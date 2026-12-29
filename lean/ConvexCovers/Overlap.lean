import ConvexCovers.Minimum
import ConvexCovers.Coset

/-! Almost invariant translates from an entropy increment.

We bound the squared ℓ¹ distance by four times the relative entropy using
square roots of the atom weights.  This applies to laws with different
supports, provided the first support lies in the second. -/

noncomputable section
namespace Bukh.Entropy
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Gibbs
open Projections.ExactShin Real Finset
open scoped Classical

private lemma atom_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (√p - √q)^2 ≤ p * (-log q - -log p) + q - p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h, sq_sqrt hq.le]
  have hsp := Real.sqrt_pos.2 h
  have hsq := Real.sqrt_pos.2 hq
  have e : p * (√q / √p) = √p * √q := by
    calc
      _ = (√p * √p) * (√q / √p) := by rw [← sq, sq_sqrt hp]
      _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ hsp.ne']
  have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hsq hsp)) hp
  rw [log_div hsq.ne' hsp.ne', log_sqrt hq.le, log_sqrt hp, mul_sub p (_ / √p), e] at t
  rw [sub_sq, sq_sqrt hp, sq_sqrt hq.le]
  linarith only [t]

private lemma atom_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    |p-q|^2 ≤ (p * (-log q - -log p) + q - p) * (2*(p+q)) := by
  have e : p-q = (√p - √q) * (√p + √q) := by
    rw [mul_comm, ← sq_sub_sq, sq_sqrt hp, sq_sqrt hq.le]
  rw [sq_abs, e, mul_pow]
  apply mul_le_mul (atom_gap hp hq) _ (sq_nonneg _) ((sq_nonneg _).trans (atom_gap hp hq))
  linarith only [sq_nonneg (√p - √q), sq_sqrt hp, sq_sqrt hq.le]

variable {α : Type}

private lemma ev_distance (P Q : Projections.Dilate.Dist α) (hs : P.raw.supp ⊆ Q.raw.supp) :
    (∑ x ∈ Q.raw.supp, |P.raw.w x - Q.raw.w x|)^2 ≤
    4 * (P.ev (fun x => -log (Q.raw.w x)) - P.H) := by
  have hp : ∑ x ∈ Q.raw.supp, P.raw.w x = 1 :=
    (sum_subset hs (fun x _ => P.raw.outside x)).symm.trans P.raw.total
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul Q.raw.supp
    (f := fun x => P.raw.w x * (-log (Q.raw.w x) - -log (P.raw.w x)) +
      Q.raw.w x - P.raw.w x)
    (g := fun x => 2*(P.raw.w x + Q.raw.w x))
    (r := fun x => |P.raw.w x - Q.raw.w x|)
    (fun x hx => (sq_nonneg _).trans (atom_gap (P.raw.nonneg x) (Q.pos x hx)))
    (fun x _ => mul_nonneg (by norm_num) (add_nonneg (P.raw.nonneg x) (Q.raw.nonneg x)))
    (fun x hx => atom_bound (P.raw.nonneg x) (Q.pos x hx))
  refine hc.trans_eq ?_
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, hp, Q.raw.total,
    ← sum_subset hs (f := fun x => P.raw.w x * (-log (Q.raw.w x) - -log (P.raw.w x)))
      (fun x _ hx => by simp [P.raw.outside x hx]), H_ev, ← P.raw.avg_sub]
  unfold FinProb.avg
  ring

private lemma ceval_distance (P Q : Projections.Dilate.Dist α) (hs : P.raw.supp ⊆ Q.raw.supp)
    (f : α → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ‖ceval P f - ceval Q f‖^2 ≤ 4 * (P.ev (fun x => -log (Q.raw.w x)) - P.H) := by
  refine le_trans ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _ => abs_nonneg _))).mpr ?_)
    (ev_distance P Q hs)
  rw [ceval, ceval, sum_subset hs (f := fun x => (P.raw.w x : ℂ) * f x)
    (fun x _ hx => by simp [P.raw.outside x hx]), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

private lemma markov (P : Projections.Dilate.Dist α) (d : α → ℝ)
    (hn : ∀ x ∈ P.raw.supp, 0 ≤ d x)
    (he : P.ev d ≤ 1/1000000) :
    9/10 ≤ ∑ x ∈ P.raw.supp with d x ≤ 1/100000, P.raw.w x := by
  have h := sum_filter_add_sum_filter_not P.raw.supp (fun x => d x ≤ 1/100000) P.raw.w
  rw [P.raw.total] at h
  have t : (∑ x ∈ P.raw.supp with ¬d x ≤ 1/100000, P.raw.w x) * (1/100000) ≤ P.ev d := by
    rw [sum_mul, sum_filter]
    refine sum_le_sum fun x hx => ?_
    split
    · exact mul_le_mul_of_nonneg_left (le_of_not_ge ‹_›) (P.raw.nonneg x)
    · exact mul_nonneg (P.raw.nonneg x) (hn x hx)
  linarith only [h,t,he]

variable {G : Type} [AddCommGroup G]

/-- A single high-mass set of translates works for every unit-bounded test. -/
theorem overlap (P W : Projections.Dilate.Dist G)
    (h : (W.cv P).H - W.H ≤ 1/1000000) :
    ∃ S : Finset G, S ⊆ P.raw.supp ∧ 9/10 ≤ ∑ x ∈ S, P.raw.w x ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ f : G → ℂ, (∀ z, ‖f z‖ ≤ 1) →
      ‖ceval W (fun z => f (z + x)) - ceval W (fun z => f (z + y))‖ ≤ 1/32 := by
  let Q := W.cv P
  let D (x : G) := W.ev (fun z => -log (Q.raw.w (z+x))) - W.H
  have hmean : P.ev D = (W.cv P).H - W.H := by
    unfold D ev
    rw [P.raw.avg_sub, P.raw.avg_const, H_ev (W.cv P), ev_cv,
      ev_swap W P (fun z x => -log (Q.raw.w (z+x)))]
  have htest (x : G) (hx : x ∈ P.raw.supp) (f : G → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
      ‖ceval W (fun z => f (z+x)) - ceval Q f‖^2 ≤ 4 * D x := by
    have hs : (W.map (fun z => z+x)).raw.supp ⊆ Q.raw.supp := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨(z,x), mem_prod.mpr ⟨hz,hx⟩, rfl⟩
    have hc := ceval_distance _ _ hs f hf
    rw [ceval_map, ev_map, H_inj W (fun _ _ he => add_right_cancel he)] at hc
    exact hc
  have hn (x : G) (hx : x ∈ P.raw.supp) : 0 ≤ D x := by
    have h0 := (sq_nonneg _).trans (htest x hx (fun _ => 0) (by simp))
    linarith only [h0]
  let S := P.raw.supp.filter (fun x => D x ≤ 1/100000)
  refine ⟨S,filter_subset _ _,markov P D hn (hmean.le.trans h),?_⟩
  intro x hx y hy f hf
  have bound (a : G) (ha : a ∈ S) :
      ‖ceval W (fun z => f (z+a)) - ceval Q f‖ ≤ 1/64 := by
    obtain ⟨ha', hD⟩ := mem_filter.mp ha
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/64)).mp
    linarith only [htest a ha' f hf,hD]
  have hxy := norm_sub_le_of_le (bound x hx) (bound y hy)
  rw [sub_sub_sub_cancel_right] at hxy
  exact hxy.trans (by norm_num)

end Bukh.Entropy
