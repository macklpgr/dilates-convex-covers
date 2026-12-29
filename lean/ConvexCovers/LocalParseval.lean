import ConvexCovers.Minimum

/-! Exact Fourier averaging on any prescribed finite list of supports.
A rational character detecting x has finite order at x. Averaging its
multiples up to that order kills x. Convolving the averaging laws keeps
all previous zeros. This replaces integration over the compact dual. -/

noncomputable section
namespace Bukh.Fourier
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Gibbs
open Projections.ExactShin Real Finset
open scoped Classical
variable {G T : Type} [AddCommGroup G] [AddCommGroup T] (B : Pairing G T)

def FiniteValues : Prop := ∀ t x, ∃ n : ℕ, 0 < n ∧ B.χ t x ^ n = 1

lemma finite_average (hv : FiniteValues B) (E : Finset G) :
    ∃ μ : Projections.Dilate.Dist T, ∀ x ∈ E, x ≠ 0 → ceval μ (fun t => B.χ t x) = 0 := by
  induction E using Finset.induction_on with
  | empty => exact ⟨point 0, by simp⟩
  | @insert x E _ ih =>
    obtain ⟨μ,hμ⟩ := ih
    by_cases hx : x = 0
    · exact ⟨μ, fun y hy hn => hμ y ((mem_insert.mp hy).resolve_left (by grind)) hn⟩
    obtain ⟨t,ht⟩ := B.sep x hx
    obtain ⟨n,hn,he⟩ := hv t x
    let ν := (Projections.Dilate.Dist.uniform (range n) ⟨0,mem_range.mpr hn⟩).map (fun i => i • t)
    have hz : ceval ν (fun s => B.χ s x) = 0 := by
      have hs := geom_sum_mul (B.χ t x) n
      rw [he,sub_self] at hs
      have h0 := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr ht)
      have hpow (i : ℕ) : B.χ (i • t) x = B.χ t x ^ i := by
        induction i with
        | zero => simp
        | succ i hi => rw [succ_nsmul,B.add',hi,pow_succ]
      unfold ν
      rw [ceval_map]
      simp only [ceval,Projections.Dilate.Dist.uniform,Projections.ExactShin.uniform,hpow]
      apply Eq.trans (b := (↑((n:ℝ)⁻¹) : ℂ) * ∑ i ∈ range n, B.χ t x ^ i)
      · rw [Finset.mul_sum]
        exact sum_congr rfl fun i hi => by simp [hi]
      · rw [h0,mul_zero]
    refine ⟨μ.cv ν, fun y hy hn' => ?_⟩
    simp only [ceval_cv,B.add',ceval_mul,ceval_mul']
    rcases mem_insert.mp hy with rfl | h
    · rw [hz,mul_zero]
    · rw [hμ y h hn',zero_mul]

lemma local_parseval (μ : Projections.Dilate.Dist T) (P : Projections.Dilate.Dist G)
    (h : ∀ x ∈ (diff P).raw.supp, x ≠ 0 → ceval μ (fun t => B.χ t x) = 0) :
    μ.ev (B.spec P) = collision P := by
  have he : ceval μ (B.phi (diff P)) = (collision P : ℂ) := by
    rw [← diff_zero,← ceval_atom]
    simp only [Pairing.phi,ceval,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    simp_rw [mul_left_comm _ ((↑((diff P).raw.w x)) : ℂ),← Finset.mul_sum]
    by_cases hn : x = 0
    · simp only [hn,B.zero,if_true]
      rw [show (∑ i ∈ μ.raw.supp, (μ.raw.w i:ℂ) * 1) = 1 from ceval_const μ 1]
    · rw [show (∑ i ∈ μ.raw.supp, (μ.raw.w i:ℂ) * B.χ i x) = 0 from h x hx hn,if_neg hn]
  apply Complex.ofReal_injective
  simpa only [ceval,B.phi_diff,ev,FinProb.avg,Complex.ofReal_sum,Complex.ofReal_mul] using he

omit [AddCommGroup G] in
lemma uniform_collision (E : Finset G) (hE : E.Nonempty) :
    collision (Projections.Dilate.Dist.uniform E hE) = (E.card : ℝ)⁻¹ := by
  have he : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr hE
  unfold collision
  simp only [Projections.Dilate.Dist.uniform,Projections.ExactShin.uniform]
  apply Eq.trans (b := ∑ _x ∈ E, ((E.card : ℝ)⁻¹)^2)
  · exact sum_congr rfl fun x hx => by simp [hx]
  · rw [sum_const,nsmul_eq_mul]
    field_simp

lemma spec_rep (P : Projections.Dilate.Dist G) (l m : ℕ) (t : T) :
    B.spec (P.rep (l*m)) t = B.spec (P.rep l) t ^ m := by
  induction m with
  | zero =>
    rw [mul_zero,rep_zero,Pairing.spec,Pairing.phi,ceval_point,B.zero]
    simp
  | succ m ih => rw [Nat.mul_succ,rep_add,B.spec_cv,ih,pow_succ]

end Bukh.Fourier
