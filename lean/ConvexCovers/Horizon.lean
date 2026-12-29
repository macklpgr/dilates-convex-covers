import ConvexCovers.Minimum

/-! Quantitative choice of convolution horizons.

Take both the smoothing length and the number of blocks to be
2^⌈10 log(2d)⌉.  The penalty 1/(10000p) absorbs this dyadic rounding. -/

noncomputable section
namespace Bukh.Entropy
open Projections.Dilate Projections.Dilate.Dist Projections.ExactShin Real Finset
open scoped Classical
variable {G : Type} [AddCommGroup G]
local notation "Law" => Projections.Dilate.Dist

private lemma increment_bound (P : Law G) (n : ℕ) :
    (n : ℝ) * (((P.rep n).cv P).H - (P.rep n).H) ≤ (P.rep (n+1)).H - P.H := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, zero_add, rep_one, sub_self, le_refl]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (H_cv_mono (P.rep n) P P) (Nat.cast_nonneg (α:=ℝ) n)
    rw [Nat.cast_succ, rep_succ P (n+1), rep_succ P n]
    rw [rep_succ] at ih
    linarith only [h, ih]

private lemma smooth_bound {A : Finset G} (hA : A.Nonempty) {P : Law G}
    (hP : P.raw.supp ⊆ A) {n : ℕ} (hn : 1 ≤ n) :
    ((P.rep n).cv (Dist.uniform A hA)).H ≤
      log A.card + log (doubling A) + ((P.rep n).H - P.H) := by
  let U := Dist.uniform A hA
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have ht : (0:ℝ) < (dilates 1 1 A A).card := by
    exact_mod_cast card_pos.mpr (dilates_nonempty hA hA 1 1)
  have hs : (P.cv U).raw.supp ⊆ dilates 1 1 A A := by
    intro z hz
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_map.mp hz
    exact mem_sums (hP (mem_prod.mp hx).1) (mem_prod.mp hx).2
  have hh : (P.cv U).H ≤ log (dilates 1 1 A A).card :=
    ent_bound _ id _ _ (fun _ hx => hs hx) le_rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [K_eq, log_div ht.ne' ha.ne', rep_add, rep_one]
  linarith only [hh, H_cv_mono P (P.rep k) U]

private lemma choose_length {d p : ℝ} (hd : 10^20 ≤ d) (hp : 1 ≤ p)
    (hu : p ≤ log (2*d)) :
    ∃ j : ℕ, 2 ≤ 2^j ∧ d^4 ≤ ((2^j : ℕ) : ℝ) ∧
      6 * (1 / (10000*p)) * ((j+j : ℕ) : ℝ) ≤ log (2*d) / (8*p) := by
  let j := ⌈10*log (2*d)⌉₊
  have hd0 : 0 < d := by linarith only [hd]
  have hp0 : 0 < p := by linarith only [hp]
  have hu1 := hp.trans hu
  have hj : 10*log (2*d) ≤ (j:ℝ) := Nat.le_ceil _
  have hj' : (j:ℝ) ≤ 11*log (2*d) := by
    have ht : (j:ℝ) < 10*log (2*d) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hu1])
    linarith only [ht,hu1]
  have hj1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith only [hj,hu1])
  refine ⟨j, by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj1, ?_, ?_⟩
  · push_cast
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_pow]
    push_cast
    have h2 : 1/2 ≤ log 2 := by
      have t := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
      rw [log_inv] at t
      linarith only [t]
    have ht : log d ≤ log (2*d) := log_le_log hd0 (by linarith only [hd0])
    linarith only [hj,hu1,ht,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j)]
  · push_cast
    field_simp
    linarith only [hj',hu1]

private lemma length_slack {d p l : ℝ} (hd : 10^20 ≤ d) (hp : 1 ≤ p)
    (hu : p ≤ log (2*d)) (hl : d^4 ≤ l) :
    10000*d*p*exp (log (2*d)/(8*p)) ≤ l * (1/1000000) := by
  have hd0 : 0 < d := by linarith only [hd]
  have hp0 : 0 < p := by linarith only [hp]
  have h2 : 0 < 2*d := by positivity
  have hp' : p ≤ 2*d := by linarith only [hu, log_le_sub_one_of_pos h2]
  have he : exp (log (2*d)/(8*p)) ≤ 2*d := by
    refine le_trans ?_ (exp_log h2).le
    rw [exp_le_exp, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (hp0.le.trans hu) (by linarith only [hp])
  calc
    _ ≤ 10000*d*(2*d)*(2*d) := by gcongr
    _ ≤ l * (1/1000000) := by
      have h := mul_le_mul_of_nonneg_right
        (show 40000*1000000 ≤ d by linarith only [hd]) (show 0 ≤ d^3 by positivity)
      linarith only [hl,h]

/-- One law with a small entropy increment at length l and controlled
entropy after adding m independent blocks to the uniform law on A. -/
theorem horizon_law {A : Finset G} (hA : A.Nonempty) {d p : ℝ}
    (hd : 10^20 ≤ d) (hK : log (doubling A) ≤ d) (hp : 1 ≤ p)
    (hu : p ≤ log (2*d)) :
    ∃ (P : Law G) (l m : ℕ), P.raw.supp ⊆ A ∧
      log A.card - P.H ≤ 10000*d*p ∧ self P ≤ 2*d ∧ (P.cv P).H - P.H ≤ 3*d ∧
      ((P.rep l).cv P).H - (P.rep l).H ≤ 1/1000000 ∧
      ((P.rep (l*m)).cv (Dist.uniform A hA)).H ≤
        log A.card + 20000*d*p*exp (log (2*d)/(8*p)) ∧
      20000*d*p*exp (log (2*d)/(8*p)) + 1 ≤ (m:ℝ)/2 := by
  obtain ⟨j,hj,hl,he⟩ := choose_length hd hp hu
  let l := 2^j
  have hd0 : 0 < d := by linarith only [hd]
  have hp0 : 0 < p := by linarith only [hp]
  have hs := length_slack hd hp hu hl
  have hmin : d ≤ 10000*d*p*exp (log (2*d)/(8*p)) := by
    have hu0 : 0 < log (2*d) := hp0.trans_le hu
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_exp (by positivity)))
    exact (show d ≤ 10000*d by linarith only [hd0]).trans
      (le_mul_of_one_le_right (by positivity) hp)
  have hl0 : 0 < l := by positivity
  have hll : 1 ≤ l*l := Nat.mul_pos hl0 hl0
  have hstep : l+1 ≤ l*l := by
    have h2 : l*2 ≤ l*l := Nat.mul_le_mul_left l hj
    omega
  have ha : 0 < 1/(10000*p) := by positivity
  obtain ⟨P,hP,hdef,hself,hplus,hg⟩ := growth_law hA ha
  have hbase : log A.card - P.H ≤ 10000*d*p := by
    have h := hdef.trans hK
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h
    linarith only [h]
  have hgrowth : (P.rep (l*l)).H - P.H ≤ 10000*d*p*exp (log (2*d)/(8*p)) := by
    have h := hg (l*l) (j+j) hll (by rw [pow_add])
    have h0 := sub_nonneg.mpr (one_le_exp (show 0 ≤ 6 * (1 / (10000*p)) *
      ((j+j : ℕ):ℝ) by positivity))
    have hb := h.trans ((mul_le_mul_of_nonneg_right hK h0).trans
      (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
        (exp_le_exp.mpr he)) hd0.le))
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hb
    linarith only [hb]
  refine ⟨P,l,l,hP,hbase,hself.trans (by linarith only [hK]),
    hplus.trans (by linarith only [hK]),?_,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (show (0:ℝ) < l by positivity)).mp
    exact (increment_bound P l).trans
      ((sub_le_sub (rep_le P hstep) le_rfl).trans (hgrowth.trans hs))
  · linarith only [smooth_bound hA hP hll, hK, hgrowth, hmin]
  · change _ ≤ ((2^j : ℕ):ℝ)/2
    linarith only [hs,hmin,hd]

end Bukh.Entropy
