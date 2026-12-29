import ConvexCovers.Tradeoff
import ConvexCovers.Small

/-! Convert the cover at large entropy scale to a model in powers of the
actual doubling constant. Below 3/2 the difference subgroup gives a
rank-zero model, so no additive error enters the exponent at K = 1. -/

noncomputable section
namespace Bukh
open Real

/-- The part of the large-scale covering theorem needed for counting. -/
def LargeModels : Prop :=
  ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
  ∀ d p : ℝ, 10^20 ≤ d → log (doubling A) ≤ d → 1 ≤ p → p ≤ log (2*d) →
  ∃ (r : ℕ) (B : Body r) (φ : Grid r →+ G) (X H : Finset G) (U : AddSubgroup G),
    (∀ x, x ∈ H ↔ x ∈ U) ∧ Covers A (plus X (B.image φ)) H ∧
    (X.card:ℝ) ≤ exp (10^7*d*p) ∧ (2:ℝ)^r ≤ exp (10^7*d) ∧
    ((B.image φ).card:ℝ)*H.card ≤ A.card * exp (10^7*d*p*exp (log (2*d)/(8*p)))

private lemma normalized_small {G : Type} [AddCommGroup G] {A : Finset G}
    (ha : A.Nonempty) (h : doubling A < 3/2) {p : ℝ} (hp : 1 ≤ p) :
    CosetModel A (10^60) (10^60*p) (10^60*p*exp (upperPrice (doubling A)/(8*p))) := by
  have hk := K_one ha
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hu : 1 ≤ upperPrice (doubling A) := le_max_left _ _
  have hu0 := zero_lt_one.trans_le hu
  obtain ⟨r,B,φ,X,H,U,hU,hc,hx,hr,hv⟩ := small_coset ha h
  refine ⟨r,B,φ,X,H,U,hU,hc,hx.trans (rpow_le_rpow_of_exponent_le hk (by positivity)),
    hr.trans (rpow_le_rpow_of_exponent_le hk (by positivity)),
    hv.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hk ?_) (by positivity))⟩
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hp)
    (one_le_exp (by positivity))

private lemma enlarged_scale {K p : ℝ} (hK : 3/2 ≤ K) (hp : 1 ≤ p) :
    ∃ d : ℝ, 10^20 ≤ d ∧ log K ≤ d ∧ upperPrice K ≤ log (2*d) ∧
      10^7*d ≤ log K * 10^30 ∧
      exp (log (2*d)/(8*p)) ≤ 10^30 * exp (upperPrice K/(8*p)) := by
  let d := max (10^20) (log (3*K))
  have hk : 0 < K := by linarith only [hK]
  have hl : 1/3 ≤ log K := by
    have ht := log_le_sub_one_of_pos (x := (3/2:ℝ)⁻¹) (by norm_num)
    rw [log_inv] at ht
    linarith only [ht,log_le_log (by norm_num) hK]
  have hd : 10^20 ≤ d := le_max_left _ _
  have hd' : log (3*K) ≤ d := le_max_right _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hu : 1 ≤ upperPrice K := le_max_left _ _
  have hu0 := zero_lt_one.trans_le hu
  have he := one_le_exp (show 0 ≤ upperPrice K/(8*p) by positivity)
  refine ⟨d,hd,(log_le_log hk (by linarith only [hk] : K ≤ 3*K)).trans hd',?_,?_,?_⟩
  · have hlog : 0 < log (3*K) := log_pos (by linarith only [hK])
    refine max_le ?_ (log_le_log (by positivity) (by linarith only [hd']))
    have ht := log_le_log (by norm_num : 0 < (2:ℝ)^2)
      (show (2:ℝ)^2 ≤ 2*d by linarith only [hd])
    rw [log_pow] at ht
    push_cast at ht
    have h2 := log2k (k:=1) le_rfl
    rw [mul_one] at h2
    linarith only [ht,h2]
  · have ht : d ≤ log K * 10^23 := by
      apply max_le (by linarith only [hl])
      rw [log_mul (by norm_num) hk.ne']
      linarith only [hl, log_le_sub_one_of_pos (x:=3) (by norm_num)]
    linarith only [ht]
  · rcases le_total (log (3*K)) (10^20) with h | h
    · have hd0 : 0 < 2*d := by linarith only [hd]
      have hd1 : d = 10^20 := max_eq_left h
      calc
        _ ≤ exp (log (2*d)) := by
          rw [exp_le_exp, div_le_iff₀ (by positivity)]
          exact le_mul_of_one_le_right (log_nonneg (by linarith only [hd]))
            (by linarith only [hp])
        _ = 2*d := exp_log hd0
        _ ≤ _ := by linarith only [he,hd1]
    · have ht : log (2*d) ≤ upperPrice K := by
        rw [show d = log (3*K) from max_eq_right h]
        exact le_max_right _ _
      refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 10^30))
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right ht (by positivity))

/-- The same constant suffices uniformly at every price, including K = 1. -/
theorem normalize (h : LargeModels) : coverTradeoff (10^60) := by
  intro G inst A ha p hp hu
  rcases lt_or_ge (doubling A) (3/2) with hk | hk
  · exact normalized_small ha hk hp
  obtain ⟨d,hd,hkd,hud,hb,he⟩ := enlarged_scale hk hp
  obtain ⟨r,B,φ,X,H,U,hU,hc,hx,hr,hv⟩ := h G A ha d p hd hkd hp (hu.trans hud)
  have hp0 := zero_lt_one.trans_le hp
  have hd0 : 0 < d := by linarith only [hd]
  have hk0 := zero_lt_one.trans_le (K_one ha)
  have hl := log_nonneg (K_one ha)
  have hb' : 10^7*d ≤ log (doubling A) * 10^60 := by linarith only [hl,hb]
  refine ⟨r,B,φ,X,H,U,hU,hc,hx.trans ?_,hr.trans ?_,
    hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  · rw [rpow_def_of_pos hk0, exp_le_exp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb' hp0.le
  · rw [rpow_def_of_pos hk0, exp_le_exp]
    exact hb'
  · rw [rpow_def_of_pos hk0, exp_le_exp]
    calc
      _ ≤ log (doubling A) * 10^30*p * (10^30*exp (upperPrice (doubling A)/(8*p))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb hp0.le) he (exp_pos _).le (by positivity)
      _ = _ := by ring

end Bukh
