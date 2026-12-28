import Research.Coset

/-! The premise 'coverTradeoff' is explicit. Its paper proof is not formalized. -/
noncomputable section
namespace Bukh
open Real
variable {G : Type} [AddCommGroup G]

def upperPrice (K : ℝ) := max 1 (log (2 * log (3*K)))
def price (K k : ℝ) := max 1 (upperPrice K / (8 * log (2*k)))

def coverTradeoff (C : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
  ∀ p : ℝ, 1 ≤ p → p ≤ upperPrice (doubling A) →
  CosetModel A C (C*p) (C*p*exp (upperPrice (doubling A)/(8*p)))

lemma log2k {k : ℝ} (hk : 1 ≤ k) : 1/2 ≤ log (2*k) := by
  have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by positivity)
  rw [log_inv] at h
  exact le_trans (b := log 2) (by linarith) (log_le_log (by norm_num) (by linarith))

lemma price_spec {K k : ℝ} (hk : 1 ≤ k) :
    1 ≤ price K k ∧ price K k ≤ upperPrice K ∧
    exp (upperPrice K / (8 * price K k)) ≤ 2*k := by
  have hu : 1 ≤ upperPrice K := le_max_left _ _
  have hp : 1 ≤ price K k := le_max_left _ _
  have ht := log2k hk
  refine ⟨hp,max_le hu ((div_le_iff₀ (by linarith : 0 < 8 * log (2*k))).mpr ?_),?_⟩
  · exact le_mul_of_one_le_right (by linarith) (by linarith)
  · have h : upperPrice K / (8 * log (2*k)) ≤ price K k := le_max_right _ _
    have hh := (div_le_iff₀ (by linarith : 0 < 8 * log (2*k))).mp h
    apply le_trans _ (exp_log (by linarith : 0 < 2*k)).le
    rw [exp_le_exp, div_le_iff₀ (by linarith : 0 < 8 * price K k)]
    exact hh.trans_eq (by ring)

lemma price_bound {K k B : ℝ} (hK : 1 ≤ K) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hb : log K ≤ k ^ B) : price K k ≤ 1 + B := by
  have ht := log2k hk
  have hk' : 0 < k := by linarith
  have hK' : 0 < K := by linarith
  have hp : 0 < log (3*K) := log_pos (by linarith)
  have hm := one_le_rpow hk hB
  have hz : 2 * log (3*K) ≤ (2:ℝ)^3 * k ^ B := by
    rw [log_mul (by norm_num) hK'.ne']
    linarith [log_le_sub_one_of_pos (x:=3) (by norm_num)]
  have hv := log_le_log (by positivity) hz
  rw [log_mul (x := (2:ℝ)^3) (by positivity) (by positivity),log_pow,log_rpow hk'] at hv
  have hn : B * log k ≤ B * log (2*k) :=
    mul_le_mul_of_nonneg_left (log_le_log hk' (by linarith)) hB
  have hl : log 2 ≤ log (2*k) := log_le_log (by norm_num) (by linarith)
  unfold price upperPrice
  apply max_le (by linarith)
  rw [div_le_iff₀ (by linarith : 0 < 8 * log (2*k))]
  push_cast at hv
  apply max_le <;> nlinarith [mul_nonneg hB (show 0 ≤ log (2*k) by linarith)]

theorem balanced_of_cover {C : ℝ} (hC : 0 < C) (hc : coverTradeoff C)
    {A : Finset G} (ha : A.Nonempty) {w : List ℤ} (hw : admissible w)
    (hk : 0 < w.length) :
    atExponent A w (6*C*price (doubling A) w.length*w.length) := by
  have hk' : (1:ℝ) ≤ w.length := by exact_mod_cast hk
  obtain ⟨hl,hu,he⟩ := price_spec (K := doubling A) hk'
  have H := coset_bound ha (hc G A ha _ hl hu) hw hk
  refine le_trans H (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (K_one ha) ?_)
    (by positivity))
  have hp : 0 ≤ price (doubling A) w.length := by linarith
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hC.le hp)
  have h2 := mul_le_mul_of_nonneg_left hl
    (mul_nonneg hC.le (show (0:ℝ) ≤ w.length by positivity))
  linarith only [h1,h2]

theorem fixed_range_of_cover {C : ℝ} (hC : 0 < C) (hc : coverTradeoff C)
    {B : ℝ} (hB : 0 ≤ B) {A : Finset G} (ha : A.Nonempty)
    {w : List ℤ} (hw : admissible w) (h : log (doubling A) ≤ (w.length:ℝ) ^ B) :
    atExponent A w (6*C*(1+B)*w.length) := by
  by_cases hk : 0 < w.length
  · have hp := price_bound (K_one ha) (by exact_mod_cast hk) hB h
    refine le_trans (balanced_of_cover hC hc ha hw hk)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (K_one ha) ?_) (by positivity))
    gcongr
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact empty ha _

end Bukh
