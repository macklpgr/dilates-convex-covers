import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Phase distances on the circle, measured in turns. -/

namespace Bukh.Fourier
open Real

/-- A short chord gives a principal phase of at most one sixty-fourth of a turn. -/
theorem chord (z : AddCircle (1 : ℝ)) (h : ‖(z.toCircle : ℂ) - 1‖ ≤ 1/16) :
    ∃ t : ℝ, |t| ≤ 1/64 ∧ (t : AddCircle (1 : ℝ)) = z := by
  have hz := Set.mem_univ z
  rw [← AddCircle.coe_image_Icc_eq (1 : ℝ) (-(1/2))] at hz
  obtain ⟨t,⟨hl,hr⟩,rfl⟩ := hz
  refine ⟨t,?_,rfl⟩
  have ht : |t| ≤ 1/2 := abs_le.mpr ⟨hl,by linarith only [hr]⟩
  have ht' : |π*t| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin ht'
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hs
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * t / 2 = π*t by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [hs,h]

/-- Uniform lower bound on the real part on the outer arc of the phase constraint. -/
theorem real_part (t : ℝ) (ht : |t| ≤ 1/8) :
    1/2 ≤ (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ).re := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    ← Real.cos_abs, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos])
  rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le, pi_pos]

end Bukh.Fourier
