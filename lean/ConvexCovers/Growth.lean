import ConvexCovers.Entropy

noncomputable section
namespace Bukh.Entropy
open Projections.Dilate Projections.Dilate.Dist Real Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] {P Q : Projections.Dilate.Dist G} {a : ℝ}

lemma twice (h : Minimal a P Q) {n : ℕ} (hn : 0 < n) :
    growth P Q (2*n) ≤ growth P Q n + 6*(d P Q + a * growth P Q n) := by
  have hy := double_le (Q.rep n) (P.rep n)
  rw [d_comm] at hy
  have hx := double_le (P.rep n) (Q.rep n)
  have hp := project h hn
  rw [two_mul]
  simp only [growth,rep_add] at *
  linarith only [hx,hy,hp]

theorem dyadic (h : Minimal a P Q) (ha : 0 ≤ a) (j : ℕ) :
    a * growth P Q (2^j) ≤ d P Q * ((1+6*a)^j - 1) := by
  induction j with
  | zero => simp [growth,rep_one]
  | succ j ih =>
    rw [pow_succ' 2,pow_succ (1+6*a)]
    have hp := mul_le_mul_of_nonneg_left (twice h (by positivity : 0 < 2^j)) ha
    have he := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+6*a by positivity)
    linarith only [hp,he]

lemma rep_le (X : Projections.Dilate.Dist G) {m n : ℕ} (hm : m ≤ n) :
    (X.rep m).H ≤ (X.rep n).H := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [rep_add]
  exact H_cv_left _ _

/-- The finite-horizon inequality used in the tradeoff, for the sum convention. -/
theorem horizon (h : Minimal a P Q) (ha : 0 ≤ a) {n j : ℕ} (hn : 0 < n) (hj : n ≤ 2^j) :
    a * ((P.rep n).H - P.H) ≤ d P Q * (exp (6*a*j) - 1) := by
  have hm := rep_le Q (show 1 ≤ 2^j from hn.trans_le hj)
  rw [rep_one] at hm
  have hh : (P.rep n).H - P.H ≤ growth P Q (2^j) := by
    unfold growth
    linarith only [hm,rep_le P hj]
  apply le_trans (mul_le_mul_of_nonneg_left hh ha)
  apply (dyadic h ha j).trans
  apply mul_le_mul_of_nonneg_left _ (d_nonneg P Q)
  refine sub_le_sub ?_ le_rfl
  rw [mul_comm (6*a), Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Real.add_one_le_exp (6*a)]

end Bukh.Entropy
