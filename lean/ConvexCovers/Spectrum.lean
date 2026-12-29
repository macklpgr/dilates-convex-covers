import ConvexCovers.LocalParseval

/-! Test every finite subset of the Bohr set at squared modulus 1/2. -/
noncomputable section
namespace Bukh.Fourier
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Gibbs
open Projections.ExactShin Real Finset
open scoped Classical
local notation "Law" => Projections.Dilate.Dist
variable {G T : Type} [AddCommGroup G] [AddCommGroup T] (B : Pairing G T)

lemma spectrum_count (hv : FiniteValues B) (P : Law G) (l m : ℕ)
    (A E : Finset G) (ha : A.Nonempty) (he : E.Nonempty)
    {c : ℝ} (hc : ((P.rep (l*m)).cv (Dist.uniform A ha)).H ≤ log A.card + c)
    (hm : c + 1 ≤ (m:ℝ)/2)
    (hs : ∀ t, 1/2 ≤ B.spec (P.rep l) t → 1/4 ≤ B.spec (Dist.uniform E he) t) :
    (E.card : ℝ) ≤ 8 * A.card * exp c := by
  let U := Dist.uniform A ha
  let V := Dist.uniform E he
  let Z := (P.rep (l*m)).cv U
  obtain ⟨μ,hμ⟩ := finite_average B hv
    ((diff Z).raw.supp ∪ (diff V).raw.supp ∪ (diff U).raw.supp)
  have hz := local_parseval B μ Z (fun x hx => hμ x (by simp [hx]))
  have hv' := local_parseval B μ V (fun x hx => hμ x (by simp [hx]))
  have hu := local_parseval B μ U (fun x hx => hμ x (by simp [hx]))
  have hi := μ.ev_mono (f := B.spec Z)
    (g := fun t => 4 * B.spec V t + exp (-(m:ℝ)/2) * B.spec U t) (by
      intro t _
      by_cases ht : 1/2 ≤ B.spec (P.rep l) t
      · have ht' : 1/4 ≤ B.spec V t := hs t ht
        exact ((B.admissible Z).le t).trans
          ((show 1 ≤ 4 * B.spec V t by linarith only [ht']).trans
            (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le ((B.admissible U).nonneg t))))
      · refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) ((B.admissible V).nonneg t)) ?_
        rw [show Z = (P.rep (l*m)).cv U from rfl,B.spec_cv,spec_rep]
        apply mul_le_mul_of_nonneg_right _ ((B.admissible U).nonneg t)
        rw [show -(m:ℝ)/2 = m*(-(1:ℝ)/2) by ring,exp_nat_mul]
        apply pow_le_pow_left₀ ((B.admissible _).nonneg _)
        linarith only [not_le.mp ht, add_one_le_exp (-1/2)])
  unfold ev at hi hz hv' hu
  rw [hz,FinProb.avg_add,FinProb.avg_mul,FinProb.avg_mul,hv',hu,
    uniform_collision E he,uniform_collision A ha] at hi
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hE : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr he
  have hlo : ((A.card:ℝ) * exp c)⁻¹ ≤ collision Z := by
    have hg := (Many.collision_le_entropy Z).trans hc
    have hb := exp_le_exp.mpr (show -(log A.card + c) ≤ log (collision Z) by linarith)
    rwa [exp_log (collision_pos _),exp_neg,exp_add,exp_log hA] at hb
  have htail : 2 * (exp (-(m:ℝ)/2) * (A.card:ℝ)⁻¹) ≤ ((A.card:ℝ) * exp c)⁻¹ := by
    rw [mul_inv_rev,← exp_neg,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ exp 1 * exp (-(m:ℝ)/2) := by gcongr; linarith [add_one_le_exp 1]
      _ ≤ exp (-c) := by rw [← exp_add,exp_le_exp]; linarith only [hm]
  have hfinal : ((A.card:ℝ) * exp c)⁻¹ ≤ 8 * (E.card:ℝ)⁻¹ := by
    linarith only [hi,hlo,htail]
  rw [inv_le_iff_one_le_mul₀ (by positivity),mul_right_comm,
    ← div_eq_mul_inv,one_le_div hE] at hfinal
  linarith only [hfinal]

end Bukh.Fourier
