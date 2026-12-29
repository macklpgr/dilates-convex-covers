import ConvexCovers.Cover
import ConvexCovers.Normalize
import ConvexCovers.BitHeight

/-! Unconditional dilate estimates. The only range restriction on doubling
in the linear bound is written explicitly in `fixed_range`. -/
noncomputable section
namespace Bukh
open Real Finset
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem large_models : LargeModels := by
  intro G _ A ha d p hd hK hp hu
  obtain ⟨r,Q,φ,X,H,U,_,_,hh,hc,_,he,hr,hx,hv⟩ := construct_cover ha hd hK hp hu
  refine ⟨r,Q,φ,X,H,U,hh,?_,hx,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,z,hz,rfl⟩ := hc _ ha
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hz
    exact ⟨x+u,plus_mem hx (mem_product.mp hm).1,v,(mem_product.mp hm).2,
      (add_assoc _ _ _).symm⟩
  · rw [← log_le_iff_le_exp (by positivity),log_pow]
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) hr
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [he,Nat.cast_mul] at hv
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show (Q.image φ).card ≤ Q.points.card
      from card_image_le)) (by positivity)).trans hv

/-- The previously conditional covering premise, at the actual doubling. -/
theorem cover_tradeoff : coverTradeoff (10^60) := normalize large_models

/-- Theorem 1. Each integer is independently chosen up to the real bit height. -/
theorem bit_height {A : Finset G} (ha : A.Nonempty) {b : ℝ} (hb : 0 ≤ b)
    {w : List ℤ} (hw : ∀ a ∈ w, |(a:ℝ)| ≤ 2 ^ b) (hk : 0 < w.length) :
    atExponent A w (4*10^60*(b+w.length*(1+log (log (3*doubling A)) / log (2*w.length)))) :=
  bit_height_of_cover (by norm_num) cover_tradeoff ha hb hw hk

theorem balanced {A : Finset G} (ha : A.Nonempty) {w : List ℤ} (hw : admissible w)
    (hk : 0 < w.length) :
    atExponent A w (6*10^60*price (doubling A) w.length*w.length) :=
  balanced_of_cover (by norm_num) cover_tradeoff ha hw hk

/-- Corollary 2, including zero and both signed endpoints. -/
theorem fixed_range {B : ℝ} (hB : 0 ≤ B) {A : Finset G} (ha : A.Nonempty)
    {w : List ℤ} (hw : admissible w) (h : log (doubling A) ≤ (w.length:ℝ) ^ B) :
    atExponent A w (6*10^60*(1+B)*w.length) :=
  fixed_range_of_cover (by norm_num) cover_tradeoff hB ha hw h

end Bukh
