import ConvexCovers.LocalParseval
import Mathlib.Algebra.Module.CharacterModule

/-! Rational characters of an arbitrary abelian group separate points. -/
noncomputable section
namespace Bukh.Fourier
open Projections.Dilate.Gibbs
open scoped Classical
abbrev Turn := AddCircle (1 : ℝ)
abbrev RationalTurn := AddCircle (1 : ℚ)
abbrev Dual (G : Type) [AddCommGroup G] := G →+ RationalTurn

def includeTurn : RationalTurn →+ Turn :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom) (by
        rw [AddSubgroup.zmultiples_le,AddMonoidHom.mem_ker]
        change ((↑(1:ℚ) : ℝ) : Turn) = 0
        rw [Rat.cast_one,AddCircle.coe_period])

lemma include_ne {q : RationalTurn} (h : q ≠ 0) : includeTurn q ≠ 0 := by
  revert h
  refine QuotientAddGroup.induction_on q ?_
  intro y hy he
  change ((↑y : ℝ) : Turn) = 0 at he
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  apply hy
  refine (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,?_⟩
  rw [zsmul_one] at hn ⊢
  exact_mod_cast hn

lemma finite_turn (q : RationalTurn) : IsOfFinAddOrder (includeTurn q) := by
  refine QuotientAddGroup.induction_on q ?_
  intro y
  change IsOfFinAddOrder ((↑y : ℝ) : Turn)
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨y,by rw [div_one]⟩

variable (G : Type) [AddCommGroup G]
def pairing : Pairing G (Dual G) where
  χ t x := (AddCircle.toCircle (includeTurn (t x)) : ℂ)
  add := by intros; simp [AddCircle.toCircle_add]
  add' := by intros; simp [AddCircle.toCircle_add]
  norm := fun _ _ => Circle.norm_coe _
  sep := by
    intro x hx
    obtain ⟨t,ht⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
    refine ⟨(t : G →+ RationalTurn),fun h => include_ne ht ?_⟩
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Circle.coe_eq_one.mp h

theorem finite_values : FiniteValues (pairing G) := by
  intro t x
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (finite_turn (t x))
  refine ⟨n,hn,?_⟩
  change (AddCircle.toCircle (includeTurn (t x)) : ℂ) ^ n = 1
  rw [← Circle.coe_pow,← AddCircle.toCircle_nsmul,he,AddCircle.toCircle_zero]
  rfl

end Bukh.Fourier
