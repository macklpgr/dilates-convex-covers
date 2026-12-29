import ConvexCovers.Tradeoff
import Mathlib.Combinatorics.Additive.VerySmallDoubling

/-!
# The range below the three-halves threshold

Use Mathlib's multiplicative form of the very small doubling theorem
(Yaël Dillies, Patrick Luo and Bhavik Mehta). The exact subgroup order
keeps the progression cost in powers of the true doubling, even at K = 1.
-/

noncomputable section
namespace Bukh
open Finset Real
open scoped Classical Pointwise
variable {G : Type} [AddCommGroup G] {A : Finset G}

/-- The difference subgroup has exactly the size of the sumset.
    Any element of the original set can serve as the coset representative. -/
theorem small_subgroup (ha : A.Nonempty) (h : doubling A < 3/2) :
    ∃ (U : AddSubgroup G) (H : Finset G), (∀ x, x ∈ H ↔ x ∈ U) ∧
      H.card = (plus A A).card ∧ ∀ a ∈ A, Covers A {a} H := by
  let T : Finset (Multiplicative G) := A
  have hA : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have he : (T*T).card = (plus A A).card := by rw [mul_def]; rfl
  have ht : ((T*T).card : ℚ) < 3/2 * T.card := by
    rw [← Rat.cast_lt (K := ℝ),he]
    push_cast
    exact (div_lt_iff₀ hA).mp h
  let H : Finset G := T⁻¹ * T
  let U : AddSubgroup G := AddSubgroup.toSubgroup.symm (invMulSubgroup T ht)
  refine ⟨U,H,?_,(card_inv_mul_of_doubling_lt_three_halves ht).trans he,?_⟩
  · intro x
    change Multiplicative.ofAdd x ∈ T⁻¹ * T ↔
      Multiplicative.ofAdd x ∈ (invMulSubgroup T ht : Set (Multiplicative G))
    rw [← mem_coe,coe_mul,invMulSubgroup_eq_inv_mul]
  · intro a ha x hx
    refine ⟨a,mem_singleton_self _, -a+x,?_,by abel⟩
    change (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd x ∈ T⁻¹ * T
    exact mul_mem_mul (inv_mem_inv ha) hx

/-- In dimension zero both the body and its lattice consist of the origin. -/
def zeroBody : Body 0 where
  region := Set.univ
  convex := convex_univ
  zero := Set.mem_univ _
  symm := fun _ => Set.mem_univ _
  points := {0}
  mem := fun x => by simp [Subsingleton.elim x 0]

/-- A rank-zero model with one translate, at cost K. -/
theorem small_coset (ha : A.Nonempty) (h : doubling A < 3/2) :
    CosetModel A 0 0 1 := by
  obtain ⟨U,H,hu,he,hc⟩ := small_subgroup ha h
  have hA : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  obtain ⟨a,ha⟩ := ha
  have hi : zeroBody.image (0 : Grid 0 →+ G) = {0} := by simp [Body.image,zeroBody]
  refine ⟨0,zeroBody,0,{a},H,U,hu,?_,by simp,by simp,?_⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,eq⟩ := hc a ha x hx
    rw [hi]
    exact ⟨y+0,plus_mem hy (mem_singleton_self _),z,hz,by simpa using eq⟩
  · rw [hi,card_singleton,Nat.cast_one,one_mul,he,rpow_one]
    change _ ≤ (A.card : ℝ) * ((plus A A).card / (A.card : ℝ))
    rw [mul_div_cancel₀ _ hA.ne']

end Bukh
