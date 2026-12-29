import ConvexCovers.SetBounds

noncomputable section
namespace Bukh
open Projections.Dilate Projections.Dilate.Many Real Finset
open scoped Classical
variable {G : Type} [AddCommGroup G]

def doubling (A : Finset G) : ℝ := ((A ×ˢ A).image fun x => x.1 + x.2).card / (A.card : ℝ)

def admissible (w : List ℤ) : Prop := ∀ a ∈ w, a.natAbs ≤ 2 ^ w.length

def atExponent (A : Finset G) (w : List ℤ) (E : ℝ) : Prop :=
  ((sumset w A).card : ℝ) ≤ (A.card : ℝ) * doubling A ^ E

def question14 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G]
    (A : Finset G), A.Nonempty → ∀ w : List ℤ, admissible w → atExponent A w (C * w.length)

def integerQuestion : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ), A.Nonempty →
    ∀ w : List ℤ, admissible w → atExponent A w (C * w.length)

theorem specializes (h : question14) : integerQuestion := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h ℤ⟩

theorem image_iff {w : List ℤ} {A : Finset G} {x : G} :
    x ∈ sumset w A ↔ ∃ y : Fin w.length → G, (∀ i, y i ∈ A) ∧ ∑ i, w.get i • y i = x :=
  mem_sumset

theorem K_eq (A : Finset G) :
    doubling A = ((dilates 1 1 A A).card : ℝ) / A.card := by
  simp only [doubling,dilates,one_smul]

theorem inclusive {w : List ℤ} (h : admissible w) : fits (w.length+1) w := by
  intro a ha
  apply lt_of_le_of_lt (h a ha)
  rw [pow_succ]
  have : 0 < 2 ^ w.length := by positivity
  omega

end Bukh
