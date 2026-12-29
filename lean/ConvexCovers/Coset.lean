import ConvexCovers.Reduction

noncomputable section
namespace Bukh
open Real Finset Projections.Dilate.Many
open scoped Classical
variable {G : Type} [AddCommGroup G] {d : ℕ}

def plus (X P : Finset G) : Finset G :=
  (X ×ˢ P).image (fun z => z.1 + z.2)

theorem plus_mem {X P : Finset G} {x y : G} (hx : x ∈ X) (hy : y ∈ P) :
    x+y ∈ plus X P := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem trivial_cover (X P : Finset G) : Covers (plus X P) X P := by
  intro z hz
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp hz
  exact ⟨x,(mem_product.mp hh).1,y,(mem_product.mp hh).2,rfl⟩

theorem add_subgroup {A V H : Finset G} (h : Covers A V H)
    (U : AddSubgroup G) (hu : ∀ x, x ∈ H ↔ x ∈ U) (w : List ℤ) :
    (sumset w A).card ≤ (sumset w V).card * H.card := by
  have he : sumset w A ⊆ plus (sumset w V) H := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_sumset.mp hz
    have hp (i : Fin w.length) := h _ (ha i)
    choose v hv u hs hu' using hp
    simp only [hu',smul_add,sum_add_distrib]
    apply plus_mem (mem_sumset.mpr ⟨v,hv,rfl⟩)
    rw [hu]
    exact U.sum_mem (fun i _ => U.zsmul_mem ((hu _).mp (hs i)) _)
  exact (card_le_card he).trans (card_image_le.trans_eq (card_product _ _))

theorem coset_count {A X H : Finset G} {B : Body d} {φ : Grid d →+ G}
    (U : AddSubgroup G) (hu : ∀ x, x ∈ H ↔ x ∈ U)
    (h : Covers A (plus X (B.image φ)) H) {w : List ℤ} (hw : admissible w)
    (hk : 0 < w.length) :
    (sumset w A).card ≤ X.card ^ w.length * scale w.length ^ d *
      ((B.image φ).card * H.card) := by
  rw [← mul_assoc]
  exact (add_subgroup h U hu w).trans
    (Nat.mul_le_mul_right _ (count (trivial_cover X (B.image φ)) hw hk))

/-- Logs of the three structural parameters, in units of log K. -/
def CosetModel (A : Finset G) (R T E : ℝ) : Prop :=
  ∃ (d : ℕ) (B : Body d) (φ : Grid d →+ G) (X H : Finset G) (U : AddSubgroup G),
    (∀ x, x ∈ H ↔ x ∈ U) ∧ Covers A (plus X (B.image φ)) H ∧
    (X.card:ℝ) ≤ doubling A ^ T ∧ (2:ℝ)^d ≤ doubling A ^ R ∧
    ((B.image φ).card:ℝ)*H.card ≤ A.card * doubling A ^ E

theorem coset_bound {A : Finset G} (hA : A.Nonempty) {R T E : ℝ} (h : CosetModel A R T E)
    {w : List ℤ} (hw : admissible w) (hk : 0 < w.length) :
    atExponent A w ((3*R+T)*w.length + E) := by
  obtain ⟨d,B,φ,X,H,U,hu,hc,hx,hd,hp⟩ := h
  have hK : 0 < doubling A := zero_lt_one.trans_le (K_one hA)
  have hs : (scale w.length : ℝ)^d ≤ (doubling A ^ R)^(3*w.length) := by
    calc
      _ ≤ ((2:ℝ)^(3*w.length))^d := by
        gcongr
        exact_mod_cast scale_bound hk
      _ = ((2:ℝ)^d)^(3*w.length) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := by gcongr
  have hcount : ((sumset w A).card : ℝ) ≤
      (X.card:ℝ)^w.length * (scale w.length:ℝ)^d * ((B.image φ).card * (H.card:ℝ)) := by
    exact_mod_cast coset_count U hu hc hw hk
  refine hcount.trans ?_
  calc
    _ ≤ (doubling A ^ T)^w.length * (doubling A ^ R)^(3*w.length) *
        (A.card * doubling A ^ E) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hK.le,← Real.rpow_mul_natCast hK.le,
        ← Real.rpow_add hK,Real.rpow_add hK ((3*R+T)*w.length)]
      push_cast
      rw [show T * (w.length:ℝ) + R * (3*w.length) = (3*R+T)*w.length by ring]
      ring

end Bukh
