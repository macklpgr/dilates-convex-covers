import ConvexCovers.Convex

noncomputable section
namespace Bukh
open Finset Projections.Dilate.Many
open scoped Classical

variable {d : ℕ} {G : Type} [AddCommGroup G]

lemma split_sum {A X : Finset G} {B : Body d} {φ : Grid d →+ G}
    (h : Covers A X (B.image φ)) {w : List ℤ} {z : G} (hz : z ∈ sumset w A) :
    ∃ c : Fin w.length → G, (∀ i, c i ∈ X) ∧
    ∃ x : Fin w.length → Grid d, (∀ i, x i ∈ B.points) ∧ z = wt w c + φ (wt w x) := by
  obtain ⟨a,ha,rfl⟩ := mem_sumset.mp hz
  have h' (i : Fin w.length) : ∃ c ∈ X, ∃ x ∈ B.points, a i = c + φ x := by
    obtain ⟨c,hc,p,hp,he⟩ := h _ (ha i)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨c,hc,x,hx,he⟩
  choose c hc x hx he using h'
  exact ⟨c,hc,x,hx,by simp only [wt,he,smul_add,sum_add_distrib,map_sum,map_zsmul]⟩

/-- No injectivity of φ, and no bound on the number of lattice parameters, is required. -/
theorem count {A X : Finset G} {B : Body d} {φ : Grid d →+ G}
    (h : Covers A X (B.image φ)) {w : List ℤ} (hw : admissible w) (hk : 0 < w.length) :
    (sumset w A).card ≤ X.card ^ w.length * scale w.length ^ d * (B.image φ).card := by
  let R := Fin d → Fin (scale w.length)
  let res := residue (d:=d) (scale_pos hk)
  let C := Fintype.piFinset (fun _ : Fin w.length => X)
  let good (r : R) (x : Fin w.length → Grid d) :=
    (∀ i, x i ∈ B.points) ∧ res (wt w x) = r
  let base (r : R) : Grid d :=
    if h : ∃ x, good r x then wt w (Classical.choose h) else 0
  let box := (C ×ˢ (univ : Finset R)) ×ˢ B.image φ
  let out := fun t : ((Fin w.length → G) × R) × G =>
    wt w t.1.1 + (φ (base t.1.2) + scale w.length • t.2)
  have surj : Set.SurjOn out (↑box) (↑(sumset w A)) := by
    intro z hz
    obtain ⟨c,hc,x,hx,he⟩ := split_sum h hz
    let r := res (wt w x)
    have hg : ∃ y, good r y := ⟨x,hx,rfl⟩
    let y := Classical.choose hg
    have hy : good r y := Classical.choose_spec hg
    have hb : base r = wt w y := dif_pos hg
    obtain ⟨u,hu⟩ := factor_diff hy.2.symm
    have hv := B.divide hw hk hx hy.1 hu
    refine ⟨((c,r),φ u),mem_product.mpr ⟨mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr hc,mem_univ _⟩,mem_image_of_mem φ hv⟩,?_⟩
    dsimp only [out]
    rw [he,hb,← map_nsmul,← map_add,← hu,add_sub_cancel]
  have hb : box.card = X.card ^ w.length * scale w.length ^ d * (B.image φ).card := by
    simp [box,C,R,Fintype.card_piFinset]
  exact (card_le_card_of_surjOn out surj).trans_eq hb
end Bukh
