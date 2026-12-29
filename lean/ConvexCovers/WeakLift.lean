import ConvexCovers.BodyLift
import ConvexCovers.Fibres
import ConvexCovers.Tradeoff
import ConvexCovers.WeakPFR

/-! Apply the PFR project's weak theorem to the integer span of the heavy
phases. The dimension in `weak_PFR_int` is the ℤ-rank of the difference
span. No real-linear independence of a ℤ-basis is required. -/
noncomputable section
namespace Bukh
open Finset Real
open scoped Classical Pointwise
variable {ι G : Type} [AddCommGroup G]

theorem weak_lift (F : Finset (ι → ℝ)) (hne : F.Nonempty) {d : ℝ} (hd : 0 ≤ d)
    (hF : ((F - F).card : ℝ) ≤ exp d * F.card) :
    ∃ (E : Finset (ι → ℝ)) (L : AddSubgroup (ι → ℝ)), Module.Finite ℤ L ∧
      E ⊆ F ∧ exp (-(17*d)) * F.card ≤ E.card ∧ (Module.finrank ℤ L : ℝ) ≤ 80*d ∧
      ∀ x ∈ E, ∀ y ∈ E, x-y ∈ L := by
  let U := Submodule.span ℤ (F : Set (ι → ℝ))
  let : Module.Finite ℤ U := Module.Finite.span_of_finite ℤ F.finite_toSet
  let S := U.subtype ⁻¹' (F : Set (ι → ℝ))
  have hs : S.Finite := F.finite_toSet.preimage U.subtype_injective.injOn
  have hval : U.subtype '' S = F :=
    Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x,Submodule.subset_span hx⟩,rfl⟩
  have hn : S.Nonempty := Set.Nonempty.of_image (hval.symm ▸ hne.to_set)
  have hcard : Nat.card S = F.card := by
    rw [← Nat.card_image_of_injective U.subtype_injective,hval,Nat.card_coe_set_eq,
      Set.ncard_coe_finset]
  have hsub : Nat.card (S-S) = (F-F).card := by
    rw [← Nat.card_image_of_injective U.subtype_injective,Set.image_sub,hval,← coe_sub,
      Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have hdiff : (Nat.card (S-S) : ℝ) ≤ exp d * Nat.card S := by rwa [hsub,hcard]
  let : Finite S := hs
  obtain ⟨E,he,hsize,hr⟩ := Weak.weak_PFR_int hn hdiff
  let he' := (hs.subset he).image U.subtype
  let L₀ := vectorSpan ℤ E
  let f := U.subtype.comp L₀.subtype
  let L := LinearMap.range f
  have hL : Module.Finite ℤ L := by unfold L; infer_instance
  refine ⟨he'.toFinset,L.toAddSubgroup,hL,?_,?_,?_,?_⟩
  · intro x hx
    exact show x ∈ (F : Set (ι → ℝ)) from
      hval ▸ Set.image_mono he (he'.mem_toFinset.mp hx)
  · rw [hcard,rpow_def_of_pos (exp_pos _),log_exp,
      show d*(-17) = -(17*d) by ring,← Nat.card_image_of_injective U.subtype_injective E,
      Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ he'] at hsize
    exact hsize
  · change (Module.finrank ℤ L : ℝ) ≤ _
    rw [log_exp] at hr
    refine (Nat.cast_le.mpr (LinearMap.finrank_range_le f)).trans (hr.trans ?_)
    have hh := log2k (k:=1) le_rfl
    rw [mul_one] at hh
    apply mul_le_mul_of_nonneg_right _ hd
    rw [div_le_iff₀ (by linarith : 0 < log 2)]
    linarith
  · intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := he'.mem_toFinset.mp hx
    obtain ⟨y',hy',rfl⟩ := he'.mem_toFinset.mp hy
    exact ⟨⟨x'-y',vsub_mem_vectorSpan ℤ hx' hy'⟩,rfl⟩

/-- Keep many original points, charging for the heavy-fibre cut only once. -/
theorem lift_rank (B : Finset G) (hb : B.Nonempty) {d : ℝ} (hd : 1 ≤ d)
    (hdbl : (plus B B).card ≤ (B.card:ℝ) * exp (10000*d))
    (w : G → ι → ℝ)
    (hw : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ t ∈ B, x+y=z+t → w x + w y = w z + w t) :
    ∃ (B' : Finset G) (L : AddSubgroup (ι → ℝ)), Module.Finite ℤ L ∧
      B' ⊆ B ∧ (B.card:ℝ) * exp (-(1800000*d)) ≤ B'.card ∧
      (Module.finrank ℤ L : ℝ) ≤ 8000000*d ∧ ∀ x ∈ B', ∀ y ∈ B', w x - w y ∈ L := by
  obtain ⟨F,hf,_,hk,hpull⟩ := heavy_fibres B hb hdbl (by linarith) w hw
  obtain ⟨E,L,hfin,hes,he,hr,hl⟩ := weak_lift F hf (by linarith) hk
  refine ⟨B.filter (fun x => w x ∈ E),L,hfin,filter_subset _ _,?_,by linarith only [hr],?_⟩
  · convert hpull E hes _ he using 3
    ring_nf
  · intro x hx y hy
    exact hl _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2

end Bukh
