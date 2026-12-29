import ConvexCovers.Coset
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# A proper convex progression from lifted phases

The parameter group is the subgroup whose reductions come from the given group.
We choose lifts of its free generators. A finite cube in parameter space contains all
the required differences. One phase inequality for each rejected grid point cuts out
the right lattice points in this cube, even for an infinite set of characters.
-/

noncomputable section
namespace Bukh
open Finset
open scoped Classical Topology
variable {G ι : Type} [AddCommGroup G] {r : ℕ}

namespace BodyLift

/-- The real extension of one coordinate of the integer parametrization. -/
def form (w : Fin r → ι → ℝ) (i : ι) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * w j i
  map_add' x y := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_assoc]

lemma continuous_form (w : Fin r → ι → ℝ) (i : ι) : Continuous (form w i) := by
  change Continuous (fun x : Fin r → ℝ => ∑ j, x j * w j i)
  fun_prop

private lemma slab_convex {κ : Type} (f : κ → (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) :
    Convex ℝ {x | ∀ j, |f j x| ≤ b} := by
  simp only [abs_le, Set.ofPred_forall]
  exact convex_iInter (fun j => (convex_Icc (-b) b).linear_preimage (f j))

private lemma slab_nhds {κ : Type} [Finite κ] (f : κ → (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ j, Continuous (f j)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝 (0 : Fin r → ℝ), ∀ j, |f j x| ≤ b := by
  refine Filter.eventually_all.mpr fun j => ?_
  have h : |f j 0| < b := by simpa using hb
  exact ((hf j).abs.continuousAt.eventually_lt continuousAt_const h).mono
    (fun _ hx => hx.le)

/-- Cut by finitely many closed slabs, with a finite cube for compactness.
Only the behaviour of the slabs on the integer grid is prescribed. -/
theorem cut (w : Fin r → ι → ℝ) (Z : Finset (Grid r))
    (hZ : ∀ z ∈ Z, ∀ i, |form w i (realVec z)| ≤ 1/8) :
    ∃ Q : Body r, IsCompact Q.region ∧ (0 : Fin r → ℝ) ∈ interior Q.region ∧
      Z ⊆ Q.points ∧ ∀ z ∈ Q.points, ∀ i, |form w i (realVec z)| ≤ 1/8 := by
  obtain ⟨m, hm⟩ := Finite.bddAbove_range (fun a : Z × Fin r => |a.1.val a.2|)
  let M := max 1 m
  have hM : (0 : ℝ) < M := by exact_mod_cast (zero_lt_one.trans_le (le_max_left (1:ℤ) m))
  let C := Fintype.piFinset (fun _ : Fin r => Icc (-M) M)
  have hC (z : Grid r) : z ∈ C ↔ ∀ j, |realVec z j| ≤ (M : ℝ) := by
    simp only [C, Fintype.mem_piFinset, mem_Icc, realVec, abs_le]
    norm_cast
  let T := C.filter fun z => ¬ ∀ i, |form w i (realVec z)| ≤ 1/8
  have bad : ∀ z : T, ∃ i, ¬ |form w i (realVec z.val)| ≤ 1/8 :=
    fun z => not_forall.mp (mem_filter.mp z.property).2
  choose f hf using bad
  let X := {x : Fin r → ℝ | ∀ j, |x j| ≤ (M : ℝ)}
  let Y := {x : Fin r → ℝ | ∀ z : T, |form w (f z) x| ≤ 1/8}
  let P := C.filter fun z => ∀ i, |form w i (realVec z)| ≤ 1/8
  have hP (z : Grid r) : z ∈ P ↔ realVec z ∈ X ∩ Y := by
    rw [mem_filter]
    constructor
    · exact fun h => ⟨(hC z).mp h.1, fun t => h.2 (f t)⟩
    · intro h
      have hc := (hC z).mpr h.1
      refine ⟨hc, ?_⟩
      by_contra hbad
      let t : T := ⟨z, mem_filter.mpr ⟨hc,hbad⟩⟩
      exact hf t (h.2 t)
  have hcX : Convex ℝ X := slab_convex (fun j => LinearMap.proj j) _
  have hcY : Convex ℝ Y := slab_convex (fun t => form w (f t)) _
  have hnX : ∀ᶠ x in 𝓝 (0 : Fin r → ℝ), x ∈ X :=
    slab_nhds (fun j => LinearMap.proj j) (fun j => continuous_apply j) hM
  have hnY : ∀ᶠ x in 𝓝 (0 : Fin r → ℝ), x ∈ Y :=
    slab_nhds (fun t => form w (f t)) (fun t => continuous_form w (f t)) (by norm_num)
  have hn : (0 : Fin r → ℝ) ∈ interior (X ∩ Y) :=
    mem_interior_iff_mem_nhds.mpr (hnX.and hnY)
  have hs : ∀ {x}, x ∈ X ∩ Y → -x ∈ X ∩ Y := by
    intro x hx
    simpa [X, Y] using hx
  let Q : Body r := ⟨X ∩ Y, hcX.inter hcY, interior_subset hn, hs, P, hP⟩
  have hk : IsCompact X := by
    simp only [X, abs_le]
    exact isCompact_pi_infinite (s := fun _ => Set.Icc (-(M : ℝ)) M) (fun _ => isCompact_Icc)
  have hclosed : IsClosed Y := by
    rw [show Y = ⋂ t : T, {x | |form w (f t) x| ≤ 1/8} from Set.ofPred_forall _]
    exact isClosed_iInter (fun t => isClosed_le (continuous_form w (f t)).abs continuous_const)
  refine ⟨Q, hk.inter_right hclosed, hn, ?_, fun z hz => (mem_filter.mp (show z ∈ P from hz)).2⟩
  intro z hz
  refine mem_filter.mpr ⟨(hC z).mpr ?_, hZ z hz⟩
  intro j
  have h : |z j| ≤ M :=
    (hm (Set.mem_range_self (f := fun a : Z × Fin r => |a.1.val a.2|) (⟨z,hz⟩,j))).trans
      (le_max_right _ _)
  change |(z j : ℝ)| ≤ (M : ℝ)
  exact_mod_cast h

/-- Reduction modulo a turn, coordinatewise. -/
def reduce : (ι → ℝ) →+ (ι → AddCircle (1 : ℝ)) :=
  AddMonoidHom.mk' (fun v i => (v i : AddCircle (1 : ℝ)))
    (fun u v => funext fun i => AddCircle.coe_add 1 (u i) (v i))

def vec (w : Fin r → ι → ℝ) (z : Grid r) (i : ι) := form w i (realVec z)

lemma vec_eq (w : Fin r → ι → ℝ) (z : Grid r) :
    vec w z = ∑ j, z j • w j := by
  funext i
  simp [vec, form, realVec, Finset.sum_apply]

theorem coordinates (ψ : G →+ (ι → AddCircle (1 : ℝ))) (L : AddSubgroup (ι → ℝ))
    [Module.Finite ℤ L] :
    ∃ (n : ℕ) (w : Fin n → ι → ℝ) (φ : Grid n →+ G),
      n ≤ Module.finrank ℤ L ∧ Function.Injective (vec w) ∧
      (∀ z, reduce (vec w z) = ψ (φ z)) ∧
      (∀ v ∈ L, reduce v ∈ ψ.range → ∃ z, vec w z = v) := by
  let S := L ⊓ ψ.range.comap reduce
  have hSL : S ≤ L := inf_le_left
  let inc := (AddSubgroup.inclusion hSL).toIntLinearMap
  have hi : Function.Injective inc := AddSubgroup.inclusion_injective hSL
  have : Module.Finite ℤ S := Module.Finite.of_injective inc hi
  let n := Module.finrank ℤ S
  let e := Module.finBasis ℤ S
  let w : Fin n → ι → ℝ := fun j => S.subtype (e j)
  have hw (j : Fin n) : ∃ x, ψ x = reduce (w j) :=
    AddMonoidHom.mem_range.mp (AddSubgroup.mem_inf.mp (e j).property).2
  choose a ha using hw
  let φ : Grid n →+ G := AddMonoidHom.mk' (fun z => ∑ j, z j • a j)
    (by intros; simp only [Pi.add_apply, add_smul, sum_add_distrib])
  have he (z : Grid n) : vec w z = S.subtype (e.equivFun.symm z) := by
    rw [e.equivFun_symm_apply, map_sum, vec_eq]
    exact sum_congr rfl fun j _ => (map_zsmul S.subtype (z j) (e j)).symm
  refine ⟨n, w, φ, LinearMap.finrank_le_finrank_of_injective hi, ?_, ?_, ?_⟩
  · intro x y h
    rw [he, he] at h
    exact e.equivFun.symm.injective (Subtype.ext h)
  · intro z
    change _ = ψ (∑ j, z j • a j)
    simp only [vec_eq, map_sum, map_zsmul, ha]
  · intro v hv hv'
    let s : S := ⟨v, AddSubgroup.mem_inf.mpr ⟨hv, hv'⟩⟩
    refine ⟨e.equivFun s, ?_⟩
    rw [he, e.equivFun.symm_apply_apply]
    rfl

lemma reduce_inj {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ 1/8)
    (hv : ∀ i, |v i| ≤ 1/8) (he : reduce u = reduce v) : u = v := by
  have small {t : ℝ} (ht : |t| ≤ 1/8) : t ∈ Set.Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1) := by
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    constructor <;> linarith
  funext i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (small (hu i)) (small (hv i))).mp (congrFun he i)

lemma proper {ψ : G →+ (ι → AddCircle (1 : ℝ))} {H : Finset G}
    (hH : ∀ h, h ∈ H ↔ h ∈ ψ.ker)
    {Q : Body r} {w : Fin r → ι → ℝ} {φ : Grid r →+ G}
    (hi : Function.Injective (vec w)) (hφ : ∀ z, reduce (vec w z) = ψ (φ z))
    (hQ : ∀ z ∈ Q.points, ∀ i, |vec w z i| ≤ 1/8) :
    Set.InjOn (fun p : Grid r × G => φ p.1 + p.2) (↑(Q.points ×ˢ H) : Set (Grid r × G)) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy (he : φ x + a = φ y + b)
  obtain ⟨hx',ha⟩ := mem_product.mp hx
  obtain ⟨hy',hb⟩ := mem_product.mp hy
  have ha' : ψ a = 0 := (hH a).mp ha
  have hb' : ψ b = 0 := (hH b).mp hb
  have h := congrArg ψ he
  rw [map_add, map_add, ha', hb', add_zero, add_zero, ← hφ, ← hφ] at h
  have hxy := hi (reduce_inj (hQ x hx') (hQ y hy') h)
  subst y
  exact Prod.ext rfl (add_left_cancel he)

lemma cardinality {Q : Body r} {φ : Grid r →+ G} {H : Finset G}
    (hi : Set.InjOn (fun p : Grid r × G => φ p.1 + p.2) (↑(Q.points ×ˢ H) : Set (Grid r × G))) :
    (plus (Q.image φ) H).card = Q.points.card * H.card := by
  have he : plus (Q.image φ) H = (Q.points ×ˢ H).image (fun p => φ p.1 + p.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_product.mp hab).1
      exact mem_image.mpr ⟨(z,b),mem_product.mpr ⟨hz,(mem_product.mp hab).2⟩,rfl⟩
    · intro hx
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
      exact plus_mem (mem_image_of_mem φ (mem_product.mp hab).1) (mem_product.mp hab).2
  rw [he, card_image_iff.mpr hi, card_product]

end BodyLift

open BodyLift in
/-- Turn a lifted difference set of small integer rank into a proper symmetric convex
coset progression. The whole kernel is retained, including in rank zero. -/
theorem body_lift (ψ : G →+ (ι → AddCircle (1 : ℝ))) (D B : Finset G)
    (L : AddSubgroup (ι → ℝ)) [Module.Finite ℤ L]
    (hD : ∀ x : G, (∃ v : ι → ℝ, (∀ i, |v i| ≤ 1/8) ∧
      (∀ i, (v i : AddCircle (1 : ℝ)) = ψ x i)) → x ∈ D)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∃ v ∈ L, (∀ i, |v i| ≤ 1/32) ∧
      (∀ i, (v i : AddCircle (1 : ℝ)) = ψ (x-y) i)) :
    ∃ (r : ℕ) (Q : Body r) (φ : Grid r →+ G) (H : Finset G),
      r ≤ Module.finrank ℤ L ∧ IsCompact Q.region ∧ (0 : Fin r → ℝ) ∈ interior Q.region ∧
      (∀ h, h ∈ H ↔ h ∈ ψ.ker) ∧ (∀ x ∈ B, ∀ y ∈ B, x-y ∈ plus (Q.image φ) H) ∧
      plus (Q.image φ) H ⊆ D ∧
      Set.InjOn (fun p : Grid r × G => φ p.1 + p.2) (↑(Q.points ×ˢ H) : Set (Grid r × G)) ∧
      (plus (Q.image φ) H).card = Q.points.card * H.card := by
  let H := D.filter fun h => h ∈ ψ.ker
  have hH (h : G) : h ∈ H ↔ h ∈ ψ.ker := by
    refine ⟨fun hh => (mem_filter.mp hh).2, fun hh => mem_filter.mpr ⟨?_,hh⟩⟩
    apply hD h
    have hh' : ψ h = 0 := hh
    exact ⟨0, by simp, fun i => by simp [hh']⟩
  obtain ⟨n,w,φ,hn,hi,hφ,hv⟩ := coordinates ψ L
  have dw (a : B × B) :
      ∃ z, (∀ i, |vec w z i| ≤ 1/8) ∧ reduce (vec w z) = ψ (a.1.val - a.2.val) := by
    obtain ⟨v,hm,hs,he⟩ := hB _ a.1.property _ a.2.property
    have hv' : reduce v = ψ (a.1.val - a.2.val) := funext he
    obtain ⟨z,hz⟩ := hv v hm (AddMonoidHom.mem_range.mpr ⟨_,hv'.symm⟩)
    refine ⟨z, ?_⟩
    rw [hz]
    exact ⟨fun i => (hs i).trans (by norm_num),hv'⟩
  choose z hz hz' using dw
  let Z := univ.image z
  have hZ : ∀ t ∈ Z, ∀ i, |form w i (realVec t)| ≤ 1/8 := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact hz a
  obtain ⟨Q,hc,ho,hzQ,hQ⟩ := cut w Z hZ
  have hproper := proper hH hi hφ (Q := Q) hQ
  refine ⟨n,Q,φ,H,hn,hc,ho,hH,?_,?_,hproper,cardinality hproper⟩
  · intro x hx y hy
    let a : B × B := (⟨x,hx⟩,⟨y,hy⟩)
    have hm : z a ∈ Q.points := hzQ (mem_image_of_mem z (mem_univ a))
    have hh : (x-y) - φ (z a) ∈ H := by
      apply (hH _).mpr
      change ψ ((x-y) - φ (z a)) = 0
      rw [map_sub, ← hφ, hz']
      exact sub_self _
    have hp := plus_mem (P := H) (X := Q.image φ) (mem_image_of_mem φ hm) hh
    rwa [add_sub_cancel] at hp
  · intro x hx
    obtain ⟨⟨u,h⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_product.mp hu).1
    have hh : ψ h = 0 := (hH h).mp (mem_product.mp hu).2
    have he : reduce (vec w t) = ψ (φ t + h) := by rw [map_add,hh,add_zero,hφ]
    exact hD _ ⟨vec w t, hQ t ht, congrFun he⟩

end Bukh
