import ConvexCovers.Spectrum
import ConvexCovers.RationalDual
import ConvexCovers.Chord
import ConvexCovers.Overlap

/-! A common phase constraint for the high-mass translates.
Only the averaging law in local Parseval depends on the finite test set.
The characters used to define the Bohr set are fixed first. -/
noncomputable section
namespace Bukh.Fourier
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Gibbs
open Projections.ExactShin Real Finset
open scoped Classical
local notation "Law" => Projections.Dilate.Dist
variable {G : Type} [AddCommGroup G]

def Gamma (W : Law G) := {t : Dual G // 1/2 ≤ (pairing G).spec W t}

def phases (W : Law G) : G →+ (Gamma W → Turn) :=
  AddMonoidHom.mk' (fun x t => includeTurn (t.val x)) (by
    intro x y
    funext t
    simp)

def outer (W : Law G) : Set G :=
  {x | ∃ v : Gamma W → ℝ, (∀ i, |v i| ≤ 1/8) ∧ (∀ i, (v i : Turn) = phases W x i)}

omit [AddCommGroup G] in
lemma real_bound (V : Law G) (f : G → ℂ) (hf : ∀ x ∈ V.raw.supp, 1/2 ≤ (f x).re) :
    1/4 ≤ Complex.normSq (ceval V f) := by
  have hr : 1/2 ≤ (ceval V f).re := by
    have hh := V.ev_mono (f:=fun _ => 1/2) (g:=fun x => (f x).re) hf
    rw [ev_const] at hh
    simpa [ceval,ev,FinProb.avg,Complex.re_sum] using hh
  rw [Complex.normSq_apply]
  nlinarith only [hr,sq_nonneg (ceval V f).im]

lemma outer_bound (P : Law G) (l m : ℕ) (A : Finset G) (ha : A.Nonempty)
    {c : ℝ} (hc : ((P.rep (l*m)).cv (Dist.uniform A ha)).H ≤ log A.card + c)
    (hm : c + 1 ≤ (m:ℝ)/2) :
    ∃ D : Finset G, (∀ x ∈ outer (P.rep l), x ∈ D) ∧
      (D.card : ℝ) ≤ 8 * A.card * exp c := by
  have test (E : Finset G) (hs : ↑E ⊆ outer (P.rep l)) :
      (E.card : ℝ) ≤ 8 * A.card * exp c := by
    rcases E.eq_empty_or_nonempty with rfl | he
    · rw [card_empty,Nat.cast_zero]; positivity
    apply spectrum_count (pairing G) (finite_values G) P l m A E ha he hc hm
    intro t ht
    apply real_bound
    intro x hx
    let i : Gamma (P.rep l) := ⟨t,ht⟩
    obtain ⟨v,hv,hx'⟩ := hs hx
    change 1/2 ≤ (AddCircle.toCircle (phases (P.rep l) x i) : ℂ).re
    rw [← hx' i]
    exact real_part _ (hv i)
  have hfin : (outer (P.rep l)).Finite := by
    by_contra h
    obtain ⟨n,hn⟩ := exists_nat_gt (8 * A.card * exp c)
    obtain ⟨E,hE,en⟩ := Set.Infinite.exists_subset_card_eq h n
    exact hn.not_ge (en ▸ test E hE)
  exact ⟨hfin.toFinset,fun _ hx => hfin.mem_toFinset.mpr hx,
    test _ (by rw [hfin.coe_toFinset])⟩

lemma phase_closeness (P W : Law G) (h : (W.cv P).H - W.H ≤ 1/1000000) :
    ∃ S : Finset G, S ⊆ P.raw.supp ∧ 9/10 ≤ ∑ x ∈ S, P.raw.w x ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ i, ∃ t : ℝ, |t| ≤ 1/64 ∧ (t : Turn) = phases W (x-y) i := by
  obtain ⟨S,hS,hp,hg⟩ := Entropy.overlap P W h
  refine ⟨S,hS,hp,fun x hx y hy i => ?_⟩
  apply chord
  let B := pairing G
  have hi : 1/2 ≤ B.spec W i.val := i.property
  rw [Pairing.spec,Complex.normSq_eq_norm_sq] at hi
  have hl : 1/2 ≤ ‖B.phi W i.val‖ := by nlinarith [norm_nonneg (B.phi W i.val)]
  have hh := hg x hx y hy (B.χ i.val) (fun z => (B.norm _ _).le)
  simp only [B.add,ceval_mul',← mul_sub,norm_mul] at hh
  have hs : ‖B.χ i.val x - B.χ i.val y‖ ≤ 1/16 := by
    change ‖B.phi W i.val‖ * _ ≤ _ at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hl (norm_nonneg (B.χ i.val x - B.χ i.val y))]
  change ‖B.χ i.val (x-y) - 1‖ ≤ _
  calc
    _ = ‖(B.χ i.val (x-y) - 1) * B.χ i.val y‖ := by rw [norm_mul,B.norm,mul_one]
    _ ≤ _ := by rwa [sub_mul,one_mul,← B.add,sub_add_cancel]

end Bukh.Fourier
