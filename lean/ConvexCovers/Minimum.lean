import ConvexCovers.Growth
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace Bukh.Entropy
open Projections.Dilate Projections.Dilate.Dist Projections.ExactShin Real Finset
open scoped Classical
variable {G : Type}
local notation "Law" => Projections.Dilate.Dist

def simplex (A : Finset G) : Set (G → ℝ) :=
  {p | ∀ x, p x ∈ Set.Icc 0 (if x ∈ A then (1:ℝ) else 0)} ∩
  {p | ∑ x ∈ A, p x = 1}

lemma compact (A : Finset G) : IsCompact (simplex A) := by
  apply IsCompact.inter_right (isCompact_pi_infinite fun _ => isCompact_Icc)
  exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

lemma of_simplex {A : Finset G} {p : G → ℝ} (hp : p ∈ simplex A) :
    ∃ P : Law G, P.raw.supp ⊆ A ∧ P.raw.w = p := by
  let B := A.filter (fun x => 0 < p x)
  have hn (x : G) : 0 ≤ p x := (hp.1 x).1
  have hz (x : G) (hx : x ∉ B) : p x = 0 := by
    apply le_antisymm _ (hn x)
    by_cases h : x ∈ A
    · exact le_of_not_gt (fun h' => hx (mem_filter.mpr ⟨h,h'⟩))
    · simpa [h] using (hp.1 x).2
  have hs : ∑ x ∈ B, p x = 1 := by
    exact (sum_subset (filter_subset _ _) (fun x _ => hz x)).trans hp.2
  exact ⟨⟨⟨B,p,hn,hs,hz⟩,fun _ h => (mem_filter.mp h).2⟩,filter_subset _ _,rfl⟩

lemma to_simplex {A : Finset G} (P : Law G) (h : P.raw.supp ⊆ A) : P.raw.w ∈ simplex A := by
  have he : ∑ x ∈ A, P.raw.w x = 1 :=
    (sum_subset h (fun x _ => P.raw.outside x)).symm.trans P.raw.total
  refine ⟨fun x => ⟨P.raw.nonneg x,?_⟩,he⟩
  by_cases hx : x ∈ A
  · rw [if_pos hx,← he]
    exact single_le_sum (fun i _ => P.raw.nonneg i) hx
  · rw [if_neg hx, P.raw.outside x (fun h' => hx (h h'))]

def shannon (A : Finset G) (p : G → ℝ) := ∑ x ∈ A, Real.negMulLog (p x)

lemma shannon_eq {A : Finset G} (P : Law G) (h : P.raw.supp ⊆ A) :
    shannon A P.raw.w = P.H := by
  rw [H_ev]
  unfold shannon ev FinProb.avg
  rw [← sum_subset h (f:=fun x => Real.negMulLog (P.raw.w x))
    (fun x _ hx => by simp [P.raw.outside x hx])]
  exact sum_congr rfl fun x _ => by rw [Real.negMulLog_def]; ring

variable [AddCommGroup G]
def weights (A : Finset G) (p q : G → ℝ) (z : G) :=
  ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 + x.2 = z), p x.1 * q x.2

lemma weights_eq {A : Finset G} {P Q : Law G} (hp : P.raw.supp ⊆ A) (hq : Q.raw.supp ⊆ A) :
    weights A P.raw.w Q.raw.w = (P.cv Q).raw.w := by
  ext z
  symm
  change (∑ x ∈ (P.raw.supp ×ˢ Q.raw.supp).filter (fun x => x.1 + x.2 = z),
    P.raw.w x.1 * Q.raw.w x.2) = _
  apply sum_subset
  · intro x hx
    have hm := mem_product.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp hm.1,hq hm.2⟩,(mem_filter.mp hx).2⟩
  · intro x hx hn
    by_cases h : x.1 ∈ P.raw.supp
    · have hg : x.2 ∉ Q.raw.supp :=
        fun h' => hn (mem_filter.mpr ⟨mem_product.mpr ⟨h,h'⟩,(mem_filter.mp hx).2⟩)
      rw [Q.raw.outside _ hg,mul_zero]
    · rw [P.raw.outside _ h,zero_mul]

def objective (A : Finset G) (a : ℝ) (z : (G → ℝ) × (G → ℝ)) :=
  shannon (dilates 1 1 A A) (weights A z.1 z.2) -
    (shannon A z.1 + shannon A z.2)/2 - a*(shannon A z.1 + shannon A z.2)

lemma objective_continuous (A : Finset G) (a : ℝ) : Continuous (objective A a) := by
  unfold objective shannon weights
  fun_prop

lemma objective_eq {A : Finset G} (a : ℝ) {P Q : Law G}
    (hp : P.raw.supp ⊆ A) (hq : Q.raw.supp ⊆ A) :
    objective A a (P.raw.w,Q.raw.w) = score a P Q := by
  have h : (P.cv Q).raw.supp ⊆ dilates 1 1 A A := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact mem_sums (hp (mem_prod.mp hx).1) (hq (mem_prod.mp hx).2)
  simp only [objective,weights_eq hp hq,shannon_eq _ h,shannon_eq _ hp,shannon_eq _ hq,score,d,M]


theorem exists_minimal {A : Finset G} (hA : A.Nonempty) (a : ℝ) :
    ∃ P Q : Law G, P.raw.supp ⊆ A ∧ Q.raw.supp ⊆ A ∧ Minimal a P Q ∧
    d P Q + a*(2*log A.card-P.H-Q.H) ≤ log (doubling A) := by
  let U := Projections.Dilate.Dist.uniform A hA
  have hu : U.raw.supp ⊆ A := Finset.Subset.refl _
  have hm := to_simplex U hu
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hmin⟩ := ((compact A).prod (compact A)).exists_isMinOn
    ⟨(U.raw.w,U.raw.w),hm,hm⟩ (objective_continuous A a).continuousOn
  obtain ⟨P,hP,rfl⟩ := of_simplex hp
  obtain ⟨Q,hQ,rfl⟩ := of_simplex hq
  have h (X Y : Law G) (hx : X.raw.supp ⊆ A) (hy : Y.raw.supp ⊆ A) :
      score a P Q ≤ score a X Y := by
    rw [← objective_eq a hP hQ,← objective_eq a hx hy]
    exact hmin (show (X.raw.w,Y.raw.w) ∈ simplex A ×ˢ simplex A from
      ⟨to_simplex X hx,to_simplex Y hy⟩)
  refine ⟨P,Q,hP,hQ,fun X Y hx hy => h X Y (hx.trans hP) (hy.trans hQ),?_⟩
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have ht : (0:ℝ) < (dilates 1 1 A A).card := by
    exact_mod_cast card_pos.mpr (dilates_nonempty hA hA 1 1)
  rw [K_eq,log_div ht.ne' ha.ne']
  have he := h U U hu hu
  have hd : d U U ≤ log (dilates 1 1 A A).card - log A.card := Gibbs.d_uniform A hA
  have hg : U.H = log A.card := H_uniform A hA
  rw [score,score,hg] at he
  linarith only [hd,he]

/-- One law works for every positive number of summands, at every positive price a. -/
theorem growth_law {A : Finset G} (hA : A.Nonempty) {a : ℝ} (ha : 0 < a) :
    ∃ P : Law G, P.raw.supp ⊆ A ∧
      a*(log A.card - P.H) ≤ log (doubling A) ∧
      self P ≤ 2*log (doubling A) ∧ (P.cv P).H-P.H ≤ 3*log (doubling A) ∧
      ∀ n j : ℕ, 0 < n → n ≤ 2^j →
      a * ((P.rep n).H - P.H) ≤ log (doubling A) * (exp (6*a*j) - 1) := by
  obtain ⟨P,Q,hp,hq,h,he⟩ := exists_minimal hA a
  have hp' : P.H ≤ log A.card := ent_bound P.raw id A A.card (fun _ hx => hp hx) le_rfl
  have hq' : Q.H ≤ log A.card := ent_bound Q.raw id A A.card (fun _ hx => hq hx) le_rfl
  have hd : d P Q ≤ log (doubling A) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ha.le (by linarith only [hp',hq']))) he
  refine ⟨P,hp,?_,(self_le P Q).trans (by linarith only [hd]),
    (double_le P Q).trans (by linarith only [hd]),fun n j hn hj => ?_⟩
  · linarith only [he,d_nonneg P Q,mul_le_mul_of_nonneg_left hq' ha.le]
  · exact (horizon h ha.le hn hj).trans
      (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))))

end Bukh.Entropy
