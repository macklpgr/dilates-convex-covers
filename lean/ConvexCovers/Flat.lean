import ConvexCovers.Minimum
import ConvexCovers.Coset

/-!
# Extracting a small-doubling set from a law

Write p₊ and p₋ for the masses of X+Y and X−Y for independent copies.
The cross-entropies c₊(x) and c₋(x) of x±Y against those laws are at
least H(X) by Gibbs. Their mean excesses are the two entropy increments.
To bound the individual atom sizes, include the nonnegative cost

  c₊(x) + log p(x) + Eᵧ[p₊(x+y)/p(x)].

The ratio has mean at most one. On the resulting good set we use Gibbs
once more, with weights p₊(x+y)p₋(x'−y) indexed by y. Their sum is at
most the mass at x+x' in the convolution of p₊ and p₋. This controls
the cardinality of the entire sumset without a second truncation.
-/

noncomputable section
namespace Bukh.Entropy
open Projections.Dilate Projections.Dilate.Dist Projections.ExactShin Real Finset
open scoped Classical
local notation "Law" => Projections.Dilate.Dist
variable {G : Type}

namespace Extraction

lemma mass_le (P : Law G) (S : Finset G) : ∑ x ∈ S, P.raw.w x ≤ 1 := by
  rw [← sum_subset (s₁ := S ∩ P.raw.supp) inter_subset_left (fun x hx h =>
    P.raw.outside x (fun hs => h (mem_inter.mpr ⟨hx,hs⟩)))]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun x _ _ => P.raw.nonneg x)).trans_eq P.raw.total

lemma mass_inj (P : Law G) (S : Finset G) {f : G → G} (hf : Function.Injective f) :
    ∑ y ∈ S, P.raw.w (f y) ≤ 1 := by
  rw [← sum_image hf.injOn]
  exact mass_le _ _

lemma cross_lower (P Q : Law G) {f : G → G} (hf : Function.Injective f)
    (hp : ∀ y ∈ P.raw.supp, 0 < Q.raw.w (f y)) :
    P.H ≤ P.ev fun y => -log (Q.raw.w (f y)) := by
  exact gibbs P.raw id (fun y => Q.raw.w (f y)) (fun _ => Q.raw.nonneg _)
    (fun y hy _ => hp y hy) (mass_inj Q _ hf)

lemma log_mass (P : Law G) {f : G → ℝ} (hn : ∀ y, 0 ≤ f y)
    (hp : ∀ y ∈ P.raw.supp, 0 < f y) :
    P.H ≤ log (∑ y ∈ P.raw.supp, f y) + P.ev (fun y => -log (f y)) := by
  let M := ∑ y ∈ P.raw.supp, f y
  have hM : 0 < M := sum_pos hp (by simpa using P.raw.image_nonempty id)
  have ht : ∑ y ∈ P.raw.supp.image id, f y / M ≤ 1 := by
    simp only [image_id, div_eq_mul_inv, ← Finset.sum_mul]
    exact (mul_inv_cancel₀ hM.ne').le
  refine (gibbs P.raw id (fun y => f y / M) (fun _ => div_nonneg (hn _) hM.le)
    (fun y hy _ => div_pos (hp y hy) hM) ht).trans_eq ?_
  rw [← P.ev_const (log _), ← P.raw.avg_add]
  apply P.ev_congr
  intro y hy
  simp only [id_eq, log_div (hp y hy).ne' hM.ne']
  unfold M
  ring

variable [AddCommGroup G]

def cPlus (P : Law G) (x : G) :=
  P.ev fun y => -log ((P.cv P).raw.w (x + y))

def cMinus (P : Law G) (x : G) :=
  P.ev fun y => -log ((Gibbs.diff P).raw.w (x - y))

def ratio (P : Law G) (x : G) :=
  P.ev fun y => (P.cv P).raw.w (x + y) / P.raw.w x

def cost (P : Law G) (x : G) :=
  (cPlus P x - P.H) + (cMinus P x - P.H) + (cPlus P x + log (P.raw.w x) + ratio P x)

variable {P : Law G} {x y : G}

lemma plus_pos (hx : x ∈ P.raw.supp) (hy : y ∈ P.raw.supp) :
    0 < (P.cv P).raw.w (x + y) :=
  (P.cv P).pos _ (mem_map.mpr ⟨(x,y),mem_prod.mpr ⟨hx,hy⟩,rfl⟩)

lemma minus_pos (hx : x ∈ P.raw.supp) (hy : y ∈ P.raw.supp) :
    0 < (Gibbs.diff P).raw.w (x - y) :=
  (Gibbs.diff P).pos _ (mem_map.mpr ⟨(x,y),mem_prod.mpr ⟨hx,hy⟩,rfl⟩)

lemma ratio_mean (P : Law G) : P.ev (ratio P) ≤ 1 := by
  unfold ratio
  rw [ev_swap P P (fun x y => (P.cv P).raw.w (x + y) / P.raw.w x)]
  refine le_trans ?_ (P.ev_const 1).le
  apply P.ev_mono
  intro y _
  refine le_trans ?_ (mass_inj (P.cv P) P.raw.supp (add_left_injective y))
  exact (sum_congr rfl (fun x hx => mul_div_cancel₀ _ (P.pos x hx).ne')).le

lemma cost_mean (P : Law G) {d : ℝ} (hd : 1 ≤ d) (hm : self P ≤ 2*d)
    (hp : (P.cv P).H - P.H ≤ 3*d) : P.ev (cost P) ≤ 9*d := by
  have cp : P.ev (cPlus P) = (P.cv P).H := by rw [H_ev,ev_cv]; rfl
  have cm : P.ev (cMinus P) = (Gibbs.diff P).H := by
    rw [H_ev,Gibbs.diff,ev_map,ev_prod]; rfl
  have eq : P.cv (P.sc (-1)) = Gibbs.diff P := by
    ext t
    simp only [Gibbs.diff,ev_map,ev_prod,ev_cv,ev_sc,neg_one_smul,sub_eq_add_neg]
  rw [self,eq] at hm
  have hlog : P.ev (fun x => log (P.raw.w x)) = -P.H := by
    rw [H_ev]
    simp [ev,FinProb.avg]
  unfold cost
  simp only [ev,FinProb.avg_add,FinProb.avg_sub,FinProb.avg_const]
  linarith only [cp,cm,hlog,ratio_mean P,hp,hm,hd]

lemma cost_controls (hx : x ∈ P.raw.supp) :
    0 ≤ cost P x ∧ P.H + log (P.raw.w x) ≤ cost P x ∧
    cPlus P x - P.H ≤ cost P x ∧ cMinus P x - P.H ≤ cost P x := by
  have hp : P.H ≤ cPlus P x := cross_lower P (P.cv P) (add_right_injective x)
    (fun _ hy => plus_pos hx hy)
  have hm : P.H ≤ cMinus P x := cross_lower P (Gibbs.diff P) sub_right_injective
    (fun _ hy => minus_pos hx hy)
  have hr : 0 ≤ ratio P x := by
    exact (P.ev_const 0).symm.le.trans (P.ev_mono (fun y _ =>
      div_nonneg ((P.cv P).raw.nonneg (x+y)) (P.raw.nonneg x)))
  have hs : 0 ≤ cPlus P x + log (P.raw.w x) + ratio P x := by
    unfold cPlus ratio
    rw [← P.ev_const (log _), ← P.raw.avg_add, ← P.raw.avg_add]
    refine (P.ev_const 0).symm.le.trans (P.ev_mono ?_)
    intro y hy
    have h := log_le_sub_one_of_pos (div_pos (plus_pos hx hy) (P.pos x hx))
    rw [log_div (plus_pos hx hy).ne' (P.pos x hx).ne'] at h
    linarith only [h]
  unfold cost
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hp,hm,hr,hs]

/-- Give each sum one atom of a single probability law, using the
    injective family of representations `(x+y, x'−y)`. -/
lemma sum_mass {z : G} (hx : x ∈ P.raw.supp) (hz : z ∈ P.raw.supp) :
    exp (P.H - cPlus P x - cMinus P z) ≤
      ((P.cv P).cv (Gibbs.diff P)).raw.w (x + z) := by
  let Q := (P.cv P).prod (Gibbs.diff P)
  let F (y : G) := (x+y,z-y)
  let f (y : G) := Q.raw.w (F y)
  have hpos (y : G) (hy : y ∈ P.raw.supp) : 0 < f y :=
    mul_pos (plus_pos hx hy) (minus_pos hz hy)
  have h := log_mass P (f := f) (fun y => Q.raw.nonneg _) hpos
  have hv : P.ev (fun y => -log (f y)) = cPlus P x + cMinus P z := by
    unfold cPlus cMinus
    rw [← P.raw.avg_add]
    apply P.ev_congr
    intro y hy
    change -log ((P.cv P).raw.w (x + y) * (Gibbs.diff P).raw.w (z - y)) = _
    rw [log_mul (plus_pos hx hy).ne' (minus_pos hz hy).ne', neg_add]
  rw [hv] at h
  have hs : 0 < ∑ y ∈ P.raw.supp, f y := sum_pos hpos ⟨x,hx⟩
  refine le_trans (b := ∑ y ∈ P.raw.supp, f y) ?_ ?_
  · exact (exp_le_exp.mpr (show P.H - cPlus P x - cMinus P z ≤
      log (∑ y ∈ P.raw.supp, f y) by linarith only [h])).trans_eq (exp_log hs)
  have hi : Function.Injective F := fun _ _ e => add_left_cancel (congrArg Prod.fst e)
  change ∑ y ∈ P.raw.supp, Q.raw.w (F y) ≤
    ∑ q ∈ Q.raw.supp with q.1 + q.2 = x + z, Q.raw.w q
  rw [← sum_image hi.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => Q.raw.nonneg y)
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  exact mem_filter.mpr ⟨(Q.mem).mpr (hpos y hy), by change x + y + (z - y) = x + z; abel⟩

lemma select (P : Law G) {d : ℝ} (hd : 1 ≤ d) (hc : P.ev (cost P) ≤ 9*d)
    (S : Finset G) (hS : 9/10 ≤ ∑ x ∈ S, P.raw.w x) :
    ∃ B : Finset G, B ⊆ S ∧ 1/2 ≤ ∑ x ∈ B, P.raw.w x ∧
      ∀ x ∈ B, x ∈ P.raw.supp ∧ cost P x ≤ 100*d := by
  let D := S ∩ P.raw.supp
  let B := D.filter (fun x => cost P x ≤ 100*d)
  have hD : D ⊆ P.raw.supp := inter_subset_right
  have hB : B ⊆ D := filter_subset _ _
  have he : ∑ x ∈ D, P.raw.w x = ∑ x ∈ S, P.raw.w x :=
    sum_subset inter_subset_left (fun x hx h => P.raw.outside x
      (fun hs => h (mem_inter.mpr ⟨hx,hs⟩)))
  have hbad : (∑ x ∈ D \ B, P.raw.w x) * (100*d) ≤ 9*d := by
    rw [sum_mul]
    refine le_trans ?_ hc
    refine le_trans (b := ∑ x ∈ D \ B, P.raw.w x * cost P x) ?_ ?_
    · apply sum_le_sum
      intro x hx
      obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h => hb (mem_filter.mpr ⟨hx,h⟩)))
        (P.raw.nonneg x)
    · exact sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hD)
        (fun x hx _ => mul_nonneg (P.raw.nonneg x) (cost_controls hx).1)
  have hs : ∑ x ∈ D \ B, P.raw.w x ≤ 1/10 := by
    apply le_of_mul_le_mul_right _ (show 0 < 100*d by linarith only [hd])
    linarith only [hbad,hd]
  refine ⟨B,hB.trans inter_subset_left,?_,?_⟩
  · linarith only [hs,he,hS,sum_sdiff (f := P.raw.w) hB]
  · intro x hx
    exact ⟨hD (hB hx),(mem_filter.mp hx).2⟩

lemma lower (P : Law G) {d : ℝ} (hd : 1 ≤ d) (B : Finset G)
    (hb : 1/2 ≤ ∑ x ∈ B, P.raw.w x)
    (hg : ∀ x ∈ B, x ∈ P.raw.supp ∧ cost P x ≤ 100*d) :
    exp (P.H - 101*d) ≤ B.card := by
  have hsum : (1:ℝ)/2 ≤ (B.card:ℝ) * exp (100*d-P.H) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine hb.trans (sum_le_sum ?_)
    intro x hx
    obtain ⟨h,hc⟩ := hg x hx
    exact (exp_log (P.pos x h)).symm.le.trans (exp_le_exp.mpr
      (by linarith only [(cost_controls h).2.1,hc]))
  apply le_of_mul_le_mul_right _ (exp_pos (100*d-P.H))
  rw [← exp_add,show P.H - 101*d + (100*d-P.H) = -d by ring,exp_neg]
  refine le_trans ?_ hsum
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hd,add_one_le_exp d])

lemma upper (P : Law G) {d : ℝ} (B : Finset G)
    (hg : ∀ x ∈ B, x ∈ P.raw.supp ∧ cost P x ≤ 100*d) :
    ((plus B B).card : ℝ) ≤ exp (P.H + 200*d) := by
  apply le_of_mul_le_mul_right _ (exp_pos (-(P.H + 200*d)))
  rw [← exp_add,add_neg_cancel,exp_zero,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (mass_le ((P.cv P).cv (Gibbs.diff P)) (plus B B))
  apply sum_le_sum
  intro t ht
  obtain ⟨⟨x,z⟩,h,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hcx⟩ := hg x (mem_product.mp h).1
  obtain ⟨hz,hcz⟩ := hg z (mem_product.mp h).2
  refine le_trans (exp_le_exp.mpr ?_) (sum_mass hx hz)
  linarith only [hcx,hcz,(cost_controls hx).2.2.1,(cost_controls hz).2.2.2]

end Extraction

open Extraction

/-- The small-doubling extraction in Section 2. The loss in doubling is
    independent of the price used to choose the law. -/
theorem flat {G : Type} [AddCommGroup G] (P : Law G) {d : ℝ} (hd : 1 ≤ d)
    (hm : self P ≤ 2*d) (hp : (P.cv P).H - P.H ≤ 3*d)
    (S : Finset G) (hS : 9/10 ≤ ∑ x ∈ S, P.raw.w x) :
    ∃ B : Finset G, B.Nonempty ∧ B ⊆ S ∧ exp (P.H - 10000*d) ≤ B.card ∧
      (plus B B).card ≤ (B.card:ℝ) * exp (10000*d) := by
  obtain ⟨B,hb,hs,hg⟩ := select P hd (cost_mean P hd hm hp) S hS
  have hl := lower P hd B hs hg
  have hne : (0:ℝ) < B.card := (exp_pos _).trans_le hl
  refine ⟨B,card_pos.mp (by exact_mod_cast hne),hb,?_,?_⟩
  · exact (exp_le_exp.mpr (by linarith only [hd])).trans hl
  · refine (upper P B hg).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hl (exp_pos _).le))
    rw [← exp_add,exp_le_exp]
    linarith only [hd]

end Bukh.Entropy
