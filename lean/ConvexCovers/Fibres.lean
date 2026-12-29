import ConvexCovers.Coset
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Retaining heavy fibres of a Freiman map

The map need only preserve equalities between two-term sums on the original set.
Its image can have nonuniform fibres. We retain fibres at least half the mean
size and bound the cost of lifting a dense subset of the retained image.
-/

noncomputable section
namespace Bukh
open Finset Real
open scoped Classical Pointwise
variable {G V : Type}

namespace Fibres

def mass (B : Finset G) (w : G → V) (i : V) : ℝ :=
  (B.filter fun x => w x = i).card

lemma total (B : Finset G) (w : G → V) (E : Finset V) :
    ∑ i ∈ E, mass B w i = ((B.filter fun x => w x ∈ E).card : ℝ) := by
  unfold mass
  exact_mod_cast sum_card_fiberwise_eq_card_filter B E w

lemma total_le (B : Finset G) (w : G → V) (E : Finset V) :
    ∑ i ∈ E, mass B w i ≤ (B.card : ℝ) := by
  rw [total]
  exact_mod_cast card_filter_le B _

lemma total_image (B : Finset G) (w : G → V) :
    ∑ i ∈ B.image w, mass B w i = (B.card : ℝ) := by
  unfold mass
  exact_mod_cast (card_eq_sum_card_image w B).symm

lemma heavy_count (B : Finset G) (w : G → V) (E : Finset V) (a b : ℝ)
    (h : ∀ i ∈ E, b ≤ a * mass B w i) :
    (E.card : ℝ) * b ≤ a * ((B.filter fun x => w x ∈ E).card : ℝ) := by
  have ht := sum_le_sum h
  rwa [← mul_sum, total, sum_const, nsmul_eq_mul] at ht

variable [AddCommGroup G] [AddCommGroup V]

/-- A single lift of the sum map accounts for all retained fibres. -/
lemma sum_map (B : Finset G) (w : G → V)
    (hw : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ t ∈ B, x+y=z+t → w x + w y = w z + w t) :
    ∃ s : G → V, ∀ i, ∀ j ∈ B.image w, mass B w i ≤ mass (plus B B) s (i+j) := by
  choose! a ha b hb he using trivial_cover B B
  let s (x : G) := w (a x) + w (b x)
  refine ⟨s, fun i j hj => ?_⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  unfold mass
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun _ _ _ _ h => add_right_cancel h)
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have hp := plus_mem hx hy
  refine mem_filter.mpr ⟨hp, ?_⟩
  rw [← hx']
  exact hw _ (ha _ hp) _ (hb _ hp) x hx y hy (he _ hp).symm

/-- Adding one fibre to one representative per image point gives disjoint sums. -/
lemma mass_cap (B : Finset G) (w s : G → V)
    (hs : ∀ i, ∀ j ∈ B.image w, mass B w i ≤ mass (plus B B) s (i+j)) (i : V) :
    (B.image w).card * mass B w i ≤ ((plus B B).card : ℝ) := by
  let E := (B.image w).image (fun j => i+j)
  have hE : E.card = (B.image w).card :=
    card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  rw [← hE]
  refine le_trans ?_ (total_le (plus B B) s E)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact hs _ _ hj

/-- At least half the mass remains, measured using the uniform fibre cap. -/
lemma retention (B : Finset G) (w s : G → V)
    (hs : ∀ i, ∀ j ∈ B.image w, mass B w i ≤ mass (plus B B) s (i+j))
    (F : Finset V)
    (hF : F = (B.image w).filter fun i => B.card ≤ 2 * ((B.image w).card : ℝ) * mass B w i) :
    (B.image w).card * (B.card : ℝ) ≤ 2 * F.card * ((plus B B).card : ℝ) := by
  let I := B.image w
  let P (i : V) := B.card ≤ 2 * (I.card : ℝ) * mass B w i
  have h (i : V) : (I.card : ℝ) * mass B w i ≤
      B.card / 2 + if P i then ((plus B B).card : ℝ) else 0 := by
    split
    · exact (mass_cap B w s hs i).trans (le_add_of_nonneg_left (by positivity))
    · next hn => unfold P at hn; linarith
  have ht := sum_le_sum (s := I) (fun i _ => h i)
  rw [← mul_sum, total_image, sum_add_distrib, ← sum_filter,
    show I.filter P = F from hF.symm, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at ht
  unfold I at ht
  linarith only [ht]

lemma sum_count (B : Finset G) (w s : G → V)
    (hs : ∀ i, ∀ j ∈ B.image w, mass B w i ≤ mass (plus B B) s (i+j))
    (F : Finset V) (hF : F ⊆ B.image w)
    (hh : ∀ i ∈ F, B.card ≤ 2 * ((B.image w).card : ℝ) * mass B w i) :
    (F + F).card * (B.card : ℝ) ≤ 2 * (B.image w).card * ((plus B B).card : ℝ) := by
  have h (u : V) (hu : u ∈ F + F) :
      (B.card : ℝ) ≤ 2 * (B.image w).card * mass (plus B B) s u := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hu
    exact (hh _ hi).trans (mul_le_mul_of_nonneg_left (hs _ _ (hF hj)) (by positivity))
  refine (heavy_count (plus B B) s _ _ _ h).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

lemma growth {V : Type} [AddCommGroup V] (F : Finset V) (hF : F.Nonempty)
    {d : ℝ} (hd : 1 ≤ d)
    (hs : ((F + F).card : ℝ) ≤ 4 * exp d * exp d * F.card) :
    ((F - F).card : ℝ) ≤ exp (10*d) * F.card := by
  have h : (4 : ℝ) ≤ exp (3*d) := by linarith [add_one_le_exp (3*d)]
  have he : 4 * exp d * exp d ≤ exp (5*d) := by
    rw [show 5*d = 3*d + d + d by ring, exp_add, exp_add]
    gcongr
  have hh := hs.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  have hf : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hF
  apply le_of_mul_le_mul_right _ hf
  calc
    _ ≤ ((F+F).card : ℝ) * (F+F).card := by
      exact_mod_cast ruzsa_triangle_inequality_sub_add_add F F F
    _ ≤ (exp (5*d) * F.card) * (exp (5*d) * F.card) := by gcongr
    _ = _ := by rw [show 10*d = 5*d + 5*d by ring, exp_add]; ring

end Fibres

open Fibres in
/-- Heavy image points have a small difference set. The final inequality gives a
lower bound for the preimage of *every* sufficiently large subset of these points. -/
theorem heavy_fibres [AddCommGroup G] [AddCommGroup V]
    (B : Finset G) (hB : B.Nonempty) {d : ℝ}
    (hK : (plus B B).card ≤ (B.card : ℝ) * exp d) (hd : 1 ≤ d) (w : G → V)
    (hw : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ t ∈ B, x+y=z+t → w x + w y = w z + w t) :
    ∃ F : Finset V, F.Nonempty ∧ F ⊆ B.image w ∧
      ((F - F).card : ℝ) ≤ exp (10*d) * F.card ∧
      (∀ E : Finset V, E ⊆ F → ∀ a : ℝ, exp (-a) * F.card ≤ E.card →
        (B.card : ℝ) * exp (-(a+10*d)) ≤ (B.filter fun x => w x ∈ E).card) := by
  let I := B.image w
  let F := I.filter fun i => B.card ≤ 2 * (I.card : ℝ) * mass B w i
  have hF : F ⊆ I := filter_subset _ _
  have hh : ∀ i ∈ F, B.card ≤ 2 * (I.card : ℝ) * mass B w i := fun i hi => (mem_filter.mp hi).2
  obtain ⟨s,hs⟩ := sum_map B w hw
  have hb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  have hi : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr (hB.image w)
  have hI : (I.card : ℝ) ≤ 2 * exp d * F.card := by
    apply le_of_mul_le_mul_right _ hb
    calc
      _ ≤ 2 * F.card * ((plus B B).card : ℝ) := retention B w s hs F rfl
      _ ≤ 2 * F.card * ((B.card : ℝ) * exp d) := by gcongr
      _ = _ := by ring
  have hf : (0 : ℝ) < F.card := pos_of_mul_pos_right (hi.trans_le hI) (by positivity)
  have hfn : F.Nonempty := card_pos.mp (by exact_mod_cast hf)
  refine ⟨F,hfn,hF,growth F hfn hd ?_,?_⟩
  · apply le_of_mul_le_mul_right _ hb
    calc
      _ ≤ 2 * I.card * ((plus B B).card : ℝ) := sum_count B w s hs F hF hh
      _ ≤ 2 * (2 * exp d * F.card) * ((B.card : ℝ) * exp d) := by gcongr
      _ = _ := by ring
  · intro E hE a ha
    let N : ℝ := (B.filter fun x => w x ∈ E).card
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have he : 4 * exp d ≤ exp (10*d) := by
      rw [show 10*d = 9*d+d by ring, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (9*d)]) (exp_pos d).le
    have h : exp (-a) * F.card * B.card ≤ exp (10*d) * (F.card : ℝ) * N := by
      calc
        _ ≤ (E.card : ℝ) * B.card := by gcongr
        _ ≤ 2 * (I.card : ℝ) * N := heavy_count B w E _ _ (fun i hi => hh i (hE hi))
        _ ≤ 2 * (2 * exp d * F.card) * N := by gcongr
        _ = 4 * exp d * F.card * N := by ring
        _ ≤ _ := by gcongr
    rw [show -(a+10*d) = -a - 10*d by ring, exp_sub, ← mul_div_assoc,
      div_le_iff₀ (exp_pos _)]
    apply le_of_mul_le_mul_right _ hf
    change _ ≤ N * _ * _
    linarith only [h]

end Bukh
