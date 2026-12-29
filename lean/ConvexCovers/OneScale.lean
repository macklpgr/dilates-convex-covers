import ConvexCovers.Reduction

/-! A sufficient single-scale entropy condition for Question 14. -/
noncomputable section
namespace Bukh
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Many
open Projections.Dilate.Gibbs Real Finset
variable {G : Type} [AddCommGroup G]
open scoped Classical

def delta (P : Projections.Dilate.Dist G) (m : ℕ) : ℝ := (Z P P (2*m)).H - (Z P P m).H

lemma delta_eq (P : Projections.Dilate.Dist G) (m : ℕ) : delta P m = d (Z P P m) (Z P P m) := by
  rw [delta,two_mul,Z_add,d,M]
  ring

lemma change_input (P U : Projections.Dilate.Dist G) (w : List ℤ) :
    (roll U (point 0) w).H ≤ (roll P (point 0) w).H + 3 * (w.length * d P U) := by
  have h : cost P (w.map (fun a => (a,U))) = w.length * d P U := by
    induction w with
    | nil => simp [cost,fee]
    | cons a w ih =>
      rw [List.map_cons,List.length_cons,Nat.cast_succ]
      change d P U + cost P _ = _
      rw [ih]
      ring
  have hm : mix (point 0) (w.map fun a => (a,U)) = roll U (point 0) w := by
    clear h
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.map_cons,mix,roll,ih]
  have hh := Many.replace P (point 0) (w.map (fun a => (a,U)))
  rw [hm,h] at hh
  simpa [Function.comp_def] using hh

/-- The noise scale m can be chosen after the list length is known. -/
theorem one_scale {A : Finset G} (ha : A.Nonempty) {w : List ℤ} (hw : admissible w)
    (P : Projections.Dilate.Dist G) {m : ℕ} (hm : w.length ≤ m) :
    log (sumset w A).card - log A.card ≤ w.length * spread A +
      ((Z P P m).H - log A.card) + 3 * (w.length * d P (Dist.uniform A ha)) +
      7*((w.length:ℝ)+1)*delta P m := by
  have h := roll_bound P (inclusive hw) hm
  dsimp only at h
  rw [Nat.cast_succ] at h
  have he : (roll P (point 0) w).H ≤ (roll P (Z P P m) w).H := by
    simpa only [← roll_left,cv_zero] using H_cv_right (Z P P m) (roll P (point 0) w)
  rw [delta_eq]
  linarith only [log_size w ha,change_input P (Dist.uniform A ha) w,he,h]

def regularScale : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] (A : Finset G) (ha : A.Nonempty)
    (k : ℕ), 0 < k → ∃ P : Projections.Dilate.Dist G, d P (Dist.uniform A ha) ≤ C * spread A ∧
      delta P k ≤ C * spread A

theorem linear_of_scale (h : regularScale) : question14 := by
  obtain ⟨C,hc,hs⟩ := h
  refine ⟨1+52*C,by positivity,?_⟩
  intro G inst A ha w hw
  by_cases hk : 0 < w.length
  · let U := Dist.uniform A ha
    obtain ⟨P,hp,hd⟩ := hs G A ha w.length hk
    have ht := one_scale ha hw P (m:=w.length) le_rfl
    have hh : P.H ≤ log A.card + 2*d P U := by
      have h₁ := H_left P U
      have hu : U.H = log A.card := H_uniform A ha
      unfold M at h₁
      linarith only [h₁,hu]
    have hm : d P P ≤ 3*d P U := by
      have h₁ : (P.cv P).H - P.H ≤ 3*d P U := double_le P U
      unfold d M at *
      linarith only [h₁]
    have hinit := init_noise P P w.length
    rw [show M P P = P.H by unfold M; ring] at hinit
    have hz := hinit.trans (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left hp (by norm_num))) (by positivity))
    have hk' : (1:ℝ) ≤ w.length := by exact_mod_cast hk
    have h1 := mul_le_mul_of_nonneg_right hk' (mul_nonneg hc.le (spread_nonneg A ha))
    unfold atExponent
    rw [K_eq]
    apply to_power w ha
    change d P U ≤ _ at hp
    change log _ - _ ≤ _ + _ + 3 * (w.length * d P U) + _ at ht
    linarith only [ht,hh,hz,hp,h1,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) w.length),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 7*((w.length:ℝ)+1))]
  · have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact empty ha _

end Bukh
