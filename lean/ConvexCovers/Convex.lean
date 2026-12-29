import ConvexCovers.Question
import Mathlib.Analysis.Convex.Combination

/-! A covering estimate using only the cardinality of the image. -/
namespace Bukh
noncomputable section
open Real Finset Projections.Dilate.Many
open scoped Classical
abbrev Grid (d : ℕ) := Fin d → ℤ
variable {G : Type} [AddCommGroup G] {d : ℕ}

def realVec (x : Grid d) : Fin d → ℝ := fun i => x i

structure Body (d : ℕ) where
  region : Set (Fin d → ℝ)
  convex : Convex ℝ region
  zero : 0 ∈ region
  symm : ∀ {x}, x ∈ region → -x ∈ region
  points : Finset (Grid d)
  mem : ∀ x, x ∈ points ↔ realVec x ∈ region

def Body.image (B : Body d) (φ : Grid d →+ G) := B.points.image φ

def Covers (A X P : Finset G) : Prop :=
  ∀ a ∈ A, ∃ c ∈ X, ∃ x ∈ P, a = c + x

def scale (k : ℕ) := 2 * k * 2 ^ k

theorem scale_pos {k : ℕ} (hk : 0 < k) : 0 < scale k := by
  unfold scale
  positivity

def residue {m : ℕ} (hm : 0 < m) (z : Grid d) : Fin d → Fin m := fun i =>
  ⟨(z i % (m:ℤ)).toNat, by
    have h := Int.emod_lt_of_pos (z i) (show (0:ℤ) < m by omega)
    omega⟩

lemma factor_diff {m : ℕ} {hm : 0 < m} {z y : Grid d}
    (h : residue hm z = residue hm y) : ∃ u : Grid d, z - y = m • u := by
  refine ⟨fun i => (z i - y i) / m, ?_⟩
  ext i
  have he := congrArg Fin.val (congrFun h i)
  simp only [residue] at he
  have hn : (m:ℤ) ≠ 0 := by omega
  have hh : z i % (m:ℤ) = y i % (m:ℤ) := by
    have := Int.emod_nonneg (z i) hn
    have := Int.emod_nonneg (y i) hn
    omega
  have hd := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
  rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,mul_comm]
  exact (Int.ediv_mul_cancel hd).symm

lemma Body.scaled (B : Body d) {x : Fin d → ℝ} (hx : x ∈ B.region)
    {t : ℝ} (ht : |t| ≤ 1) : t • x ∈ B.region := by
  rcases le_total 0 t with hn | hn
  · exact B.convex.smul_mem_of_zero_mem B.zero hx ⟨hn,(abs_le.mp ht).2⟩
  · have hh := B.convex.smul_mem_of_zero_mem B.zero (B.symm hx)
      (show -t ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith [(abs_le.mp ht).1]⟩)
    simpa using hh

def wt {D : Type} [AddCommGroup D] (w : List ℤ) (x : Fin w.length → D) : D :=
  ∑ i, w.get i • x i

lemma Body.divide (B : Body d) {w : List ℤ} (hw : admissible w) (hk : 0 < w.length)
    {x y : Fin w.length → Grid d} (hx : ∀ i, x i ∈ B.points) (hy : ∀ i, y i ∈ B.points)
    {u : Grid d} (hu : wt w x - wt w y = scale w.length • u) : u ∈ B.points := by
  let z (i : Fin w.length) :=
    ((w.get i : ℝ) / 2 ^ w.length) • ((2:ℝ)⁻¹ • (realVec (x i) + - realVec (y i)))
  have hz : ∀ i, z i ∈ B.region := by
    intro i
    apply B.scaled
    · have hh := B.convex.midpoint_mem ((B.mem _).mp (hx i)) (B.symm ((B.mem _).mp (hy i)))
      simpa only [midpoint_eq_smul_add, invOf_eq_inv] using hh
    · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^w.length),div_le_one (by positivity)]
      have ha := hw (w.get i) (List.get_mem _ _)
      have hb : |w.get i| ≤ (2:ℤ)^w.length := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast ha
      exact_mod_cast hb
  have hp : (0:ℝ) < w.length := by exact_mod_cast hk
  have hs := B.convex.sum_mem (t:=univ) (w:=fun _ : Fin w.length => (w.length:ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hp.ne']) (fun i _ => hz i)
  apply (B.mem _).mpr
  have hev : realVec u = ∑ i, (w.length:ℝ)⁻¹ • z i := by
    ext j
    have he := congrFun hu j
    simp only [wt,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] at he
    simp only [zsmul_eq_mul,nsmul_eq_mul] at he
    have hh := congrArg (fun a : ℤ => (a:ℝ)) he
    simp only [scale, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hh
    simp only [z,realVec,Finset.sum_apply,Pi.smul_apply, Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    push_cast at hh
    rw [← Finset.sum_sub_distrib] at hh
    have e : (∑ i, (w.length:ℝ)⁻¹ * ((w.get i : ℝ) / 2 ^ w.length *
          ((2:ℝ)⁻¹ * ((x i j:ℝ) + -(y i j:ℝ))))) =
        (∑ i, ((w.get i:ℝ) * x i j - (w.get i:ℝ) * y i j)) / (2*w.length*2^w.length) := by
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e,hh]
    field_simp
  rwa [hev]

end
end Bukh
