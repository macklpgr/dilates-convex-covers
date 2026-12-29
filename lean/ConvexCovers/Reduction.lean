import ConvexCovers.Counting

/-! Image-size covering hypotheses and their implication for Question 14. -/
noncomputable section
namespace Bukh
open Finset Projections.Dilate.Many Real
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem K_one {A : Finset G} (ha : A.Nonempty) : 1 ≤ doubling A := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  obtain ⟨a,ha⟩ := ha
  rw [K_eq,le_div_iff₀ hp,one_mul]
  have h : A.card ≤ (Projections.Dilate.dilates 1 1 A A).card :=
    card_le_card_of_injOn (a + ·) (fun _ hb => Projections.Dilate.mem_sums ha hb)
      (fun _ _ _ _ hh => add_left_cancel hh)
  exact_mod_cast h

def Model (A : Finset G) (C E : ℝ) : Prop :=
  ∃ (d : ℕ) (B : Body d) (φ : Grid d →+ G) (X : Finset G),
    Covers A X (B.image φ) ∧
    (X.card:ℝ) ≤ doubling A ^ C ∧ (2:ℝ)^d ≤ doubling A ^ C ∧
    ((B.image φ).card:ℝ) ≤ A.card * doubling A ^ E

def convexPFR : Prop := ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, A.Nonempty → Model A C C

def lengthCover : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ), A.Nonempty →
    ∀ k : ℕ, 0 < k → Model A C (C*k)

lemma scale_bound {k : ℕ} (hk : 0 < k) : scale k ≤ 2^(3*k) := by
  rw [scale,show 3*k = (k+k)+k by omega,pow_add,pow_add]
  have ht : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hk
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ht Nat.lt_two_pow_self.le)

theorem geometric_bound {A : Finset G} (hA : A.Nonempty) {C E : ℝ} (h : Model A C E)
    {w : List ℤ} (hw : admissible w) (hk : 0 < w.length) :
    atExponent A w (4*C*w.length + E) := by
  obtain ⟨d,B,φ,X,hc,hx,hd,hp⟩ := h
  have hK : 0 < doubling A := zero_lt_one.trans_le (K_one hA)
  have hs : (scale w.length : ℝ)^d ≤ (doubling A ^ C)^(3*w.length) := by
    calc
      _ ≤ ((2:ℝ)^(3*w.length))^d := by
        gcongr
        exact_mod_cast scale_bound hk
      _ = ((2:ℝ)^d)^(3*w.length) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := by gcongr
  have hcount : ((sumset w A).card : ℝ) ≤
      (X.card:ℝ)^w.length * (scale w.length:ℝ)^d * (B.image φ).card := by
    exact_mod_cast count hc hw hk
  refine hcount.trans ?_
  calc
    _ ≤ (doubling A ^ C)^w.length * (doubling A ^ C)^(3*w.length) *
        (A.card * doubling A ^ E) := by gcongr
    _ = _ := by
      rw [← pow_add,← Real.rpow_mul_natCast hK.le,Real.rpow_add hK]
      push_cast
      rw [show C * ((w.length:ℝ) + 3*w.length) = 4*C*w.length by ring]
      ring

theorem pfr_length : convexPFR → lengthCover := by
  rintro ⟨C,hC,h⟩
  refine ⟨C,hC,fun A ha k hk => ?_⟩
  obtain ⟨d,B,φ,X,hc,hx,hd,hp⟩ := h A ha
  refine ⟨d,B,φ,X,hc,hx,hd,hp.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (K_one ha)
    (le_mul_of_one_le_right hC.le (by exact_mod_cast hk))) (by positivity)

lemma empty {A : Finset G} (hA : A.Nonempty) (C : ℝ) : atExponent A [] (C * ([] : List ℤ).length) := by
  have h : (sumset [] A).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := mem_sumset.mp ha
    obtain ⟨_,_,rfl⟩ := mem_sumset.mp hb
    simp
  have hh : (sumset [] A).card ≤ A.card := h.trans (card_pos.mpr hA)
  simpa [atExponent] using (show ((sumset [] A).card:ℝ) ≤ A.card by exact_mod_cast hh)

theorem length_linear : lengthCover → integerQuestion := by
  rintro ⟨C,hC,h⟩
  refine ⟨5*C,by positivity,fun A ha w hw => ?_⟩
  cases w with
  | nil => exact empty ha _
  | cons a w =>
    have hk : 0 < (a::w).length := Nat.succ_pos _
    have hh := geometric_bound ha (h A ha _ hk) hw hk
    rwa [show 5*C*((a::w).length:ℝ) = 4*C*(a::w).length + C*(a::w).length by ring]

theorem pfr_linear : convexPFR → integerQuestion := length_linear ∘ pfr_length

end Bukh
