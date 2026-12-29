import ConvexCovers.Bohr
import ConvexCovers.Flat
import ConvexCovers.Horizon
import ConvexCovers.WeakLift
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-! Theorem 4, with an explicit threshold and absolute constants. -/
noncomputable section
namespace Bukh
open Finset Real Fourier
open scoped Classical Pointwise
variable {G ι : Type} [AddCommGroup G]

/-- The phase lift is a Freiman homomorphism even in the presence of torsion. -/
lemma lift_phases (ψ : G →+ (ι → Turn)) (B : Finset G) (hb : B.Nonempty)
    (h : ∀ x ∈ B, ∀ y ∈ B, ∀ i, ∃ t : ℝ, |t| ≤ 1/64 ∧ (t : Turn) = ψ (x-y) i) :
    ∃ w : G → ι → ℝ,
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ t ∈ B, x+y=z+t → w x + w y = w z + w t) ∧
      ∀ x ∈ B, ∀ y ∈ B, (∀ i, |(w x - w y) i| ≤ 1/32) ∧
        ∀ i, ((w x - w y) i : Turn) = ψ (x-y) i := by
  obtain ⟨b,hb'⟩ := hb
  have he (x : G) (i : ι) : ∃ t : ℝ, |t| ≤ 1/64 ∧ (x ∈ B → (t : Turn) = ψ (x-b) i) := by
    by_cases hx : x ∈ B
    · obtain ⟨t,ht,ht'⟩ := h x hx b hb' i
      exact ⟨t,ht,fun _ => ht'⟩
    exact ⟨0,by norm_num,fun hx' => (hx hx').elim⟩
  choose w hw hw' using he
  have hv (x : G) (hx : x ∈ B) : BodyLift.reduce (w x) = ψ (x-b) :=
    funext fun i => hw' x i hx
  have hs (x y : G) (i : ι) : |(w x + w y) i| ≤ 1/8 :=
    (abs_add_le _ _).trans (by linarith only [hw x i,hw y i])
  refine ⟨w,?_,?_⟩
  · intro x hx y hy z hz t ht eq
    apply BodyLift.reduce_inj (hs _ _) (hs _ _)
    rw [map_add,map_add,hv x hx,hv y hy,hv z hz,hv t ht,← map_add,← map_add]
    congr 1
    rw [sub_add_sub_comm,sub_add_sub_comm,eq]
  · intro x hx y hy
    have hr : BodyLift.reduce (w x - w y) = ψ (x-y) := by
      rw [map_sub,hv x hx,hv y hy,← map_sub,sub_sub_sub_cancel_right]
    exact ⟨fun i => (abs_sub _ _).trans (by linarith only [hw x i,hw y i]),congrFun hr⟩

/-- The rank and the loss on passage to heavy fibres do not contain the price p. -/
theorem phase_set {A : Finset G} (ha : A.Nonempty) {d p : ℝ}
    (hd : 10^20 ≤ d) (hK : log (doubling A) ≤ d) (hp : 1 ≤ p) (hu : p ≤ log (2*d)) :
    ∃ (I : Type) (ψ : G →+ (I → Turn)) (D B : Finset G) (L : AddSubgroup (I → ℝ)),
      Module.Finite ℤ L ∧ B ⊆ A ∧ (A.card:ℝ) * exp (-(1820000*d*p)) ≤ B.card ∧
      (Module.finrank ℤ L : ℝ) ≤ 8000000*d ∧
      (D.card : ℝ) ≤ 8 * A.card * exp (20000*d*p*exp (log (2*d)/(8*p))) ∧
      (∀ x : G, (∃ v : I → ℝ, (∀ i, |v i| ≤ 1/8) ∧ (∀ i, (v i : Turn) = ψ x i)) → x ∈ D) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∃ v ∈ L, (∀ i, |v i| ≤ 1/32) ∧
        (∀ i, (v i : Turn) = ψ (x-y) i) := by
  obtain ⟨P,l,m,hP,hdef,hself,hplus,hinc,hc,hm⟩ := Entropy.horizon_law ha hd hK hp hu
  obtain ⟨D,hD,hsize⟩ := outer_bound P l m A ha hc hm
  obtain ⟨S,hS,hmass,hs⟩ := phase_closeness P (P.rep l) hinc
  have hd' : 1 ≤ d := by linarith only [hd]
  obtain ⟨B,hb,hbs,hlo,hdbl⟩ := Entropy.flat P hd' hself hplus S hmass
  obtain ⟨w,hw,hw'⟩ := lift_phases (phases (P.rep l)) B hb
    (fun x hx y hy => hs x (hbs hx) y (hbs hy))
  obtain ⟨B',L,hf,hb',hcard,hr,hl⟩ := lift_rank B hb hd' hdbl w hw
  refine ⟨Gamma (P.rep l),phases (P.rep l),D,B',L,hf,hb'.trans (hbs.trans (hS.trans hP)),
    ?_,hr,hsize,hD,fun x hx y hy => ⟨w x-w y,hl x hx y hy,hw' x (hb' hx) y (hb' hy)⟩⟩
  have ha' : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hlo (exp_pos _).le).trans hcard)
  rw [← exp_add,← exp_log ha',← exp_add]
  apply exp_le_exp.mpr
  linarith only [hdef,le_mul_of_one_le_right (zero_le_one.trans hd') hp]

/-- A proper convex coset progression, with the full lattice parameter count. -/
def ProperCover (A : Finset G) (R T E : ℝ) : Prop :=
  ∃ (r : ℕ) (Q : Body r) (φ : Grid r →+ G) (X H : Finset G) (U : AddSubgroup G),
    IsCompact Q.region ∧ (0 : Fin r → ℝ) ∈ interior Q.region ∧
    (∀ h, h ∈ H ↔ h ∈ U) ∧ Covers A X (plus (Q.image φ) H) ∧
    Set.InjOn (fun z : Grid r × G => φ z.1 + z.2) (↑(Q.points ×ˢ H) : Set (Grid r × G)) ∧
    (plus (Q.image φ) H).card = Q.points.card * H.card ∧
    (r : ℝ) ≤ R ∧ (X.card : ℝ) ≤ exp T ∧
    ((plus (Q.image φ) H).card : ℝ) ≤ A.card * exp E

theorem construct_cover {A : Finset G} (ha : A.Nonempty) {d p : ℝ}
    (hd : 10^20 ≤ d) (hK : log (doubling A) ≤ d) (hp : 1 ≤ p) (hu : p ≤ log (2*d)) :
    ProperCover A (10^7*d) (10^7*d*p) (10^7*d*p*exp (log (2*d)/(8*p))) := by
  obtain ⟨I,ψ,D,B,L,hf,hba,hlo,hr,hsize,hD,hB⟩ := phase_set ha hd hK hp hu
  obtain ⟨r,Q,φ,H,hr',hc,ho,hh,hdiff,hs,hi,he⟩ := body_lift ψ D B L hD hB
  have ha' : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hb' : 0 < (B.card:ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hb : B.Nonempty := card_pos.mp (by exact_mod_cast hb')
  have hd0 : 0 < d := by linarith only [hd]
  have hp0 : 0 < p := by linarith only [hp]
  have hd1 := le_mul_of_one_le_right hd0.le hp
  have hk' : (↑(A + A).card:ℝ) ≤ exp d * A.card := by
    rw [Finset.add_def]
    exact (div_le_iff₀ ha').mp ((log_le_iff_le_exp (zero_lt_one.trans_le (K_one ha))).mp hK)
  have ht : (↑(A + B).card : ℝ) ≤ exp (10^7*d*p) * B.card := by
    refine le_trans (Nat.cast_le.mpr (card_le_card (add_subset_add (Finset.Subset.refl A) hba)))
      (hk'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlo (exp_pos _).le)))
    rw [mul_left_comm,← exp_add,mul_comm (exp d)]
    gcongr
    linarith only [hd1,hd0]
  obtain ⟨X,_,hx,haX⟩ := ruzsa_covering_add hb ht
  refine ⟨r,Q,φ,X,H,ψ.ker,hc,ho,hh,?_,hi,he,?_,hx,?_⟩
  · intro a ha
    obtain ⟨t,ht,z,hz,rfl⟩ := mem_add.mp (haX ha)
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    exact ⟨t,ht,x-y,hdiff _ hx _ hy,rfl⟩
  · exact (Nat.cast_le.mpr hr').trans (hr.trans (by linarith only [hd0]))
  · refine (Nat.cast_le.mpr (card_le_card hs)).trans (hsize.trans ?_)
    rw [mul_comm 8,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha'.le
    have hb0 : 1 ≤ exp (log (2*d)/(8*p)) :=
      one_le_exp (div_nonneg (hp0.le.trans hu) (by positivity))
    refine (mul_le_mul_of_nonneg_right (show 8 ≤ exp 7 by linarith [add_one_le_exp 7])
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hd,hd1,le_mul_of_one_le_right (show 0 ≤ d*p by positivity) hb0]

/-- Theorem 4. K can be any upper bound on the doubling constant. -/
theorem cover {A : Finset G} (ha : A.Nonempty) {K p : ℝ} (hK : doubling A ≤ K)
    (hd : 10^20 ≤ log (3*K)) (hp : 1 ≤ p) (hu : p ≤ log (2*log (3*K))) :
    ProperCover A (10^7*log (3*K)) (10^7*log (3*K)*p)
      (10^7*log (3*K)*p*exp (log (2*log (3*K))/(8*p))) := by
  exact construct_cover ha hd
    (log_le_log (zero_lt_one.trans_le (K_one ha)) (by linarith [K_one ha])) hp hu

end Bukh
