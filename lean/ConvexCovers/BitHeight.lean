import ConvexCovers.Tradeoff

/-!
# Counting by total coefficient size

Lemma 3 of the paper counts the image of the progression, including
collisions modulo the finite subgroup. The theorem for arbitrary real
bit height then uses only the rank, translate and size costs in a
`CosetModel`.
-/

noncomputable section
namespace Bukh
open Real Finset Projections.Dilate.Many
open scoped Classical
variable {d : ℕ} {G : Type} [AddCommGroup G]

/-- The factor D in Lemma 3, with D = 1 for an all-zero or empty list. -/
def totalSize (w : List ℤ) := max 1 (∑ i : Fin w.length, (w.get i).natAbs)

lemma totalSize_pos (w : List ℤ) : 0 < totalSize w := lt_of_lt_of_le Nat.zero_lt_one
  (le_max_left _ _)

/-- The signed midpoints are averaged with weights proportional to
    the absolute coefficients. Unused weight is placed at zero. -/
lemma Body.divide_total (B : Body d) {w : List ℤ}
    {x y : Fin w.length → Grid d} (hx : ∀ i, x i ∈ B.points) (hy : ∀ i, y i ∈ B.points)
    {u : Grid d} (hu : wt w x - wt w y = (2 * totalSize w) • u) : u ∈ B.points := by
  let a (i : Fin w.length) : ℝ := w.get i
  let v (i : Fin w.length) := (2:ℝ)⁻¹ • (realVec (x i) + -realVec (y i))
  let z (i : Fin w.length) := if 0 ≤ a i then v i else -v i
  have hz (i : Fin w.length) : z i ∈ B.region := by
    have hv : v i ∈ B.region := by
      have h := B.convex.midpoint_mem ((B.mem _).mp (hx i)) (B.symm ((B.mem _).mp (hy i)))
      simpa only [midpoint_eq_smul_add,invOf_eq_inv] using h
    unfold z
    split
    · exact hv
    · exact B.symm hv
  have hsign (i : Fin w.length) : |a i| • z i = a i • v i := by
    unfold z
    split
    · rw [abs_of_nonneg ‹_›]
    · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_smul_neg]
  let q (i : Option (Fin w.length)) : ℝ :=
    i.elim (totalSize w - ∑ j, |a j|) (fun j => |a j|)
  let Z (i : Option (Fin w.length)) := i.elim 0 z
  have hq (i) (_ : i ∈ univ) : 0 ≤ q i := by
    cases i with
    | none =>
      change 0 ≤ (totalSize w : ℝ) - ∑ j, |a j|
      have h : ∑ i : Fin w.length, (w.get i).natAbs ≤ totalSize w := le_max_right _ _
      apply sub_nonneg.mpr
      simpa only [Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs,a] using
        (Nat.cast_le (α := ℝ)).mpr h
    | some j => exact abs_nonneg (a j)
  have htot : ∑ i, q i = (totalSize w : ℝ) := by
    simp [Fintype.sum_option,q]
  have hD : (0:ℝ) < totalSize w := by exact_mod_cast totalSize_pos w
  have hs := B.convex.centerMass_mem (t := univ) (w := q) (z := Z) hq
    (htot.symm ▸ hD) (by
      intro i _
      cases i with
      | none => exact B.zero
      | some j => exact hz j)
  rw [centerMass,htot,Fintype.sum_option] at hs
  simp only [q,Z,Option.elim,smul_zero,zero_add,hsign] at hs
  apply (B.mem _).mpr
  suffices realVec u = (totalSize w:ℝ)⁻¹ • ∑ i, a i • v i by rwa [this]
  ext j
  have he := congrFun hu j
  simp only [wt,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] at he
  simp only [zsmul_eq_mul,nsmul_eq_mul] at he
  have hh := congrArg (fun t : ℤ => (t:ℝ)) he
  push_cast at hh
  simp only [v,a,realVec,Pi.smul_apply,Finset.sum_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
  have e : (∑ i, (w.get i:ℝ) * ((2:ℝ)⁻¹ * ((x i j:ℝ) + -(y i j:ℝ)))) =
      (2:ℝ)⁻¹ * ((∑ i, (w.get i:ℝ) * x i j) - ∑ i, (w.get i:ℝ) * y i j) := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [e,hh]
  field_simp

/-- Multiplication by m on the quotient can only decrease the number
    of cosets. On each input coset translate the subgroup coordinate
    unchanged, since multiplication need not be onto the subgroup. -/
private lemma cover_multiple (V H : Finset G) (U : AddSubgroup G)
    (hu : ∀ x, x ∈ H ↔ x ∈ U) (m : ℕ) :
    ∃ f : G → G, ∀ v ∈ V, ∀ h ∈ H, ∃ t ∈ plus V H, f t = m • v + h := by
  let fibre (v : G) := V.filter fun x => v - x ∈ U
  let pick (S : Finset G) := if h : S.Nonempty then Classical.choose h else 0
  let r (v : G) := pick (fibre v)
  refine ⟨fun t => m • r t + (t - r t),?_⟩
  intro v hv h hh
  have hne : (fibre v).Nonempty := ⟨v,mem_filter.mpr ⟨hv,by simp⟩⟩
  have hr : r v ∈ fibre v := by
    dsimp only [r,pick]
    rw [dif_pos hne]
    exact Classical.choose_spec hne
  obtain ⟨hrv,hsub⟩ := mem_filter.mp hr
  let k := m • (v - r v) + h
  have hk : k ∈ U := U.add_mem (U.nsmul_mem hsub m) ((hu _).mp hh)
  have hf : fibre (r v + k) = fibre v := by
    ext x
    have e : r v + k - v ∈ U := by
      rw [show r v + k - v = k - (v - r v) by abel]
      exact U.sub_mem hk hsub
    simp only [fibre,mem_filter]
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,by simpa only [sub_sub_sub_cancel_left] using U.sub_mem hx' e⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,by simpa only [sub_add_sub_cancel] using U.add_mem e hx'⟩
  have hr' : r (r v + k) = r v := congrArg pick hf
  refine ⟨r v + k,plus_mem hrv ((hu _).mpr hk),?_⟩
  dsimp only
  rw [hr']
  unfold k
  rw [smul_sub]
  abel

/-- Lemma 3. Count the actual image, with no properness hypothesis. -/
theorem count_total {A X H : Finset G} {B : Body d} {φ : Grid d →+ G}
    (U : AddSubgroup G) (hu : ∀ x, x ∈ H ↔ x ∈ U)
    (h : Covers A X (plus H (B.image φ))) (w : List ℤ) :
    (sumset w A).card ≤ X.card ^ w.length * (2 * totalSize w) ^ d *
      (plus H (B.image φ)).card := by
  let m := 2 * totalSize w
  have hm : 0 < m := Nat.mul_pos (by decide) (totalSize_pos _)
  let R := Fin d → Fin m
  let res := residue (d := d) hm
  let C := Fintype.piFinset (fun _ : Fin w.length => X)
  let good (r : R) (x : Fin w.length → Grid d) :=
    (∀ i, x i ∈ B.points) ∧ res (wt w x) = r
  let base (r : R) : Grid d :=
    if h : ∃ x, good r x then wt w (Classical.choose h) else 0
  have he : plus H (B.image φ) = plus (B.image φ) H := by
    ext t
    constructor
    · intro ht
      obtain ⟨v,hv,u,hu',rfl⟩ := trivial_cover _ _ _ ht
      rw [add_comm]
      exact plus_mem hu' hv
    · intro ht
      obtain ⟨v,hv,u,hu',rfl⟩ := trivial_cover _ _ _ ht
      rw [add_comm]
      exact plus_mem hu' hv
  rw [he] at h ⊢
  obtain ⟨f,hf⟩ := cover_multiple (B.image φ) H U hu m
  let box := (C ×ˢ (univ : Finset R)) ×ˢ plus (B.image φ) H
  let out := fun t : ((Fin w.length → G) × R) × G =>
    wt w t.1.1 + (φ (base t.1.2) + f t.2)
  have surj : Set.SurjOn out (↑box) (↑(sumset w A)) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_sumset.mp hz
    have h' (i : Fin w.length) :
        ∃ c ∈ X, ∃ x ∈ B.points, ∃ s ∈ H, a i = c + (φ x + s) := by
      obtain ⟨c,hc,p,hp,e⟩ := h _ (ha i)
      obtain ⟨v,hv,s,hs,rfl⟩ := trivial_cover _ _ _ hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact ⟨c,hc,x,hx,s,hs,e⟩
    choose c hc x hx s hs eq using h'
    have hw : wt w s ∈ H := (hu _).mpr
      (U.sum_mem (fun i _ => U.zsmul_mem ((hu _).mp (hs i)) _))
    let r := res (wt w x)
    have hg : ∃ y, good r y := ⟨x,hx,rfl⟩
    let y := Classical.choose hg
    have hy : good r y := Classical.choose_spec hg
    have hb : base r = wt w y := dif_pos hg
    obtain ⟨u,hu'⟩ := factor_diff hy.2.symm
    have hv := B.divide_total hx hy.1 hu'
    obtain ⟨t,ht,et⟩ := hf (φ u) (mem_image_of_mem _ hv) (wt w s) hw
    refine ⟨((c,r),t),mem_product.mpr ⟨mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr hc,mem_univ _⟩,ht⟩,?_⟩
    dsimp only [out]
    rw [et,hb,← add_assoc (φ _),← map_nsmul,← map_add,← hu',add_sub_cancel]
    simp only [wt,eq,smul_add,sum_add_distrib,map_sum,map_zsmul]
  exact (card_le_card_of_surjOn out surj).trans_eq
    (by simp [box,C,R,m,Fintype.card_piFinset])

/-- The real height is used directly, with no rounding of b. -/
private lemma total_bound {b : ℝ} (hb : 0 ≤ b) {w : List ℤ}
    (hw : ∀ a ∈ w, |(a : ℝ)| ≤ 2 ^ b) (hk : 0 < w.length) :
    ((2 * totalSize w : ℕ) : ℝ) ≤ (2:ℝ) ^ (b + w.length) := by
  have hk' : (1:ℝ) ≤ w.length := by exact_mod_cast hk
  have he : (1:ℝ) ≤ 2 ^ b := one_le_rpow (by norm_num) hb
  have ht : (totalSize w : ℝ) ≤ w.length * (2:ℝ)^b := by
    rw [totalSize,Nat.cast_max,Nat.cast_one]
    refine max_le (one_le_mul_of_one_le_of_one_le hk' he) ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin w.length, (2:ℝ) ^ b := by
        refine sum_le_sum (fun i _ => ?_)
        rw [Nat.cast_natAbs,Int.cast_abs]
        exact hw (w.get i) (List.get_mem _ _)
      _ = _ := by simp
  have hpow (k : ℕ) (h : 0 < k) : 2*k ≤ 2^k := by
    cases k with
    | zero => omega
    | succ n =>
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr Nat.lt_two_pow_self)
  have hn : 2 * (w.length : ℝ) ≤ 2 ^ w.length := by exact_mod_cast hpow _ hk
  rw [Nat.cast_mul,Nat.cast_ofNat,rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast]
  calc
    _ ≤ 2 * (w.length * (2:ℝ)^b) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = (2:ℝ)^b * (2 * w.length) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- The cost in the rank depends additively on the height and length. -/
theorem coset_height {A : Finset G} (ha : A.Nonempty) {R T E : ℝ}
    (h : CosetModel A R T E) {b : ℝ} (hb : 0 ≤ b) {w : List ℤ}
    (hw : ∀ a ∈ w, |(a : ℝ)| ≤ 2 ^ b) (hk : 0 < w.length) :
    atExponent A w (T*w.length + R*(b+w.length) + E) := by
  obtain ⟨d,B,φ,X,H,U,hu,hc,hx,hd,hp⟩ := h
  have hK : 0 < doubling A := zero_lt_one.trans_le (K_one ha)
  have hcov : Covers A X (plus H (B.image φ)) := by
    intro a h
    obtain ⟨z,hz,t,ht,rfl⟩ := hc _ h
    obtain ⟨x,hx,v,hv,rfl⟩ := trivial_cover _ _ _ hz
    exact ⟨x,hx,t+v,plus_mem ht hv,by abel⟩
  have hsize : ((plus H (B.image φ)).card:ℝ) ≤ A.card * doubling A ^ E := by
    refine le_trans ?_ hp
    have hcard := (card_image_le.trans_eq (card_product H (B.image φ))
      : (plus H (B.image φ)).card ≤ H.card * (B.image φ).card)
    rw [Nat.mul_comm] at hcard
    exact_mod_cast hcard
  have hs : ((2 * totalSize w : ℕ) : ℝ)^d ≤ (doubling A ^ R)^(b+w.length) := by
    calc
      _ ≤ ((2:ℝ)^(b+w.length))^d :=
        pow_le_pow_left₀ (by positivity) (total_bound hb hw hk) d
      _ = ((2:ℝ)^d)^(b+w.length) := by
        rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,
          rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := rpow_le_rpow (by positivity) hd (by positivity)
  have hcount : ((sumset w A).card : ℝ) ≤
      (X.card:ℝ)^w.length * ((2 * totalSize w : ℕ):ℝ)^d *
        (plus H (B.image φ)).card := by
    exact_mod_cast count_total U hu hcov w
  refine hcount.trans ?_
  calc
    _ ≤ (doubling A ^ T)^w.length * (doubling A ^ R)^(b+w.length) *
        (A.card * doubling A ^ E) := by gcongr
    _ = _ := by
      rw [← rpow_mul_natCast hK.le,← rpow_mul hK.le,← rpow_add hK,
        Real.rpow_add hK (T*w.length + R*(b+w.length))]
      ring

/-- Theorem 1 before eliminating the optimizing price. -/
theorem priced_height_of_cover {C : ℝ} (hC : 0 < C) (hc : coverTradeoff C)
    {A : Finset G} (ha : A.Nonempty) {b : ℝ} (hb : 0 ≤ b) {w : List ℤ}
    (hw : ∀ a ∈ w, |(a : ℝ)| ≤ 2 ^ b) (hk : 0 < w.length) :
    atExponent A w (C*(b + 4*price (doubling A) w.length*w.length)) := by
  have hk' : (1:ℝ) ≤ w.length := by exact_mod_cast hk
  obtain ⟨hl,hu,he⟩ := price_spec (K := doubling A) hk'
  have H := coset_height ha (hc G A ha _ hl hu) hb hw hk
  refine le_trans H (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (K_one ha) ?_)
    (by positivity))
  have hp : 0 ≤ price (doubling A) w.length := by linarith only [hl]
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hC.le hp)
  have h2 := mul_le_mul_of_nonneg_left hl
    (mul_nonneg hC.le (show (0:ℝ) ≤ w.length by positivity))
  linarith only [h1,h2]

lemma price_loglog {K k : ℝ} (hK : 1 ≤ K) (hk : 1 ≤ k) :
    price K k ≤ 1 + log (log (3*K)) / log (2*k) := by
  have hd : 1 ≤ log (3*K) := by
    have h : 1/8 ≤ log (8/7) := by
      have t := log_le_sub_one_of_pos (x := (8/7:ℝ)⁻¹) (by norm_num)
      rw [log_inv] at t
      linarith only [t]
    have s := log_le_log (by norm_num : (0:ℝ) < (8/7)^8)
      (show (8/7:ℝ)^8 ≤ 3*K by linarith only [hK])
    rw [log_pow] at s
    push_cast at s
    linarith only [h,s]
  have hL := log_nonneg hd
  have ht := log2k hk
  have ht' : 0 < log (2*k) := by linarith only [ht]
  have h2 : log 2 ≤ log (2*k) := log_le_log (by norm_num) (by linarith only [hk])
  unfold price upperPrice
  refine max_le (le_add_of_nonneg_right (div_nonneg hL ht'.le)) ?_
  rw [log_mul (by norm_num) (by linarith only [hd] : log (3*K) ≠ 0),
    div_le_iff₀ (by positivity),show (1 + log (log (3*K)) / log (2*k)) * (8 * log (2*k))
      = 8*log (2*k) + 8*log (log (3*K)) by field_simp]
  exact max_le (by linarith only [ht,hL]) (by linarith only [h2,ht,hL])

/-- Theorem 1 with explicit constant and inclusive signed endpoints.
    No restriction on the doubling constant or on the real bit height. -/
theorem bit_height_of_cover {C : ℝ} (hC : 0 < C) (hc : coverTradeoff C)
    {A : Finset G} (ha : A.Nonempty) {b : ℝ} (hb : 0 ≤ b) {w : List ℤ}
    (hw : ∀ a ∈ w, |(a : ℝ)| ≤ 2 ^ b) (hk : 0 < w.length) :
    atExponent A w (4*C*(b + w.length *
      (1 + log (log (3*doubling A)) / log (2*w.length)))) := by
  have hp := price_loglog (K_one ha) (by exact_mod_cast hk : (1:ℝ) ≤ w.length)
  refine le_trans (priced_height_of_cover hC hc ha hb hw hk)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (K_one ha) ?_) (by positivity))
  have he := mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le (Nat.cast_nonneg w.length))
  linarith only [he,mul_nonneg hC.le hb]

end Bukh
