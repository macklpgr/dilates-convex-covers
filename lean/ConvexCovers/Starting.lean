import ConvexCovers.Cover

/-! Upper-bound specialization at the highest price for covering rank. -/
noncomputable section
namespace Bukh
open Real Finset
open scoped Classical
variable {G : Type} [AddCommGroup G]

/-- Both logarithmic costs at most a constant times κ log(2+κ), κ = log₂ K.
The finite subgroup and the injection are explicit for downstream use. -/
theorem starting_cover {A : Finset G} (ha : A.Nonempty) {K : ℝ}
    (hk : 2 ≤ K) (hK : doubling A ≤ K) :
    let κ := log K / log 2
    ∃ (r : ℕ) (B : Body r) (φ : Grid r →+ G) (H : AddSubgroup G)
      (hf : H.carrier.Finite) (T : Finset G),
      (∀ x ∈ A, ∃ t ∈ T, ∃ y ∈ H, ∃ z ∈ B.points, x = t + (y + φ z)) ∧
      (∀ y ∈ H, ∀ y' ∈ H, ∀ z ∈ B.points, ∀ z' ∈ B.points,
        y + φ z = y' + φ z' → y = y' ∧ z = z') ∧
      (r:ℝ) ≤ 10^32 * κ ∧ log T.card ≤ 10^32 * (κ * log (2+κ)) ∧
      log (hf.toFinset.card * (B.points.card:ℝ)) - log A.card ≤ 10^32 * (κ * log (2+κ)) := by
  intro κ
  have h2 := log2k (k:=1) le_rfl
  rw [mul_one] at h2
  have h2' : 0 < log 2 := by linarith
  have hκ : 1 ≤ κ := (one_le_div h2').mpr (log_le_log (by norm_num) hk)
  have hκ' : log K ≤ κ := by
    unfold κ
    apply le_div_self (log_nonneg (by linarith)) (by linarith)
    linarith [log_le_sub_one_of_pos (x:=2) (by norm_num)]
  let d := 10^20 * κ
  have hd : 10^20 ≤ d := by unfold d; linarith only [hκ]
  have hdk : log (doubling A) ≤ d :=
    (log_le_log (zero_lt_one.trans_le (K_one ha)) hK).trans
      (hκ'.trans (by unfold d; linarith only [hκ]))
  let u := log (2*d)
  have hu : 1 ≤ u := by
    have h := log_le_log (by norm_num : 0 < (2:ℝ)^2)
      (by linarith only [hd] : (2:ℝ)^2 ≤ 2*d)
    rw [log_pow] at h
    push_cast at h
    unfold u
    linarith only [h,h2]
  have hul : u ≤ 400 * log (2+κ) := by
    have hk0 : 0 < κ := by linarith
    have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2+κ by linarith)
    unfold u d
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) hk0.ne',log_pow]
    push_cast
    linarith only [h2,hl,log_le_sub_one_of_pos (x:=10) (by norm_num),
      log_le_log hk0 (show κ ≤ 2+κ by linarith)]
  have hcost : 10^7*d*u*exp (u/(8*u)) ≤ 10^32 * (κ * log (2+κ)) := by
    have hu0 : 0 < u := by linarith
    have hd0 : 0 < d := by linarith
    have he : exp (u/(8*u)) ≤ 2 := by
      rw [← le_log_iff_exp_le (by norm_num),div_le_iff₀ (by positivity)]
      linarith only [hu0,mul_le_mul_of_nonneg_right h2 hu0.le]
    have hm := mul_le_mul_of_nonneg_left hul (zero_le_one.trans hκ)
    have hn := mul_pos (zero_lt_one.trans_le hκ) hu0
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ 10^7*d*u by positivity)
    unfold d at hb ⊢
    linarith only [hb,hm,hn]
  obtain ⟨r,B,φ,X,Y,H,_,_,hh,hc,hi,he,hr,hx,hv⟩ := construct_cover ha hd hdk hu le_rfl
  have hf : H.carrier.Finite := Y.finite_toSet.subset (fun x hx => (hh x).mpr hx)
  have ey : hf.toFinset = Y := by ext x; rw [hf.mem_toFinset,hh]; rfl
  let a := ha.choose
  have ha₀ : a ∈ A := ha.choose_spec
  obtain ⟨x,hx₀,y,hy,_⟩ := hc a ha₀
  refine ⟨r,B,φ,H,hf,X,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨t,ht,w,hw,rfl⟩ := hc a ha
    obtain ⟨⟨v,y⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_product.mp hm).1
    exact ⟨t,ht,y,(hh y).mp (mem_product.mp hm).2,z,hz,by rw [add_comm (φ z)]⟩
  · intro y hy y' hy' z hz z' hz' h
    have eq : (z,y) = (z',y') := hi (mem_product.mpr ⟨hz,(hh _).mpr hy⟩)
      (mem_product.mpr ⟨hz',(hh _).mpr hy'⟩) (by simpa only [add_comm y,add_comm y'] using h)
    exact ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩
  · unfold d at hr
    linarith only [hr,hκ]
  · have hx' : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨x,hx₀⟩)
    refine ((log_le_iff_le_exp hx').mpr hx).trans (le_trans ?_ hcost)
    have hu0 : 0 < u := by linarith
    have hd0 : 0 < d := by linarith
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  · have hm : 0 < ((plus (B.image φ) Y).card:ℝ) :=
      by exact_mod_cast card_pos.mpr (show (plus (B.image φ) Y).Nonempty from ⟨y,hy⟩)
    have ha' : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
    rw [ey,mul_comm,← Nat.cast_mul,← he]
    have hlog := log_le_log hm hv
    rw [log_mul ha'.ne' (exp_pos _).ne',log_exp] at hlog
    exact (sub_le_iff_le_add'.mpr hlog).trans hcost

end Bukh
