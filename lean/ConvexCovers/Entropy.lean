import ConvexCovers.Question

/-! # Splitting the entropy objective over an arbitrary number of columns
We use the independent sum convention d(X,Y) = H(X+Y) − (H(X)+H(Y))/2.
The additive constant 2a log|A| vanishes from the minimum comparison.
-/
noncomputable section
namespace Bukh.Entropy
open Projections.Dilate Projections.Dilate.Dist Projections.Dilate.Many
open Projections.ExactShin Real Finset
open scoped Classical
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] {a : ℝ}

def score (a : ℝ) (P Q : Projections.Dilate.Dist G) := d P Q - a * (P.H + Q.H)

def Minimal (a : ℝ) (P Q : Projections.Dilate.Dist G) : Prop :=
  ∀ X Y : Projections.Dilate.Dist G, X.raw.supp ⊆ P.raw.supp → Y.raw.supp ⊆ Q.raw.supp →
    score a P Q ≤ score a X Y

omit [AddCommGroup G] [AddCommGroup F] in
lemma fst_supp {X : Projections.Dilate.Dist (G × F)} {P : Projections.Dilate.Dist G} {L : Projections.Dilate.Dist F}
    (hx : X.raw.supp ⊆ (P.prod L).raw.supp) :
    (X.map Prod.fst).raw.supp ⊆ P.raw.supp := by
  intro x h
  obtain ⟨z,hz,rfl⟩ := mem_map.mp h
  exact (mem_prod.mp (hx hz)).1

omit [AddCommGroup G] [AddCommGroup F] in
lemma tail_supp {X : Projections.Dilate.Dist (G × F)} {P : Projections.Dilate.Dist G} {L : Projections.Dilate.Dist F}
    (hx : X.raw.supp ⊆ (P.prod L).raw.supp)
    {x : G} (h : x ∈ (X.map Prod.fst).raw.supp) : (X.given x).raw.supp ⊆ L.raw.supp := by
  intro u hu
  have h' : (x,u) ∈ ((X.map Prod.fst).joint X.given).raw.supp := mem_joint.mpr ⟨h,hu⟩
  rw [joint_given] at h'
  exact (mem_prod.mp (hx h')).2

lemma tensor {P Q : Projections.Dilate.Dist G} {L T : Projections.Dilate.Dist F} (h : Minimal a P Q) (hl : Minimal a L T) :
    Minimal a (P.prod L) (Q.prod T) := by
  intro X Y hx hy
  let U := X.map Prod.fst
  let V := Y.map Prod.fst
  have hf := h U V (fst_supp hx) (fst_supp hy)
  have he := Split.conditional (P:=X) (Q:=Y) (Joins.prod false U V)
  change (U.cv V).H - M U V +
      (U.prod V).ev (fun z => D false (X.given z.1) (Y.given z.2)) ≤ D false X Y at he
  simp only [D_false,ev_prod] at he
  have hb := U.ev_mono (f:=fun _ => score a L T)
    (g:=fun x => V.ev (fun y => score a (X.given x) (Y.given y))) (by
      intro x hxu
      rw [← V.ev_const (score a L T)]
      exact V.ev_mono (fun y hyv => hl _ _ (tail_supp hx hxu) (tail_supp hy hyv)))
  have hu : U.ev (fun x => (X.given x).H) = X.H - U.H := H_given X
  have hv : V.ev (fun y => (Y.given y).H) = Y.H - V.H := H_given Y
  rw [ev_const] at hb
  simp only [score,ev,FinProb.avg_sub,FinProb.avg_mul,FinProb.avg_add,FinProb.avg_const] at hb
  unfold ev at hu hv he
  rw [hu,hv] at hb
  have hd : d (P.prod L) (Q.prod T) = d P Q + d L T := by
    simp only [d,M,cv_prod,H_prod]
    ring
  rw [score,hd,H_prod,H_prod,score]
  unfold score at hf
  change d U V + _ ≤ d X Y at he
  linarith only [he,hf,hb]


variable {P Q : Projections.Dilate.Dist G} {n : ℕ}
lemma copies (h : Minimal a P Q) (hn : 0 < n) :
    ∃ (L : Type) (_ : AddCommGroup L) (s : Copies G L n),
    Minimal a (s.dup P) (s.dup Q) ∧
    ∀ X, s.sample X = X.rep n := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨G,inferInstance,Copies.one G 1,h,fun X => ?_⟩
    rw [Copies.sample_one,sc_one,rep_one]
  | succ m _ ih =>
    obtain ⟨L,i,s,hs,he⟩ := ih
    refine ⟨L × G,inferInstance,s.add (Copies.one G 1),tensor hs h,fun X => ?_⟩
    rw [Copies.sample_add,he,Copies.sample_one,sc_one,rep_succ]

lemma post_supp (s : Copies G F n) {x : G} (hx : x ∈ (s.probe P).raw.supp) :
    (s.post P x).raw.supp ⊆ (s.dup P).raw.supp := by
  intro z hz
  rw [← s.post_bind]
  exact mem_map.mpr ⟨(x,z), mem_joint.mpr ⟨hx,hz⟩,rfl⟩

lemma split (s : Copies G F n) (h : Minimal a (s.dup P) (s.dup Q)) :
    d (s.probe P) (s.probe Q) ≤ d P Q +
      a * ((s.probe P).H - P.H + ((s.probe Q).H - Q.H)) := by
  have he := s.charge_bound P Q
  have hh := (s.probe Q).ev_mono (f:=fun _ => score a (s.dup P) (s.dup Q))
    (g:=fun y => (s.probe P).ev (fun x => score a (s.post P x) (s.post Q y))) (by
      intro y hy
      rw [← (s.probe P).ev_const (score a (s.dup P) (s.dup Q))]
      exact (s.probe P).ev_mono (fun x hx => h _ _ (post_supp s hx) (post_supp s hy)))
  have hp := s.post_H P
  have hq := s.post_H Q
  rw [ev_const] at hh
  simp only [score,ev,FinProb.avg_sub,FinProb.avg_mul,FinProb.avg_add,FinProb.avg_const] at hh
  unfold ev at hp hq
  rw [hp,hq,s.dup_d] at hh
  unfold Copies.charge ev at he
  linarith only [hh,he]

def growth (P Q : Projections.Dilate.Dist G) (n : ℕ) :=
  (P.rep n).H - P.H + ((Q.rep n).H - Q.H)

theorem project (h : Minimal a P Q) (hn : 0 < n) :
    d (P.rep n) (Q.rep n) ≤ d P Q + a * growth P Q n := by
  match n with
  | 0 => omega
  | 1 => simp [growth,rep_one]
  | m+2 =>
    obtain ⟨L,i,s,hs,he⟩ := copies (n:=m+1) h (by omega)
    have h' (X : Projections.Dilate.Dist G) : s.probe X = X.rep (m+2) := by
      change X.cv (s.sample X) = _
      rw [he,cv_comm,rep_succ X (m+1)]
    have hh := split s hs
    rwa [h',h'] at hh

end Bukh.Entropy
