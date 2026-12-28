import LaverEmbeddingPeriods.RelValid

/-! One pure formula certifies an elementary graph for pair-closed
transitive set structures. Tags, labels and derivations are *variables*,
not new constants or predicates of the source language. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {A B S g P Q : V} {F : V → V} {L : Index → V}

def Matches (m : Rel V) (d : V → V → V) (A P Q : V) (F : V → V) :=
  ∀ x y, m x A → m y A → (rel m d P x y ↔ rel m d Q (F x) (F y))

def Tests (m : Rel V) (d : V → V → V) (S A B : V) (F : V → V) :=
  ∀ T P Q, m T S → m P S → m Q S → Derives m d A B T P Q → Matches m d A P Q F

def Accepted (m : Rel V) (d : V → V → V) (S A B g : V) :=
  Paired m d A ∧ Paired m d B ∧ ∃ F, Graph m d A g F ∧
    (∀ x, m x A → m (F x) B) ∧ Tests m d S A B F

/-- At the body slots 3,2,1,0 carry x,y,Fx,Fy respectively. -/
def matchF (a p q g : Nat) : Form :=
  .all (.all (.all (.all
    (.imp (.mem 3 (a+4)) (.imp (.mem 2 (a+4))
      (.imp (hit (g+4) 3 1) (.imp (hit (g+4) 2 0)
        (.bi (hit (p+4) 3 2) (hit (q+4) 1 0)))))))))

/-- Environment A,B,g. Quantify T,P,Q before testing the conclusion. -/
def testF : Form :=
  .all (.all (.all (.imp (derivesF 3 4 2 1 0) (matchF 3 1 0 5))))

def judge : Form :=
  .and (scope closedF (some 0) id) (.and (scope closedF (some 1) id)
    (.and allGraph testF))

namespace Ambient
variable (s : Ambient m d S)
include s

theorem match_code (σ : Nat → V) (a p q g : Nat)
    (ha : m (σ a) S) (hp : m (σ p) S) (hq : m (σ q) S) (hg : m (σ g) S)
    (gr : Graph m d (σ a) (σ g) F) :
    Sat m S σ (matchF a p q g) ↔ Matches m d (σ a) (σ p) (σ q) F := by
  constructor
  · intro h x y xa ya
    have xs := s.tr _ ha _ xa
    have ys := s.tr _ ha _ ya
    have fs := gr.value s.dbl s.tr hg xa
    have gs := gr.value s.dbl s.tr hg ya
    have i := (abs_hit s.ext s.dbl s.tr hg xs fs).mpr ((gr _ xa _).mpr rfl)
    have j := (abs_hit s.ext s.dbl s.tr hg ys gs).mpr ((gr _ ya _).mpr rfl)
    exact (abs_hit s.ext s.dbl s.tr hp xs ys).symm.trans
      ((h _ xs _ ys _ fs _ gs xa ya i j).trans (abs_hit s.ext s.dbl s.tr hq fs gs))
  · intro h x xs y ys f fs k ks xa ya i j
    have ef : f=F x := (gr _ xa _).mp ((abs_hit s.ext s.dbl s.tr hg xs fs).mp i)
    have ek : k=F y := (gr _ ya _).mp ((abs_hit s.ext s.dbl s.tr hg ys ks).mp j)
    subst f; subst k
    exact (abs_hit s.ext s.dbl s.tr hp xs ys).trans
      ((h _ _ xa ya).trans (abs_hit s.ext s.dbl s.tr hq fs ks).symm)

theorem test_code (ha : m A S) (hb : m B S) (hg : m g S)
    (ta : Transitive m A) (tb : Transitive m B) (gr : Graph m d A g F) :
    Sat m S (triple A B g) testF ↔ Tests m d S A B F := by
  let σ := fun T P Q => push Q (push P (push T (triple A B g)))
  have body (T P Q : V) (ts : m T S) (ps : m P S) (qs : m Q S) :
      Sat m S (σ T P Q) (.imp (derivesF 3 4 2 1 0) (matchF 3 1 0 5)) ↔
        (Derives m d A B T P Q → Matches m d A P Q F) :=
    imp_congr (s.derives_code (σ T P Q) 3 4 2 1 0 ha hb ts ps qs ta tb)
      (s.match_code (σ T P Q) 3 1 0 5 ha ps qs hg gr)
  exact ⟨fun h T P Q ts ps qs => (body T P Q ts ps qs).mp (h _ ts _ ps _ qs),
    fun h T ts P ps Q qs => (body T P Q ts ps qs).mpr (h T P Q ts ps qs)⟩

theorem closed_at (σ : Nat → V) (i : Nat) (hi : m (σ i) S) (ti : Transitive m (σ i)) :
    Sat m S σ (scope closedF (some i) id) ↔ Paired m d (σ i) :=
  (scope_code s.tr closedF σ (some i) id hi).trans (closed_code s.ext s.dbl ti σ)

theorem judge_code (ha : m A S) (hb : m B S) (hg : m g S)
    (ta : Transitive m A) (tb : Transitive m B) :
    Sat m S (triple A B g) judge ↔ Accepted m d S A B g := by
  refine and_congr (s.closed_at (triple A B g) 0 ha ta)
    (and_congr (s.closed_at (triple A B g) 1 hb tb) ?_)
  have total : Sat m S (triple A B g) allGraph ↔ Total m d A B g :=
    total_code s.ext s.dbl s.tr _ ha hb hg
  constructor
  · rintro ⟨h,test⟩
    have t := total.mp h
    classical
    let G := fun x => if hx : m x A then Classical.choose (t x hx) else B
    have atx (x : V) (xa : m x A) : m (G x) B ∧
        ∀ y, m (pair d x y) g ↔ y=G x := by
      unfold G; rw [dite_eq_left xa]
      exact Classical.choose_spec (t x xa)
    have gr : Graph m d A g G := fun x xa => (atx x xa).2
    exact ⟨G,gr,fun x xa => (atx _ xa).1,(s.test_code ha hb hg ta tb gr).mp test⟩
  · rintro ⟨G,gr,maps,test⟩
    exact ⟨total.mpr (fun x xa => ⟨_,maps x xa,gr x xa⟩),
      (s.test_code ha hb hg ta tb gr).mpr test⟩

end Ambient
#print axioms Ambient.judge_code

/-- No closure of the ambient target under external subsets here.
Inspect only the candidate certificates that it actually contains. -/
theorem send_judge (s : Ambient m d S) (wf : WellFounded m)
    (ha : m A S) (hb : m B S) (hg : m g S)
    (ta : Transitive m A) (tb : Transitive m B)
    (pa : Paired m d A) (pb : Paired m d B)
    (gr : Graph m d A g F) (e : Elementary m A B F) :
    Sat m S (triple A B g) judge := by
  apply (s.judge_code ha hb hg ta tb).mpr
  refine ⟨pa,pb,F,gr,e.1,?_⟩
  intro T X Y _ _ _ deriv x y xa ya
  obtain ⟨r,h,k⟩ := deriv.sound wf s.dbl
  have same := commutes s.ext s.dbl ta tb e r x y xa ya
  exact (h x y xa ya).trans
    (same.trans (k _ _ (e.1 x xa) (e.1 y ya)).symm)

/-- Here, unlike in send_judge, low separation in the source really
is used: construct the requested certificate before applying Tests. -/
theorem receive_judge (W : Layers m d S L) (wf : WellFounded m)
    (ha : m A S) (hb : m B S) (hg : m g S)
    (ta : Transitive m A) (tb : Transitive m B)
    (h : Sat m S (triple A B g) judge) :
    ∃ F, Graph m d A g F ∧ Elementary m A B F := by
  have s : Ambient m d S := ⟨W.ext,W.dbl,W.trans⟩
  obtain ⟨pa,pb,F,gr,maps,test⟩ := (s.judge_code ha hb hg ta tb).mp h
  have com : Commutes m d A B F := by
    intro e x y xa ya
    obtain ⟨T,P,Q,ts,ps,qs,der,hp,hq⟩ := complete W ha hb e
    exact (hp x y xa ya).symm.trans ((test T P Q ts ps qs der _ _ xa ya).trans
      (hq _ _ (maps x xa) (maps y ya)))
  exact ⟨F,gr,com.elementary wf W.dbl pa pb maps⟩

#print axioms send_judge
#print axioms receive_judge

end LaverCopy.Traces.Binary
