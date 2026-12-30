import OriginalSeedRecoder.Transport.ReviewRows
import OriginalSeedRecoder.Transport.ReviewPA

/-! Every sequent inferred from an accepted proof is well formed in
    its own inherited context. The induction is numerical and only
    assumes context width, not well-foundedness of proof codes. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def SeqOK (c x : M) := clear c (L x) ≠ Z ∧ clear c (R x) ≠ Z
def seqTest {a b : M → M} (c : Num a) (x : Num b) :
    Test fun u => SeqOK (a u) (b u) :=
  (clearTest c x.predecessor.fst).and (clearTest c x.predecessor.snd)

theorem both {c l r : M} (a : clear c l ≠ Z) (b : clear c r ≠ Z) :
    SeqOK c (S (pairN l r)) := by
  rw [SeqOK,L,R,predS,fstPair,sndPair];exact ⟨a,b⟩
theorem put {c a l : M} (h : wfM c a ≠ Z) (t : clear c l ≠ Z) :
    clear c (consN a l) ≠ Z := (clearCons ..).mpr ⟨h,t⟩
theorem oneItem {c a : M} (h : wfM c a ≠ Z) : clear c (consN a Z) ≠ Z :=
  put h (clearEmpty _)
theorem rightOne {c a : M} (h : wfM c a ≠ Z) :
    SeqOK c (S (pairN Z (consN a Z))) := both (clearEmpty _) (oneItem h)
theorem formNeg {c a : M} (h : wfM c a ≠ Z) :
    wfM c (pairN (lit 3) a) ≠ Z := by rw [wfNeg];exact h

def WfPiece (t : Nat) := ∀ c d p q u : M, ContextOK c → dataN t d = d →
    infer c (nodeN (lit t) d p q) = S u →
    (3 ≤ t ∧ t < 24 → SeqOK (childCtx t c d) (infer (childCtx t c d) p)) →
    (Walk.Binary t → SeqOK c (infer c q)) → SeqOK c (S u)

theorem piece1 {t : Nat} (lo : 1 ≤ t) (hi : t ≤ 9) : WfPiece (M:=M) t := by
  intro c d p q u hc dat ok l r
  have e : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨a,rfl⟩ := (rule1 c d p q u).mp ok
    exact both (oneItem a) (oneItem a)
  · rw [← (rule2 c d p q u).mp ok]
    exact both (oneItem (by rw [wfBottom];exact Equations.nz _)) (clearEmpty c)
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨a,_,rfl⟩ := (rule3 c d p q u).mp ok
    exact both (put a x.1) x.2
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨a,_,rfl⟩ := (rule4 c d p q u).mp ok
    exact both x.1 (put a x.2)
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,k,_,_,rfl⟩ := (rule5 c d p q u).mp ok
    exact both (clearTail k x.1) x.2
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,k,_,_,rfl⟩ := (rule6 c d p q u).mp ok
    exact both x.1 (clearTail k x.2)
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,k,_,rfl⟩ := (rule7 c d p q u).mp ok
    exact both (clearExchange d k x.1) x.2
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,k,_,rfl⟩ := (rule8 c d p q u).mp ok
    exact both x.1 (clearExchange d k x.2)
  · have x : SeqOK c (infer c p) := l (by decide)
    have y := r (by decide)
    obtain ⟨_,_,_,a,b,_,_,_,_,rfl⟩ := (rule9 c d p q u).mp ok
    exact both (clearTail b y.1) (clearTail a x.2)
theorem piece10 {t : Nat} (lo : 10 ≤ t) (hi : t ≤ 19) : WfPiece (M:=M) t := by
  intro c d p q u hc dat ok l r
  have e : t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,a,rfl⟩ := (rule10 c d p q u).mp ok
    exact both (put (formNeg (clearHead a x.2)) x.1) (clearTail a x.2)
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,a,rfl⟩ := (rule11 c d p q u).mp ok
    exact both (clearTail a x.1) (put (formNeg (clearHead a x.1)) x.2)
  · have x : SeqOK c (infer c p) := l (by decide)
    have y := r (by decide)
    obtain ⟨_,_,a,b,_,_,rfl⟩ := (rule12 c d p q u).mp ok
    exact both (put (formImp (clearHead a x.2) (clearHead b y.1))
      (clearTail b y.1)) (clearTail a x.2)
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨_,a,b,rfl⟩ := (rule13 c d p q u).mp ok
    exact both (clearTail b x.1) (put (formImp (clearHead b x.1) (clearHead a x.2))
      (clearTail a x.2))
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨a,_,b,rfl⟩ := (rule14 c d p q u).mp ok
    exact both (put (formAnd (clearHead b x.1) a) (clearTail b x.1)) x.2
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨a,_,b,rfl⟩ := (rule15 c d p q u).mp ok
    exact both (put (formAnd a (clearHead b x.1)) (clearTail b x.1)) x.2
  · have x : SeqOK c (infer c p) := l (by decide)
    have y := r (by decide)
    obtain ⟨_,_,a,b,_,_,rfl⟩ := (rule16 c d p q u).mp ok
    exact both x.1 (put (formAnd (clearHead a x.2) (clearHead b y.2)) (clearTail a x.2))
  · have x : SeqOK c (infer c p) := l (by decide)
    have y := r (by decide)
    obtain ⟨_,_,a,b,_,_,rfl⟩ := (rule17 c d p q u).mp ok
    exact both (put (formOr (clearHead a x.1) (clearHead b y.1)) (clearTail a x.1)) x.2
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨a,_,b,rfl⟩ := (rule18 c d p q u).mp ok
    exact both x.1 (put (formOr (clearHead b x.2) a) (clearTail b x.2))
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨a,_,b,rfl⟩ := (rule19 c d p q u).mp ok
    exact both x.1 (put (formOr a (clearHead b x.2)) (clearTail b x.2))
theorem piece20 {t : Nat} (lo : 20 ≤ t) (hi : t ≤ 29) : WfPiece (M:=M) t := by
  intro c d p q u hc dat ok l r
  have e : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨⟨⟨g,a⟩,_⟩,_,b,_,rfl⟩ := (rule20 c d p q u).mp ok
    exact both (put (formAll g a) (clearTail b x.1)) x.2
  · obtain ⟨⟨⟨g,a⟩,l',r'⟩,_,rfl⟩ := (rule21 c d p q u).mp ok
    exact both l' (put (formAll g a) r')
  · have x : SeqOK c (infer c p) := l (by decide)
    obtain ⟨⟨⟨g,a⟩,_⟩,_,b,_,rfl⟩ := (rule22 c d p q u).mp ok
    exact both x.1 (put (formEx g a) (clearTail b x.2))
  · obtain ⟨⟨⟨g,a⟩,l',r'⟩,_,rfl⟩ := (rule23 c d p q u).mp ok
    exact both (put (formEx g a) l') r'
  · obtain ⟨⟨g,a⟩,rfl⟩ := (rule24 c d p q u).mp ok
    exact rightOne (formComprehension hc g a)
  · obtain ⟨g,rfl⟩ := (rule25 c d p q u).mp ok
    exact rightOne (formExtension hc g)
  · obtain ⟨⟨g,a⟩,rfl⟩ := (rule26 c d p q u).mp ok
    exact rightOne (formInduction hc g a)
  · obtain ⟨⟨g,a⟩,rfl⟩ := (rule27 c d p q u).mp ok
    exact rightOne (formEq g a a)
  · obtain ⟨⟨⟨⟨g,a⟩,b⟩,w⟩,rfl⟩ := (rule28 c d p q u).mp ok
    exact both (put (formEq g a b) (oneItem (instantiate hc a w)))
      (oneItem (instantiate hc b w))
  · obtain ⟨g,rfl⟩ := (rule29 c d p q u).mp ok
    exact rightOne (choiceWf hc g dat)

theorem provePiece {t : Nat} (lo : 1 ≤ t) (hi : t ≤ 29) : WfPiece (M:=M) t := by
  by_cases a : t ≤ 9
  · exact piece1 lo a
  by_cases b : t ≤ 19
  · exact piece10 (by omega) b
  exact piece20 (by omega) hi

theorem childOK {c : M} (h : ContextOK c) (t : Nat) (d : M) :
    ContextOK (childCtx t c d) := by
  unfold childCtx;split
  · exact ctxOK h _
  · exact h

theorem goodWf {c p : M} (hc : ContextOK c) (h : Good c p) :
    clear c (L (infer c p)) ≠ Z ∧ clear c (R (infer c p)) ≠ Z := by
  refine byProof (fun c p _ : M => ContextOK c → SeqOK c (infer c p))
    ((contextTest Num.arg.snd.fst).imp
      (seqTest Num.arg.snd.fst (inferTerm Num.arg.snd.fst Num.arg.fst)))
    (fun _ _ e => e) (fun _ _ e => e) Num.arg.snd.snd Num.arg.snd.snd ?_ c p Z h hc
  intro t a d x y _ lo hi ok l r m
  have e := (pos ok.2).symm
  rw [e]
  exact provePiece lo hi a d x y _ m ((shape lo hi d x y).mp ok.1).1 e
    (fun i => l i (childOK m _ _)) (fun i => r i m)

#print axioms goodWf
end Aperture.PRA.Finite.Checker
