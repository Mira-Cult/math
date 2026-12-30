import OriginalSeedRecoder.Transport.ReviewFocus

/-! A de Bruijn depth update really increments just one coordinate.
    It preserves the context width, including at nonstandard grades.
    The proof is a primitive-recursive failing-child selection. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Rows (slot width slotZ slotS slotNil widthCons widthNil)

def bump (i l : M) := updateM (S (S (slot i l))) i (updateM Z i l)
theorem bumpZ (x l : M) : bump Z (consN x l) = consN (S x) l := by
  rw [bump,slotZ,updateZ,base,condS,predS,updateZ,base,condZ,tailCons]
theorem bumpS (i x l : M) : bump (S i) (consN x l) = consN x (bump i l) := by
  rw [bump,slotS,updateS,updateS];rfl

section Terms
variable {a b c : M → M}
def widthT (l : Num a) : Num fun u => width (a u) := Num.unary Rows.widthCode l
def slotT (i : Num a) (l : Num b) : Num fun u => slot (a u) (b u) := by
  refine ⟨entry l.code i.code,?_⟩
  intro u;rw [at1,Exec.getAtE]
  change Exec.getAt (at1 l.code u) (at1 i.code u) = _
  rw [l.eval,i.eval];rfl
def updateT (m : Num a) (i : Num b) (l : Num c) : Num fun u => updateM (a u) (b u) (c u) := by
  refine ⟨update m.code i.code l.code,?_⟩
  intro u;rw [at1,updateE]
  change updateM (at1 m.code u) (at1 i.code u) (at1 l.code u) = _
  rw [m.eval,i.eval,l.eval]
def bumpT (i : Num a) (l : Num b) : Num fun u => bump (a u) (b u) :=
  updateT (slotT i l).succ.succ i (updateT Num.zero i l)
end Terms

def Record (i j l : M) := i <ₚ width l →
  width (bump i l) = width l ∧
  (i = j → slot j (bump i l) = S (slot j l)) ∧
  (i ≠ j → slot j (bump i l) = slot j l)

def recTest : Test (M:=M) fun u => Record (F (G u)) (G (G u)) (F u) :=
  let i := Num.arg.snd.fst
  let j := Num.arg.snd.snd
  let l := Num.arg.fst
  let b := bumpT i l
  Test.imp (Test.lt i (widthT l)) (Test.and (Test.eq (widthT b) (widthT l))
    (Test.and (Test.imp (Test.eq i j) (Test.eq (slotT j b) (slotT j l).succ))
      (Test.imp (Test.ne i j) (Test.eq (slotT j b) (slotT j l)))))

theorem peel (i : M) : i = Z ∨ ∃ j, i = S j := by
  by_cases h : i = Z
  · exact .inl h
  · exact .inr ⟨P i,(pos h).symm⟩

theorem recStep (x l i j : M) (ih : Record (P i) (P j) l) : Record i j (consN x l) := by
  unfold Record at *
  rw [widthCons]
  intro k
  rcases peel i with rfl|⟨i,rfl⟩
  · rw [bumpZ,widthCons]
    refine ⟨rfl,?_,?_⟩
    · intro h;rw [←h,slotZ,slotZ]
    · intro h
      rcases peel j with rfl|⟨j,rfl⟩
      · exact (h rfl).elim
      · rw [slotS,slotS]
  · rw [predS] at ih
    obtain ⟨w,a,b⟩ := ih (lePred k)
    rw [bumpS,widthCons,w]
    refine ⟨rfl,?_,?_⟩
    · intro h;rw [←h,slotS,slotS]
      rw [←h,predS] at a;exact a rfl
    · intro h
      rcases peel j with rfl|⟨j,rfl⟩
      · rw [slotZ,slotZ]
      · rw [slotS,slotS]
        rw [predS] at b;exact b (fun t => h (congrArg S t))

theorem recAll (i j l : M) : Record i j l := by
  have t := byLists (fun l e : M => Record (F e) (G e) l)
    recTest (fun _ e => pairN (P (F e)) (P (G e)))
    (Num.arg.snd.fst.predecessor.pairCode Num.arg.snd.snd.predecessor)
    (by intro e;unfold Record;rw [widthNil];intro h;exact (noSuccZ _ h).elim)
    (by intro x l e h;rw [fstPair,sndPair] at h;exact recStep x l _ _ h) l (pairN i j)
  rw [fstPair,sndPair] at t
  exact t

def ContextOK (c : M) := width (G c) = F c
theorem ctxPush (c s : M) (h : s <ₚ F c) : pushM c s = pairN (F c) (bump s (G c)) := by
  rw [pushM,Exec.small h];rfl
theorem ctxWidth (c s : M) : F (pushM c s) = F c := by rw [pushM,fstPair]
theorem ctxOK {c : M} (h : ContextOK c) (s : M) : ContextOK (pushM c s) := by
  unfold ContextOK at *
  rw [ctxWidth]
  rcases Exec.leOrLt (F c) s with k|k
  · rw [pushM,sndPair,Exec.large k,h]
  · rw [ctxPush c s k,sndPair,(recAll s s _ (by rw [h];exact k)).1,h]
theorem depthHit {c s : M} (h : ContextOK c) (k : s <ₚ F c) :
    depth (pushM c s) s = S (depth c s) := by
  rw [depth,depth,ctxPush c s k,sndPair]
  exact (recAll s s (G c) (by rw [h];exact k)).2.1 rfl
theorem depthMiss {c s j : M} (h : ContextOK c) (e : s ≠ j) :
    depth (pushM c s) j = depth c j := by
  rw [depth,depth,pushM,sndPair]
  rcases Exec.leOrLt (F c) s with k|k
  · rw [Exec.large k]
  · rw [Exec.small k]
    exact (recAll s j (G c) (by rw [h];exact k)).2.2 e

#print axioms recAll
#print axioms ctxOK
#print axioms depthHit
#print axioms depthMiss

def zeroes (k : M) := PRA.run Q.zeros k Z

theorem zeroesZ : zeroes (Z:M) = Z := runZ _ _
theorem zeroesS (k : M) : zeroes (S k) = consN Z (zeroes k) := by
  unfold zeroes;rw [runS,at1,Q.zeros,consCodeN,argN,constE];rfl

theorem widthZeroes (k : M) : width (zeroes k) = k := by
  refine Model.induction (fun i => width (zeroes i) = i) (by unfold width zeroes;pra_matrix) ?_ ?_ k
  · rw [zeroesZ,widthNil]
  · intro i h;rw [zeroesS,widthCons,h]

theorem dropZeroes (k i : M) : Rows.drop i (zeroes k) = zeroes (k ⊖ₚ i) := by
  refine Model.induction (fun n => Rows.drop n (zeroes k) = zeroes (k ⊖ₚ n))
    (by unfold Rows.drop zeroes;pra_matrix) ?_ ?_ i
  · rw [Rows.dropZ,subZ]
  · intro n h;rw [Rows.dropS,h,subS]
    rcases peel (k ⊖ₚ n) with a|⟨j,a⟩
    · rw [a,predZ,zeroesZ,tail,predZ,sndZ]
    · rw [a,predS,zeroesS,tailCons]

theorem initOK (k : M) : ContextOK (initEnv k) := by
  rw [ContextOK,initEnv,fstPair,sndPair]
  exact widthZeroes _
theorem initWidth (k : M) : F (initEnv k) = k := fstPair ..
theorem initDepth (k i : M) : depth (initEnv k) i = Z := by
  rw [depth,initEnv,sndPair]
  change head (Rows.drop i (zeroes k)) = Z
  rw [dropZeroes]
  rcases peel (k ⊖ₚ i) with a|⟨j,a⟩
  · rw [a,zeroesZ,head,predZ,fstZ]
  · rw [a,zeroesS,headCons]

#print axioms initOK
#print axioms initDepth
end Aperture.PRA.Finite.Checker
