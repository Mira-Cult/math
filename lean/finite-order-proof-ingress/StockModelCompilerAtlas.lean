import StockModelCompilerArm
import StockModelScopeChild

/-! Actual rooted atlas for the historical Plan compiler. A request key is
extracted from a real first/second static turn; it is not an opaque selector
on a host derivation. In binary clauses the real subsequent address does not
depend on the value of the first reply, although its saved binder does. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerAtlas
open Bridge Code
open StockSponsor.Static (Branch)
open StockSponsor.Static.Rules
open StockModelOriginalCompiler (network)
open StockModelOriginalCutSelect (cutTable actual_table)
open StockModelStaticDispatch (label chosen_entry chosen_call chosen_return)
open StockModelCompilerOne (rawEntry)
open StockModelCompilerTwo (keepR)
open StockModelStaticJoin (leftPC)
open StockModelCompilerZero (terminalTag)
open StockModelReverseHeap (child child_later_address)
open StockModelScopeHalves (child0 child1)
open StockIndexedSourcePRHeap (halves)
open StockModelInferTableAt (rows result result_at earlier)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedUnifiedPRTableAt (appendAt)
open StockActualTable (prior_model)
variable {M : Type} [Ops M] [Model M]

def peek : PR 1 := one network.turn (pair (one network.entry (.proj 0)) .zero)
def again : PR 1 := one network.turn (pair (one Code.second (one peek (.proj 0))) .zero)

def askAt : PR 2 :=
  let w := PR.proj 0
  let arm := PR.proj 1
  let a := one peek w
  chooseZero arm (one first a)
    (eqIf arm (inc .zero) (chooseZero (one first a) .zero (one first (one again w))) .zero)

theorem peek_val (w : M) : at1 peek w = at1 network.turn (pairN (at1 network.entry w) Z) := by
  unfold at1 peek
  rw [oneE,pairE,oneE,Equations.proj,Equations.zero]; rfl

theorem again_val (w : M) : at1 again w = at1 network.turn (pairN (G (at1 peek w)) Z) := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval again v = _
  unfold again
  simp only [oneE,pairE,Equations.proj,v0,Equations.zero,gE]

theorem ask0 (w : M) : at2 askAt w Z = F (at1 peek w) := by
  let v := push w (push (Z : M) Fin.elim0)
  have v0 : v 0 = w := rfl
  have v1 : v 1 = Z := rfl
  change eval askAt v = _
  unfold askAt
  rw [chooseE,Equations.proj,v1,condZ,oneE,oneE,Equations.proj,v0,fE]

theorem ask1 (w : M) : at2 askAt w O =
    cond (F (at1 peek w)) Z (F (at1 again w)) := by
  let v := push w (push (O : M) Fin.elim0)
  have v0 : v 0 = w := rfl
  have v1 : v 1 = O := rfl
  change eval askAt v = _
  unfold askAt
  rw [chooseE,Equations.proj,v1,show (O : M) = S Z from rfl,condS,
    eqIfSame _ _ _ _ _ (by rw [Equations.proj,v1,incE,Equations.zero]; rfl),
    chooseE,oneE,oneE,oneE,oneE,Equations.proj,Equations.zero,v0,fE,fE]

theorem choose (w : M) (j : Nat) (b : Branch) (tag : at1 StockSponsor.Static.Rules.opcode w = lit j)
    (row : cutTable[j]? = some b) :
    at1 network.entry w = label j (at1 b.entry w) := by
  change at1 StockSponsor.Static.Rules.table.entry w = _
  rw [actual_table]
  exact chosen_entry cutTable j _ b w tag row

theorem arityZero (w : M) (j : Nat) (h : terminalTag j)
    (tag : at1 StockSponsor.Static.Rules.opcode w = lit j) :
    at2 askAt w Z = Z ∧ at2 askAt w O = Z := by
  obtain ⟨b,row,turn⟩ := StockModelCompilerZero.actual_row j h
  have q : at1 peek w = pairN Z (at1 b.entry w) := by
    rw [peek_val,choose _ _ _ tag row]
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    apply chosen_return cutTable j _ b _ _ _ row
    rw [turn]
    exact StockModelCutSecondCall.pure_return _ _
  rw [ask0,ask1,q,fstPair,condZ]
  exact ⟨rfl,rfl⟩

theorem arityOne (w : M) (j : Nat) (b : Branch) (tag : at1 StockSponsor.Static.Rules.opcode w = lit j)
    (row : cutTable[j]? = some b) (k z : PR 1)
    (left : b.entry = rawEntry k) (turn : b.turn = StockModelCompilerOne.rawTurn k z) :
    at2 askAt w Z = S (at1 k w) ∧ at2 askAt w O = Z := by
  let pc := leftPC w (leftPC w Z)
  have q : at1 peek w = pairN (S (at1 k w)) (label j pc) := by
    rw [peek_val,choose _ _ _ tag row]
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    apply chosen_call cutTable j _ b _ _ _ _ row
    rw [left,turn]
    exact StockModelCompilerOne.call _ _ _
  have r : F (at1 again w) = Z := by
    rw [again_val,q,sndPair]
    change F (at1 StockSponsor.Static.Rules.table.turn _) = _
    rw [actual_table]
    have end' := StockModelCompilerOne.finish k z w Z
    rw [← turn] at end'
    rw [chosen_return cutTable j _ b _ _ _ row end',fstPair]
  rw [ask0,ask1,q,fstPair,condS,r]
  exact ⟨rfl,rfl⟩

theorem arityTwo (w : M) (j : Nat) (b : Branch) (tag : at1 StockSponsor.Static.Rules.opcode w = lit j)
    (row : cutTable[j]? = some b) (l r z : PR 1)
    (left : b.entry = rawEntry l) (turn : b.turn = StockModelCompilerTwo.rawTurn l r z) :
    at2 askAt w Z = S (at1 l w) ∧ at2 askAt w O = S (at1 r w) := by
  let pc := leftPC w (leftPC w Z)
  have q : at1 peek w = pairN (S (at1 l w)) (label j pc) := by
    rw [peek_val,choose _ _ _ tag row]
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    apply chosen_call cutTable j _ b _ _ _ _ row
    rw [left,turn]
    exact StockModelCompilerTwo.first _ _ _ _
  have rr : F (at1 again w) = S (at1 r w) := by
    rw [again_val,q,sndPair]
    change F (at1 StockSponsor.Static.Rules.table.turn _) = _
    rw [actual_table]
    have e := StockModelCompilerTwo.second l r z w Z
    rw [← turn] at e
    rw [chosen_call cutTable j _ b _ _ _ _ row e,fstPair]
  rw [ask0,ask1,q,fstPair,condS,rr]
  exact ⟨rfl,rfl⟩

def scopeStep : PR 3 :=
  let j := PR.proj 0
  let tb := PR.proj 1
  let rt := PR.proj 2
  let d := one halves j
  let p := priorPR j (one first d) tb
  chooseZero j .zero (eqIf j (inc .zero) (inc rt)
    (chooseZero p .zero (two askAt (one pred p) (one Code.second d))))

def atlasPR : PR 2 := appendAt scopeStep

theorem at_zero (c : M) : at2 atlasPR Z c = Z := by
  change result scopeStep c Z = _
  rw [result_at]
  let v := push (Z : M) (push (rows scopeStep c Z) (push c Fin.elim0))
  have v0 : v 0 = Z := rfl
  change eval scopeStep v = _
  rw [scopeStep,chooseE,Equations.proj,v0,condZ,Equations.zero]

theorem root (c : M) : at2 atlasPR O c = S c := by
  change result scopeStep c O = _
  rw [result_at]
  let v := push (O : M) (push (rows scopeStep c O) (push c Fin.elim0))
  have v0 : v 0 = O := rfl
  have v2 : v 2 = c := rfl
  change eval scopeStep v = _
  unfold scopeStep
  rw [chooseE,Equations.proj,v0,show (O : M) = S Z from rfl,condS,
    eqIfSame _ _ _ _ _ (by rw [Equations.proj,v0,incE,Equations.zero]; rfl),incE,Equations.proj,v2]

theorem at_child (c j a : M) (yes : a = Z ∨ a = O) (live : j ≠ Z) :
    at2 atlasPR (child j a) c =
      cond (at2 atlasPR j c) Z (at2 askAt (P (at2 atlasPR j c)) a) := by
  let i := child j a
  have half : at1 halves i = pairN j a := by
    rcases yes with e|e
    · subst a; exact child0 j
    · subst a; exact child1 j
  have lower : S j ≤ₚ i := child_later_address j a live
  have nonzero : i ≠ Z := fun e => noSuccZ j (e ▸ lower)
  have gt1 : O <ₚ i := by
    have first : (O : M) ≤ₚ j := by
      rw [← pos live]; exact leSucc (leZ _)
    exact leTrans (leSucc first) lower
  change result scopeStep c i = _
  rw [result_at]
  let v := push i (push (rows scopeStep c i) (push c Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = rows scopeStep c i := rfl
  let j' := one first (one halves (.proj 0 : PR 3))
  let a' := one Code.second (one halves (.proj 0 : PR 3))
  have jj : eval j' v = j := by unfold j'; rw [oneE,oneE,Equations.proj,v0,half,fE,fstPair]
  have aa : eval a' v = a := by unfold a'; rw [oneE,oneE,Equations.proj,v0,half,gE,sndPair]
  let p := priorPR (.proj 0) j' (.proj 1)
  have pp : eval p v = at2 atlasPR j c := by
    unfold p
    rw [prior_model,Equations.proj,Equations.proj,v0,v1,jj]
    exact earlier scopeStep c i j lower
  change eval scopeStep v = _
  unfold scopeStep
  rw [chooseE,condNZ (show eval (.proj 0) v ≠ Z from by rw [Equations.proj,v0]; exact nonzero),
    eqIfDiff _ _ _ _ _ (by rw [Equations.proj,v0,incE,Equations.zero]; exact (ltNe gt1).symm)]
  change eval (chooseZero p .zero (two askAt (one pred p) a')) v = _
  rw [chooseE,Equations.zero,pp,twoE,oneE,predE,pp,aa]

#print axioms arityZero
#print axioms arityOne
#print axioms arityTwo
#print axioms at_child
end Aperture.PRA.StockModelCompilerAtlas
