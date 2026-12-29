import SourceProofTransport.Source.StockChosenCompPack
import SourceProofTransport.Lazy.StockLazyUnifiedFiniteReady

set_option warningAsError true

namespace StockChosenCompPack
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full
open StockTheoryLeafEnvelope (Request Root Sealed nominal)
open StockCompSourceEntrance
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockLazyUnifiedFront
open StockLazyUnifiedFront.ScopeCredit

theorem exposeNotF {k : Nat} {F : Frame} {A : E} {body : CutTree} (code : Full.ITree k F)
    (exact : code.erase = .notF A body) :
    ∃ (z l : Role) (read : Read F z (neg (.neg A))) (P : Full.ITree k (⟨l,pos A⟩::F)),
      code = .notF A l read P ∧ P.erase = body := by
  cases code <;> simp only [Full.ITree.erase,reduceCtorEq,CutTree.notF.injEq] at exact
  case notF a l read P =>
    obtain ⟨rfl,h⟩ := exact
    exact ⟨_,_,read,P,rfl,h⟩

theorem exposeAllT {k : Nat} {F : Frame} {s : Nat} {A t : E} {body : CutTree} (code : Full.ITree k F)
    (exact : code.erase = .allT s A t body) :
    ∃ (z l : Role) (read : Read F z (pos (E.all s A))) (wf : t.kind k [] = some (.obj s))
      (P : Full.ITree k (⟨l,pos (E.plug t 0 A)⟩::F)),
      code = .allT s A t l read wf P ∧ P.erase = body := by
  cases code <;> simp only [Full.ITree.erase,reduceCtorEq,CutTree.allT.injEq] at exact
  case allT =>
    obtain ⟨rfl,rfl,rfl,h⟩ := exact
    exact ⟨_,_,by assumption,by assumption,_,rfl,h⟩

theorem exposeNotT {k : Nat} {F : Frame} {A : E} {body : CutTree} (code : Full.ITree k F)
    (exact : code.erase = .notT A body) :
    ∃ (z l : Role) (read : Read F z (pos (.neg A))) (P : Full.ITree k (⟨l,neg A⟩::F)),
      code = .notT A l read P ∧ P.erase = body := by
  cases code <;> simp only [Full.ITree.erase,reduceCtorEq,CutTree.notT.injEq] at exact
  case notT a l read P =>
    obtain ⟨rfl,h⟩ := exact
    exact ⟨_,_,read,P,rfl,h⟩

theorem exposeAndF {k : Nat} {F : Frame} {A B : E} {left right : CutTree} (code : Full.ITree k F)
    (exact : code.erase = .andF A B left right) :
    ∃ (z l r : Role) (read : Read F z (neg (.conj A B)))
      (L : Full.ITree k (⟨l,neg A⟩::F)) (T : Full.ITree k (⟨r,neg B⟩::F)),
      code = .andF A B l r read L T ∧ L.erase = left ∧ T.erase = right := by
  cases code <;> simp only [Full.ITree.erase,reduceCtorEq,CutTree.andF.injEq] at exact
  case andF a b l r read L T =>
    obtain ⟨rfl,rfl,h,j⟩ := exact
    exact ⟨_,_,_,read,L,T,rfl,h,j⟩

/-- All four literal constructors are recognized in exactly the owned
ITree. The original witness is the literal canonical w, with its
checked type at the actual ordered AllT. No reselection of proof. -/
theorem exactInstalledPack {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    (j : SortTy) (a : Fm) (rule : p.leaf.seal.request.rule = .comp j a)
    (b : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original) :
    ∃ good, b.machine.typed.erase =
      StockLogicalBase.embed (StockCompLiteralJoin.pack p.leaf.seal.request j a good) := by
  obtain ⟨good,_,exact⟩ := selected p.leaf.seal j a rule
  have same := Option.some.inj (b.selected.symm.trans exact)
  exact ⟨good,b.machine.original.trans (congrArg StockTheoryLeafEnvelope.Reply.proof same)⟩

/-- Expose actual typed NotF then AllT at the canonical selected
object. The old proof tree retains its actual ordered left/right
children as precise constructor witnesses. -/
theorem packHead {k : Nat} {F : Frame} (r : Request) (j : SortTy) (a : Fm)
    (good : Tree) (P : Full.ITree k F)
    (exact : P.erase = StockLogicalBase.embed (StockCompLiteralJoin.pack r j a good)) :
    let W := E.plug (w r j a) 0 (sh r j a)
    let U := E.all (j.level+1) (.neg (sh r j a))
    ∃ (look z : Role) (port : Read F look (neg (.neg U)))
      (q : Full.ITree k (⟨z,pos U⟩::F)),
      P = .notF U z port q ∧
      ∃ (pick l : Role) (read : Read (⟨z,pos U⟩::F) pick (pos U))
        (ht : (w r j a).kind k [] = some (.obj (j.level+1)))
        (tail : Full.ITree k (⟨l,pos (.neg W)⟩::⟨z,pos U⟩::F)),
        q = .allT (j.level+1) (.neg (sh r j a)) (w r j a) l read ht tail ∧
        tail.erase = StockLogicalBase.embed (.notT W (.andF (gd r j a) (spec r j a) good
          (StockCanonicalSpec.buildCanonicalSpec j.level (g j) (matrix r j a) (roof r j a)))) := by
  let W := E.plug (w r j a) 0 (sh r j a)
  let U := E.all (j.level+1) (.neg (sh r j a))
  let packTail := StockLogicalBase.embed (Tree.notT W (.andF (gd r j a) (spec r j a) good
    (StockCanonicalSpec.buildCanonicalSpec j.level (g j) (matrix r j a) (roof r j a))))
  have h : P.erase = .notF U (.allT (j.level+1) (.neg (sh r j a)) (w r j a) packTail) := exact
  obtain ⟨look,z,port,q,root,inner⟩ := exposeNotF P h
  obtain ⟨pick,l,read,ht,tail,call,after⟩ := exposeAllT q inner
  exact ⟨look,z,port,q,root,pick,l,read,ht,tail,call,after⟩

theorem chooseAtHead {F : Frame} (r : Role) (s : Signed) (h : s ∈ bracket (⟨r,s⟩::F)) :
    Full.Lift.chooseRead (⟨r,s⟩::F) s h = ⟨r,⟨0,rfl⟩⟩ := by
  have found : Full.Lift.firstRead s (⟨r,s⟩::F) = some ⟨r,⟨0,rfl⟩⟩ := by
    simp [Full.Lift.firstRead]
  unfold Full.Lift.chooseRead
  split
  · rename_i eq
    rw [found] at eq
    exact (Option.some.inj eq).symm
  · rename_i eq
    rw [found] at eq
    cases eq

/-- On this original singleton Comp leaf there are no other negative
rows. The unprotected positional annotator can only select the exact
signed original right0 role, never some print-equal older guard. -/
theorem compRootPort {R : Root} {path : Site} (s : Sealed R path) (j : SortTy) (a : Fm)
    (rule : s.request.rule = .comp j a) {F : Frame} (exactRoof : bracket F = s.request.target)
    {role : Role} (read : Read F role (neg (E.ex (j.level+1) (sh s.request j a)))) :
    ∃ p, s.request.ports.getLast? = some p ∧ p.coordinate = .right 0 ∧ read.slot = p.index := by
  have owned := original s j a rule
  obtain ⟨N,q,_,_,exact⟩ := StockTheorySourceView.ownView s
  have shape : q = ⟨[],[compFormula j a]⟩ := exact.originalSequent.symm.trans owned.original
  have roof : s.request.target = StockNominalShells.guardsAt (nominal s.request.scope) s.request.context ++
      [neg (E.ex (j.level+1) (sh s.request j a))] := by
    rw [exact.roof,shape]
    simp [StockNominalShells.bracket,(shaped owned).1]
  obtain ⟨p,top,_,port,_,atPort⟩ := StockCompSourceEntrance.selected owned
  let gs := StockNominalShells.guardsAt (nominal s.request.scope) s.request.context
  let sign := neg (E.ex (j.level+1) (sh s.request j a))
  have atRead : s.request.target[read.slot]? = some sign := by
    rw [← exactRoof]
    change (F.map Row.sign)[read.slot]? = some sign
    rw [List.getElem?_map,read.hit]
    rfl
  have unique : ∀ i, s.request.target[i]? = some sign → i = gs.length := by
    intro i belongs
    rw [roof] at belongs
    change (gs ++ [sign])[i]? = some sign at belongs
    by_cases h : i < gs.length
    · rw [List.getElem?_append_left h] at belongs
      have present : sign ∈ gs := List.mem_of_getElem? belongs
      unfold gs StockNominalShells.guardsAt at present
      obtain ⟨lev,_,within⟩ := List.mem_flatMap.mp present
      obtain ⟨slot,_,invalid⟩ := List.mem_map.mp within
      simp [sign] at invalid
    · rw [List.getElem?_append_right (Nat.le_of_not_gt h)] at belongs
      have within := (List.getElem?_eq_some_iff.mp belongs).choose
      have z : i - gs.length < 1 := within
      omega
  exact ⟨p,top,port,(unique _ atRead).trans (unique _ (of_decide_eq_true atPort)).symm⟩

theorem actual_annotation {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    (b : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original)
    (actual : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
      p.original p.leaf.exactRoof = some b) :
    b.machine.typed = (Full.Lift.annotateTree p.leaf.seal.request.context.length p.original [] b.reply.proof
      (by rw [p.leaf.exactRoof]; exact (Bool.and_eq_true_iff.mp b.checked).2)).val := by
  unfold StockPreparedReady.prepareStart at actual
  split at actual
  · contradiction
  · split at actual
    · cases Option.some.inj actual
      rfl
    · contradiction

theorem annotateNotF_exact {k : Nat} {F : Frame} {A : E} {t : CutTree}
    (path : List Nat) (old : neg (.neg A) ∈ bracket F)
    (child : t.check k (pos A::bracket F) = true)
    (seen : (CutTree.notF A t).check k (bracket F) = true) :
    (Full.Lift.annotateTree k F path (.notF A t) seen).val =
      .notF A (Full.Lift.localRole path 0) (Full.Lift.chooseRead F (neg (.neg A)) old).2
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 0,pos A⟩::F) (path++[0]) t child).val := rfl

theorem annotateAllT_head {k : Nat} {F : Frame} {r : Role} {s : Nat} {A t : E} {tail : CutTree}
    (path : List Nat) (wf : t.kind k [] = some (.obj s))
    (child : tail.check k (pos (E.plug t 0 A)::pos (E.all s A)::bracket F) = true)
    (seen : (CutTree.allT s A t tail).check k (bracket (⟨r,pos (E.all s A)⟩::F)) = true) :
    (Full.Lift.annotateTree k (⟨r,pos (E.all s A)⟩::F) path (.allT s A t tail) seen).val =
      .allT s A t (Full.Lift.localRole path 0) ⟨0,rfl⟩ wf
        (Full.Lift.annotateTree k
          (⟨Full.Lift.localRole path 0,pos (E.plug t 0 A)⟩::⟨r,pos (E.all s A)⟩::F)
          (path++[0]) tail child).val := by
  have raw : (Full.Lift.annotateTree k (⟨r,pos (E.all s A)⟩::F) path (.allT s A t tail) seen).val =
      .allT s A t (Full.Lift.localRole path 0)
        (Full.Lift.chooseRead (⟨r,pos (E.all s A)⟩::F) (pos (E.all s A)) (by simp [bracket])).2 wf
        (Full.Lift.annotateTree k
          (⟨Full.Lift.localRole path 0,pos (E.plug t 0 A)⟩::⟨r,pos (E.all s A)⟩::F)
          (path++[0]) tail child).val := rfl
  rw [raw]
  exact congrArg (fun (sel : Σ z, Read (⟨r,pos (E.all s A)⟩::F) z (pos (E.all s A))) =>
    Full.ITree.allT s A t (Full.Lift.localRole path 0) sel.2 wf _) (chooseAtHead r (pos (E.all s A)) (.head _))

theorem annotateNotT_head {k : Nat} {F : Frame} {r : Role} {A : E} {tail : CutTree}
    (path : List Nat) (child : tail.check k (neg A::pos (.neg A)::bracket F) = true)
    (seen : (CutTree.notT A tail).check k (bracket (⟨r,pos (.neg A)⟩::F)) = true) :
    (Full.Lift.annotateTree k (⟨r,pos (.neg A)⟩::F) path (.notT A tail) seen).val =
      .notT A (Full.Lift.localRole path 0) ⟨0,rfl⟩
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 0,neg A⟩::⟨r,pos (.neg A)⟩::F)
          (path++[0]) tail child).val := by
  have raw : (Full.Lift.annotateTree k (⟨r,pos (.neg A)⟩::F) path (.notT A tail) seen).val =
      .notT A (Full.Lift.localRole path 0)
        (Full.Lift.chooseRead (⟨r,pos (.neg A)⟩::F) (pos (.neg A)) (by simp [bracket])).2
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 0,neg A⟩::⟨r,pos (.neg A)⟩::F)
          (path++[0]) tail child).val := rfl
  rw [raw]
  exact congrArg (fun (sel : Σ z, Read (⟨r,pos (.neg A)⟩::F) z (pos (.neg A))) =>
    Full.ITree.notT A (Full.Lift.localRole path 0) sel.2 _) (chooseAtHead r (pos (.neg A)) (.head _))

theorem annotateAndF_head {k : Nat} {F : Frame} {r : Role} {A B : E} {left right : CutTree}
    (path : List Nat)
    (l : left.check k (neg A::neg (.conj A B)::bracket F) = true)
    (t : right.check k (neg B::neg (.conj A B)::bracket F) = true)
    (seen : (CutTree.andF A B left right).check k (bracket (⟨r,neg (.conj A B)⟩::F)) = true) :
    (Full.Lift.annotateTree k (⟨r,neg (.conj A B)⟩::F) path (.andF A B left right) seen).val =
      .andF A B (Full.Lift.localRole path 0) (Full.Lift.localRole path 1) ⟨0,rfl⟩
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 0,neg A⟩::⟨r,neg (.conj A B)⟩::F)
          (path++[0]) left l).val
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 1,neg B⟩::⟨r,neg (.conj A B)⟩::F)
          (path++[1]) right t).val := by
  have raw : (Full.Lift.annotateTree k (⟨r,neg (.conj A B)⟩::F) path (.andF A B left right) seen).val =
      .andF A B (Full.Lift.localRole path 0) (Full.Lift.localRole path 1)
        (Full.Lift.chooseRead (⟨r,neg (.conj A B)⟩::F) (neg (.conj A B)) (by simp [bracket])).2
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 0,neg A⟩::⟨r,neg (.conj A B)⟩::F)
          (path++[0]) left l).val
        (Full.Lift.annotateTree k (⟨Full.Lift.localRole path 1,neg B⟩::⟨r,neg (.conj A B)⟩::F)
          (path++[1]) right t).val := rfl
  rw [raw]
  exact congrArg (fun (sel : Σ z, Read (⟨r,neg (.conj A B)⟩::F) z (neg (.conj A B))) =>
    Full.ITree.andF A B (Full.Lift.localRole path 0) (Full.Lift.localRole path 1) sel.2 _ _)
    (chooseAtHead r (neg (.conj A B)) (.head _))

#print axioms annotateNotF_exact
#print axioms annotateAllT_head
#print axioms annotateNotT_head
#print axioms annotateAndF_head
#print axioms compRootPort
#print axioms actual_annotation
#print axioms exactInstalledPack
#print axioms packHead
end StockChosenCompPack

