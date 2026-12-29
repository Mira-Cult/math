import SourceProofTransport.Source.StockSetMatrixCov
import SourceProofTransport.Source.StockHigherCovNatTermBase
import SourceProofTransport.Source.StockKnownNatReflTotal
import SourceProofTransport.Source.StockNatCovNumFrame

/-! Exact arbitrary authored arithmetic term support in a moved set frame.
Its Nat names are stationary, but the original Number rows are positional. -/
namespace StockHigherSetNumberFrame
open Z3Source RichGentzen RichGentzen.Signed StockSetMatrixCov
open StockSealedRelationTermSelf StockKnownNumberTotal StockPreparedNatPair

structure NatFrame (k : Nat) (c : Ctx) (C : Br) (H : Frame) : Prop where
  width : ∀ i, i < c.depth .nat → ∃ p, H.numbers[i]? = some p ∧
    p.tag = H.namesL .nat i ∧ p.tag = H.namesR .nat i ∧
    C[C.length-p.tailDistance]? = some (pos (.number p.tag)) ∧
    OK k [] p.tag (.obj 0)

def recipe (H : Frame) (C : Br) (a : NumTm) : NatTerm :=
  ⟨a,H.numbers.map NatPort.tag,H.numbers.map (fun q =>
    StockScopedLinkedNumber.Basis.mk q.tag (C.length-q.tailDistance) (.refl q.tag))⟩

theorem decodeAt {k : Nat} {c : Ctx} {C : Br} {H : Frame} (F : NatFrame k c C H)
    {a : NumTm} {i : Nat} (h : i < c.depth .nat) :
    (recipe H C a).decode .nat i = H.namesL .nat i ∧ (recipe H C a).decode .nat i = H.namesR .nat i := by
  obtain ⟨p,row,l,r,_,_⟩ := F.width i h
  have names : (recipe H C a).decode .nat i = p.tag := by
    unfold recipe NatTerm.decode
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,row]
  exact ⟨names.trans l,names.trans r⟩

theorem exactBase {k : Nat} {c : Ctx} {C : Br} {H : Frame}
    (F : NatFrame k c C H) (a : NumTm) (ok : a.wf c = true) :
    let n := recipe H C a
    Base k ⟨n.authored,n.values,(n.raise 0).basis⟩ C := by
  let n := recipe H C a
  change Base k ⟨n.authored,n.values,(n.raise 0).basis⟩ C
  intro i h
  have depth := usedInScope c a ok i h
  obtain ⟨p,row,l,_,at',t⟩ := F.width i depth
  have tag : n.decode .nat i = p.tag := (decodeAt F (a := a) depth).1.trans l.symm
  refine ⟨⟨p.tag,C.length-p.tailDistance,.refl p.tag⟩,?_,at',decide_eq_true t.check,?_,t,by change OK k [] (n.decode .nat i) (.obj 0); rwa [tag]⟩
  · change ((n.raise 0).basis)[i]? = _
    simp [n,recipe,NatTerm.raise,List.getElem?_map,row]
  · change (p.tag,p.tag) = (p.tag,n.decode .nat i)
    rw [tag]

theorem elaborates {k : Nat} {c : Ctx} {C : Br} {H : Frame}
    (F : NatFrame k c C H) (a : NumTm) (ok : a.wf c = true) :
    let n := recipe H C a
    H.term .nat (.num a) C = some (num H.namesL a,num H.namesR a,.natTermSelf n) ∧
    Base k ⟨n.authored,n.values,(n.raise 0).basis⟩ C := by
  let n := recipe H C a
  have eqL : n.value = num H.namesL a :=
    StockKnownNatReflTotal.numCongr a (fun i h => (decodeAt F (usedInScope c a ok i h)).1)
  have eqR : n.value = num H.namesR a :=
    StockKnownNatReflTotal.numCongr a (fun i h => (decodeAt F (usedInScope c a ok i h)).2)
  refine ⟨?_,exactBase F a ok⟩
  change (if n.value = num H.namesL a ∧ n.value = num H.namesR a then
    some (n.value,n.value,Desc.natTermSelf n) else none) = _
  rw [ite_eq_left ⟨eqL,eqR⟩]
  exact congrArg some (Prod.ext eqL (Prod.ext eqR rfl))

end StockHigherSetNumberFrame
