import SourceProofTransport.Source.StockHigherSetFrameBasis
import SourceProofTransport.Source.StockIndOriginalGuardTable
import SourceProofTransport.Source.StockIndInitialNumbers
import SourceProofTransport.Source.StockNatCovBinders

/-! Nat guard provenance for actual SetMatrixCov.start at any changed
set sort. Uses the exact authored source reservation and current suffix,
not caller-chosen Number proofs or equal endpoint values. -/
namespace StockHigherSetInitialNat
open Z3Source RichGentzen RichGentzen.Signed StockSetMatrixCov
open StockTheoryLeafEnvelope StockIndOriginalGuardTable StockIndInitialNumbers
open StockHigherSetNumberFrame StockHigherSetFrameBasis
open StockSealedRelationTermSelf (atPort)

def keys (r : Request) : List (SortTy × Nat × Nat) :=
  r.ports.filterMap (fun p => match p.coordinate with
    | .guard s i => some (s,i,p.index)
    | _ => none)

def pick (r : Request) (i : Nat) := (keys r).find? (fun (s,j,_) => decide (s = SortTy.nat ∧ i = j))

def numSelector (r : Request) (i : Nat) : Option NatPort := do
  let (_,_,p) ← pick r i
  return ⟨nominal r.scope .nat i,r.target.length-p⟩

def Exact (r : Request) (i : Nat) (q : NatPort) : Prop :=
  q.tag = nominal r.scope .nat i ∧ 0 < q.tailDistance ∧ q.tailDistance ≤ r.target.length ∧
    r.target[r.target.length-q.tailDistance]? = some (pos (.number q.tag))

theorem pickNat {r : Request} (T : Table r) (fit : r.context.allows .nat = true) {i : Nat}
    (h : i < r.context.depth .nat) : ∃ q, numSelector r i = some q ∧ Exact r i q := by
  obtain ⟨p,pAt,k⟩ := T.found .nat i fit h
  have mem : (.nat,i,p.index) ∈ keys r := by
    exact List.mem_filterMap.mpr ⟨p,pAt,by rw [k]⟩
  have existsPick : (pick r i).isSome := List.find?_isSome.mpr
    ⟨(.nat,i,p.index),mem,by simp⟩
  have O := Option.eq_some_of_isSome existsPick
  cases data : (pick r i).get existsPick with
  | mk s pair =>
  cases pair with
  | mk j t =>
  have found : pick r i = some (s,j,t) := O.trans (congrArg some data)
  have chosen : (keys r).find? (fun (s,j,_) => decide (s = SortTy.nat ∧ i = j)) = some (s,j,t) := found
  have selectedKey : s = .nat ∧ i = j := of_decide_eq_true
    (List.find?_some (p := fun (x : SortTy × Nat × Nat) => decide (x.1 = SortTy.nat ∧ i = x.2.1)) chosen)
  have originRow : (s,j,t) ∈ keys r := List.mem_of_find?_eq_some chosen
  obtain ⟨q,own,qq⟩ := List.mem_filterMap.mp originRow
  cases e : q.coordinate with
  | left n | right n => simp [e] at qq
  | guard u j' =>
    have pair : (u,j',q.index) = (s,j,t) := Option.some.inj (by simpa only [e] using qq)
    have hit : q.coordinate = .guard .nat i := by
      cases pair
      rw [selectedKey.1,← selectedKey.2] at e
      exact e
    have hh := T.every q own .nat i hit
    obtain ⟨idx,rf⟩ := physical T own
    let port := NatPort.mk (nominal r.scope .nat i) (r.target.length-t)
    have ix : t = q.index := (congrArg (fun p : SortTy × Nat × Nat => p.2.2) pair).symm
    have normalization : r.target.length-(r.target.length-t) = q.index := by rw [ix]; omega
    refine ⟨port,by simp [numSelector,found,port],rfl,by change 0 < r.target.length-t; rw [ix]; omega,Nat.sub_le _ _,?_⟩
    change r.target[r.target.length-(r.target.length-t)]? = some _
    rw [normalization,rf,hh]
    rfl

theorem itsNats {r : Request} (T : Table r) (fit : 1 < r.context.length) :
    ∃ old, (List.range (r.context.depth .nat)).mapM (numSelector r) = some old ∧
      ∀ i, i < r.context.depth .nat → ∃ p, old[i]? = some p ∧ Exact r i p := by
  have pos : 0 < r.context.length := by omega
  obtain ⟨xs,X,V⟩ := StockIndInitialNumbers.allIndexed (numSelector r) (Exact r)
    (List.range (r.context.depth .nat))
    (fun i h => pickNat T (decide_eq_true pos) (List.mem_range.mp h))
  exact ⟨xs,X,fun i h => V i i (List.getElem?_range h)⟩

def oldView (r : Request) (t : SortTy) (C : Br) : (SortTy × Nat × Nat) → Option SetView :=
  fun (s,i,p) => match s with
  | .nat => none
  | .set _ =>
    let x := nominal r.scope s i
    some ⟨s,(if s = .set t then i+1 else i),x,x,C.length,
      .read x x ((C.length-r.target.length)+p)⟩

def viewsAt (r : Request) (t : SortTy) (X Y : E) (C : Br) (j : Nat) : List SetView :=
  ⟨.set t,0,X,Y,C.length,.read X Y j⟩::(keys r).filterMap (oldView r t C)

theorem startNat {r : Request} {t : SortTy} {X Y : E} {C P : Br} {j : Nat}
    (T : Table r) (k : 1 < r.context.length) (inherit : C = P++r.target)
    (reln : C[j]? = some (pos (.equality (.set t) X Y))) :
    ∃ H, start r (.set t) X Y C j = some H ∧ NatRows r.context.length (r.context.push (.set t)) C H ∧
      H.namesL = StockNominalShells.push (nominal r.scope) (.set t) X ∧
      H.namesR = StockNominalShells.push (nominal r.scope) (.set t) Y ∧
      H.views = viewsAt r t X Y C j := by
  let ν := nominal r.scope
  obtain ⟨ns,N,checks⟩ := itsNats T k
  let H : Frame := ⟨StockNominalShells.push ν (.set t) X,StockNominalShells.push ν (.set t) Y,
    viewsAt r t X Y C j,ns⟩
  have suffix : C.drop (C.length-r.target.length) = r.target := by
    rw [inherit,List.length_append,Nat.add_sub_cancel,List.drop_left]
  have hit : atPort C j (pos (.equality (.set t) X Y)) = true := decide_eq_true reln
  have gate : ¬ (C.drop (C.length-r.target.length) ≠ r.target ∨
      ¬ atPort C j (pos (.equality (.set t) X Y))) := by simp [suffix,hit]
  have exactStart : start r (.set t) X Y C j = some H := by
    unfold start
    change (if C.drop (C.length-r.target.length) ≠ r.target ∨
      ¬ atPort C j (pos (.equality (.set t) X Y)) then none else
      ((List.range (r.context.depth .nat)).mapM (numSelector r)).bind
        (fun z => some {H with numbers := z})) = _
    rw [ite_eq_right gate,N]
    rfl
  have oldDepth (i : Nat) (h : i < (r.context.push (.set t)).depth .nat) :
      i < r.context.depth .nat := by
    have allow : r.context.allows .nat = true := decide_eq_true (show 0 < r.context.length by omega)
    rw [Z3Source.OpenWf.depth allow] at h
    exact h
  refine ⟨H,exactStart,⟨⟨?_⟩,?_⟩,rfl,rfl,rfl⟩
  · intro i h
    obtain ⟨n,N',id,_,dist,sig⟩ := checks i (oldDepth i h)
    have lk : n.tag = H.namesL .nat i := id
    have rk : n.tag = H.namesR .nat i := id
    have row : C[C.length-n.tailDistance]? = some (pos (.number n.tag)) := by
      rw [inherit,StockNatCovNumFrame.indexCarry P r.target dist]
      exact sig
    have fits := StockKnownNumberTotal.natOK (StockKnownNumberTotal.nominalGround r.scope) k i
    have slot : OK r.context.length [] n.tag (.obj 0) := id.symm ▸ fits
    exact ⟨n,N',lk,rk,row,slot⟩
  · intro i p I at'
    obtain ⟨n,N',_,pos,dist,_⟩ := checks i (oldDepth i I)
    have e : p = n := Option.some.inj (at'.symm.trans N')
    subst p
    exact ⟨pos,by rw [inherit,List.length_append]; omega⟩

end StockHigherSetInitialNat
