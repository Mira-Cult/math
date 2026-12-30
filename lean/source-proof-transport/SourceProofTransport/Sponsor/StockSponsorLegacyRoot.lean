import SourceProofTransport.Sponsor.StockSponsorLegacyStore
import SourceProofTransport.Source.StockLegacyQuoteCertificate
/-!
**Search terms** · exact reflexivity tree at arbitrary set depth |
read-only singleton | numeric equality literal | retained historical read

Strengthen StockLegacyReadTotal.oneRoot at its actual lookup, using
the preserved preparation equations alongside its owner permutation.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockSealedRelation (Desc Request Sketch Mode prepare)
open StockRelationBuckets

namespace Legacy

open StockLegacyBucketOps StockLegacyPhase StockLegacyReadClosure StockLegacyDescending StockLegacyAscending
theorem oneRoot {k : Nat} {r : Request} (hk : 1 < k) (fit : r.sort.level < k) (h : Read k r) :
    solveOneRoot k r = some (response r) := by
  let n := r.sort.level+1
  let j : Job := ⟨0,r⟩
  have lower : r.sort.level < n := Nat.lt_succ_self _
  have ready := closed hk lower fit h
  have roster : ∀ q ∈ [r], q.sort.level < n ∧ StockLegacyReadClosure.Ready k q := by
    intro q m
    have eq := List.mem_singleton.mp m
    subst q
    exact ⟨lower,ready⟩
  obtain ⟨B,book,start,owners⟩ := StockLegacyDescending.init (fun q m => (roster q m).2) (fun q m => (roster q m).1)
  obtain ⟨F,downEq,final,kept⟩ := StockLegacyDescending.sweep start (Nat.le_refl _)
  obtain ⟨D,upEq,count,audited⟩ := StockLegacyAscending.original final
  have live : j ∈ allOwners F [] := kept (owners.mem_iff.mpr (List.Mem.head _))
  obtain ⟨p,check,proof⟩ := audited j live
  have empty := allEmpty (pendingEmpty final)
  have dispatched : StockRelationBuckets.dispatch k n [r] = some (D,[j]) := by
    unfold StockRelationBuckets.dispatch
    change (allocAll ⟨0,List.replicate n [],List.replicate n []⟩ [r]).bind _ = _
    rw [book]
    change (descending k n B).bind _ = _
    rw [downEq]
    change (if !F.pending.all List.isEmpty then none else _) = _
    rw [empty]
    change (rising k F.sealed 0 []).bind _ = _
    rw [upEq]
    change (if D.length = F.next then some (D,[j]) else none) = _
    rw [ite_eq_left count]
  have emptyStore : Retains k B := by
    unfold Retains; rw [alloc book]; simp
  have sound := up (down emptyStore downEq) (by intro d m; cases m) upEq
  obtain ⟨x,y,i,d,m,_⟩ := h.witness
  have result : p = response r :=
    sound _ (List.mem_of_find?_eq_some check) ⟨x,y,i,d,m⟩
  rw [← result]
  unfold solveOneRoot
  change (StockRelationBuckets.dispatch k n [r]).bind _ = _
  rw [dispatched]
  change (lookup j.id D).bind _ = _
  rw [check]
  rfl


open StockLegacyQuoteCertificate (compilerEq readReceipt reserveRead)
open StockTheoryLeafEnvelope (Root Sealed nominal)

theorem original {R : Root} {path : List Nat} (s : Sealed R path) (t : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl (.set t) u) :
    let x := obj (nominal s.request.scope) u
    StockTheoryRelationAdapters.reflexive s.request (.set t) u =
      some (read (.set t) x x s.request.target) := by
  intro x
  obtain ⟨q,eq,tag,_,ok⟩ := readReceipt s t u rule
  have lvl : (SortTy.set t).level < s.request.context.length :=
    of_decide_eq_true (StockEqReflHigherSource.original s (.set t) u rule).1
  have fit : q.sort.level < s.request.context.length := tag.symm ▸ lvl
  have hk : 1 < s.request.context.length := by simp only [SortTy.level] at lvl; omega
  rw [compilerEq,eq,Option.bind_some,oneRoot hk fit ok]
  simp only [reserveRead,Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
  obtain ⟨_,_,eq⟩ := eq
  cases u
  case num => contradiction
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨_,_,rfl⟩ := eq
  rfl

end Legacy

def Rep.Legacy_read {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Legacy.read (a x) (b x) (c x) (d x)) := by
  unfold Legacy.read
  exact Rep.Relate_solve (Rep.fixed true) ha ((hb.D_read hc).Need_mk (Rep.fixed false) hd)

#print axioms Legacy.original
end StockSponsor.Static
