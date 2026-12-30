import SourceProofTransport.Indexed.StockIndexedLazyView
import SourceProofTransport.Sponsor.StockSponsorPlanPR
import SourceProofTransport.Sponsor.StockSponsorRoster
import SourceProofTransport.Sponsor.StockSponsorMount

/-! Ordered route quotient for both actual AndR arms and Cut wrappers.
The route depends on finite block lengths, never equal signed formulas.
It composes exact child Plan words, not a choice between equal leaves. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockIndexedSponsorForkQuotient
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index)
open StockIndexedCutTree.Full.Graft.LazyView
open StockIndexedCutTree.Full.Graft.Deferred (branchSlot rotateSlot)
open StockSponsor.Static
open Aperture.Batch

theorem listOf {C F : Frame} (m : ThinMap C F) (i : Nat) :
    parentIndex m i=(routeIndices m)[i]? := by
  induction m generalizing i with
  | nil => rfl
  | cons p q ih => cases i <;> simp [parentIndex,routeIndices,ih]

theorem routeLength {C F : Frame} (m : ThinMap C F) :
    (routeIndices m).length = F.length := by
  induction m with
  | nil => rfl
  | cons p q ih => simp [routeIndices,ih]

def numerical (slot : Nat → Nat → Nat) (p d : Nat) : List Nat :=
  (List.range (p+1+d)).map (slot p)

theorem andRouteExact (x f : Row) (P D : Frame) :
    routeIndices (andRoute x f P D) = numerical branchSlot P.length D.length := by
  apply List.ext_getElem
  · rw [routeLength]
    simp [numerical,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · intro i hl hr
    have hi : i<(P++x::D).length := (routeLength (andRoute x f P D)) ▸ hl
    let t := (P++x::D)[i]'hi
    let u : Read (P++x::D) t.role t.sign := ⟨i,by
      rw [List.getElem?_eq_getElem hi]⟩
    have own : (readParent (andRoute x f P D) u).slot = branchSlot P.length i :=
      andRoute_slot x f P D u
    have read := readParent_index (andRoute x f P D) u
    change parentIndex (andRoute x f P D) i = _ at read
    rw [own,listOf,List.getElem?_eq_getElem hl] at read
    have kept := Option.some.inj read
    simpa [numerical,List.getElem_range] using kept

theorem cutRouteExact (x : Row) (P D : Frame) :
    routeIndices (StockLazyShellLocal.Thin.rotate x P D) = numerical rotateSlot P.length D.length := by
  apply List.ext_getElem
  · rw [routeLength]
    simp [numerical,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · intro i hl hr
    have hi : i < (P++x::D).length := (routeLength (StockLazyShellLocal.Thin.rotate x P D)) ▸ hl
    have h := rotate_index x P D i
    rw [ite_eq_left hi,listOf,List.getElem?_eq_getElem hl] at h
    have kept := Option.some.inj h
    simpa [numerical,List.getElem_range] using kept

def both (p d : Nat) (l r : StockSponsor.Plan) : StockSponsor.Plan :=
  StockSponsor.offer p
    (StockSponsor.thin (numerical branchSlot p d) l)
    (StockSponsor.thin (numerical branchSlot p d) r)

def cut (g a d : Nat) (l r : StockSponsor.Plan) : StockSponsor.Plan :=
  StockSponsor.cut
    (StockSponsor.thin (numerical rotateSlot (g+a) d) l)
    (StockSponsor.thin (numerical rotateSlot g (a+d)) r)

theorem signedBoth (u v f : Row) (P D : Frame) (l r : StockSponsor.Plan) :
    StockSponsor.offer P.length
      (StockSponsor.thin (routeIndices (andRoute u f P D)) l)
      (StockSponsor.thin (routeIndices (andRoute v f P D)) r) =
    both P.length D.length l r := by
  rw [andRouteExact,andRouteExact]
  rfl

theorem signedCut (u v : Row) (G P D : Frame) (l r : StockSponsor.Plan) :
    StockSponsor.cut
      (StockSponsor.thin (routeIndices (StockLazyShellLocal.Thin.rotate u (G++P) D)) l)
      (StockSponsor.thin (routeIndices (StockLazyShellLocal.Thin.rotate v G (P++D))) r) =
    cut G.length P.length D.length l r := by
  rw [cutRouteExact,cutRouteExact]
  simp only [cut,List.length_append]


open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Shell revealCutHeader revealAndHeader cutInput andInput)
open StockLazyUnifiedFront (Code revealHead originalHead shellHead)

def shellPlan {R : Root} {k : Nat} {F : Frame} (hk : 1<k) :
    Shell R k F → StockSponsor.Plan
  | .cut _ _ _ _ l r => StockSponsor.cut
      (StockSponsor.thin (routeIndices l.pull) (StockSponsor.write hk (.authored l.h)))
      (StockSponsor.thin (routeIndices r.pull) (StockSponsor.write hk (.authored r.h)))
  | .andF _ _ _ _ h l r => StockSponsor.offer h.slot
      (StockSponsor.thin (routeIndices l.pull) (StockSponsor.write hk (.authored l.h)))
      (StockSponsor.thin (routeIndices r.pull) (StockSponsor.write hk (.authored r.h)))

theorem shellWrite {R : Root} {k : Nat} {F : Frame} (hk : 1<k)
    (u : Handle R k F) (s : Shell R k F)
    (head : revealHead hk (.authored u) = .rule (shellHead s)) :
    StockSponsor.write hk (.authored u) = shellPlan hk s := by
  rw [StockSponsor.write_eq,head]
  cases s <;> rfl

def actualAnd {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (l r : Z3Source.Pf) (authored : u.source.cursor.proof = .andR l r) : Shell R k F :=
  revealAndHeader u l r authored (andInput (authored ▸ u.source.checked))

def actualCut {R : Root} {k : Nat} {F : Frame} (hk : 1<k) (u : Handle R k F)
    (a : Z3Source.Fm) (l r : Z3Source.Pf) (authored : u.source.cursor.proof = .cut a l r) :
    Shell R k F :=
  revealCutHeader u a l r authored (cutInput (authored ▸ u.source.checked)) hk

theorem exactAndWrite {R : Root} {k : Nat} {F : Frame} (hk : 1<k)
    (u : Handle R k F) (l r : Z3Source.Pf) (authored : u.source.cursor.proof = .andR l r) :
    StockSponsor.write hk (.authored u) = shellPlan hk (actualAnd u l r authored) ∧
      BothPorts u.source (actualAnd u l r authored) := by
  refine ⟨shellWrite hk u _ ?_,revealAndHeader_ports u l r authored _⟩
  rcases u with ⟨⟨p,⟨c,sp,tp,z,S⟩,origin,header,checked⟩,height,frame,sorted⟩
  dsimp only at authored
  cases authored
  rfl

theorem exactCutWrite {R : Root} {k : Nat} {F : Frame} (hk : 1<k)
    (u : Handle R k F) (a : Z3Source.Fm) (l r : Z3Source.Pf)
    (authored : u.source.cursor.proof = .cut a l r) :
    StockSponsor.write hk (.authored u) = shellPlan hk (actualCut hk u a l r authored) ∧
      BothPorts u.source (actualCut hk u a l r authored) := by
  refine ⟨shellWrite hk u _ ?_,revealCutHeader_ports u a l r authored _ hk⟩
  rcases u with ⟨⟨p,⟨c,sp,tp,z,S⟩,origin,header,checked⟩,height,frame,sorted⟩
  dsimp only at authored
  cases authored
  rfl

#print axioms exactAndWrite
#print axioms exactCutWrite

#print axioms andRouteExact
#print axioms cutRouteExact
#print axioms signedBoth
#print axioms signedCut
end StockIndexedSponsorForkQuotient
