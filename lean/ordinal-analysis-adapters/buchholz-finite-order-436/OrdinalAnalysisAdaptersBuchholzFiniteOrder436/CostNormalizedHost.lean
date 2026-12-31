import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostFiniteSum
import FiniteOrderCollapsing.Lazy.CostCanonical
import FiniteOrderCollapsing.Lazy.CostRawCompare
import FiniteOrderCollapsing.Lazy.LazyAlignment
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open Aperture.PRA.Packed
open StructuralTrace (Tag)
open LazyMajorant
open FiniteTrace.LazyNumeric
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteOrderAnalysis.HenkinDecoratedWords
noncomputable section

theorem litNat (n : Nat) : (Aperture.PRA.lit n : Nat)=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (Aperture.PRA.lit n : Nat)+1=n+1;rw [ih]

theorem nodeModelNat (t : Nat) (xs : List Nat) : nodeM t xs=node t xs := by
  have h:=nodeLit (M:=Nat) t xs
  have e : (Aperture.PRA.lit : Nat→Nat)=id := funext litNat
  rw [e,List.map_id] at h
  exact h

theorem pairNat (a b : Nat) : pairN a b=encode a b := by
  have h := pairE (.proj 0 : PR 2) (.proj 1) (cons a (cons b Fin.elim0))
  rw [Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj] at h
  change (pair (PR.proj 0) (PR.proj 1)).eval (cons a (cons b Fin.elim0))=pairN a b at h
  rw [runPair] at h
  exact h.symm

theorem packConsNat (a : Nat) (w : List Nat) : pack (a::w)=consN a (pack w) := by
  change encode a (pack w)+1=pairN a (pack w)+1
  rw [pairNat]

theorem packWidthNat (w : List Nat) : Aperture.PRA.Packed.Rows.width (pack w)=w.length := by
  induction w with
  | nil=>exact Aperture.PRA.Packed.Rows.widthNil
  | cons a w ih=>rw [packConsNat,Aperture.PRA.Packed.Rows.widthCons,ih];rfl

def readSupport (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def normalizedTag (xs : List Nat) : Tag→Nat×Nat
  | .fixed i=>(0,i)
  | .indices l=>(1,pack (l.map (readSupport xs)))

def normalizedMark (xs : List Nat) (m : Mark) : Nat :=
  node (normalizedTag xs m.tag).1 [(normalizedTag xs m.tag).2,receiptCode m.receipt]

def normalizedPath (xs : List Nat) (p : Path) := pack (p.map (normalizedMark xs))

theorem normalizeIndex (xs : List Nat) (m : Mark) :
    eraseIndexM (normalizedMark xs m) = tagIndex m.tag := by
  rcases m with ⟨t,r⟩
  cases t with
  | fixed i=>
    change eraseIndexM (node 0 [i,receiptCode r])=i
    rw [eraseIndexM,←nodeModelNat,fieldNodeListM,fieldNodeListM]
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litNat,show (Aperture.PRA.Z:Nat)=0 from rfl,ite_true]
  | indices l=>
    change eraseIndexM (node 1 [pack (l.map (readSupport xs)),receiptCode r])=l.length
    rw [eraseIndexM,←nodeModelNat,fieldNodeListM,fieldNodeListM]
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litNat,show (Aperture.PRA.Z:Nat)=0 from rfl,show (1:Nat)≠0 by decide,ite_false,packWidthNat,List.length_map]

theorem normalizeReceipt (xs : List Nat) (m : Mark) :
    fieldM 2 (normalizedMark xs m)=receiptCode m.receipt := by
  unfold normalizedMark
  rw [←nodeModelNat,fieldNodeListM]
  rfl

theorem nextOfChild {n : Nat} {c d : CostD} {m : Mark}
    (h : child n c m=some d) : next c (tagIndex m.tag) m.receipt=some d := by
  rcases m with ⟨t,r⟩
  rw [lazyChildEq] at h
  split at h <;> simp_all

theorem normalizedFollowNonzero (xs : List Nat) (c : CostD) (p : Path) (r : Receipt)
    (h : check xs.length c p r=true) :
    decoratedFollowM (costCode c+1) (normalizedPath xs p)≠0 := by
  induction p generalizing c with
  | nil=>
    change decoratedFollowM (Aperture.PRA.S (costCode c)) (Aperture.PRA.Z:Nat)≠0
    rw [decoratedFollowNilM];exact Nat.succ_ne_zero _
  | cons a p ih=>
    simp only [check] at h
    cases hd : child xs.length c a with
    | none=>simp [hd] at h
    | some d=>
      simp only [hd] at h
      change decoratedFollowM (costCode c+1) (pack (normalizedMark xs a::p.map (normalizedMark xs)))≠0
      rw [packConsNat,decoratedFollowConsM,normalizeIndex,normalizeReceipt]
      have no : (costCode c+1 : Nat)≠Aperture.PRA.Z := Nat.succ_ne_zero _
      rw [ite_eq_right no]
      have hp : nextM (costCode c) (tagIndex a.tag) (receiptCode a.receipt)=costOption (next c (tagIndex a.tag) a.receipt) := by
        unfold nextM Aperture.PRA.at3
        exact nextParity c (tagIndex a.tag) a.receipt
      rw [nextOfChild hd] at hp
      have ep : Aperture.PRA.P (costCode c+1)=costCode c := Aperture.PRA.predS _
      rw [ep,hp]
      exact ih d h

theorem normalizedRootValid (xs : List Nat) (e : Aperture.Pure.S) (p : Path) (r : Receipt)
    (h : check xs.length (.root (StructuralMajorant.emit e)) p r=true) :
    Aperture.PRA.at1 (rootValidPR (exprCode (StructuralMajorant.emit e))) (normalizedPath xs p)=1 := by
  -- This is the standard numeral instance of the same raw PR guard,
  -- not a separate checker.
  unfold rootValidPR Aperture.PRA.at1
  simp only [Aperture.PRA.chooseE,condIf,Aperture.PRA.twoE,Aperture.PRA.oneE,Aperture.PRA.incE,mkPRE,
    List.map_cons,List.map_nil,numPRE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Aperture.PRA.Equations.zero]
  rw [litNat,nodeModelNat]
  have hh := normalizedFollowNonzero xs (.root (StructuralMajorant.emit e)) p r h
  change Aperture.PRA.at2 followPR (Aperture.PRA.S (node 1 [exprCode (StructuralMajorant.emit e)])) (Aperture.PRA.at1 (mapAllPR eraseDecoratedPR) (normalizedPath xs p))≠Aperture.PRA.Z at hh
  rw [ite_eq_right hh]
  rfl

#print axioms normalizedRootValid
end
end FiniteTrace.LazyFlat
