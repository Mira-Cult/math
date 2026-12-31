import OrdinalAnalysisExamples.EnumerableStages
import OrdinalAnalysis.RankDiagonal
import Mathlib.Computability.RE

/-! The actual universal evaluator realizes the receipt interface from
RankDiagonal: the unique receipt is the first successful stage of the
bounded interpreter, not an unbounded evaluator. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Diagonal
open Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code
open OrdinalProperties.RelativeSearch

def receipt (e x t : Nat) : Option Nat :=
  if firstHit (ofNat Code e) x t then evaln t (ofNat Code e) x else none

def actualReceipts : Receipts where
  result := receipt
  unique := by
    intro e x i j a b hi hj
    unfold receipt at hi hj
    split at hi <;> try contradiction
    split at hj <;> try contradiction
    rename_i h1 h2
    have eq := firstHitUnique (ofNat Code e) h1 h2
    subst j
    exact ⟨rfl,Option.some.inj (hi.symm.trans hj)⟩

theorem receiptComplete (e x a : Nat) (h : a ∈ eval (ofNat Code e) x) :
    ∃ t, receipt e x t = some a := by
  have hd : (eval (ofNat Code e) x).Dom := h.1
  obtain ⟨t,ht⟩ := (firstHitComplete (ofNat Code e) x).mpr hd
  have hit := ((firstHitIff (ofNat Code e) x t).mp ht).1
  unfold hitBy at hit
  cases et : evaln t (ofNat Code e) x with
  | none => simp [et] at hit
  | some b =>
    have be := evaln_sound (k := t) (show b ∈ evaln t (ofNat Code e) x by simp [et])
    have eq := Part.mem_unique be h
    subst b
    exact ⟨t,by simp [receipt,ht,et]⟩

theorem receiptPR : Primrec (fun p : Nat × Nat × Nat => receipt p.1 p.2.1 p.2.2) := by
  let c := (Primrec.ofNat Code).comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat × Nat → Nat))
  let x := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × Nat → Nat × Nat))
  let t := Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × Nat → Nat × Nat))
  let ev := primrec_evaln.comp ((t.pair c).pair x)
  let prev := primrec_evaln.comp (((Primrec.pred.comp t).pair c).pair x)
  let hit := Primrec.option_isSome.comp ev
  let miss := Primrec.not.comp (Primrec.option_isSome.comp prev)
  let first := Primrec.and.comp hit (Primrec.or.comp
    (Primrec.beq.comp t (Primrec.const 0)) miss)
  apply Primrec.of_eq (Primrec.cond first ev (Primrec.const none))
  rintro ⟨e,x,t⟩
  simp [receipt,firstHit,hitBy]

/-- Any total recursive numerical labeller on the branch-node codes is
diagonalized by its own standard Mathlib program index. -/
theorem actualNoLabel (A : Target) (encode : Node → Nat)
    (f : Nat → Nat) (cf : Computable f)
    (legal : ∀ x, valid actualReceipts A encode x → A.legal (f (encode x)) = true)
    (drops : ∀ x y, edge actualReceipts A encode y x →
      A.less (f (encode y)) (f (encode x)) = true) : False := by
  have part : Nat.Partrec (fun n => Part.some (f n)) := Partrec.nat_iff.mp cf.partrec
  obtain ⟨c,hc⟩ := exists_code.mp part
  let e := Encodable.encode c
  have eq : ofNat Code e = c := ofNat_encode c
  apply noLabel actualReceipts A encode (fun x => f (encode x)) e
  · intro x _
    apply receiptComplete
    rw [eq,hc]
    exact Part.mem_some _
  · exact legal
  · exact drops

#print axioms receiptPR
#print axioms actualNoLabel
end OrdinalProperties.Diagonal
