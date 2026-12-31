import OrdinalAnalysisExamples.DiagonalTreeRank
import ArithmeticCoding.Numeric

/-! Raw codes of every actual node and uniform literal PR tests. The
finite packet list is decoded only when its re-encoding matches the
raw payload, so invalid codes do not create duplicate tree nodes. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Diagonal
open Aperture Bridge Code Aperture.ComputabilityBridge

def rawBranch (r : Nat) := (Nat.unpair (r-1)).1
def payload (r : Nat) := (Nat.unpair (r-1)).2

def rawList (r : Nat) : Option (List Nat) := Encodable.decode (payload r)

def rawEvenLegal (A : Target) (r : Nat) : Bool :=
  Option.casesOn (rawList r) false (fun p => (Encodable.encode p == payload r) &&
      (checked actualReceipts A encodeNode (rawBranch r/2) p).isSome)

def rawTreeLegal (A : Target) (r : Nat) : Bool :=
  bif r == 0 then true else
  bif rawBranch r % 2 == 1 then payload r ≤ rawBranch r/2 else rawEvenLegal A r

def tailMatch (y x : Option (List Nat)) : Bool :=
  Option.casesOn y false (fun p => List.casesOn p false (fun _ q =>
    Option.casesOn x false (fun r => decide (q=r))))

def rawTreeChild (A : Target) (y x : Nat) : Bool :=
  (y != 0) && rawTreeLegal A y &&
  (bif x == 0 then
    bif rawBranch y % 2 == 1 then payload y == 0
    else decide (rawList y = some [])
  else (rawBranch y == rawBranch x) &&
    (bif rawBranch x % 2 == 1 then payload y == payload x+1
      else tailMatch (rawList y) (rawList x)))

theorem branchPR : Primrec rawBranch := Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)
theorem payloadPR : Primrec payload := Primrec.snd.comp (Primrec.unpair.comp Primrec.pred)
theorem rawListPR : Primrec rawList := Primrec.decode.comp payloadPR

theorem rawEvenLegalPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec (rawEvenLegal A) := by
  unfold rawEvenLegal
  apply Primrec.option_casesOn rawListPR (Primrec.const false)
  unfold Primrec₂
  let r : Primrec (Prod.fst : Nat × List Nat → Nat) := Primrec.fst
  let p : Primrec (Prod.snd : Nat × List Nat → List Nat) := Primrec.snd
  let e := Primrec.nat_div.comp (branchPR.comp r) (Primrec.const 2)
  exact Primrec.and.comp (Primrec.beq.comp (Primrec.encode.comp p) (payloadPR.comp r))
    ((validPR A lp bp).comp e p)

theorem rawTreeLegalPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec (rawTreeLegal A) := by
  unfold rawTreeLegal
  let leP : Primrec₂ (fun a b : Nat => decide (a ≤ b)) := Primrec.nat_le.decide
  exact Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)) (Primrec.const true)
    (Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp branchPR (Primrec.const 2)) (Primrec.const 1))
      (leP.comp payloadPR (Primrec.nat_div.comp branchPR (Primrec.const 2))) (rawEvenLegalPR A lp bp))

theorem tailMatchPR : Primrec₂ tailMatch := by
  let y : Primrec (Prod.fst : Option (List Nat) × Option (List Nat) → Option (List Nat)) := Primrec.fst
  let x : Primrec (Prod.snd : Option (List Nat) × Option (List Nat) → Option (List Nat)) := Primrec.snd
  let py := Primrec.option_getD_default.comp y
  let px := Primrec.option_getD_default.comp x
  let nonempty := Primrec.option_isSome.comp (Primrec.list_head?.comp py)
  have h : Primrec₂ (fun y x : Option (List Nat) =>
      y.isSome && x.isSome && (y.getD []).head?.isSome && decide ((y.getD []).tail=x.getD [])) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.option_isSome.comp y)
      (Primrec.option_isSome.comp x)) nonempty) (Primrec.eq.decide.comp (Primrec.list_tail.comp py) px)
  apply Primrec₂.of_eq h
  intro y x
  cases y with
  | none => rfl
  | some p =>
    cases p <;> cases x <;> rfl

theorem rawTreeChildPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec₂ (rawTreeChild A) := by
  unfold Primrec₂ rawTreeChild
  let y : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let x : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let oddY := Primrec.beq.comp (Primrec.nat_mod.comp (branchPR.comp y) (Primrec.const 2)) (Primrec.const 1)
  let oddX := Primrec.beq.comp (Primrec.nat_mod.comp (branchPR.comp x) (Primrec.const 2)) (Primrec.const 1)
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp y (Primrec.const 0))) ((rawTreeLegalPR A lp bp).comp y))
    (Primrec.cond (Primrec.beq.comp x (Primrec.const 0))
      (Primrec.cond oddY (Primrec.beq.comp (payloadPR.comp y) (Primrec.const 0))
        (Primrec.eq.decide.comp (rawListPR.comp y) (Primrec.const (some []))))
      (Primrec.and.comp (Primrec.beq.comp (branchPR.comp y) (branchPR.comp x))
        (Primrec.cond oddX (Primrec.beq.comp (payloadPR.comp y) (Primrec.succ.comp (payloadPR.comp x)))
          (tailMatchPR.comp (rawListPR.comp y) (rawListPR.comp x)))))

theorem evenCodeParts (x : Node) : rawBranch (encodeNode x) = 2*x.program ∧
    payload (encodeNode x) = Encodable.encode x.packets ∧ encodeNode x ≠ 0 := by
  simp [rawBranch,payload,encodeNode]

theorem oddCodeParts (e k : Nat) : rawBranch (treeCode (.odd e k)) = 2*e+1 ∧
    payload (treeCode (.odd e k)) = k ∧ treeCode (.odd e k) ≠ 0 := by
  simp [rawBranch,payload,treeCode]

theorem evenCodeList (x : Node) : rawList (encodeNode x) = some x.packets := by
  rw [rawList,(evenCodeParts x).2.1]
  exact Encodable.encodek _

theorem rawTreeLegalExact (A : Target) (x : TreeNode) :
    rawTreeLegal A (treeCode x) = true ↔ treeLegal A x := by
  cases x with
  | root => simp [rawTreeLegal,treeCode,treeLegal]
  | even x =>
    change rawTreeLegal A (encodeNode x) = true ↔ valid actualReceipts A encodeNode x
    simp [rawTreeLegal,(evenCodeParts x).1,(evenCodeParts x).2.2,rawEvenLegal,
      evenCodeList,(evenCodeParts x).2.1,valid]
  | odd e k =>
    simp [rawTreeLegal,(oddCodeParts e k).1,(oddCodeParts e k).2.1,(oddCodeParts e k).2.2,treeLegal]
    omega

theorem edgeValid (A : Target) {x y : TreeNode} (e : treeChild A y x) :
    treeLegal A x ∧ treeLegal A y := by
  cases x with
  | root =>
    cases y with
    | root => contradiction
    | even x =>
      change x.packets=[] at e
      exact ⟨trivial,by simp [treeLegal,valid,e,checked]⟩
    | odd a b => change b=0 at e; exact ⟨trivial,by simp [treeLegal,e]⟩
  | even x =>
    cases y <;> try contradiction
    rename_i y
    obtain ⟨i,a,old,eq,hx,hy,_,_,_⟩ := childResult actualReceipts A encodeNode e
    exact ⟨by simp [treeLegal,valid,hx],by simp [treeLegal,valid,hy]⟩
  | odd a b =>
    cases y <;> try contradiction
    rename_i c d
    obtain ⟨rfl,rfl,lt⟩ := e
    exact ⟨lt.le,Nat.succ_le_of_lt lt⟩

@[simp] theorem rootCode : treeCode .root = 0 := rfl
@[simp] theorem evenBranch (x : Node) : rawBranch (treeCode (.even x)) = 2*x.program := (evenCodeParts x).1
@[simp] theorem evenPayload (x : Node) : payload (treeCode (.even x)) = Encodable.encode x.packets := (evenCodeParts x).2.1
@[simp] theorem evenNonzero (x : Node) : treeCode (.even x) ≠ 0 := (evenCodeParts x).2.2
@[simp] theorem evenList (x : Node) : rawList (treeCode (.even x)) = some x.packets := evenCodeList x
@[simp] theorem oddBranch (n k : Nat) : rawBranch (treeCode (.odd n k)) = 2*n+1 := (oddCodeParts n k).1
@[simp] theorem oddPayload (n k : Nat) : payload (treeCode (.odd n k)) = k := (oddCodeParts n k).2.1
@[simp] theorem oddNonzero (n k : Nat) : treeCode (.odd n k) ≠ 0 := (oddCodeParts n k).2.2

theorem rawTreeChildExact (A : Target) (x y : TreeNode) :
    rawTreeChild A (treeCode y) (treeCode x) = true ↔ treeChild A y x := by
  cases x with
  | root =>
    cases y with
    | root => simp [rawTreeChild,treeChild]
    | even y =>
      simp [rawTreeChild,rawTreeLegalExact,treeLegal,treeChild]
      intro h
      simp [valid,h,checked]
    | odd n k =>
      simp [rawTreeChild,rawTreeLegalExact,treeLegal,treeChild]
      omega
  | even x =>
    cases y with
    | root => simp [rawTreeChild,treeChild]
    | odd n k => simp [rawTreeChild,treeChild]; omega
    | even y =>
      rcases x with ⟨e,p⟩
      rcases y with ⟨f,q⟩
      cases q with
      | nil =>
        simp [rawTreeChild,treeChild,edge,tailMatch]
      | cons i q =>
        simp [rawTreeChild,rawTreeLegalExact,treeLegal,treeChild,edge,tailMatch]
        exact and_comm
  | odd n k =>
    cases y with
    | root => simp [rawTreeChild,treeChild]
    | even y => simp [rawTreeChild,treeChild]; omega
    | odd m l =>
      simp [rawTreeChild,rawTreeLegalExact,treeLegal,treeChild]
      omega

theorem literalTree (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    ∃ d : PR 1, ∃ edge : PR 2, (∀ x, unary d (treeCode x)=1 ↔ treeLegal A x) ∧
      ∀ x y, test edge (treeCode y) (treeCode x)=1 ↔ treeChild A y x := by
  have dp : Primrec (fun r => bif rawTreeLegal A r then 1 else 0) :=
    Primrec.cond (rawTreeLegalPR A lp bp) (Primrec.const 1) (Primrec.const 0)
  have ep : Primrec₂ (fun y x => bif rawTreeChild A y x then 1 else 0) :=
    Primrec.cond (rawTreeChildPR A lp bp) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr dp)
  obtain ⟨e,he⟩ := literalPR₂ ep
  refine ⟨d,e,?_,?_⟩
  · intro x; rw [unary,hd]
    change (bif rawTreeLegal A (treeCode x) then 1 else 0)=1 ↔ _
    simp [rawTreeLegalExact]
  · intro x y; rw [he]; simp [rawTreeChildExact]

#print axioms literalTree
end OrdinalProperties.Diagonal
