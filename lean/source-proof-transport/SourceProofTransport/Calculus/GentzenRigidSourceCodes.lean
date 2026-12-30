import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureWord
import SourceProofTransport.Lazy.StockLazyUnifiedRigidTotal

namespace Aperture.Tier.RigidLazyCompiler.SourceCodes
open Aperture.Bridge (PR)
open Aperture.Code (inc pair runInc runPair runHd runTl)
open Aperture.Batch (encode decode tri decoded)
open Aperture.KB (pack)
open Z3Source
open StockTheoryLeafEnvelope (Root)

def node (tag : Nat) (args : List Nat) : Nat := encode tag (pack args) + 1

theorem decodeNode (tag : Nat) (args : List Nat) :
    decode (node tag args - 1) = (tag, pack args) := by simp [node,decoded]

def cellPR : PR 2 := inc (pair (.proj 0) (.proj 1))

theorem cellExact (tag payload : Nat) :
    Aperture.Bridge.test cellPR tag payload = encode tag payload+1 := by
  unfold Aperture.Bridge.test cellPR
  rw [runInc,runPair]
  rfl

theorem triLower (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n bound => simp only [tri]; omega

theorem pairFstSmaller (a b : Nat) : a < encode a b+1 := by
  have h := triLower (a+b)
  unfold encode
  omega

theorem pairSndSmaller (a b : Nat) : b < encode a b+1 := by
  unfold encode
  omega

theorem encodedArgSmaller {i : Nat} {args : List Nat} (h : i ∈ args) : i < pack args := by
  induction args with
  | nil => simp at h
  | cons a l ih =>
    cases h with
    | head => exact pairFstSmaller _ _
    | tail _ h => exact Nat.lt_trans (ih h) (pairSndSmaller _ _)

theorem nodeArgSmaller {tag i : Nat} {args : List Nat} (h : i ∈ args) : i < node tag args :=
  Nat.lt_trans (encodedArgSmaller h) (pairSndSmaller _ _)

def number : NumTm → Nat
  | .var i => node 0 [i]
  | .zero => node 1 []
  | .succ a => node 2 [number a]
  | .add a b => node 3 [number a,number b]
  | .mul a b => node 4 [number a,number b]

def term : Tm → Nat
  | .num n => node 0 [number n]
  | .setVar s i => node 1 [s.level,i]

def form : Fm → Nat
  | .bot => node 0 []
  | .eq s l r => node 1 [s.level, term l, term r]
  | .mem s l r => node 2 [s.level, term l, term r]
  | .neg a => node 3 [form a]
  | .imp a b => node 4 [form a,form b]
  | .and a b => node 5 [form a,form b]
  | .or a b => node 6 [form a,form b]
  | .all s a => node 7 [s.level,form a]
  | .ex s a => node 8 [s.level,form a]

def seq (s : Seq) : Nat := pack [pack (s.ant.map form),pack (s.suc.map form)]

def ax : PAAxiom → Nat
  | .succNeZero => 0
  | .succInj => 1
  | .addZero => 2
  | .addSucc => 3
  | .mulZero => 4
  | .mulSucc => 5

def proof : Pf → Nat
  | .id a => node 0 [form a]
  | .botL => node 1 []
  | .wkL a p => node 2 [form a,proof p]
  | .wkR a p => node 3 [form a,proof p]
  | .ctrL p => node 4 [proof p]
  | .ctrR p => node 5 [proof p]
  | .unfocusL j p => node 6 [j,proof p]
  | .unfocusR j p => node 7 [j,proof p]
  | .cut a l r => node 8 [form a,proof l,proof r]
  | .negL p => node 9 [proof p]
  | .negR p => node 10 [proof p]
  | .impL l r => node 11 [proof l,proof r]
  | .impR p => node 12 [proof p]
  | .andL1 a p => node 13 [form a,proof p]
  | .andL2 b p => node 14 [form b,proof p]
  | .andR l r => node 15 [proof l,proof r]
  | .orL l r => node 16 [proof l,proof r]
  | .orR1 a p => node 17 [form a,proof p]
  | .orR2 b p => node 18 [form b,proof p]
  | .allL s a t p => node 19 [s.level,form a,term t,proof p]
  | .allR s a q p => node 20 [s.level,form a,seq q,proof p]
  | .exR s a t p => node 21 [s.level,form a,term t,proof p]
  | .exL s a q p => node 22 [s.level,form a,seq q,proof p]
  | .comp s a => node 23 [s.level,form a]
  | .ext s => node 24 [s.level]
  | .ind a => node 25 [form a]
  | .eqRefl s t => node 26 [s.level,term t]
  | .eqSubst s t u a => node 27 [s.level,term t,term u,form a]
  | .pa a => node 28 [ax a]

def root (r : Root) : Nat := pack [pack r.context, proof r.original]

def rootTag (p : Pf) : Nat := (decode (proof p-1)).1
def rigidSyntax : Pf → Bool
  | .id .. | .botL => true
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .andL1 _ p | .andL2 _ p | .impR p | .orR1 _ p | .orR2 _ p => rigidSyntax p
  | .cut _ l r | .andR l r | .impL l r | .orL l r => rigidSyntax l && rigidSyntax r
  | _ => false

theorem rigidSyntaxExact (p : Pf) : rigidSyntax p = true ↔ IsRigid p := by
  induction p <;> simp_all [rigidSyntax,IsRigid]

theorem admittedTag {p : Pf} (allowed : IsRigid p) : rootTag p < 19 := by
  cases p <;> simp_all [IsRigid,rootTag,proof,decodeNode]


/-- Bounded primitive recursion over a packed word. Canonical calls use
its numerical code as a sufficient cap; zero is the unique empty word. -/
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1, code =>
    if code = 0 then [] else
      let w := decode (code-1)
      w.1 :: unpack fuel w.2

theorem packLength (a : List Nat) : a.length ≤ pack a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons i a ih =>
    have h := pairSndSmaller i (pack a)
    change a.length+1 ≤ encode i (pack a)+1
    omega

theorem unpackPack (xs : List Nat) (fuel : Nat) (enough : xs.length ≤ fuel) :
    unpack fuel (pack xs) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons i l ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      change List.length l+1 ≤ fuel+1 at enough
      have sub := ih fuel (by omega)
      simp only [pack,unpack,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,decoded,sub]

def shape (code : Nat) : Nat × List Nat :=
  let raw := decode (code-1)
  (raw.1, unpack raw.2 raw.2)

theorem shapeNode (tag : Nat) (args : List Nat) : shape (node tag args) = (tag,args) := by
  unfold shape
  rw [decodeNode]
  change (tag,unpack (pack args) (pack args)) = (tag,args)
  rw [unpackPack _ _ (packLength args)]

/-- Counts exactly source proof nodes after checking the permitted
head/arity grammar, but does not bless formula payloads or conclude infer.
Fuel is over proper numerical subcodes, not an actual evaluation bound. -/
def rigidNodesCoded : Nat → Nat → Option Nat
  | 0,_ => none
  | fuel+1, c =>
    if c = 0 then none else
    let one (p : Nat) := (rigidNodesCoded fuel p).map (· + 1)
    let two (l r : Nat) := do
      let v ← rigidNodesCoded fuel l
      let w ← rigidNodesCoded fuel r
      pure (v+w+1)
    match shape c with
    | (0,[_]) | (1,[]) => some 1
    | (2,[_,p]) | (3,[_,p]) | (6,[_,p]) | (7,[_,p])
    | (13,[_,p]) | (14,[_,p]) | (17,[_,p]) | (18,[_,p]) => one p
    | (4,[p]) | (5,[p]) | (9,[p]) | (10,[p]) | (12,[p]) => one p
    | (8,[_,l,r]) | (11,[l,r]) | (15,[l,r]) | (16,[l,r]) => two l r
    | _ => none

theorem nodePositive (tag : Nat) (args : List Nat) : 0 < node tag args := Nat.succ_pos _

theorem proofPositive (p : Pf) : 0 < proof p := by
  cases p <;> exact nodePositive _ _

theorem codedNodesStep (n k : Nat) (args : List Nat) :
    rigidNodesCoded (n+1) (node k args) =
      let one (p : Nat) := (rigidNodesCoded n p).map (· + 1)
      let two (l r : Nat) := do
        let v ← rigidNodesCoded n l
        let w ← rigidNodesCoded n r
        pure (v+w+1)
      match (k,args) with
      | (0,[_]) | (1,[]) => some 1
      | (2,[_,p]) | (3,[_,p]) | (6,[_,p]) | (7,[_,p])
      | (13,[_,p]) | (14,[_,p]) | (17,[_,p]) | (18,[_,p]) => one p
      | (4,[p]) | (5,[p]) | (9,[p]) | (10,[p]) | (12,[p]) => one p
      | (8,[_,l,r]) | (11,[l,r]) | (15,[l,r]) | (16,[l,r]) => two l r
      | _ => none := by
  simp only [rigidNodesCoded,show node k args ≠ 0 from Nat.ne_of_gt (nodePositive _ _),
    ite_false,shapeNode]

theorem codedNodesExact (p : Pf) (admitted : IsRigid p)
    (cap : Nat) (bound : proof p ≤ cap) :
    rigidNodesCoded cap (proof p) = some (nodes p) := by
  induction p generalizing cap with
  | id a =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      exact codedNodesStep fuel 0 [form a]
  | botL =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      exact codedNodesStep fuel 1 []
  | wkL a p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 2 [form a,proof p] := nodeArgSmaller (by simp)
      change node 2 [form a,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | wkR a p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 3 [form a,proof p] := nodeArgSmaller (by simp)
      change node 3 [form a,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | ctrL p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 4 [proof p] := nodeArgSmaller (by simp)
      change node 4 [proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | ctrR p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 5 [proof p] := nodeArgSmaller (by simp)
      change node 5 [proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | unfocusL i p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 6 [i,proof p] := nodeArgSmaller (by simp)
      change node 6 [i,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | unfocusR i p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 7 [i,proof p] := nodeArgSmaller (by simp)
      change node 7 [i,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | cut a p q ih jh =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 8 [form a,proof p,proof q] := nodeArgSmaller (by simp)
      have rsmall : proof q < node 8 [form a,proof p,proof q] := nodeArgSmaller (by simp)
      change node 8 [form a,proof p,proof q] ≤ fuel+1 at bound
      have child := ih admitted.1 fuel (by omega : proof p ≤ fuel)
      have other := jh admitted.2 fuel (by omega : proof q ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child,other] <;> rfl
  | negL p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 9 [proof p] := nodeArgSmaller (by simp)
      change node 9 [proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | negR p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 10 [proof p] := nodeArgSmaller (by simp)
      change node 10 [proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | impL p q ih jh =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 11 [proof p,proof q] := nodeArgSmaller (by simp)
      have rsmall : proof q < node 11 [proof p,proof q] := nodeArgSmaller (by simp)
      change node 11 [proof p,proof q] ≤ fuel+1 at bound
      have child := ih admitted.1 fuel (by omega : proof p ≤ fuel)
      have other := jh admitted.2 fuel (by omega : proof q ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child,other] <;> rfl
  | impR p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 12 [proof p] := nodeArgSmaller (by simp)
      change node 12 [proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | andL1 a p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 13 [form a,proof p] := nodeArgSmaller (by simp)
      change node 13 [form a,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | andL2 a p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 14 [form a,proof p] := nodeArgSmaller (by simp)
      change node 14 [form a,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | andR p q ih jh =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 15 [proof p,proof q] := nodeArgSmaller (by simp)
      have rsmall : proof q < node 15 [proof p,proof q] := nodeArgSmaller (by simp)
      change node 15 [proof p,proof q] ≤ fuel+1 at bound
      have child := ih admitted.1 fuel (by omega : proof p ≤ fuel)
      have other := jh admitted.2 fuel (by omega : proof q ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child,other] <;> rfl
  | orL p q ih jh =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 16 [proof p,proof q] := nodeArgSmaller (by simp)
      have rsmall : proof q < node 16 [proof p,proof q] := nodeArgSmaller (by simp)
      change node 16 [proof p,proof q] ≤ fuel+1 at bound
      have child := ih admitted.1 fuel (by omega : proof p ≤ fuel)
      have other := jh admitted.2 fuel (by omega : proof q ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child,other] <;> rfl
  | orR1 a p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 17 [form a,proof p] := nodeArgSmaller (by simp)
      change node 17 [form a,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | orR2 a p ih =>
    have hp := Nat.lt_of_lt_of_le (proofPositive _) bound
    cases cap with
    | zero => omega
    | succ fuel =>
      have lsmall : proof p < node 18 [form a,proof p] := nodeArgSmaller (by simp)
      change node 18 [form a,proof p] ≤ fuel+1 at bound
      have child := ih admitted fuel (by omega : proof p ≤ fuel)
      simp only [proof,nodes,codedNodesStep,child] <;> rfl
  | allL | allR | exR | exL | comp | ext | ind | eqRefl | eqSubst | pa =>
    exact False.elim admitted

#print axioms codedNodesExact

#print axioms unpackPack
#print axioms shapeNode
#print axioms codedNodesStep

#print axioms cellExact
#print axioms nodeArgSmaller
#print axioms rigidSyntaxExact
#print axioms admittedTag
end Aperture.Tier.RigidLazyCompiler.SourceCodes
