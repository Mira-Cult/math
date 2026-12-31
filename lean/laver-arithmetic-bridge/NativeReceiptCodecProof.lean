import NativeLongAskMacroReceipt
import NativeSelectionLaws
import ArithmeticCoding.Word
import GradedClocks.Internal.ApertureKB
namespace NativeLazyReceipt.ReceiptPairing
def diagPair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let p := diagPair n
    if p.2 = 0 then (0,p.1+1) else (p.1+1,p.2-1)

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem diagPair_sum (n : Nat) : (diagPair n).1 + (diagPair n).2 ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [diagPair]
    split
    · omega
    · omega

theorem diagPair_offset (n k : Nat) (h : diagPair n = (0,k)) :
    ∀ a, a≤k → diagPair (n+a) = (a,k-a) := by
  intro a
  induction a with
  | zero => simpa using h
  | succ a ih =>
    intro ha
    have e := ih (by omega)
    rw [Nat.add_succ,diagPair,e]
    simp
    have hne : k-a ≠ 0 := by omega
    rw [ite_eq_right hne]
    congr 1

theorem diagPair_triangle (k : Nat) : diagPair (triangle k) = (0,k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangle,Nat.add_succ,diagPair,diagPair_offset (triangle k) k ih k (by omega)]
    simp

end NativeLazyReceipt.ReceiptPairing
namespace NativeLazyReceipt
open NativeLongAsk
inductive SilentReceiptChain : Term → List SourceReceipt → Term → Prop where
 | nil (t : Term) : SilentReceiptChain t [] t
 | cons {t u v : Term} {r : SourceReceipt} {rs : List SourceReceipt} :
   r.before = t → r.after = u → r.ok = true → r.label = none →
   SilentReceiptChain u rs v → SilentReceiptChain t (r::rs) v
end NativeLazyReceipt
namespace NativeLongAsk.ReceiptProofPlan
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 2000000

def quiet (t : Term) : Bool := decide (sourceMode t ≠ 1)
def active (t : Term) : Bool := decide (sourceMode t = 2)

structure MacroCode where
  first : SourceReceipt
  rest : List SourceReceipt
  deriving DecidableEq, Repr

def checkSilent (t : Term) : List SourceReceipt → Option Term
  | [] => if quiet t then some t else none
  | r::rs => if r.before=t && r.ok && r.label.isNone then checkSilent r.after rs else none

def checkMacro (t : Term) (n : Nat) (c : MacroCode) : Option Term :=
  if quiet t && decide (c.first.before=t) && c.first.ok && decide (c.first.label=some n)
  then checkSilent c.first.after c.rest else none

theorem checkSilent_sound {t u rs} (h : checkSilent t rs=some u) :
    SilentReceiptChain t rs u ∧ quiet u=true := by
  induction rs generalizing t with
  | nil =>
    simp only [checkSilent] at h
    split at h
    · rename_i eq
      cases h
      exact ⟨.nil _,eq⟩
    · contradiction
  | cons r rs ih =>
    simp only [checkSilent] at h
    split at h
    · rename_i eq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at eq
      obtain ⟨chain,q⟩ := ih h
      exact ⟨.cons eq.1.1 rfl eq.1.2 eq.2 chain,q⟩
    · contradiction

theorem checkMacro_sound {t n c u} (h : checkMacro t n c=some u) :
    quiet t=true ∧ quiet u=true ∧ Selected t (some n) c.first.after ∧
      SilentReceiptChain c.first.after c.rest u := by
  unfold checkMacro at h
  split at h
  · rename_i eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
    obtain ⟨chain,qu⟩ := checkSilent_sound h
    have hs := c.first.sound eq.1.2
    rw [eq.1.1.2,eq.2] at hs
    exact ⟨eq.1.1.1,qu,hs,chain⟩
  · contradiction

end NativeLongAsk.ReceiptProofPlan
namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 2000000

inductive Tree where
  | atom : Nat → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def encNat : Nat → Tree := .atom
def decNat : Tree → Option Nat
  | .atom n => some n
  | _ => none
@[simp] theorem rtNat (n : Nat) : decNat (encNat n)=some n := rfl

def encKind : Kind → Tree
  | .star => .atom 0
  | .arr a b => .fork (encKind a) (.fork (encKind b) (.atom 1))
def decKind : Tree → Option (Kind)
  | .atom 0 => some (.star)
  | .fork (a) (.fork (b) (.atom 1)) => do
    let a ← decKind a
    let b ← decKind b
    return .arr a b
  | _ => none
@[simp] theorem rtKind (v : Kind) : decKind (encKind v)=some v := by
  induction v <;> simp_all [encKind,decKind]

def encTy : Ty → Tree
  | .var i => .fork (encNat i) (.atom 0)
  | .arr a b => .fork (encTy a) (.fork (encTy b) (.atom 1))
  | .all k b => .fork (encKind k) (.fork (encTy b) (.atom 2))
  | .lam k b => .fork (encKind k) (.fork (encTy b) (.atom 3))
  | .app f a => .fork (encTy f) (.fork (encTy a) (.atom 4))
def decTy : Tree → Option (Ty)
  | .fork (i) (.atom 0) => do
    let i ← decNat i
    return .var i
  | .fork (a) (.fork (b) (.atom 1)) => do
    let a ← decTy a
    let b ← decTy b
    return .arr a b
  | .fork (k) (.fork (b) (.atom 2)) => do
    let k ← decKind k
    let b ← decTy b
    return .all k b
  | .fork (k) (.fork (b) (.atom 3)) => do
    let k ← decKind k
    let b ← decTy b
    return .lam k b
  | .fork (f) (.fork (a) (.atom 4)) => do
    let f ← decTy f
    let a ← decTy a
    return .app f a
  | _ => none
@[simp] theorem rtTy (v : Ty) : decTy (encTy v)=some v := by
  induction v <;> simp_all [encTy,decTy]

def encTerm : Term → Tree
  | .var i => .fork (encNat i) (.atom 0)
  | .lam a b => .fork (encTy a) (.fork (encTerm b) (.atom 1))
  | .app f a => .fork (encTerm f) (.fork (encTerm a) (.atom 2))
  | .gen k b => .fork (encKind k) (.fork (encTerm b) (.atom 3))
  | .spec f a => .fork (encTerm f) (.fork (encTy a) (.atom 4))
  | .ask f => .fork (encTerm f) (.atom 5)
def decTerm : Tree → Option (Term)
  | .fork (i) (.atom 0) => do
    let i ← decNat i
    return .var i
  | .fork (a) (.fork (b) (.atom 1)) => do
    let a ← decTy a
    let b ← decTerm b
    return .lam a b
  | .fork (f) (.fork (a) (.atom 2)) => do
    let f ← decTerm f
    let a ← decTerm a
    return .app f a
  | .fork (k) (.fork (b) (.atom 3)) => do
    let k ← decKind k
    let b ← decTerm b
    return .gen k b
  | .fork (f) (.fork (a) (.atom 4)) => do
    let f ← decTerm f
    let a ← decTy a
    return .spec f a
  | .fork (f) (.atom 5) => do
    let f ← decTerm f
    return .ask f
  | _ => none
@[simp] theorem rtTerm (v : Term) : decTerm (encTerm v)=some v := by
  induction v <;> simp_all [encTerm,decTerm]

def encStep : StepCode → Tree
  | .beta => .atom 0
  | .typeBeta => .atom 1
  | .reply n => .fork (encNat n) (.atom 2)
  | .appL c => .fork (encStep c) (.atom 3)
  | .appR c => .fork (encStep c) (.atom 4)
  | .spec c => .fork (encStep c) (.atom 5)
  | .ask c => .fork (encStep c) (.atom 6)
def decStep : Tree → Option (StepCode)
  | .atom 0 => some (.beta)
  | .atom 1 => some (.typeBeta)
  | .fork (n) (.atom 2) => do
    let n ← decNat n
    return .reply n
  | .fork (c) (.atom 3) => do
    let c ← decStep c
    return .appL c
  | .fork (c) (.atom 4) => do
    let c ← decStep c
    return .appR c
  | .fork (c) (.atom 5) => do
    let c ← decStep c
    return .spec c
  | .fork (c) (.atom 6) => do
    let c ← decStep c
    return .ask c
  | _ => none
@[simp] theorem rtStep (v : StepCode) : decStep (encStep v)=some v := by
  induction v <;> simp_all [encStep,decStep]

def encLabel : Option Nat → Tree
  | .none => .atom 0
  | .some n => .fork (encNat n) (.atom 1)
def decLabel : Tree → Option (Option Nat)
  | .atom 0 => some (.none)
  | .fork (n) (.atom 1) => do
    let n ← decNat n
    return .some n
  | _ => none
@[simp] theorem rtLabel (v : Option Nat) : decLabel (encLabel v)=some v := by
  cases v <;> simp_all [encLabel,decLabel]

def encSource : SourceReceipt → Tree
  | .mk before after label code => .fork (encTerm before) (.fork (encTerm after) (.fork (encLabel label) (.fork (encStep code) (.atom 0))))
def decSource : Tree → Option (SourceReceipt)
  | .fork (before) (.fork (after) (.fork (label) (.fork (code) (.atom 0)))) => do
    let before ← decTerm before
    let after ← decTerm after
    let label ← decLabel label
    let code ← decStep code
    return .mk before after label code
  | _ => none
@[simp] theorem rtSource (v : SourceReceipt) : decSource (encSource v)=some v := by
  cases v <;> simp_all [encSource,decSource]

def encSources : List SourceReceipt → Tree
  | .nil => .atom 0
  | .cons r rs => .fork (encSource r) (.fork (encSources rs) (.atom 1))
def decSources : Tree → Option (List SourceReceipt)
  | .atom 0 => some (.nil)
  | .fork (r) (.fork (rs) (.atom 1)) => do
    let r ← decSource r
    let rs ← decSources rs
    return .cons r rs
  | _ => none
@[simp] theorem rtSources (v : List SourceReceipt) : decSources (encSources v)=some v := by
  induction v <;> simp_all [encSources,decSources]

def encMacro : MacroCode → Tree
  | .mk first rest => .fork (encSource first) (.fork (encSources rest) (.atom 0))
def decMacro : Tree → Option (MacroCode)
  | .fork (first) (.fork (rest) (.atom 0)) => do
    let first ← decSource first
    let rest ← decSources rest
    return .mk first rest
  | _ => none
@[simp] theorem rtMacro (v : MacroCode) : decMacro (encMacro v)=some v := by
  cases v <;> simp_all [encMacro,decMacro]

def treeCode : Tree → Nat
  | .atom n => 2*n
  | .fork a b => 2*(triangle (treeCode a + treeCode b) + treeCode a)+1

theorem diagCode (a b : Nat) : diagPair (triangle (a+b)+a)=(a,b) := by
  rw [diagPair_offset (triangle (a+b)) (a+b) (diagPair_triangle _) a (by omega)]
  simp

def treeDecode (n : Nat) : Tree :=
  if n%2=0 then .atom (n/2)
  else
    let ab := diagPair (n/2)
    have _h := diagPair_sum (n/2)
    .fork (treeDecode ab.1) (treeDecode ab.2)
termination_by n
decreasing_by all_goals omega

theorem tree_roundtrip (t : Tree) : treeDecode (treeCode t)=t := by
  induction t with
  | atom n =>
    rw [treeCode,treeDecode]
    simp
  | fork a b ha hb =>
    rw [treeCode,treeDecode]
    have hdiv : (2*(triangle (treeCode a + treeCode b)+treeCode a)+1)/2 = triangle (treeCode a + treeCode b)+treeCode a := by omega
    simp [hdiv,diagCode,ha,hb]

end NativeLongAsk.ReceiptProofPlan.Numeric
namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false

theorem batch_triangle (n : Nat) : Aperture.Batch.tri n=triangle n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Aperture.Batch.tri,NativeLazyReceipt.ReceiptPairing.triangle,ih,Nat.add_assoc]

theorem batch_diag (n : Nat) :
    Aperture.Batch.decode n = ((diagPair n).2,(diagPair n).1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Aperture.Batch.decode,ih,diagPair]
    cases e : diagPair n with
    | mk a b => cases b <;> rfl

theorem diagonal_inverse (n : Nat) :
    triangle ((diagPair n).1+(diagPair n).2)+(diagPair n).1=n := by
  have h:=Aperture.Batch.encoded n
  rw [batch_diag] at h
  simpa only [Aperture.Batch.encode,batch_triangle,Nat.add_comm] using h

theorem treeDecode_inverse (n : Nat) : treeCode (treeDecode n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [treeDecode]
    by_cases he:n%2=0
    · simp only [he,ite_true,treeCode]; omega
    · simp only [he,ite_false,treeCode]
      have hsum := diagPair_sum (n/2)
      rw [ih _ (by omega),ih _ (by omega),diagonal_inverse]
      omega

#print axioms treeDecode_inverse
end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

@[simp] theorem pure_option_some {A : Type} (x : A) : (pure x : Option A)=some x := rfl

theorem encNat_of_dec {t : Tree} {v : Nat} (h : decNat t=some v) : encNat v=t := by
  cases t <;> simp_all [decNat,encNat]

theorem encKind_of_dec {t : Tree} {v : Kind} (h : decKind t=some v) : encKind v=t := by
  induction t using decKind.induct generalizing v with
  | case1=>simp [decKind] at h; subst v; rfl
  | case2 a b ia ib=>
    simp only [decKind.eq_2,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨a',ha,b',hb,rfl⟩:=h
    rw [encKind,ia ha,ib hb]
  | case3 t h1 h2=>rw [decKind.eq_3 t h1 h2] at h; contradiction

theorem encTy_of_dec {t : Tree} {v : Ty} (h : decTy t=some v) : encTy v=t := by
  induction t using decTy.induct generalizing v with
  | case1 i=>
    simp only [decTy.eq_1,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨j,hj,rfl⟩:=h
    rw [encTy,encNat_of_dec hj]
  | case2 a b ia ib=>
    simp only [decTy.eq_2,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨a',ha,b',hb,rfl⟩:=h
    rw [encTy,ia ha,ib hb]
  | case3 k b ib=>
    simp only [decTy.eq_3,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨k',hk,b',hb,rfl⟩:=h
    rw [encTy,encKind_of_dec hk,ib hb]
  | case4 k b ib=>
    simp only [decTy.eq_4,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨k',hk,b',hb,rfl⟩:=h
    rw [encTy,encKind_of_dec hk,ib hb]
  | case5 f a iff ia=>
    simp only [decTy.eq_5,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨f',hf,a',ha,rfl⟩:=h
    rw [encTy,iff hf,ia ha]
  | case6 t h1 h2 h3 h4 h5=>rw [decTy.eq_6 t h1 h2 h3 h4 h5] at h; contradiction

theorem encTerm_of_dec {t : Tree} {v : Term} (h : decTerm t=some v) : encTerm v=t := by
  induction t using decTerm.induct generalizing v with
  | case1 i=>
    simp only [decTerm.eq_1,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨j,hj,rfl⟩:=h
    rw [encTerm,encNat_of_dec hj]
  | case2 a b ib=>
    simp only [decTerm.eq_2,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨a',ha,b',hb,rfl⟩:=h
    rw [encTerm,encTy_of_dec ha,ib hb]
  | case3 f a iff ia=>
    simp only [decTerm.eq_3,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨f',hf,a',ha,rfl⟩:=h
    rw [encTerm,iff hf,ia ha]
  | case4 k b ib=>
    simp only [decTerm.eq_4,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨k',hk,b',hb,rfl⟩:=h
    rw [encTerm,encKind_of_dec hk,ib hb]
  | case5 f a iff=>
    simp only [decTerm.eq_5,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨f',hf,a',ha,rfl⟩:=h
    rw [encTerm,iff hf,encTy_of_dec ha]
  | case6 f iff=>
    simp only [decTerm.eq_6,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨f',hf,rfl⟩:=h
    rw [encTerm,iff hf]
  | case7 t h1 h2 h3 h4 h5 h6=>rw [decTerm.eq_7 t h1 h2 h3 h4 h5 h6] at h; contradiction

#print axioms encNat_of_dec
#print axioms encKind_of_dec
#print axioms encTy_of_dec
#print axioms encTerm_of_dec
end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

theorem encStep_of_dec {t : Tree} {v : StepCode} (h : decStep t=some v) : encStep v=t := by
  induction t using decStep.induct generalizing v with
  | case1=>simp [decStep] at h; subst v; rfl
  | case2=>simp [decStep] at h; subst v; rfl
  | case3 n=>
    simp only [decStep.eq_3,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨i,hi,rfl⟩:=h
    rw [encStep,encNat_of_dec hi]
  | case4 c ic=>
    simp only [decStep.eq_4,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨c',hc,rfl⟩:=h
    rw [encStep,ic hc]
  | case5 c ic=>
    simp only [decStep.eq_5,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨c',hc,rfl⟩:=h
    rw [encStep,ic hc]
  | case6 c ic=>
    simp only [decStep.eq_6,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨c',hc,rfl⟩:=h
    rw [encStep,ic hc]
  | case7 c ic=>
    simp only [decStep.eq_7,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨c',hc,rfl⟩:=h
    rw [encStep,ic hc]
  | case8 t h1 h2 h3 h4 h5 h6 h7=>rw [decStep.eq_8 t h1 h2 h3 h4 h5 h6 h7] at h; contradiction

theorem encLabel_of_dec {t : Tree} {v : Option Nat} (h : decLabel t=some v) : encLabel v=t := by
  induction t using decLabel.fun_cases generalizing v with
  | case1=>simp [decLabel] at h; subst v; rfl
  | case2 n=>
    simp only [decLabel.eq_2,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨i,hi,rfl⟩:=h
    rw [encLabel,encNat_of_dec hi]
  | case3 t h1 h2=>rw [decLabel.eq_3 t h1 h2] at h; contradiction


end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

theorem encSource_of_dec {t : Tree} {v : SourceReceipt} (h : decSource t=some v) : encSource v=t := by
  induction t using decSource.fun_cases generalizing v with
  | case1 a b l c=>
    simp only [decSource.eq_1,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨a',ha,b',hb,l',hl,c',hc,rfl⟩:=h
    rw [encSource,encTerm_of_dec ha,encTerm_of_dec hb,encLabel_of_dec hl,encStep_of_dec hc]
  | case2 t h1=>rw [decSource.eq_2 t h1] at h; contradiction

theorem encSources_of_dec {t : Tree} {v : List SourceReceipt} (h : decSources t=some v) : encSources v=t := by
  induction t using decSources.induct generalizing v with
  | case1=>simp [decSources] at h; subst v; rfl
  | case2 a b ib=>
    simp only [decSources.eq_2,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨a',ha,b',hb,rfl⟩:=h
    rw [encSources,encSource_of_dec ha,ib hb]
  | case3 t h1 h2=>rw [decSources.eq_3 t h1 h2] at h; contradiction

theorem encMacro_of_dec {t : Tree} {v : MacroCode} (h : decMacro t=some v) : encMacro v=t := by
  induction t using decMacro.fun_cases generalizing v with
  | case1 a b=>
    simp only [decMacro.eq_1,Option.bind_eq_bind,Option.bind_eq_some_iff,pure_option_some,Option.some.injEq] at h
    obtain ⟨a',ha,b',hb,rfl⟩:=h
    rw [encMacro,encSource_of_dec ha,encSources_of_dec hb]
  | case2 t h1=>rw [decMacro.eq_2 t h1] at h; contradiction


end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk
open ReceiptProofPlan ReceiptProofPlan.Numeric
theorem quietMode (t : Term) : quiet t=true ↔ sourceMode t≠1 := by simp [quiet]
theorem activeMode (t : Term) : active t=true ↔ sourceMode t=2 := by simp [active]
end NativeLongAsk
