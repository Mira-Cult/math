
import ParameterFreeReaders.ObjectID
import ParameterFreeReaders.RowRealizability

namespace ParameterFreeReaders.ObjectID

/-- Finite proof data, rather than merely a Prop-valued derivability
assertion. The weakening constructor has a computed finite index
roster determined by its source and target context. -/
inductive Proof : List Formula → Formula → Type where
  | hyp {Γ p} (i : Nat) : Γ[i]?=some p → Proof Γ p
  | impI {Γ p q} : Proof (p::Γ) q → Proof Γ (.imp p q)
  | impE {Γ p q} : Proof Γ (.imp p q) → Proof Γ p → Proof Γ q
  | allI {Γ p} : Proof (Γ.map Formula.shift) p → Proof Γ (.all p)
  | allE {Γ p} (v : Nat) : Proof Γ (.all p) → Proof Γ (p.inst v)
  | allENum {Γ p} (n : Nat) : Proof Γ (.all p) → Proof Γ (p.atNumeral n)
  | shiftVars {Γ p} : Proof Γ p → Proof (Γ.map Formula.shift) p.shift
  | weaken {Γ Δ p} : (∀ q∈Γ,q∈Δ) → Proof Γ p → Proof Δ p

def findIndex (p : Formula) : List Formula → Nat
  | [] => 0
  | q::Γ => if p=q then 0 else findIndex p Γ+1

theorem findIndexExact {p : Formula} {Γ : List Formula} (h : p∈Γ) :
    Γ[findIndex p Γ]?=some p := by
  induction Γ with
  | nil => simp at h
  | cons q Γ ih =>
    by_cases he : p=q
    · subst q; simp [findIndex]
    · have hp : p∈Γ := by simpa [he] using h
      simp [findIndex,he,ih hp]

/-- Reify a context-membership premise by a *computable* first matching
index. No choice or proof search is used by later compilation. -/
def Proof.hypMem {Γ p} (h : p∈Γ) : Proof Γ p := .hyp (findIndex p Γ) (findIndexExact h)

theorem Proof.derives {Γ p} (d : Proof Γ p) : Derives Γ p := by
  induction d with
  | hyp i h =>
    exact .hyp (List.mem_of_getElem? h)
  | impI _ ih => exact .impI ih
  | impE _ _ ih ie => exact .impE ih ie
  | allI _ ih => exact .allI ih
  | allE v _ ih => exact .allE v ih
  | allENum n _ ih => exact .allENum n ih
  | shiftVars _ ih => exact .shiftVars ih
  | weaken h _ ih => exact .weaken h ih

def Formula.readerType (atomTy : Nat → Ty) : Formula → Ty
  | .atom i _ => atomTy i
  | .bot => .nat
  | .imp p q => .arr (p.readerType atomTy) (q.readerType atomTy)
  | .all p => .arr .nat (p.readerType atomTy)

theorem Formula.readerTypeRename (atomTy : Nat → Ty) (p : Formula) (r : Nat → Nat) :
    (p.rename r).readerType atomTy=p.readerType atomTy := by
  induction p generalizing r with
  | atom | bot => rfl
  | imp p q ip iq => simp [Formula.rename,Formula.readerType,ip,iq]
  | all p ih => simp [Formula.rename,Formula.readerType,ih]

theorem Formula.readerTypeSubst (p : Formula) (s : Nat → Argument) (A : Nat → Ty) :
    (p.subst s).readerType A=p.readerType A := by
  induction p generalizing s with
  | atom | bot => rfl
  | imp p q ip iq => simp [Formula.subst,Formula.readerType,ip,iq]
  | all p ih => simp [Formula.subst,Formula.readerType,ih]

theorem Formula.readerTypePF (atomTy : Nat → Ty) (h : ∀ i, (atomTy i).parameterFree)
    (p : Formula) : (p.readerType atomTy).parameterFree := by
  induction p with
  | atom i => exact h i
  | bot => trivial
  | imp p q ip iq => exact ⟨ip,iq⟩
  | all p ih => exact ⟨True.intro,ih⟩

/-- Compiler is structural recursion on finite object proof data.
The two index maps locate numerical variables and proof assumptions
in the actual CBV environment. Logical weakening is compiled by
reindexing the finite source context, not by a runtime proof checker. -/
def Proof.compile {Γ : List Formula} {p : Formula} (d : Proof Γ p)
    (numVar proofVar : Nat → Nat) : Term :=
  match d with
  | .hyp i _ => .var (proofVar i)
  | .impI h => .lam (h.compile (Nat.succ ∘ numVar) (fun i => match i with
      | 0 => 0 | j+1 => proofVar j+1))
  | .impE f x => .app (f.compile numVar proofVar) (x.compile numVar proofVar)
  | .allI h => .lam (h.compile (fun i => match i with
      | 0 => 0 | j+1 => numVar j+1) (Nat.succ ∘ proofVar))
  | .allE v h => .app (h.compile numVar proofVar) (.var (numVar v))
  | .allENum n h => .app (h.compile numVar proofVar) (.num n)
  | .shiftVars h => h.compile (numVar ∘ Nat.succ) proofVar
  | @Proof.weaken Γ Δ _ _ h =>
    h.compile numVar (fun i => proofVar (findIndex ((Γ[i]?).getD .bot) Δ))

/-- The finite numerical-variable demand of the proof's executable
compiler, counting only indices actually read by the generated term.
Unbound numerical parameters in formulas remain semantic parameters. -/
def Proof.need {Γ p} (d : Proof Γ p) : Nat :=
  match d with
  | .hyp _ _ => 0
  | .impI h => h.need
  | .impE f x => max f.need x.need
  | .allI h => h.need-1
  | .allE v h => max h.need (v+1)
  | .allENum _ h => h.need
  | .shiftVars h => h.need+1
  | .weaken _ h => h.need

def TypedEnv (atomTy : Nat → Ty) (Γ : List Formula) (types : List Ty)
    (numVar proofVar : Nat → Nat) (n : Nat) : Prop :=
  (∀ i, i<n → types[numVar i]?=some Ty.nat) ∧
  ∀ i p, Γ[i]?=some p → types[proofVar i]?=some (p.readerType atomTy)

theorem Proof.compileTyped {Γ p} (d : Proof Γ p) (atomTy : Nat → Ty)
    (hpf : ∀ i, (atomTy i).parameterFree) (types : List Ty)
    (numVar proofVar : Nat → Nat) (henv : TypedEnv atomTy Γ types numVar proofVar d.need) :
    Typed types (d.compile numVar proofVar) (p.readerType atomTy) := by
  induction d generalizing types numVar proofVar with
  | hyp i h => exact .var (henv.2 i _ h) (Formula.readerTypePF _ hpf _)
  | impI d ih =>
    apply Typed.lam (Formula.readerTypePF _ hpf _)
    apply ih
    constructor
    · intro i hi; exact henv.1 i hi
    · intro i p hp
      cases i with
      | zero =>
        simp at hp
        subst p
        rfl
      | succ i => exact henv.2 i p hp
  | impE d e ih ie =>
    apply Typed.app
    · apply ih
      exact ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),henv.2⟩
    · apply ie
      exact ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)),henv.2⟩
  | @allI G p d ih =>
    change Typed types (.lam (d.compile _ _)) (.arr .nat (p.readerType atomTy))
    apply Typed.lam (show Ty.nat.parameterFree from True.intro)
    apply ih
    constructor
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        apply henv.1 i
        change i < d.need-1
        omega
    · intro i q hq
      rw [List.getElem?_map] at hq
      cases he : G[i]? with
      | none => simp [he] at hq
      | some p =>
        simp [he] at hq
        subst q
        rw [Formula.shift,Formula.readerTypeRename]
        exact henv.2 i p he
  | @allE G p v d ih =>
    change Typed types (.app (d.compile numVar proofVar) (.var (numVar v)))
      ((p.inst v).readerType atomTy)
    rw [Formula.inst,Formula.readerTypeRename]
    exact .app (ih _ _ _ ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),henv.2⟩)
      (.var (henv.1 v (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))) True.intro)
  | @allENum G p n d ih =>
    change Typed types (.app (d.compile numVar proofVar) (.num n)) ((p.atNumeral n).readerType atomTy)
    rw [Formula.atNumeral,Formula.readerTypeSubst]
    exact .app (ih _ _ _ henv) .num
  | @shiftVars G p d ih =>
    change Typed types (d.compile (numVar ∘ Nat.succ) proofVar) (p.shift.readerType atomTy)
    rw [Formula.shift,Formula.readerTypeRename]
    apply ih
    constructor
    · intro i hi; exact henv.1 (i+1) (Nat.succ_lt_succ hi)
    · intro i p hp
      have hq : (G.map Formula.shift)[i]? = some p.shift := by
        rw [List.getElem?_map,hp]; rfl
      simpa [Formula.shift,Formula.readerTypeRename] using henv.2 i p.shift hq
  | weaken h d ih =>
    apply ih
    constructor
    · exact henv.1
    · intro i p hp
      simp only [hp,Option.getD_some]
      exact henv.2 _ _ (findIndexExact (h p (List.mem_of_getElem? hp)))

#print axioms Proof.compileTyped

end ParameterFreeReaders.ObjectID



namespace ParameterFreeReaders.ObjectID
open RowRealizability

def argNat (ν : Nat → Nat) : Argument → Nat
  | .var i => ν i
  | .lit n => n

def numExtend (n : Nat) (ν : Nat → Nat) : Nat → Nat
  | 0 => n
  | i+1 => ν i

abbrev AtomReal := Nat → List Nat → Candidate

def Formula.real (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat) : Formula → Candidate
  | .atom i xs => A i (xs.map (argNat ν))
  | .bot => R
  | .imp p q => Arr op (p.real op R A ν) (q.real op R A ν)
  | .all p => NumAll op (fun n => p.real op R A (numExtend n ν))

theorem argNatRename (ν r : Nat → Nat) (a : Argument) :
    argNat ν (a.rename r) = argNat (ν ∘ r) a := by cases a <;> rfl

theorem Formula.realRename (op : Op) (R : Candidate) (A : AtomReal)
    (ν r : Nat → Nat) (p : Formula) :
    (p.rename r).real op R A ν=p.real op R A (ν ∘ r) := by
  induction p generalizing ν r with
  | atom => simp [Formula.rename,Formula.real,List.map_map,Function.comp_def,argNatRename]
  | bot => rfl
  | imp p q ip iq => simp [Formula.rename,Formula.real,ip,iq]
  | all p ih =>
    simp only [Formula.rename,Formula.real]
    congr 1
    funext n
    rw [ih]
    have e : numExtend n ν ∘ liftRen r = numExtend n (ν ∘ r) := by
      funext i; cases i <;> rfl
    rw [e]

theorem argNatSubst (ν : Nat → Nat) (s : Nat → Argument) (a : Argument) :
    argNat ν (a.subst s)=argNat (fun i => argNat ν (s i)) a := by cases a <;> rfl

theorem Formula.realSubst (p : Formula) (s : Nat → Argument) (op : Op)
    (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    (p.subst s).real op R A ν=p.real op R A (fun i => argNat ν (s i)) := by
  induction p generalizing ν s with
  | atom i xs => simp [Formula.subst,Formula.real,List.map_map,Function.comp_def,argNatSubst]
  | bot => rfl
  | imp p q ip iq => simp [Formula.subst,Formula.real,ip,iq]
  | all p ih =>
    simp only [Formula.subst,Formula.real]
    congr 1
    funext n
    rw [ih]
    have he : (fun i => argNat (numExtend n ν) (liftArgSub s i))=
        numExtend n (fun i => argNat ν (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change argNat (numExtend n ν) ((s i).rename Nat.succ)=argNat ν (s i)
        rw [argNatRename]
        rfl
    rw [he]

theorem Formula.realNumeral (p : Formula) (n : Nat) (op : Op)
    (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    (p.atNumeral n).real op R A ν=p.real op R A (numExtend n ν) := by
  rw [Formula.atNumeral,p.realSubst]
  congr 1
  funext i
  cases i <;> rfl

def RealEnv (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat)
    (Γ : List Formula) (e : List Value) (numVar proofVar : Nat → Nat) (n : Nat) : Prop :=
  (∀ i, i<n → e[numVar i]?=some (.num (ν i))) ∧
  ∀ i p, Γ[i]?=some p → ∃ v, e[proofVar i]?=some v ∧ p.real op R A ν v

/-- Semantic proof-to-reader compiler for this finite first-order
logical derivation core. Every actual proof assumption is supplied
with a realizing value; no derivability or WF premise is substituted
for the operational realization requirement. -/
theorem Proof.compileReal {Γ p} (d : Proof Γ p) (op : Op)
    (R : Candidate) (A : AtomReal) (ν : Nat → Nat) (e : List Value)
    (numVar proofVar : Nat → Nat) (henv : RealEnv op R A ν Γ e numVar proofVar d.need) :
    RealComp op (p.real op R A ν) (d.compile numVar proofVar) e := by
  induction d generalizing ν e numVar proofVar with
  | hyp i h =>
    obtain ⟨v,hv,hr⟩ := henv.2 i _ h
    exact evalVar hv hr
  | impI d ih =>
    apply evalLam
    intro a ha
    apply ih
    constructor
    · intro i hi; exact henv.1 i hi
    · intro i p hp
      cases i with
      | zero =>
        simp at hp
        subst p
        exact ⟨a,rfl,ha⟩
      | succ i => exact henv.2 i p hp
  | impE d f ih jf =>
    apply evalApp
    · apply ih
      exact ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),henv.2⟩
    · apply jf
      exact ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)),henv.2⟩
  | @allI G p d ih =>
    apply evalNumLam
    intro n
    apply ih
    constructor
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        apply henv.1 i
        change i < d.need-1
        omega
    · intro i q hq
      rw [List.getElem?_map] at hq
      cases he : G[i]? with
      | none => simp [he] at hq
      | some p =>
        simp [he] at hq
        subst q
        rw [Formula.shift,Formula.realRename]
        have e' : numExtend n ν ∘ Nat.succ=ν := rfl
        rw [e']
        exact henv.2 i p he
  | @allE G p v d ih =>
    change RealComp op ((p.inst v).real op R A ν)
      (.app (d.compile numVar proofVar) (.var (numVar v))) e
    rw [Formula.inst,Formula.realRename]
    have e' : ν ∘ instRen v = numExtend (ν v) ν := by funext i; cases i <;> rfl
    rw [e']
    exact evalNumApp (ih _ _ _ _ ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),henv.2⟩)
      (.var (henv.1 v (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))))
  | @allENum G p n d ih =>
    change RealComp op ((p.atNumeral n).real op R A ν) (.app (d.compile numVar proofVar) (.num n)) e
    rw [p.realNumeral]
    exact evalNumApp (ih _ _ _ _ henv) .num
  | @shiftVars G p d ih =>
    change RealComp op (p.shift.real op R A ν) (d.compile (numVar ∘ Nat.succ) proofVar) e
    rw [Formula.shift,Formula.realRename]
    apply ih
    constructor
    · intro i hi; exact henv.1 (i+1) (Nat.succ_lt_succ hi)
    · intro i p hp
      have hq : (G.map Formula.shift)[i]?=some p.shift := by
        rw [List.getElem?_map,hp]; rfl
      simpa [Formula.shift,Formula.realRename] using henv.2 i p.shift hq
  | weaken h d ih =>
    apply ih
    constructor
    · exact henv.1
    · intro i p hp
      simp only [hp,Option.getD_some]
      exact henv.2 _ _ (findIndexExact (h p (List.mem_of_getElem? hp)))

#print axioms Proof.compileReal

end ParameterFreeReaders.ObjectID



namespace ParameterFreeReaders.ObjectID
namespace ProofData

def shift {Γ p} (d : Proof Γ p) :
    Proof (Γ.map Formula.shift) p.shift := .shiftVars d

def weakenLeft {Γ p q} (d : Proof Γ p) : Proof (q::Γ) p :=
  .weaken (fun _a ha => List.mem_cons_of_mem _ ha) d

def openShifted {Γ p} (d : Proof Γ (.all p)) : Proof (Γ.map Formula.shift) p := by
  have h := shift d
  change Proof (Γ.map Formula.shift) (.all (p.rename (liftRen Nat.succ))) at h
  have he := Proof.allE 0 h
  rwa [Formula.shift_all_inst] at he

def progressSelf (Γ : List Formula) (M L : Formula) :
    Proof Γ (progress M L M) :=
  .allI (.impI (.impI (.hypMem (by simp))))

/-- A closed row is contained in its guard, as a literal derivation
using the leastness instance with Q=M. -/
def rowSubset (M L W : Formula) :
    Proof [leastness M L W M] (subset W M) :=
  .impE (show Proof [leastness M L W M] (.imp (progress M L M) (subset W M)) from .hypMem (by simp [leastness])) (progressSelf _ M L)

def openedIn {Γ p} (h : Proof Γ (Formula.all p).shift) : Proof Γ p := by
  change Proof Γ (.all (p.rename (liftRen Nat.succ))) at h
  have he := Proof.allE 0 h
  rwa [Formula.shift_all_inst] at he

def openedTwiceIn {Γ p} (h : Proof Γ (Formula.all p).shift.shift) :
    Proof Γ (underY p) := by
  change Proof Γ (.all ((p.rename (liftRen Nat.succ)).rename (liftRen Nat.succ))) at h
  have he := Proof.allE 0 h
  rwa [twice_open] at he

/-- Literal derivation of progressivity for Q = W → P under the two
premises W⊆M and progressivity of P on W. Every quantifier operation
below is a checked object-calculus inference. -/
def rowProgress (M L W P : Formula) :
    Proof [subset W M,progress W L P] (progress M L (.imp W P)) := by
  unfold progress at ⊢
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  apply Proof.impI
  let Γx := [W,predecessors M L (.imp W P),M,
    (subset W M).shift,(progress W L P).shift]
  change Proof Γx P
  have hp : Proof Γx (.imp W (.imp (predecessors W L P) P)) :=
    openedIn (show Proof Γx (Formula.all (.imp W (.imp (predecessors W L P) P))).shift from
      .hypMem (by simp [Γx,progress]))
  have hw : Proof Γx W := .hypMem (by simp [Γx])
  apply Proof.impE (Proof.impE hp hw)
  unfold predecessors
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  let Γy := underY W :: L :: Γx.map Formula.shift
  change Proof Γy (underY P)
  have hpre : Proof Γy (.imp L (.imp (underY M) (underY (.imp W P)))) :=
    openedIn (show Proof Γy (predecessors M L (.imp W P)).shift from .hypMem (by simp [Γy,Γx]))
  have hinc : Proof Γy (.imp (underY W) (underY M)) := by
    have h := openedTwiceIn (show Proof Γy (subset W M).shift.shift from .hypMem (by simp [Γy,Γx]))
    exact h
  have hwy : Proof Γy (underY W) := .hypMem (by simp [Γy])
  have hly : Proof Γy L := .hypMem (by simp [Γy])
  have hmy : Proof Γy (underY M) := .impE hinc hwy
  have hq : Proof Γy (.imp (underY W) (underY P)) :=
    .impE (.impE hpre hly) hmy
  exact .impE hq hwy

def subsetContract {Γ W P} (h : Proof Γ (subset W (.imp W P))) :
    Proof Γ (subset W P) := by
  apply Proof.allI
  apply Proof.impI
  have h' : Proof (Γ.map Formula.shift) (.imp W (.imp W P)) := openShifted h
  have hr : Proof (W::Γ.map Formula.shift) (.imp W (.imp W P)) := weakenLeft h'
  exact .impE (.impE hr (.hypMem (by simp))) (.hypMem (by simp))

/-- An ordinary finite first-order derivation of transfinite induction
on an inductive row, from just the two explicit leastness instances.
The guard/comparison and predicate are literal formula templates.
No semantic well-foundedness premise is assumed. -/
def rowTI (M L W P : Formula) :
    Proof [leastness M L W M,leastness M L W (.imp W P)]
      (.imp (progress W L P) (subset W P)) := by
  apply Proof.impI
  let Γ := [progress W L P,leastness M L W M,leastness M L W (.imp W P)]
  change Proof Γ (subset W P)
  have hinc : Proof Γ (subset W M) := .weaken (by simp [Γ]) (rowSubset M L W)
  have hprogress : Proof Γ (progress M L (.imp W P)) := by
    -- Replace the first assumption of rowProgress by its derivation.
    have aux : Proof [subset W M,progress W L P] (progress M L (.imp W P)) :=
      rowProgress M L W P
    have implication : Proof [progress W L P] (.imp (subset W M) (progress M L (.imp W P))) := .impI aux
    exact .impE (.weaken (by simp [Γ]) implication) hinc
  have least : Proof Γ (.imp (progress M L (.imp W P)) (subset W (.imp W P))) :=
    .hypMem (by simp [Γ,leastness])
  exact subsetContract (.impE least hprogress)


/-- Data-producing counterpart of the literal row transfinite induction
derivation. This invokes the structural compiler on a finite syntax tree
built by the constructors above; no proof search occurs. -/
def rowTIReader (M L W P : Formula) (numVar proofVar : Nat → Nat) : Term :=
  (rowTI M L W P).compile numVar proofVar

#print axioms rowTIReader

end ProofData
end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- Closed proof compilation has an actual finite empty environment,
rather than a premise requiring infinitely many entries. -/
theorem Proof.compileClosedTyped {p : Formula} (d : Proof [] p)
    (hn : d.need=0) (atomTy : Nat → Ty) (hpf : ∀ i, (atomTy i).parameterFree) :
    Typed [] (d.compile id id) (p.readerType atomTy) := by
  apply d.compileTyped atomTy hpf [] id id
  constructor
  · intro i hi; rw [hn] at hi; omega
  · intro i p hp; simp at hp

theorem Proof.compileClosedReal {p : Formula} (d : Proof [] p)
    (hn : d.need=0) (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    RealComp op (p.real op R A ν) (d.compile id id) [] := by
  apply d.compileReal op R A ν [] id id
  constructor
  · intro i hi; rw [hn] at hi; omega
  · intro i p hp; simp at hp

/-- A concrete closed derivation reading a newly bound numeric
variable, then returning its conclusion assumption. -/
def quantifiedIdentity : Proof [] (.all (.imp (.atom 0 [.var 0]) (.atom 0 [.var 0]))) :=
  .allI (.impI (.hyp 0 rfl))

/-- This checked typing has no environment hypothesis. -/
theorem quantifiedIdentityTyped :
    Typed [] (quantifiedIdentity.compile id id) (.arr .nat (.arr .nat .nat)) :=
  quantifiedIdentity.compileClosedTyped rfl (fun _ => .nat) (fun _ => True.intro)

theorem quantifiedIdentityReal (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    RealComp op ((Formula.all (.imp (.atom 0 [.var 0]) (.atom 0 [.var 0]))).real op R A ν)
      (quantifiedIdentity.compile id id) [] :=
  quantifiedIdentity.compileClosedReal rfl op R A ν

#print axioms quantifiedIdentityTyped
#print axioms quantifiedIdentityReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- This checked proof actually reads the numerical variable: the
conclusion is obtained by specializing the universal assumption at it. -/
def quantifiedSpecialization :
    Proof [] (.all (.imp (.all (.atom 0 [.var 0])) (.atom 0 [.var 0]))) :=
  .allI (.impI (show Proof [Formula.all (.atom 0 [.var 0])] (Formula.inst (.atom 0 [.var 0]) 0) from
    .allE 0 (.hyp 0 rfl)))

theorem quantifiedSpecializationTyped :
    Typed [] (quantifiedSpecialization.compile id id)
      (.arr .nat (.arr (.arr .nat .nat) .nat)) :=
  quantifiedSpecialization.compileClosedTyped rfl (fun _ => .nat) (fun _ => True.intro)

/-- Discharge the two concrete leastness premises of one row proof. -/
def concreteRowTI :=
  let M := Formula.atom 0 [.var 0]
  let L := Formula.atom 1 [.var 0,.var 1]
  let W := Formula.atom 2 [.var 0]
  let P := Formula.atom 3 [.var 0]
  Proof.impI (Proof.impI (ProofData.rowTI M L W P))

theorem concreteRowTI_need : concreteRowTI.need=0 := by decide

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def concreteRowStatement : Formula :=
  let M := Formula.atom 0 [.var 0]
  let L := Formula.atom 1 [.var 0,.var 1]
  let W := Formula.atom 2 [.var 0]
  let P := Formula.atom 3 [.var 0]
  .imp (leastness M L W (.imp W P))
    (.imp (leastness M L W M) (.imp (progress W L P) (subset W P)))

/-- The actual closed row-TI proof, after discharge of leastness
premises, compiles into a typed term in the empty runtime context. -/
theorem concreteRowTITyped (atomTy : Nat → Ty) (hpf : ∀ i, (atomTy i).parameterFree) :
    Typed [] (concreteRowTI.compile id id) (concreteRowStatement.readerType atomTy) :=
  concreteRowTI.compileClosedTyped concreteRowTI_need atomTy hpf

theorem concreteRowTIReal (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    RealComp op (concreteRowStatement.real op R A ν) (concreteRowTI.compile id id) [] :=
  concreteRowTI.compileClosedReal concreteRowTI_need op R A ν

#print axioms quantifiedSpecializationTyped
#print axioms concreteRowTITyped
#print axioms concreteRowTIReal

end ParameterFreeReaders.ObjectID
