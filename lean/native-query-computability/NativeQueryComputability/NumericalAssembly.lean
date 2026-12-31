import NativeRawNumericalCompiler
import NativeQueryComputability.RawAssembly
import ArithmeticCodingMathlib.ComputableListFold
import ArithmeticCodingMathlib.SerialPRFold
import Mathlib.Computability.PartrecCode


/-! Universal machine kernels for assembling raw Church programs.
The kernels execute previously compiled finite code on term-list
arguments, rather than running the primitive-recursive numerical
function on numerical values. -/
namespace NativeQuery.RawPRMachineKernels
open NativeLongAsk (Term CN Ty)
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeRawChurchComputable NativeQuery.NativeRawChurchBuilders
open NativeQuery.NativeRawPRCompiler NativeQuery.NativeRawShifts
open Encodable Nat.Partrec Nat.Partrec.Code
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev Env := List Term
abbrev Machine := Nat.Partrec.Code

theorem parameterizedCode {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (f : A×B→Part C) (hf : Partrec f) :
    ∃ c : Machine, ∀ a b, eval (curry c (encode a)) (encode b) = (f (a,b)).map encode := by
  obtain ⟨c,hc⟩ := exists_code.mp hf
  refine ⟨c,fun a b=>?_⟩
  rw [eval_curry,hc]
  change (Part.bind (decode (α:=A×B) (encode (a,b))) fun v => (f v).map encode)=_
  simp

def evalTerm (c : Machine) (xs : Env) : Part Term :=
  (eval c (encode xs)).bind fun n=>(decode (α:=Term) n : Part Term)

theorem evalTermPartrec : Partrec₂ evalTerm := by
  change Partrec (fun p : Machine×Env=>evalTerm p.1 p.2)
  exact Partrec.bind (eval_part.comp Computable.fst (Computable.encode.comp Computable.snd))
    ((Computable.ofOption (Computable.decode.comp (Computable.snd : Computable (Prod.snd : (Machine×Env)×Nat→Nat)))).to₂)

theorem evalTermExact (c : Machine) (xs : Env) (r : Term)
    (h : eval c (encode xs)=Part.some (encode r)) : evalTerm c xs=Part.some r := by
  simp [evalTerm,h]

def get (xs : Env) (n : Nat) : Term := xs.getD n (v 0)
theorem getComputable : Computable₂ get := (Primrec.list_getD (v 0)).to_comp

def projectionCore (a : Nat × Env) : Part Term := Part.some (get a.2 a.1)
theorem projectionCorePartrec : Partrec projectionCore :=
  (getComputable.comp Computable.snd Computable.fst).partrec

def succCore (a : Unit × Env) : Part Term := Part.some (succRaw (get a.2 0))
theorem succCorePartrec : Partrec succCore :=
  (succComp (getComputable.comp Computable.snd (Computable.const 0))).partrec

/-- Process a list of child codes, retaining the shared input environment. -/
def evalChildrenUpTo (cs : List Machine) (xs : Env) (n : Nat) : Part Env :=
  n.rec (Part.some []) fun k ih => ih.bind fun acc =>
    (evalTerm (cs.getD k .zero) xs).map fun t=>acc++[t]
def evalChildren (cs : List Machine) (xs : Env) : Part Env := evalChildrenUpTo cs xs cs.length

theorem evalChildrenPartrec : Partrec₂ evalChildren := by
  change Partrec (fun p : List Machine×Env=>evalChildren p.1 p.2)
  let A := List Machine×Env
  have hstep : Partrec₂ (fun (a : A) (z : Nat×Env)=>
      (evalTerm (a.1.getD z.1 .zero) a.2).map fun t=>z.2++[t]) := by
    change Partrec (fun p : A×(Nat×Env)=> (evalTerm (p.1.1.getD p.2.1 .zero) p.1.2).map fun t=>p.2.2++[t])
    have h1 : Computable (fun p : A×(Nat×Env)=>p.1.1) := Computable.fst.comp Computable.fst
    have h2 : Computable (fun p : A×(Nat×Env)=>p.2.1) := Computable.fst.comp Computable.snd
    have h3 : Computable (fun p : A×(Nat×Env)=>p.1.2) := Computable.snd.comp Computable.fst
    have h := evalTermPartrec.comp ((Primrec.list_getD Code.zero).to_comp.comp h1 h2) h3
    exact h.map (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
  exact Partrec.nat_rec (Computable.list_length.comp Computable.fst) (Computable.const []).partrec hstep

theorem childrenExact (cs : List Machine) (xs : Env) (ys : Env)
    (len : cs.length=ys.length)
    (h : ∀ i : Fin cs.length, evalTerm cs[i] xs=Part.some (ys[i.val]'(by rw [←len]; exact i.isLt))) :
    evalChildren cs xs=Part.some ys := by
  have e : ∀ n≤cs.length, evalChildrenUpTo cs xs n=Part.some (ys.take n) := by
    intro n
    induction n with
    | zero=>intro _; rfl
    | succ n ih=>
      intro hn
      change (evalChildrenUpTo cs xs n).bind (fun acc=>(evalTerm (cs.getD n .zero) xs).map fun t=>acc++[t])=_
      rw [ih (n.le_succ.trans hn)]
      have hi : n<cs.length := by omega
      have th := h ⟨n,hi⟩
      simp only [List.getD, List.getElem?_eq_getElem hi,Option.getD_some] at *
      change evalTerm cs[n] xs=Part.some ys[n] at th
      rw [th]
      simp only [Part.bind_some,Part.map_some]
      rw [List.take_succ_eq_append_getElem]
  rw [evalChildren,e _ (Nat.le_refl _),len,List.take_length]

def compCore (a : (Machine×List Machine)×Env) : Part Term :=
  (evalChildren a.1.2 a.2).bind (evalTerm a.1.1)
theorem compCorePartrec : Partrec compCore :=
  Partrec.bind (evalChildrenPartrec.comp (Computable.snd.comp Computable.fst) Computable.snd)
    (evalTermPartrec.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂

#print axioms parameterizedCode
#print axioms evalTermPartrec
#print axioms evalChildrenPartrec
#print axioms childrenExact
#print axioms compCorePartrec
end NativeQuery.RawPRMachineKernels

namespace NativeQuery.RawPRMachineKernels
open NativeLongAsk (Term CN Ty)
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeRawChurchComputable NativeQuery.NativeRawChurchBuilders
open NativeQuery.NativeRawPRCompiler NativeQuery.NativeRawShifts NativeQuery.NativeChurchBuilders
open Encodable Nat.Partrec Nat.Partrec.Code
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem weakListComp : Computable (fun xs : Env=>xs.map weaken) := by
  have h : Computable (fun xs : Env=>xs.foldl (fun s t=>s++[weaken t]) []) :=
    Computable.listFoldl id (fun _=>[]) (fun _ s t=>s++[weaken t])
      Computable.id (Computable.const []) (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        (weakenComputable.comp (Computable.snd.comp Computable.snd)))
  refine h.of_eq fun xs=>?_ 
  have e : ∀ (l s : Env), l.foldl (fun s t=>s++[weaken t]) s=s++l.map weaken := by
    intro l s
    induction l generalizing s with
    | nil=>simp
    | cons x l ih=>simp [List.foldl_cons,ih,List.append_assoc]
  simpa using e xs []

def stepEnv (xs : Env) : Env := accumulator::index::xs.tail.map weaken

theorem stepEnvComp : Computable stepEnv :=
  Computable.list_cons.comp (Computable.const accumulator)
    (Computable.list_cons.comp (Computable.const index) (weakListComp.comp Primrec.list_tail.to_comp))

theorem stepEnvExact (xs : Fin (n+1)→Term) :
    stepEnv (List.ofFn xs)=List.ofFn (stepArguments xs) := by
  simp only [stepEnv,stepArguments,List.ofFn_succ,List.tail_cons,List.map_ofFn]
  congr 2

theorem recResultComp {A : Type} [Primcodable A] {count base stepBody : A→Term}
    (hc : Computable count) (hb : Computable base) (hs : Computable stepBody) :
    Computable (fun a=>recResult (count a) (base a) (stepBody a)) := by
  have cn := Computable.const (α:=A) CN
  have p := Computable.const (α:=A) (PairType CN CN)
  have s := pairComp cn cn (Computable.const (succRaw index)) hs
  exact sndComp cn cn (iterComp p hc (termLamPR.to_comp.comp p s)
    (pairComp cn cn (Computable.const (NativeLongAsk.numeral 0)) hb))

def recCore (a : (Machine×Machine)×Env) : Part Term :=
  (evalTerm a.1.1 a.2.tail).bind fun b=>
    (evalTerm a.1.2 (stepEnv a.2)).map fun h=>recResult (get a.2 0) b h

theorem recCorePartrec : Partrec recCore := by
  let A := (Machine×Machine)×Env
  have hb : Partrec (fun a : A=>evalTerm a.1.1 a.2.tail) :=
    evalTermPartrec.comp (Computable.fst.comp Computable.fst) (Primrec.list_tail.to_comp.comp Computable.snd)
  have hh : Partrec (fun p : A×Term=>evalTerm p.1.1.2 (stepEnv p.1.2)) :=
    evalTermPartrec.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (stepEnvComp.comp (Computable.snd.comp Computable.fst))
  have hr : Computable (fun p : (A×Term)×Term=>recResult (get p.1.1.2 0) p.1.2 p.2) :=
    recResultComp (getComputable.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.const 0))
      (Computable.snd.comp Computable.fst) Computable.snd
  exact Partrec.bind hb (hh.map hr.to₂).to₂

#print axioms recCorePartrec
#print axioms stepEnvExact
end NativeQuery.RawPRMachineKernels


/-! Compile literal numerical PR syntax to a code which assembles its
exact raw Church term on coded term-list arguments. The fixed machine
kernels are obtained once by the ordinary Kleene code theorem; the
assembly-code generator itself is primitive recursive. -/
namespace NativeQuery.RawPRMachineFold
open NativeLongAsk (Term CN)
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeRawChurchBuilders NativeQuery.NativeRawPRCompiler NativeQuery.RawPRMachineKernels
open Aperture.Bridge Aperture.Graded.PrimitiveDescent.Index Aperture.ComputabilityBridge
open Encodable Nat.Partrec Nat.Partrec.Code
open scoped NativeQuery.NativeSyntaxPrimcodable

structure Kernels where
  proj : Machine
  succ : Machine
  comp : Machine
  recN : Machine
  projExact : ∀ i xs, eval (curry proj (encode i)) (encode xs)=(projectionCore (i,xs)).map encode
  succExact : ∀ (u : Unit) xs, eval (curry succ (encode u)) (encode xs)=(succCore (u,xs)).map encode
  compExact : ∀ a xs, eval (curry comp (encode a)) (encode xs)=(compCore (a,xs)).map encode
  recExact : ∀ a xs, eval (curry recN (encode a)) (encode xs)=(recCore (a,xs)).map encode

theorem kernelsExist : Nonempty Kernels := by
  obtain ⟨p,hp⟩ := parameterizedCode projectionCore projectionCorePartrec
  obtain ⟨s,hs⟩ := parameterizedCode succCore succCorePartrec
  obtain ⟨c,hc⟩ := parameterizedCode compCore compCorePartrec
  obtain ⟨r,hr⟩ := parameterizedCode recCore recCorePartrec
  exact ⟨⟨p,s,c,r,hp,hs,hc,hr⟩⟩

def operations (k : Kernels) : FoldOps Machine where
  zero := Code.const (encode (NativeLongAsk.numeral 0))
  succ := curry k.succ (encode ())
  proj i := curry k.proj (encode i)
  comp _ f gs := curry k.comp (encode (f,gs))
  recN b h := curry k.recN (encode (b,h))

theorem operationsPrim (k : Kernels) : Primrec (operations k).fold := by
  apply FoldOps.foldPrim
  · exact primrec₂_curry.comp (Primrec.const k.proj) Primrec.encode
  · exact primrec₂_curry.comp (Primrec.const k.comp) (Primrec.encode.comp Primrec.snd)
  · exact primrec₂_curry.comp (Primrec.const k.recN) Primrec.encode

theorem getOfFn (xs : Fin n→Term) (i : Fin n) : get (List.ofFn xs) i.val=xs i := by
  simp [RawPRMachineKernels.get,List.getD,i.isLt]

theorem directExact (k : Kernels) {n : Nat} (p : PR n) (xs : Fin n→Term) :
    eval ((operations k).direct p) (encode (List.ofFn xs))=Part.some (encode (compileRaw p xs)) := by
  induction p with
  | zero=> simp [FoldOps.direct,operations,compileRaw]
  | succ=>
    rw [FoldOps.direct,operations]
    change eval (curry k.succ (encode ())) (encode (List.ofFn xs))=_
    rw [k.succExact]
    simp [succCore,compileRaw,RawPRMachineKernels.get]
  | proj i=>
    rw [FoldOps.direct,operations]
    change eval (curry k.proj (encode i.val)) (encode (List.ofFn xs))=_
    rw [k.projExact]
    simp [projectionCore,compileRaw,getOfFn]
  | comp f gs hf hg=>
    rw [FoldOps.direct,operations]
    let cs := List.ofFn fun i=>(operations k).direct (gs i)
    let ys := List.ofFn fun i=>compileRaw (gs i) xs
    change eval (curry k.comp (encode ((operations k).direct f,cs))) (encode (List.ofFn xs))=_
    rw [k.compExact]
    have hc : evalChildren cs (List.ofFn xs)=Part.some ys := by
      apply childrenExact cs _ ys (by simp [cs,ys])
      intro i
      apply evalTermExact
      simpa [cs,ys] using hg ⟨i.val,by simpa [cs] using i.isLt⟩ xs
    simp only [compCore,hc,Part.bind_some]
    have he : evalTerm ((operations k).direct f) ys=Part.some (compileRaw f (fun i=>compileRaw (gs i) xs)) :=
      evalTermExact _ _ _ (hf _)
    rw [he]
    rfl
  | recN b h hb hh=>
    rw [FoldOps.direct,operations]
    change eval (curry k.recN (encode ((operations k).direct b,(operations k).direct h))) (encode (List.ofFn xs))=_
    rw [k.recExact]
    have hb' : evalTerm ((operations k).direct b) (List.ofFn xs).tail=Part.some (compileRaw b (fun i=>xs i.succ)) := by
      rw [List.ofFn_succ,List.tail_cons]
      exact evalTermExact _ _ _ (hb _)
    have hh' : evalTerm ((operations k).direct h) (stepEnv (List.ofFn xs))=Part.some (compileRaw h (stepArguments xs)) := by
      rw [stepEnvExact]
      exact evalTermExact _ _ _ (hh _)
    simp only [recCore,hb',hh',Part.bind_some,Part.map_some,compileRaw]
    simp [RawPRMachineKernels.get,List.ofFn_succ]

theorem allPrograms : ∃ build : Nat→Machine, Primrec build ∧
    ∀ {n : Nat} (p : PR n) (xs : Fin n→Term),
      eval (build (serial p)) (encode (List.ofFn xs))=Part.some (encode (compileRaw p xs)) := by
  obtain ⟨k⟩ := kernelsExist
  exact ⟨(operations k).fold,operationsPrim k,fun p xs=>by rw [FoldOps.fold_serial]; exact directExact k p xs⟩

#print axioms allPrograms
#print axioms directExact
#print axioms operationsPrim
end NativeQuery.RawPRMachineFold

