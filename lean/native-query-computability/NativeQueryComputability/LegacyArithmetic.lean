import NativeQueryComputability.SourceCheckEvents
import GradedClocks.Internal.ApertureTierProofOracle
import ArithmeticCodingMathlib.SerialPRFold

/-! Shared elementary constructor-event templates and compositional
computability. These operate on the raw source event ABI only. -/
namespace NativeQuery.SourceEventTemplates
open Aperture.Tier (Ty)
open NativeQuery.SourceCheckEvents NativeQuery.AddressedTypeCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

abbrev Events := List Event
def callE (i j : Nat) : Events := [event 4 none none i j]
def retE (a : Ty) (i : Nat) : Events := [event 0 (direct a) none i]
def lamE (a b : Ty) (body : Events) : Events := body++[event 1 (direct a) (direct b)]
def bindE (a b : Ty) (p q : Events) : Events := p++q++[event 5 (direct a) (direct b)]
def andOpenE (a b : Ty) (i : Nat) (body : Events) : Events :=
  bindE (Ty.arr a (Ty.arr b Ty.ground)) Ty.ground (lamE a (Ty.arr b Ty.ground) (lamE b Ty.ground body)) (callE (i+1) 0)
def pairE (a b : Ty) (i j : Nat) : Events :=
  lamE (Ty.arr a (Ty.arr b Ty.ground)) Ty.ground
    (bindE (Ty.arr b Ty.ground) Ty.ground (callE 0 (i+1)) (callE 0 (j+2)))
def specE (j : Nat) (a b : Ty) (body : Events) : Events :=
  body++[event 8 (direct b) (specOperand j a)]
def genE (j : Nat) (a : Ty) (body : Events) : Events :=
  [event 9 none none j]++body++[event 10 none none j,event 7 (direct (.all j a)) none 0 j]

variable {X : Type} [Primcodable X]

theorem eventC {t : X→Nat} {a b : X→RawOperand} {i j k : X→Nat}
    (ht : Computable t) (ha : Computable a) (hb : Computable b) (hi : Computable i) (hj : Computable j) (hk : Computable k) :
    Computable (fun x=>event (t x) (a x) (b x) (i x) (j x) (k x)) :=
  ht.pair (ha.pair (hb.pair (hi.pair (hj.pair hk))))

theorem directC {a : X→Ty} (ha : Computable a) : Computable (fun x=>direct (a x)) :=
  Computable.option_some.comp (ha.pair (Computable.const none))

theorem specOperandComp : Computable₂ specOperand :=
  Computable₂.mk (((Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.option_some.comp (Primrec.snd.pair (Primrec.const none)))
    (Primrec.option_some.comp (Primrec.snd.pair (Primrec.option_some.comp (Primrec.pred.comp Primrec.fst))))).of_eq fun p=>by cases p.1 <;> rfl).to_comp)

theorem specOperandC {j : X→Nat} {a : X→Ty} (hj : Computable j) (ha : Computable a) :
    Computable (fun x=>specOperand (j x) (a x)) := specOperandComp.comp hj ha

theorem oneC {e : X→Event} (he : Computable e) : Computable (fun x=>[e x]) :=
  Computable.list_cons.comp he (Computable.const [])

theorem callC {i j : X→Nat} (hi : Computable i) (hj : Computable j) : Computable (fun x=>callE (i x) (j x)) :=
  oneC (eventC (Computable.const 4) (Computable.const none) (Computable.const none) hi hj (Computable.const 0))

theorem retC {a : X→Ty} {i : X→Nat} (ha : Computable a) (hi : Computable i) : Computable (fun x=>retE (a x) (i x)) :=
  oneC (eventC (Computable.const 0) (directC ha) (Computable.const none) hi (Computable.const 0) (Computable.const 0))

theorem lamC {a b : X→Ty} {es : X→Events} (ha : Computable a) (hb : Computable b) (he : Computable es) :
    Computable (fun x=>lamE (a x) (b x) (es x)) :=
  Computable.list_concat.comp he (eventC (Computable.const 1) (directC ha) (directC hb) (Computable.const 0) (Computable.const 0) (Computable.const 0))

theorem bindC {a b : X→Ty} {es fs : X→Events} (ha : Computable a) (hb : Computable b) (he : Computable es) (hf : Computable fs) :
    Computable (fun x=>bindE (a x) (b x) (es x) (fs x)) :=
  Computable.list_concat.comp (Computable.list_append.comp he hf)
    (eventC (Computable.const 5) (directC ha) (directC hb) (Computable.const 0) (Computable.const 0) (Computable.const 0))

theorem specC {j : X→Nat} {a b : X→Ty} {es : X→Events}
    (hj : Computable j) (ha : Computable a) (hb : Computable b) (he : Computable es) :
    Computable (fun x=>specE (j x) (a x) (b x) (es x)) :=
  Computable.list_concat.comp he (eventC (Computable.const 8) (directC hb) (specOperandC hj ha)
    (Computable.const 0) (Computable.const 0) (Computable.const 0))

theorem genC {j : X→Nat} {a : X→Ty} {es : X→Events}
    (hj : Computable j) (ha : Computable a) (he : Computable es) :
    Computable (fun x=>genE (j x) (a x) (es x)) := by
  refine (Computable.list_concat.comp (Computable.list_concat.comp (Computable.list_cons.comp
    (eventC (Computable.const 9) (Computable.const none) (Computable.const none) hj (Computable.const 0) (Computable.const 0)) he)
    (eventC (Computable.const 10) (Computable.const none) (Computable.const none) hj (Computable.const 0) (Computable.const 0)))
    (eventC (Computable.const 7) (directC (allPrim.to_comp.comp hj ha)) (Computable.const none) (Computable.const 0) hj (Computable.const 0))).of_eq ?_
  intro x
  simp [genE,List.append_assoc]

theorem fnC {a b : X→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>Ty.arr (a x) (b x)) :=
  arrPrim.to_comp.comp ha hb

end NativeQuery.SourceEventTemplates

/-! Erasure of the legacy arithmetic proof templates. The event stream
is the actual addressed constructor walk; no evaluator is run. -/
namespace NativeQuery.LegacyArithmeticEvents
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation level)
open Aperture.Tier.Native.Ask (Check legacy)
open Aperture.Pure.Oracle (E)
open Aperture.Bridge (PR)
open Aperture.Bridge.Arith (NatFlow)
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.SourceEventTemplates
abbrev G := Ty.ground
abbrev fn := Ty.arr
abbrev meth := fn G (fn G G)

def zeroE : Events := [event 2]
def succE (i : Nat) : Events := [event 3 none none i]
def recE (a : Ty) (i j l : Nat) : Events := [event 6 (direct a) none i j l]
def fillE (m : Nat) (a : Ty) (cs : Fin m → Nat→Events) (b : Events) : Events :=
  match m with
  | 0=>b
  | k+1=>fillE k a (fun i=>cs i.succ) (bindE G a (cs 0 k) b)

open Aperture.Bridge.Arith (checked emit fillChecked fill params bodySlots)

def arithE : {n : Nat}→PR n→(Fin n→Nat)→Events
  | _,.zero,_=>zeroE
  | _,.succ,v=>succE (v 0)
  | _,.proj i,v=>retE G (v i)
  | _,.comp (m:=m) f gs,v=>fillE m G (fun i k=>arithE (gs i) (fun j=>v j+k)) (arithE f Fin.val)
  | _,.recN b s,v=>bindE G G (arithE b (params v))
      (bindE meth G (lamE G (fn G G) (lamE G G (arithE s (bodySlots v))))
        (recE G 1 0 (v 0+2)))

variable {g n : Nat} (one : 1≤g)

theorem fillExact (m : Nat) (ps : Fin m→(Fin n→Nat)→E) (Γ : List Aperture.Syntax.Proper)
    (v : Fin n→Nat) (b : E) (hv : NatFlow Γ v)
    (hp : ∀ j Γ' v',NatFlow Γ' v'→Aperture.Pure.Oracle.Check Γ' (ps j v') Aperture.Bridge.Arith.N)
    (hb : Aperture.Pure.Oracle.Check (List.replicate m Aperture.Bridge.Arith.N++Γ) b Aperture.Bridge.Arith.N)
    (cs : Fin m→Nat→Events)
    (hc : ∀ j Γ' k (h : NatFlow Γ' (fun i=>v i+k)), events (legacy one (hp j Γ' (fun i=>v i+k) h))=cs j k) :
    events (legacy one (fillChecked m ps Γ v b hv hp hb))=fillE m G cs (events (legacy one hb)) := by
  induction m generalizing b with
  | zero=>rfl
  | succ m ih=>
    change events (legacy one (fillChecked m (fun i=>ps i.succ) Γ v _ hv
      (fun i=>hp i.succ) (.bind (hp 0 _ (fun i=>v i+m)
        (fun i=>(Aperture.Bridge.Arith.oldTy m _ _).trans (hv i))) hb))) = _
    rw [ih (fun i=>ps i.succ) _ (fun i=>hp i.succ) _ (fun i=>cs i.succ) (fun j Γ' k h=>hc j.succ Γ' k h)]
    change fillE m G (fun i=>cs i.succ)
      (bindE G G (events (legacy one (hp 0 _ (fun i=>v i+m) _))) (events (legacy one hb))) =
      fillE m G (fun i=>cs i.succ) (bindE G G (cs 0 m) (events (legacy one hb)))
    rw [hc]

theorem arithExact (p : PR n) (Γ : List Aperture.Syntax.Proper) (v : Fin n→Nat) (h : NatFlow Γ v) :
    events (legacy one (checked p Γ v h))=arithE p v := by
  induction p generalizing Γ with
  | zero=>rfl
  | succ=>rfl
  | proj=>rfl
  | @comp n m f gs hf hg=>
    change events (legacy one (fillChecked m (fun i=>emit (gs i)) Γ v _ h
      (fun i=>checked (gs i)) (checked f _ Fin.val (Aperture.Bridge.Arith.newTy _ _)))) = _
    rw [fillExact one m _ _ v _ h _ _ (fun i k=>arithE (gs i) (fun j=>v j+k))
      (fun j Γ' k h' => hg j Γ' (fun i=>v i+k) h')]
    rw [hf]
    rfl
  | recN b s hb hs=>
    let G0 := Aperture.Bridge.Arith.N
    change bindE G G (events (legacy one (checked b Γ (params v) (fun i=>h i.succ))))
      (bindE meth G (lamE G (fn G G) (lamE G G (events (legacy one
        (checked s (G0::G0::G0::Γ) (bodySlots v) (Aperture.Bridge.Arith.bodyTy h))))))
        (recE G 1 0 (v 0+2))) = _
    erw [hb,hs]
    rfl

#print axioms fillExact
#print axioms arithExact
end NativeQuery.LegacyArithmeticEvents

/-! Symbolic free-slot parameters for the legacy event compiler.
A constant remains constant under substitution, and a free slot can
be renamed or assigned a constant without traversing an indexed proof. -/
namespace NativeQuery.LegacySlotTemplates
open NativeQuery.LegacyArithmeticEvents NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.AddressedTypeCoding
open Aperture.Tier (Ty)
open Aperture.ComputabilityBridge
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
abbrev Slot := Option Nat × Nat
abbrev TEvent := Nat×RawOperand×RawOperand×Slot×Slot×Slot
abbrev Template := List TEvent

def constSlot (n : Nat) : Slot := (none,n)
def inputSlot (i k : Nat) : Slot := (some i,k)
def slotVal (v : Nat→Nat) (s : Slot) : Nat := (s.1.map v).getD 0+s.2
def subSlot (v : Nat→Slot) (s : Slot) : Slot :=
  match s.1 with |none=>s |some i=>((v i).1,(v i).2+s.2)

def tEvent (tag : Nat) (a b : RawOperand := none) (i j k : Slot := constSlot 0) : TEvent := (tag,a,b,i,j,k)
def tEval (v : Nat→Nat) (e : TEvent) : Event :=
  (e.1,e.2.1,e.2.2.1,slotVal v e.2.2.2.1,slotVal v e.2.2.2.2.1,slotVal v e.2.2.2.2.2)
def tSub (v : Nat→Slot) (e : TEvent) : TEvent :=
  (e.1,e.2.1,e.2.2.1,subSlot v e.2.2.2.1,subSlot v e.2.2.2.2.1,subSlot v e.2.2.2.2.2)
def evalT (v : Nat→Nat) (t : Template) := t.map (tEval v)
def subT (v : Nat→Slot) (t : Template) := t.map (tSub v)

theorem valSub (v : Nat→Nat) (u : Nat→Slot) (s : Slot) :
    slotVal v (subSlot u s)=slotVal (fun i=>slotVal v (u i)) s := by
  rcases s with ⟨q,k⟩
  cases q <;> simp [subSlot,slotVal,Nat.add_assoc]
theorem evalSub (v : Nat→Nat) (u : Nat→Slot) (t : Template) :
    evalT v (subT u t)=evalT (fun i=>slotVal v (u i)) t := by
  simp only [evalT,subT,List.map_map,Function.comp_def,tEval,tSub,valSub]
  rfl

def evalTFin {n : Nat} (v : Fin n→Nat) (t : Template) :=
  evalT (fun i=>if h:i<n then v ⟨i,h⟩ else 0) t

-- Primitive recursive operations under the selected finite codings.
variable {X : Type} [Primcodable X]
theorem subSlotPrim {u : X→Nat→Slot} (hu : Primrec₂ u) :
    Primrec (fun p : X×Slot=>subSlot (u p.1) p.2) := by
  let Y:=X×Slot
  have h : Primrec (fun p : Y×Nat=>u p.1.1 p.2) := hu.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.option_casesOn (Primrec.fst.comp (Primrec.snd : Primrec (fun p : Y=>p.2))) Primrec.snd
    ((Primrec.fst.comp h).pair (Primrec.nat_add.comp (Primrec.snd.comp h) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).of_eq
      fun p=>by rcases p with ⟨x,o,k⟩; cases o <;> rfl
theorem tSubPrim {u : X→Nat→Slot} (hu : Primrec₂ u) : Primrec (fun p : X×TEvent=>tSub (u p.1) p.2) := by
  let Y:=X×TEvent
  let e : Primrec (fun p : Y=>p.2) := Primrec.snd
  let h0:=Primrec.fst.comp e
  let ha:=Primrec.fst.comp (Primrec.snd.comp e)
  let hb:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp e))
  let ijk:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp e))
  let hi:=subSlotPrim hu |>.comp (Primrec.fst.pair (Primrec.fst.comp ijk))
  let hj:=subSlotPrim hu |>.comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp ijk)))
  let hk:=subSlotPrim hu |>.comp (Primrec.fst.pair (Primrec.snd.comp (Primrec.snd.comp ijk)))
  exact h0.pair (ha.pair (hb.pair (hi.pair (hj.pair hk))))
theorem subTPrim {u : X→Nat→Slot} (hu : Primrec₂ u) :
    Primrec (fun p : X×Template=>subT (u p.1) p.2) :=
  Primrec.list_map Primrec.snd ((tSubPrim hu).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂

theorem tEventPrim {a : X→Nat} {b c : X→RawOperand} {i j k : X→Slot}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun p=>tEvent (a p) (b p) (c p) (i p) (j p) (k p)) :=
  ha.pair (hb.pair (hc.pair (hi.pair (hj.pair hk))))
def bindT (a b : Ty) (p q : Template) : Template := p++q++[tEvent 5 (direct a) (direct b)]
def lamT (a b : Ty) (p : Template) : Template := p++[tEvent 1 (direct a) (direct b)]
def retT (a : Ty) (i : Slot) : Template := [tEvent 0 (direct a) none i]
def recT (a : Ty) (i j k : Slot) : Template := [tEvent 6 (direct a) none i j k]
def zeroT : Template := [tEvent 2]
def succT (i : Slot) : Template := [tEvent 3 none none i]
def callT (i j : Slot) : Template := [tEvent 4 none none i j]

theorem evalBind (v : Nat→Nat) (a b : Ty) (p q : Template) :
    evalT v (bindT a b p q)=bindE a b (evalT v p) (evalT v q) := by simp [evalT,bindT,bindE,tEval,tEvent,event,slotVal,constSlot]
theorem evalLam (v : Nat→Nat) (a b : Ty) (p : Template) :
    evalT v (lamT a b p)=lamE a b (evalT v p) := by simp [evalT,lamT,lamE,tEval,tEvent,event,slotVal,constSlot]
theorem evalRet (v : Nat→Nat) (a : Ty) (i : Slot) :
    evalT v (retT a i)=retE a (slotVal v i) := rfl
theorem evalRec (v : Nat→Nat) (a : Ty) (i j k : Slot) :
    evalT v (recT a i j k)=recE a (slotVal v i) (slotVal v j) (slotVal v k) := rfl
theorem evalSucc (v : Nat→Nat) (i : Slot) :
    evalT v (succT i)=succE (slotVal v i) := rfl
theorem evalCall (v : Nat→Nat) (i j : Slot) :
    evalT v (callT i j)=callE (slotVal v i) (slotVal v j) := rfl

def offset (k i : Nat) : Slot := inputSlot i k
def fixed (k i : Nat) : Slot := constSlot (i+k)
def skip (k i : Nat) : Slot := inputSlot (i+k) 0
def body (i : Nat) : Slot := if i=0 then constSlot 0 else if i=1 then constSlot 1 else inputSlot (i-1) 3

theorem offsetPrim : Primrec₂ offset := Primrec₂.mk ((Primrec.option_some.comp Primrec.snd).pair Primrec.fst)
theorem fixedPrim : Primrec₂ fixed := Primrec₂.mk ((Primrec.const none).pair (Primrec.nat_add.comp Primrec.snd Primrec.fst))
theorem skipPrim : Primrec₂ skip := Primrec₂.mk ((Primrec.option_some.comp (Primrec.nat_add.comp Primrec.snd Primrec.fst)).pair (Primrec.const 0))
theorem bodyPrim : Primrec body :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (constSlot 0))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (constSlot 1))
      ((Primrec.option_some.comp Primrec.pred).pair (Primrec.const 3)))

-- Composition arguments are bound in reverse order, so each argument
-- is shifted by the number of arguments after it. The order of emitted
-- events is the source's exact postorder.
def fillT (a : Ty) (l : List Template) (q : Template) : Template :=
  match l with
  | []=>q
  | t::ts=>fillT a ts (bindT G a (subT (offset ts.length) t) q)

def arithOps : FoldOps Template where
  zero := zeroT
  succ := succT (inputSlot 0 0)
  proj i := retT G (inputSlot i 0)
  comp _ f args := fillT G args (subT (fixed 0) f)
  recN b s := bindT G G (subT (skip 1) b)
    (bindT meth G (lamT G (fn G G) (lamT G G (subT body s)))
      (recT G (constSlot 1) (constSlot 0) (inputSlot 0 2)))

theorem fillEval {m : Nat} (v : Nat→Nat) (a : Ty)
    (ts : Fin m→Template) (b : Template) :
    evalT v (fillT a (List.ofFn ts) b) =
      fillE m a (fun i k=>evalT (fun j=>v j+k) (ts i)) (evalT v b) := by
  induction m generalizing b with
  | zero=>rfl
  | succ m ih=>
    rw [List.ofFn_succ]
    simp only [fillT,List.length_ofFn,fillE,ih,evalBind,evalSub,offset,inputSlot,slotVal,Option.map_some,Option.getD_some]

theorem arithOpsExact (p : Aperture.Bridge.PR n) (v : Nat→Nat) :
    evalT v (arithOps.direct p)=arithE p (fun i=>v i) := by
  induction p generalizing v with
  | zero=>rfl
  | succ=>rfl
  | proj=>rfl
  | @comp _n m f gs hf hg =>
    change evalT v (fillT G (List.ofFn fun i=>arithOps.direct (gs i)) (subT (fixed 0) (arithOps.direct f)))=_
    rw [fillEval,evalSub,hf]
    simp only [fixed,constSlot,slotVal,Option.map_none,Option.getD_none,Nat.zero_add,Nat.add_zero]
    change fillE m G (fun i k=>evalT (fun j=>v j+k) (arithOps.direct (gs i))) (arithE f Fin.val) =
      fillE m G (fun i k=>arithE (gs i) (fun j=>v j+k)) (arithE f Fin.val)
    exact congrArg (fun h=>fillE m G h (arithE f Fin.val)) (funext fun i=>funext fun k=>hg i (fun j=>v j+k))
  | @recN m b s hb hs =>
    change evalT v (bindT G G (subT (skip 1) (arithOps.direct b))
      (bindT meth G (lamT G (fn G G) (lamT G G (subT body (arithOps.direct s))))
      (recT G (constSlot 1) (constSlot 0) (inputSlot 0 2))))=_
    rw [evalBind,evalSub,hb,evalBind,evalLam,evalLam,evalSub,hs,evalRec,arithE]
    have h1 : (fun (i : Fin m) => slotVal v (skip 1 i)) =
        Aperture.Bridge.Arith.params (fun j=>v j) := by funext i; simp [slotVal,skip,inputSlot,Aperture.Bridge.Arith.params]
    have h2 : (fun (i : Fin (m+2)) => slotVal v (body i)) =
        Aperture.Bridge.Arith.bodySlots (fun j=>v j) := by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>by
        change slotVal v (body (k.val+2))=v (k.val+1)+3
        simp [body,inputSlot,slotVal]) j) i
    rw [h1,h2]
    rfl

#print axioms arithOpsExact
#print axioms subTPrim
end NativeQuery.LegacySlotTemplates

/-! Literal PR compiler for the arithmetic event templates.
All its parameters are numerical/type codes. The generated stream
exactly reproduces the legacy typed source constructor stream. -/
namespace NativeQuery.LegacySlotTemplates
set_option synthInstance.maxSize 1024
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
open NativeQuery.LegacyArithmeticEvents NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.AddressedTypeCoding
open Aperture.Tier (Ty)
open Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

variable {X : Type} [Primcodable X]
theorem directPrim {a : X→Ty} (ha : Primrec a) : Primrec (fun x=>direct (a x)) :=
  Primrec.option_some.comp (ha.pair (Primrec.const none))

theorem bindTPrim {a b : X→Ty} {p q : X→Template} (ha : Primrec a) (hb : Primrec b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x=>bindT (a x) (b x) (p x) (q x)) :=
  Primrec.list_concat.comp (Primrec.list_append.comp hp hq)
    (tEventPrim (Primrec.const 5) (directPrim ha) (directPrim hb)
      (Primrec.const (constSlot 0)) (Primrec.const (constSlot 0)) (Primrec.const (constSlot 0)))
theorem lamTPrim {a b : X→Ty} {p : X→Template} (ha : Primrec a) (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun x=>lamT (a x) (b x) (p x)) :=
  Primrec.list_concat.comp hp
    (tEventPrim (Primrec.const 1) (directPrim ha) (directPrim hb)
      (Primrec.const (constSlot 0)) (Primrec.const (constSlot 0)) (Primrec.const (constSlot 0)))
theorem retTPrim {a : X→Ty} {i : X→Slot} (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun x=>retT (a x) (i x)) :=
  Primrec.list_cons.comp (tEventPrim (Primrec.const 0) (directPrim ha) (Primrec.const none) hi
      (Primrec.const (constSlot 0)) (Primrec.const (constSlot 0))) (Primrec.const [])
def fillStep (a : Ty) (s : Nat×Template) (t : Template) : Nat×Template :=
  (s.1-1,bindT G a (subT (offset (s.1-1)) t) s.2)
theorem fillRun (a : Ty) (l : List Template) (b : Template) :
    l.foldl (fillStep a) (l.length,b)=(0,fillT a l b) := by
  induction l generalizing b with
  | nil=>rfl
  | cons t ts ih=>
    change ts.foldl (fillStep a) (ts.length,bindT G a (subT (offset ts.length) t) b)=_
    exact ih _
theorem fillStepPrim : Primrec (fun p : Ty×(Nat×Template)×Template=>fillStep p.1 p.2.1 p.2.2) := by
  let Y := Ty×(Nat×Template)×Template
  let ha : Primrec (fun p : Y=>p.1) := Primrec.fst
  let hn : Primrec (fun p : Y=>p.2.1.1-1) := Primrec.pred.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  let hb : Primrec (fun p : Y=>p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let ht : Primrec (fun p : Y=>p.2.2) := Primrec.snd.comp Primrec.snd
  exact hn.pair (bindTPrim (Primrec.const G) ha ((subTPrim offsetPrim).comp (hn.pair ht)) hb)

theorem fillTPrim : Primrec (fun p : Ty×List Template×Template=>fillT p.1 p.2.1 p.2.2) := by
  let Y := Ty×List Template×Template
  let ha : Primrec (fun p : Y=>p.1) := Primrec.fst
  let hl : Primrec (fun p : Y=>p.2.1) := Primrec.fst.comp Primrec.snd
  let hb : Primrec (fun p : Y=>p.2.2) := Primrec.snd.comp Primrec.snd
  have hs : Primrec (fun x : (Ty×List Template×Template) × ((Nat×Template)×Template) =>
      fillStep x.1.1 x.2.1 x.2.2) :=
    fillStepPrim.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact (Primrec.snd.comp (Primrec.list_foldl hl ((Primrec.list_length.comp hl).pair hb) hs.to₂)).of_eq
    fun p=>congrArg Prod.snd (fillRun p.1 p.2.1 p.2.2)

theorem arithProjPrim : Primrec arithOps.proj :=
  retTPrim (Primrec.const G) ((Primrec.option_some.comp Primrec.id).pair (Primrec.const 0))

theorem arithCompPrim : Primrec (fun p : Nat×Template×List Template=>arithOps.comp p.1 p.2.1 p.2.2) := by
  let Y := Nat×Template×List Template
  have hf : Primrec (fun p : Y=>subT (fixed 0) p.2.1) :=
    (subTPrim fixedPrim).comp ((Primrec.const 0).pair (Primrec.fst.comp Primrec.snd))
  exact fillTPrim.comp ((Primrec.const G).pair ((Primrec.snd.comp Primrec.snd).pair hf))

theorem arithRecPrim : Primrec₂ arithOps.recN := by
  let Y := Template×Template
  have hb : Primrec (fun p : Y=>subT (skip 1) p.1) :=
    (subTPrim skipPrim).comp ((Primrec.const 1).pair Primrec.fst)
  have hs : Primrec (fun p : Y=>subT body p.2) :=
    (subTPrim (X:=Unit) (u:=fun _=>body) (Primrec₂.mk (bodyPrim.comp Primrec.snd))).comp ((Primrec.const ()).pair Primrec.snd)
  exact Primrec₂.mk (bindTPrim (Primrec.const G) (Primrec.const G) hb
    (bindTPrim (Primrec.const meth) (Primrec.const G)
      (lamTPrim (Primrec.const G) (Primrec.const (fn G G))
        (lamTPrim (Primrec.const G) (Primrec.const G) hs))
      (Primrec.const (recT G (constSlot 1) (constSlot 0) (inputSlot 0 2)))))

def arithTemplate (p : Nat) := arithOps.fold p
theorem arithTemplatePrim : Primrec arithTemplate :=
  arithOps.foldPrim arithProjPrim arithCompPrim arithRecPrim

def evalSlots (v : List Nat) (t : Template) : Events := evalT (fun i=>v.getD i 0) t
theorem slotValPrim : Primrec (fun p : List Nat×Slot=>slotVal (fun i=>p.1.getD i 0) p.2) := by
  let Y := List Nat×Slot
  have h : Primrec (fun p : Y×Nat=>p.1.1.getD p.2 0) := (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hopt : Primrec (fun p : Y=>(p.2.1.map (fun i=>p.1.getD i 0)).getD 0) :=
    (Primrec.option_casesOn (Primrec.fst.comp (Primrec.snd : Primrec (fun p : Y=>p.2))) (Primrec.const 0) h.to₂).of_eq
      fun p=>by rcases p with ⟨v,o,k⟩; cases o <;> rfl
  exact Primrec.nat_add.comp hopt (Primrec.snd.comp Primrec.snd)

theorem tEvalPrim : Primrec (fun p : List Nat×TEvent=>tEval (fun i=>p.1.getD i 0) p.2) := by
  let Y := List Nat×TEvent
  let e : Primrec (fun p : Y=>p.2) := Primrec.snd
  let h0:=Primrec.fst.comp e
  let ha:=Primrec.fst.comp (Primrec.snd.comp e)
  let hb:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp e))
  let ijk:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp e))
  let hi:=slotValPrim.comp (Primrec.fst.pair (Primrec.fst.comp ijk))
  let hj:=slotValPrim.comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp ijk)))
  let hk:=slotValPrim.comp (Primrec.fst.pair (Primrec.snd.comp (Primrec.snd.comp ijk)))
  exact h0.pair (ha.pair (hb.pair (hi.pair (hj.pair hk))))
theorem evalSlotsPrim : Primrec₂ evalSlots := Primrec₂.mk
  (Primrec.list_map Primrec.snd ((tEvalPrim.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).to₂)

def arithNumeric (p : Nat) (v : List Nat) := evalSlots v (arithTemplate p)
theorem arithNumericPrim : Primrec₂ arithNumeric :=
  Primrec₂.mk (evalSlotsPrim.comp Primrec.snd (arithTemplatePrim.comp Primrec.fst))

theorem arithNumericExact (p : Aperture.Bridge.PR n) (v : Fin n→Nat) :
    arithNumeric (serial p) (List.ofFn v)=arithE p v := by
  rw [arithNumeric,arithTemplate,FoldOps.fold_serial,evalSlots,arithOpsExact]
  congr 1
  funext i
  simp [List.getD,i.isLt]

#print axioms arithNumericPrim
#print axioms arithNumericExact
end NativeQuery.LegacySlotTemplates
