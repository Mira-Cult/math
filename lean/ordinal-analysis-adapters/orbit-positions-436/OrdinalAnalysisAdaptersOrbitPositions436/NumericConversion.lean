import OrdinalAnalysisAdaptersOrbitPositions436.PositionCollapse
import ArithmeticCodingMathlib.LiteralPRSound
import Mathlib.Computability.Partrec

/-! Effective uniform conversions on literal numerical names. Computability
of operand index functions is explicit; no higher-type function comparison
is executed. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code
open Aperture.Batch (decoded encoded)
abbrev enc := Aperture.Batch.encode
abbrev dec := Aperture.Batch.decode

theorem unaryComp (p:PR 1):Computable (unary p):=by
  apply (Aperture.ComputabilityBridge.unaryPrim p).to_comp.of_eq
  intro n;unfold unary
  congr 1;funext i;exact Fin.cases rfl (fun j=>j.elim0) i

theorem encComp:Computable₂ enc:=
  (Aperture.ComputabilityBridge.binaryPrim (pair (.proj 0) (.proj 1))).to_comp.of_eq
    (fun _=>runPair _ _ _)
theorem fstComp:Computable (fun n=>(dec n).1):=by
  exact (unaryComp first).of_eq (fun n=>runFirst n)
theorem sndComp:Computable (fun n=>(dec n).2):=by
  exact (unaryComp second).of_eq (fun n=>runSecond n)

theorem predComp:Computable (fun n:Nat=>n-1):=(unaryComp pred).of_eq runPred
theorem succComp:Computable Nat.succ:=Primrec.succ.to_comp

theorem boolEqComp {X:Type}[Primcodable X]{f g:X→Nat}(hf:Computable f)(hg:Computable g):
    Computable (fun x=>decide (f x=g x)):=by
  exact (Primrec.beq.to_comp.comp hf hg).of_eq (fun _=>rfl)

theorem ifComp {X Y:Type}[Primcodable X][Primcodable Y]{c:X→Bool}{f g:X→Y}
    (hc:Computable c)(hf:Computable f)(hg:Computable g):
    Computable (fun x=>if c x then f x else g x):=
  (Computable.cond hc hf hg).of_eq (fun x=>by cases c x <;>rfl)

def tagCode (n p:Nat):Nat:=enc n p+1
def expNilCode:Nat:=tagCode 3 0
def expConsCode (a b:Nat):Nat:=tagCode 4 (enc a b)
def atomCode (n:Nat):Nat:=tagCode 5 (enc n expNilCode)
def pairCode (i a b:Nat):Nat:=tagCode 5 (enc i (expConsCode a (expConsCode b expNilCode)))

theorem atomCodeExact (n:Nat):atomCode n=(Key.atom n).code:=rfl
theorem pairCodeExact (i:Nat)(a b:Key):pairCode i a.code b.code=(Key.pair i a b).code:=rfl

theorem tagComp {X:Type}[Primcodable X]{f g:X→Nat}(hf:Computable f)(hg:Computable g):
    Computable (fun x=>tagCode (f x) (g x)):=
  succComp.comp (encComp.comp hf hg)

theorem expConsComp {X:Type}[Primcodable X]{f g:X→Nat}(hf:Computable f)(hg:Computable g):
    Computable (fun x=>expConsCode (f x) (g x)):=
  tagComp (Computable.const _) (encComp.comp hf hg)

theorem atomComp:Computable atomCode:=tagComp (Computable.const _) (encComp.comp Computable.id (Computable.const _))

theorem pairComp {X:Type}[Primcodable X]{i a b:X→Nat}
    (hi:Computable i)(ha:Computable a)(hb:Computable b):
    Computable (fun x=>pairCode (i x) (a x) (b x)):=
  tagComp (Computable.const _) (encComp.comp hi (expConsComp ha (expConsComp hb (Computable.const _))))

def tagPayload (n:Nat):Nat:=(dec (n-1)).2
def keyNumber (n:Nat):Nat:=(dec (tagPayload n)).1
def keyPayload (n:Nat):Nat:=(dec (tagPayload n)).2
def keyLeft (n:Nat):Nat:=(dec (tagPayload (keyPayload n))).1
def keyRight (n:Nat):Nat:=(dec (tagPayload ((dec (tagPayload (keyPayload n))).2))).1

theorem keyNumberAtom (n:Nat):keyNumber (atomCode n)=n:=by
  simp [keyNumber,tagPayload,atomCode,tagCode,decoded]
theorem keyNumberPair (n a b:Nat):keyNumber (pairCode n a b)=n:=by
  simp [keyNumber,tagPayload,pairCode,tagCode,decoded]
theorem keyPayloadAtom (n:Nat):keyPayload (atomCode n)=expNilCode:=by
  simp [keyPayload,tagPayload,atomCode,tagCode,decoded]
theorem keyPayloadPair (n a b:Nat):keyPayload (pairCode n a b)=expConsCode a (expConsCode b expNilCode):=by
  simp [keyPayload,tagPayload,pairCode,tagCode,decoded]
theorem keyLeftPair (n a b:Nat):keyLeft (pairCode n a b)=a:=by
  simp [keyLeft,keyPayloadPair,expConsCode,tagPayload,tagCode,decoded]
theorem keyRightPair (n a b:Nat):keyRight (pairCode n a b)=b:=by
  simp [keyRight,keyPayloadPair,expConsCode,tagPayload,tagCode,decoded]

theorem tagPayloadComp:Computable tagPayload:=sndComp.comp predComp
theorem keyNumberComp:Computable keyNumber:=fstComp.comp tagPayloadComp
theorem keyPayloadComp:Computable keyPayload:=sndComp.comp tagPayloadComp
theorem keyLeftComp:Computable keyLeft:=fstComp.comp (tagPayloadComp.comp keyPayloadComp)
theorem keyRightComp:Computable keyRight:=
  fstComp.comp (tagPayloadComp.comp (sndComp.comp (tagPayloadComp.comp keyPayloadComp)))

structure Effective {I:Index}(e:Encoding I) where
  rawDecode : Nat→Option Nat
  exactDecode : ∀ k,rawDecode k.code=e.decode k
  encodeComp : Computable (fun n=>(e.encode n).code)
  decodeComp : Computable rawDecode

/-- Malformed numerical names can be rejected by re-encoding. The resulting
numerical domain is computably decidable if the original index validity is. -/
def Effective.accept {I:Index}{e:Encoding I}(E:Effective e)(n:Nat):Bool:=
  match E.rawDecode n with
  | none=>false
  | some k=>I.valid k&&decide ((e.encode k).code=n)

theorem Effective.acceptExact {I:Index}{e:Encoding I}(E:Effective e)(n:Nat):
    E.accept n=true↔∃ k,I.valid k=true∧(e.encode k).code=n:=by
  constructor
  · intro h;cases q:E.rawDecode n with
    | none=>simp [accept,q] at h
    | some k=>exact ⟨k,by simpa [accept,q] using h⟩
  · rintro ⟨k,h,rfl⟩
    simp [accept,E.exactDecode,e.exactInverse k h,h]

theorem Effective.acceptComp {I:Index}{e:Encoding I}(E:Effective e)(h:Computable I.valid):
    Computable E.accept:=by
  have hg:Computable₂ (fun n k=>I.valid k&&decide ((e.encode k).code=n)):=
    (Primrec.and.to_comp.comp (h.comp Computable.snd)
      (boolEqComp (E.encodeComp.comp Computable.snd) Computable.fst)).to₂
  exact (Computable.option_casesOn E.decodeComp (Computable.const false) hg).of_eq
    (fun n=>by unfold accept;cases E.rawDecode n <;>rfl)

def zeroRawDecode (n:Nat):Option Nat:=if n=atomCode 0 then some 0 else none
def oneRawDecode (n:Nat):Option Nat:=if n=atomCode 0 then some 0 else if n=atomCode 1 then some 1 else none

def zeroEffective:Effective zeroEncoding where
  rawDecode:=zeroRawDecode
  exactDecode k:=by
    simp [zeroRawDecode,zeroEncoding,Z,atomCodeExact,Key.codeInj]
    by_cases h:k=Key.atom 0
    · subst k;rfl
    · have q:k.code≠(Key.atom 0).code:=fun e=>h (Key.codeInj e)
      simp [q,h]
  encodeComp:=Computable.const _
  decodeComp:=by
    apply (ifComp (boolEqComp Computable.id (Computable.const (atomCode 0))) (Computable.const (some 0)) (Computable.const none)).of_eq
    intro n;by_cases h:n=atomCode 0 <;>simp [zeroRawDecode,h]

def oneEffective:Effective oneEncoding where
  rawDecode:=oneRawDecode
  exactDecode k:=by
    simp only [oneRawDecode,oneEncoding,Z,S,atomCodeExact]
    by_cases h:k=Key.atom 0
    · subst k;rfl
    · have q:k.code≠(Key.atom 0).code:=fun e=>h (Key.codeInj e)
      simp [q,h]
      by_cases h':k=Key.atom 1
      · subst k;rfl
      · have q':k.code≠(Key.atom 1).code:=fun e=>h' (Key.codeInj e)
        simp [q',h']
  encodeComp:=by
    apply (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const (atomCode 0)) (Computable.const (atomCode 1))).of_eq
    intro n
    by_cases h:n=0 <;>simp [h,oneEncoding,Z,S,atomCodeExact]
  decodeComp:=by
    apply (ifComp (boolEqComp Computable.id (Computable.const (atomCode 0))) (Computable.const (some 0))
      (ifComp (boolEqComp Computable.id (Computable.const (atomCode 1))) (Computable.const (some 1)) (Computable.const none))).of_eq
    intro n;by_cases h:n=atomCode 0 <;>by_cases k:n=atomCode 1 <;>simp [oneRawDecode,h,k]

#print axioms Effective.acceptComp
end NativeLongAsk.OrderSemantic.OrbitPosition
