import OrdinalAnalysisAdaptersOrbitPositions436.NumericConversion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code
open Aperture.Batch (decoded encoded)

theorem expConsNeEmpty (a b:Nat):expConsCode a b≠expNilCode:=by
  intro h
  have k:=congrArg (fun n=>(dec (n-1)).1) h
  simp [expConsCode,expNilCode,tagCode,decoded] at k

def isAtomCode (n:Nat):Bool:=decide (keyPayload n=expNilCode)
theorem isAtomAtom (n:Nat):isAtomCode (atomCode n)=true:=by simp [isAtomCode,keyPayloadAtom]
theorem isAtomPair (i a b:Nat):isAtomCode (pairCode i a b)=false:=by
  simp [isAtomCode,keyPayloadPair,expConsNeEmpty]

theorem isAtomComp:Computable isAtomCode:=boolEqComp keyPayloadComp (Computable.const _)

theorem boolAndComp {X:Type}[Primcodable X]{p q:X→Bool}(hp:Computable p)(hq:Computable q):
    Computable (fun n=>p n&&q n):=Primrec.and.to_comp.comp hp hq
theorem boolNotComp {X:Type}[Primcodable X]{p:X→Bool}(hp:Computable p):Computable (fun n=>!(p n)):=
  ifComp hp (Computable.const false) (Computable.const true) |>.of_eq (fun n=>by cases p n <;>rfl)

def sumDecodeNum (l r:Nat→Option Nat)(n:Nat):Option Nat:=
  if !isAtomCode n&&decide (keyNumber n=2)&&decide (keyRight n=atomCode 0) then
    (l (keyLeft n)).map (enc 0)
  else if !isAtomCode n&&decide (keyNumber n=3)&&decide (keyRight n=atomCode 0) then
    (r (keyLeft n)).map (enc 1)
  else none

theorem sumDecodeNumComp {l r:Nat→Option Nat}(hl:Computable l)(hr:Computable r):
    Computable (sumDecodeNum l r):=by
  unfold sumDecodeNum
  apply ifComp
  · exact boolAndComp (boolAndComp (boolNotComp isAtomComp) (boolEqComp keyNumberComp (Computable.const 2)))
      (boolEqComp keyRightComp (Computable.const _))
  · exact Computable.option_map (hl.comp keyLeftComp) ((encComp.comp (Computable.const 0) Computable.snd).to₂)
  · apply ifComp
    · exact boolAndComp (boolAndComp (boolNotComp isAtomComp) (boolEqComp keyNumberComp (Computable.const 3)))
        (boolEqComp keyRightComp (Computable.const _))
    · exact Computable.option_map (hr.comp keyLeftComp) ((encComp.comp (Computable.const 1) Computable.snd).to₂)
    · exact Computable.const none

theorem sumDecodeNumExact {I J:Index}{e:Encoding I}{f:Encoding J}(E:Effective e)(F:Effective f)(p:Key):
    sumDecodeNum E.rawDecode F.rawDecode p.code=sumDecode e f p:=by
  cases p with
  | atom n=>simp [sumDecodeNum,←atomCodeExact,isAtomAtom,sumDecode]
  | pair n a b=>
    simp only [←pairCodeExact,sumDecodeNum,isAtomPair,Bool.not_false,Bool.true_and,keyNumberPair,keyLeftPair,keyRightPair,atomCodeExact,E.exactDecode,F.exactDecode]
    have he : b.code=(Key.atom 0).code↔b=Key.atom 0:=
      ⟨Key.codeInj,fun h=>congrArg Key.code h⟩
    simp only [he]
    by_cases hb:b=Key.atom 0
    · subst b
      by_cases h:n=2
      · subst n;rfl
      · by_cases h':n=3
        · subst n;rfl
        · simp [h,h',sumDecode]
    · simp [hb,sumDecode]

def sumEffective {I J:Index}{e:Encoding I}{f:Encoding J}(E:Effective e)(F:Effective f):
    Effective (sumEncoding e f) where
  rawDecode:=sumDecodeNum E.rawDecode F.rawDecode
  exactDecode:=sumDecodeNumExact E F
  decodeComp:=sumDecodeNumComp E.decodeComp F.decodeComp
  encodeComp:=by
    change Computable (fun n=>(sumEncode e f n).code)
    apply (ifComp (boolEqComp fstComp (Computable.const 0))
      (pairComp (Computable.const 2) (E.encodeComp.comp sndComp) (Computable.const (atomCode 0)))
      (pairComp (Computable.const 3) (F.encodeComp.comp sndComp) (Computable.const (atomCode 0)))).of_eq
    intro n
    by_cases h:(dec n).1=0 <;> simp [h,sumEncode,L,R,atomCodeExact,pairCodeExact]

def orbitDecodeNum (f:Nat→Nat→Option Nat)(n:Nat):Option Nat:=
  if n=atomCode 5 then some 0
  else if !isAtomCode n&&decide (keyNumber n=4)&&isAtomCode (keyLeft n) then
    (f (keyNumber (keyLeft n)) (keyRight n)).map (fun m=>enc (keyNumber (keyLeft n)) m+1)
  else none

theorem orbitDecodeNumComp {f:Nat→Nat→Option Nat}(hf:Computable₂ f):
    Computable (orbitDecodeNum f):=by
  have branch:Computable (fun n:Nat=>if !isAtomCode n&&decide (keyNumber n=4)&&isAtomCode (keyLeft n) then
      (f (keyNumber (keyLeft n)) (keyRight n)).map (fun m=>enc (keyNumber (keyLeft n)) m+1) else none):=by
    apply ifComp
    · exact boolAndComp (boolAndComp (boolNotComp isAtomComp) (boolEqComp keyNumberComp (Computable.const 4)))
        (isAtomComp.comp keyLeftComp)
    · exact Computable.option_map (hf.comp (keyNumberComp.comp keyLeftComp) keyRightComp)
        ((succComp.comp (encComp.comp (keyNumberComp.comp (keyLeftComp.comp Computable.fst)) Computable.snd)).to₂)
    · exact Computable.const none
  exact (ifComp (boolEqComp Computable.id (Computable.const (atomCode 5))) (Computable.const (some 0)) branch).of_eq
    (fun n=>by by_cases h:n=atomCode 5 <;>simp [orbitDecodeNum,h])

theorem orbitDecodeNumExact {I:Nat→Index}(e:∀ i,Encoding (I i))
    (f:Nat→Nat→Option Nat)(hf:∀ i k,f i k.code=(e i).decode k)(p:Key):
    orbitDecodeNum f p.code=orbitDecode e p:=by
  cases p with
  | atom n=>
    simp only [orbitDecodeNum,←atomCodeExact,isAtomAtom,Bool.not_true,Bool.false_and,ite_false]
    by_cases h:n=5
    · subst n;simp [orbitDecode]
    · have q:atomCode n≠atomCode 5:=by
        intro a;have e:=Key.codeInj (by simpa only [atomCodeExact] using a);cases e;exact h rfl
      simp [q,orbitDecode]
      split <;>simp_all
  | pair n a b=>
    have q:pairCode n a.code b.code≠atomCode 5:=by
      intro h;have z : Key.pair n a b=Key.atom 5:=Key.codeInj (by simpa only [pairCodeExact,atomCodeExact] using h);contradiction
    simp only [orbitDecodeNum,←pairCodeExact,q,ite_false,isAtomPair,Bool.not_false,Bool.true_and,keyNumberPair,keyLeftPair,keyRightPair]
    by_cases h:n=4
    · subst n
      cases a with
      | atom i=>simp [←atomCodeExact,isAtomAtom,keyNumberAtom,hf,orbitDecode]
      | pair i a b=>simp [←pairCodeExact,isAtomPair,orbitDecode]
    · simp [h,orbitDecode]

def orbitEffective {I:Nat→Index}(e:∀ i,Encoding (I i))(f:Nat→Nat→Option Nat)
    (hf:∀ i k,f i k.code=(e i).decode k)(hc:Computable₂ f)
    (he:Computable₂ (fun i n=>((e i).encode n).code)):Effective (orbitEncoding e) where
  rawDecode:=orbitDecodeNum f
  exactDecode:=orbitDecodeNumExact e f hf
  decodeComp:=orbitDecodeNumComp hc
  encodeComp:=by
    change Computable (fun n=>(orbitEncode e n).code)
    apply (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const (atomCode 5))
      (pairComp (Computable.const 4) (atomComp.comp (fstComp.comp predComp))
        (he.comp (fstComp.comp predComp) (sndComp.comp predComp)))).of_eq
    intro n
    by_cases h:n=0 <;>simp [h,orbitEncode,B,BTop,atomCodeExact,pairCodeExact]

#print axioms sumEffective
#print axioms orbitEffective
end NativeLongAsk.OrderSemantic.OrbitPosition
