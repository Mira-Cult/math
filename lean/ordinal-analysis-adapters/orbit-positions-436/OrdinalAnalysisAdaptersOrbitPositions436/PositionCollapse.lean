import OrdinalAnalysisAdaptersOrbitPositions436.PositionConstructors
import ParameterFreeReadersCoding.BuchholzCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code
abbrev RawTerm:=ParameterFreeReaders.Buchholz.Term
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

def rawLabels (I:Index):RawTerm→Prop
 | .zero=>True
 | .cons i a b=>I.valid i=true∧rawLabels I a∧rawLabels I b

def rawEncode {I:Index}(e:Encoding I):RawTerm→Key
 | .zero=>rawZero
 | .cons i a b=>rawCons (e.encode i) (rawEncode e a) (rawEncode e b)

def rawDecode {I:Index}(e:Encoding I):Key→Option RawTerm
 | .atom 8=>some .zero
 | .pair 9 i (.pair 10 a b)=>
    match e.decode i,rawDecode e a,rawDecode e b with
    | some j,some a',some b'=>some (.cons j a' b')
    | _,_,_=>none
 | _=>none

theorem rawDecodeEncode {I:Index}(e:Encoding I)(t:RawTerm)(h:rawLabels I t):
    rawDecode e (rawEncode e t)=some t:=by
  induction t with
  | zero=>rfl
  | cons i a b ia ib=>
    simp [rawEncode,rawCons,rawDecode,e.exactInverse _ h.1,ia h.2.1,ib h.2.2]

theorem rawEncodeInj {I:Index}(e:Encoding I){a b:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(h:rawEncode e a=rawEncode e b):a=b:=by
  have q:=congrArg (rawDecode e) h
  rw [rawDecodeEncode e a ha,rawDecodeEncode e b hb] at q
  exact Option.some.inj q

theorem rawEncodeSyntax {I:Index}(e:Encoding I)(t:RawTerm)(h:rawLabels I t):
    rawSyntax (rawEncode e t)=true:=by
  induction t with
  | zero=>rfl
  | cons i a b ia ib=>simp [rawEncode,rawCons,rawSyntax,e.syntactic _ h.1,ia h.2.1,ib h.2.2]

def rawBefore (I:Index):RawTerm→RawTerm→Bool
 | .zero,.zero=>false
 | .zero,.cons ..=>true
 | .cons ..,.zero=>false
 | .cons i a t,.cons j b u=>
    I.before i j||(decide (i=j)&&(rawBefore I a b||(decide (a=b)&&rawBefore I t u)))
termination_by a b=>sizeOf a+sizeOf b

theorem rawCompareExact {I:Index}(e:Encoding I)(a b:RawTerm)
    (ha:rawLabels I a)(hb:rawLabels I b):
    Key.LT (rawEncode e a) (rawEncode e b)↔rawBefore I a b=true:=by
  induction a generalizing b with
  | zero=>
    cases b with
    | zero=>simp [rawEncode,rawBefore,Key.irrefl]
    | cons j a b=>simp [rawEncode,rawBefore,rawZeroBefore]
  | cons i a t ia it=>
    cases b with
    | zero=>
      simp [rawEncode,rawBefore]
      intro h
      have q:=h.tagLE
      change 9≤8 at q
      omega
    | cons j b u=>
      rw [rawEncode,rawEncode,compareRawCons]
      have ij : e.encode i=e.encode j↔i=j:=
        ⟨fun h=>e.inj ha.1 hb.1 h,fun h=>congrArg e.encode h⟩
      have ab : rawEncode e a=rawEncode e b↔a=b:=
        ⟨rawEncodeInj e ha.2.1 hb.2.1,fun h=>congrArg (rawEncode e) h⟩
      simp [rawBefore,e.exactOrder _ _ ha.1 hb.1,ij,ia b ha.2.1 hb.2.1,ab,it u ha.2.2 hb.2.2]

/-- The original finite Buchholz generator and sorted-word tests,
parametrized by the actual numerical index comparison. -/
def generators (I:Index)(i:Nat):RawTerm→List RawTerm
 | .zero=>[]
 | .cons j a b=>
   (if I.before j i then [] else a::generators I i a)++generators I i b

def headOK (I:Index)(i:Nat)(a:RawTerm):RawTerm→Bool
 | .zero=>true
 | .cons j b _=>I.before j i||(decide (j=i)&&(!rawBefore I a b))

def rawLegal (I:Index):RawTerm→Bool
 | .zero=>true
 | .cons i a b=>I.valid i&&rawLegal I a&&rawLegal I b&&
    (generators I i a).all (fun g=>rawBefore I g a)&&headOK I i a b

theorem rawLegalLabels {I:Index}(t:RawTerm)(h:rawLegal I t=true):rawLabels I t:=by
  induction t with
  | zero=>trivial
  | cons i a b ia ib=>
    simp [rawLegal] at h
    exact ⟨h.1.1.1.1,ia h.1.1.1.2,ib h.1.1.2⟩

def countable (I:Index):RawTerm→Bool
 | .zero=>true
 | .cons i _ _=>decide (i=I.bottom)

def collapseIndex (I:Index):Index where
  valid n:=if n=0 then true else rawLegal I (uncode (n-1))&&countable I (uncode (n-1))
  before a b:=if a=0 then false else if b=0 then true else rawBefore I (uncode (a-1)) (uncode (b-1))
  bottom:=code .zero+1
  top:=0

def collapseEncode {I:Index}(e:Encoding I)(n:Nat):Key:=
  if n=0 then CTop else C (rawEncode e (uncode (n-1)))

def collapseDecode {I:Index}(e:Encoding I):Key→Option Nat
 | .atom 7=>some 0
 | .pair 6 a (.atom 0)=>(rawDecode e a).map (fun t=>code t+1)
 | _=>none

theorem collapseValid {I:Index}{n:Nat}(h:(collapseIndex I).valid (n+1)=true):
    rawLabels I (uncode n):=rawLegalLabels _ (by
  simp [collapseIndex] at h;exact h.1)

def collapseEncoding {I:Index}(e:Encoding I):Encoding (collapseIndex I) where
  encode:=collapseEncode e
  decode:=collapseDecode e
  exactInverse n hn:=by
    cases n with
    | zero=>rfl
    | succ n=>
      simp [collapseEncode,C,collapseDecode,rawDecodeEncode e _ (collapseValid hn),code_uncode]
  syntactic n hn:=by
    cases n with
    | zero=>rfl
    | succ n=>simp [collapseEncode,C,positionSyntax,rawEncodeSyntax e _ (collapseValid hn)]
  exactOrder a b ha hb:=by
    cases a with
    | zero=>
      cases b with
      | zero=>simp [collapseEncode,collapseIndex,Key.irrefl]
      | succ b=>
        simp [collapseEncode,collapseIndex]
        intro h;have h:=h.tagLE;change 7≤6 at h;omega
    | succ a=>
      cases b with
      | zero=>simp [collapseEncode,collapseIndex,CBeforeTop]
      | succ b=>
        simp only [collapseEncode,collapseIndex,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,compareC]
        exact rawCompareExact e _ _ (collapseValid ha) (collapseValid hb)

#print axioms rawCompareExact
#print axioms collapseEncoding
end NativeLongAsk.OrderSemantic.OrbitPosition
