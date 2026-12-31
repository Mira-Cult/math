import OrdinalAnalysisAdaptersOrbitPositions436.RawNumericEncode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

theorem keyLeftSmaller (n:Nat)(a b:Key):a.code<(Key.pair n a b).code:=by
  change a.address.code<(Address.indexed n (.expCons a.address (.expCons b.address .expNil))).code
  have e:=addrCodeChildExp a.address (.expCons b.address .expNil)
  exact e.1.trans (addrCodeChildIndexed _ _)
theorem keyRightSmaller (n:Nat)(a b:Key):b.code<(Key.pair n a b).code:=by
  change b.address.code<(Address.indexed n (.expCons a.address (.expCons b.address .expNil))).code
  have e:=addrCodeChildExp b.address .expNil
  have f:=addrCodeChildExp a.address (.expCons b.address .expNil)
  exact e.1.trans (f.2.trans (addrCodeChildIndexed _ _))

def rawConsCode (i a b:Nat):Nat:=enc i (enc a b)+1

theorem rawConsCodeComp {X:Type}[Primcodable X]{i a b:X→Nat}
    (hi:Computable i)(ha:Computable a)(hb:Computable b):
    Computable (fun x=>rawConsCode (i x) (a x) (b x)):=
  succComp.comp (encComp.comp hi (encComp.comp ha hb))

def combineRaw (i a b:Option Nat):Option Nat:=
  match i,a,b with
  | some i,some a,some b=>some (rawConsCode i a b)
  | _,_,_=>none

theorem combineComp {X:Type}[Primcodable X]{i a b:X→Option Nat}
    (hi:Computable i)(ha:Computable a)(hb:Computable b):
    Computable (fun x=>combineRaw (i x) (a x) (b x)):=by
  have h:Computable (fun x:((X×Nat)×Nat)×Nat=>
      some (rawConsCode x.1.1.2 x.1.2 x.2)):=Computable.option_some.comp
        (rawConsCodeComp (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst) Computable.snd)
  have h₁:=Computable.option_casesOn (hb.comp (Computable.fst.comp Computable.fst)) (Computable.const none) h.to₂
  have h₂:=Computable.option_casesOn (ha.comp Computable.fst) (Computable.const none) h₁.to₂
  exact (Computable.option_casesOn hi (Computable.const none) h₂.to₂).of_eq
    (fun x=>by cases hi:i x <;> cases ha:a x <;> cases hb:b x <;>simp [hi,ha,hb,combineRaw])

def rawDecodeStep (f:Nat→Option Nat)(n:Nat)(l:List (Option Nat)):Option Nat:=
  if n=atomCode 8 then some 0 else
  if !isAtomCode n&&decide (keyNumber n=9)&&!isAtomCode (keyRight n)&&decide (keyNumber (keyRight n)=10) then
    combineRaw (f (keyLeft n)) (prev none n l (keyLeft (keyRight n))) (prev none n l (keyRight (keyRight n)))
  else none

def rawDecodeNum (f:Nat→Option Nat):Nat→Option Nat:=tableAt (rawDecodeStep f)

theorem rawDecodeStepComp {f:Nat→Option Nat}(hf:Computable f):Computable₂ (rawDecodeStep f):=by
  let X := Nat×List (Option Nat)
  have hn:Computable (fun p:X=>p.1):=Computable.fst
  have hl:Computable (fun p:X=>p.2):=Computable.snd
  have hR:=keyRightComp.comp hn
  have z:Computable (fun p:X=>decide (p.1=atomCode 8)):=boolEqComp hn (Computable.const (atomCode 8))
  have c:Computable (fun p:X=>!isAtomCode p.1&&decide (keyNumber p.1=9)&&!isAtomCode (keyRight p.1)&&decide (keyNumber (keyRight p.1)=10)):=
    boolAndComp
      (boolAndComp (boolAndComp (boolNotComp (isAtomComp.comp hn))
        (boolEqComp (keyNumberComp.comp hn) (Computable.const 9)))
        (boolNotComp (isAtomComp.comp hR)))
      (boolEqComp (keyNumberComp.comp hR) (Computable.const 10))
  have d:Computable (fun p:X=>combineRaw (f (keyLeft p.1))
      (prev none p.1 p.2 (keyLeft (keyRight p.1))) (prev none p.1 p.2 (keyRight (keyRight p.1)))):=
    combineComp (hf.comp (keyLeftComp.comp hn))
      (prevComp none hn hl (keyLeftComp.comp hR)) (prevComp none hn hl (keyRightComp.comp hR))
  exact (ifComp z (Computable.const (some 0)) (ifComp c d (Computable.const none))).to₂.of_eq
    (fun p=>by rcases p with ⟨n,l⟩;by_cases h:n=atomCode 8 <;>simp [h,rawDecodeStep])

theorem rawDecodeNumComp {f:Nat→Option Nat}(hf:Computable f):Computable (rawDecodeNum f):=
  tableAtComp (rawDecodeStepComp hf)



theorem rawDecodeNumExact {I:Index}{e:Encoding I}(E:Effective e)(p:Key):
    rawDecodeNum E.rawDecode p.code=(rawDecode e p).map ParameterFreeReaders.Buchholz.code:=by
  induction p using (measure (fun p:Key=>sizeOf p)).wf.induction with
  | h p ih=>
    cases p with
    | atom n=>
      change tableAt (rawDecodeStep E.rawDecode) (Key.atom n).code=_
      rw [tableAt,rawDecodeStep,←atomCodeExact]
      by_cases h:n=8
      · subst n
        rw [ite_eq_left rfl,rawDecode.eq_1]
        rfl
      · have q:atomCode n≠atomCode 8:=by
          intro h'
          have q:Key.atom n=Key.atom 8:=Key.codeInj (by simpa only [atomCodeExact] using h')
          cases q;exact h rfl
        rw [ite_eq_right q,rawDecode.eq_3 e (.atom n) (by intro q;cases q;exact h rfl) (by intro i a b q;cases q)]
        simp only [isAtomAtom,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,Option.map_none]
    | pair n i p=>
      have q:pairCode n i.code p.code≠atomCode 8:=by
        intro h
        have q:Key.pair n i p=Key.atom 8:=Key.codeInj (by simpa only [atomCodeExact,pairCodeExact] using h)
        cases q
      change tableAt (rawDecodeStep E.rawDecode) (Key.pair n i p).code=_
      rw [tableAt,rawDecodeStep,←pairCodeExact,ite_eq_right q]
      simp only [isAtomPair,Bool.not_false,Bool.true_and,keyNumberPair,keyRightPair,keyLeftPair]
      by_cases hn:n=9
      · subst n
        cases p with
        | atom m=>
          rw [rawDecode.eq_3 e (.pair 9 i (.atom m)) (by intro q;cases q)
            (by intro i a b q;cases q)]
          simp only [decide_true,Bool.true_and,←atomCodeExact,isAtomAtom,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,Option.map_none]
        | pair j a b=>
          by_cases hj:j=10
          · subst j
            have ha:a.code<(Key.pair 9 i (Key.pair 10 a b)).code:=
              (keyLeftSmaller 10 a b).trans (keyRightSmaller 9 i _)
            have hb:b.code<(Key.pair 9 i (Key.pair 10 a b)).code:=
              (keyRightSmaller 10 a b).trans (keyRightSmaller 9 i _)
            simp only [decide_true,Bool.true_and,←pairCodeExact,isAtomPair,Bool.not_false,keyNumberPair,keyLeftPair,keyRightPair,ite_true]
            rw [prevTable none (rawDecodeStep E.rawDecode) _ _ (by simpa only [pairCodeExact] using ha),
              prevTable none (rawDecodeStep E.rawDecode) _ _ (by simpa only [pairCodeExact] using hb),
              E.exactDecode]
            have hia:=ih a (by simp_wf;omega)
            have hib:=ih b (by simp_wf;omega)
            change combineRaw (e.decode i) (rawDecodeNum E.rawDecode a.code) (rawDecodeNum E.rawDecode b.code)=_
            rw [hia,hib,rawDecode.eq_2]
            cases e.decode i <;> cases rawDecode e a <;> cases rawDecode e b <;>rfl
          · rw [rawDecode.eq_3 e (.pair 9 i (.pair j a b)) (by intro q;cases q)
                (by intro i a b q;cases q;exact hj rfl)]
            simp [←pairCodeExact,isAtomPair,keyNumberPair,hj]
      · rw [rawDecode.eq_3 e (.pair n i p) (by intro q;cases q)
              (by intro i a b q;cases q;exact hn rfl)]
        simp [hn]

#print axioms rawDecodeNumExact
end NativeLongAsk.OrderSemantic.OrbitPosition
