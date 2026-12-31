import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.EffectiveSumMap
import OrdinalAnalysisAdaptersAggregate436.ExponentWordPR
import ArithmeticCodingMathlib.SerialPRFold
import ArithmeticCodingMathlib.ExplicitCodeProgram
import ArithmeticCoding.WordIndex
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open Denumerable Encodable
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalComp evalPair leftEval rightEval)
open Nat.Partrec.Code
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (decoded)

def expConsPR : PR 2 := inc (pair (constant 4) (pair (.proj 0) (.proj 1)))
def expOutputList (xs : List Nat) : Nat :=
  xs.foldr (test expConsPR) Address.expNil.code

theorem expOutputListPrim : Primrec expOutputList := by
  exact Primrec.list_foldr Primrec.id (Primrec.const _) 
    ((Aperture.ComputabilityBridge.binaryPrim expConsPR).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem expOutputListExact (xs : List Address) :
    expOutputList (xs.map Address.code) = (Address.exponent xs).code := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [expOutputList,List.map_cons,List.foldr_cons,Address.exponent,Address.code]
    change test expConsPR x.code (expOutputList (xs.map Address.code))=_
    rw [ih]
    unfold expConsPR test
    simp only [runInc,runPair,runConstant,PR.eval,cons,Fin.cases_zero]
    rfl

def evidencePrefix (w : Nat) (xs : List Nat) : Nat → Part (List Nat)
  | 0=>Part.some []
  | n+1=>(evidencePrefix w xs n).bind fun ys =>
    (evalIndex w (xs.getD n 0)).map (fun y=>y::ys)

def evidenceList (w : Nat) (xs : List Nat) : Part (List Nat) :=
  evidencePrefix w xs.reverse xs.length

theorem evidenceListPartrec : Partrec₂ evidenceList := by
  let step (p : Nat×List Nat) (q : Nat×List Nat) :=
    (evalIndex p.1 (p.2.reverse.getD q.1 0)).map (fun y=>y::q.2)
  have hp : Partrec (fun p : (Nat×List Nat)×(Nat×List Nat)=>evalIndex p.1.1 (p.1.2.reverse.getD p.2.1 0)) :=
    evalIndexPartrec.comp (Computable.fst.comp Computable.fst)
      ((Primrec.list_getD 0).to_comp.comp
      (Primrec.list_reverse.to_comp.comp (Computable.snd.comp Computable.fst)) (Computable.fst.comp Computable.snd))
  have hs : Partrec₂ step := (Partrec.map hp
    ((Primrec.list_cons.to_comp.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂)).to₂
  have h := Partrec.nat_rec (Primrec.list_length.to_comp.comp (Computable.snd : Computable (Prod.snd : Nat×List Nat→List Nat))) 
    (Partrec.const' (Part.some ([] : List Nat))) hs
  apply h.to₂.of_eq
  intro p
  change Nat.rec (Part.some []) (fun y IH=>IH.bind fun i=>step p (y,i)) p.2.length = evidencePrefix p.1 p.2.reverse p.2.length
  generalize p.2.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [evidencePrefix,ih,step]

theorem evidencePrefixAppend (w : Nat) (xs zs : List Nat) (n : Nat) (h : n≤xs.length) :
    evidencePrefix w (xs++zs) n=evidencePrefix w xs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evidencePrefix,ih (by omega : n≤xs.length)]
    have he : (xs++zs).getD n 0=xs.getD n 0 := by
      simp [List.getD,List.getElem?_append_left (by omega : n<xs.length)]
    rw [he]

theorem evidenceListCons (w x : Nat) (xs : List Nat) :
    evidenceList w (x::xs)=(evidenceList w xs).bind fun ys=>(evalIndex w x).map fun y=>y::ys := by
  unfold evidenceList
  simp only [List.reverse_cons,List.length_cons,evidencePrefix]
  rw [evidencePrefixAppend w xs.reverse [x] xs.length (by simp)]
  have he : (xs.reverse++[x]).getD xs.length 0=x := by simp [List.getD]
  rw [he]

theorem evidenceListGraph {w : Nat} {xs ys : List Nat}
    (h : List.Forall₂ (fun x y=>y∈evalIndex w x) xs ys) : ys∈evidenceList w xs := by
  induction h with
  | nil => exact Part.mem_some _
  | @cons x y xs ys h ht ih =>
    rw [evidenceListCons]
    exact Part.mem_bind ih (Part.mem_map _ h)

def expMapRuntime (w a : Nat) : Part Nat :=
  (evidenceList w (unpack (unary expWordPR a-1))).map expOutputList

theorem expMapRuntimePartrec : Partrec₂ expMapRuntime := by
  have he : Computable (fun a=>unpack (unary expWordPR a-1)) :=
    Aperture.ComputabilityBridge.unpackPrim.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (literalUnaryPrim expWordPR).to_comp (Computable.const 1))
  exact (Partrec.map (evidenceListPartrec.comp Computable.fst (he.comp Computable.snd))
    (expOutputListPrim.to_comp.comp Computable.snd).to₂).to₂

theorem expMapRuntimeCode : ∃ c : RCode,∀ w a,c.eval (Nat.pair w a)=expMapRuntime w a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr expMapRuntimePartrec)
  exact ⟨c,fun w a=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def expStepMachine : RCode :=
  binaryApply (binaryMachine expConsPR)
    (applyIndexCode (.comp .left .left)
      (binaryApply (binaryMachine reverseGetPR) (.comp .right .left) (.comp .left .right)))
    (.comp .right .right)

theorem expStepMachineEval (w : Nat) (xs : List Nat) (i a : Nat) (hi:i<xs.length) :
    expStepMachine.eval (Nat.pair (Nat.pair w (pack xs)) (Nat.pair i a))=
      (evalIndex w (xs.reverse.getD i 0)).map (fun y=>test expConsPR y a) := by
  rw [expStepMachine,binaryApplyEval]
  have he : (applyIndexCode (.comp .left .left)
      (binaryApply (binaryMachine reverseGetPR) (.comp .right .left) (.comp .left .right))).eval
      (Nat.pair (Nat.pair w (pack xs)) (Nat.pair i a))=evalIndex w (xs.reverse.getD i 0) := by
    apply applyIndexTotalArgs
    · exact evalComp (leftEval _ _) (leftEval _ _)
    · rw [binaryApplyTotal (evalComp (leftEval _ _) (rightEval _ _))
        (evalComp (rightEval _ _) (leftEval _ _)),binaryMachineEval,reverseGetExact xs i hi]
      rfl
  rw [he,←Part.bind_some_eq_map]
  apply congrArg (Part.bind _)
  funext y
  rw [evalComp (rightEval _ _) (rightEval _ _),Part.bind_some,binaryMachineEval]

def expFoldMachine : RCode := .prec (.const Address.expNil.code) expStepMachine

theorem expFoldMachineEval (w : Nat) (xs : List Nat) (n : Nat) (h:n≤xs.length) :
    expFoldMachine.eval (Nat.pair (Nat.pair w (pack xs)) n)=
      (evidencePrefix w xs.reverse n).map expOutputList := by
  induction n with
  | zero => rw [expFoldMachine,eval_prec_zero,eval_const];rfl
  | succ n ih =>
    rw [expFoldMachine,eval_prec_succ,←expFoldMachine,ih (by omega)]
    simp only [evidencePrefix,Part.map_bind]
    change ((evidencePrefix w xs.reverse n).map expOutputList).bind _ = _
    rw [Part.bind_map]
    apply congrArg (Part.bind _)
    funext ys
    rw [expStepMachineEval w xs n _ (by omega),Part.map_map]
    rfl

def packedExpPR : PR 1 := one pred expWordPR
def expMapMachine : RCode :=
  binaryApply expFoldMachine
    (.pair .left (.comp (unaryMachine packedExpPR) .right))
    (.comp (unaryMachine wordLengthPR) (.comp (unaryMachine packedExpPR) .right))

theorem expMapMachineEval (w a : Nat) :
    expMapMachine.eval (Nat.pair w a)=expMapRuntime w a := by
  let xs:=unpack (unary expWordPR a-1)
  have h : (unaryMachine packedExpPR).eval a=Part.some (pack xs) := by
    rw [unaryMachineEval]; unfold packedExpPR
    have he : pack xs=unary expWordPR a-1 := pack_unpack _
    rw [he]; unfold unary; rw [runOne,runPred]
  rw [expMapMachine,binaryApplyTotal
    (evalPair (leftEval _ _) (evalComp (rightEval _ _) h))
    (evalComp (evalComp (rightEval _ _) h) (by rw [unaryMachineEval,wordLengthExact])),
    expFoldMachineEval w xs xs.length (Nat.le_refl _)]
  rfl

def expWitnessCode (w : Nat) : RCode := expMapMachine.curry w

theorem expWitnessCodeEval (w a : Nat) :
    (expWitnessCode w).eval a=expMapRuntime w a := by
  unfold expWitnessCode
  rw [Nat.Partrec.Code.eval_curry,expMapMachineEval]
theorem expWitnessCodePrim : Primrec expWitnessCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

theorem expMapImage {f : RCode} {xs ys : List Address}
    (h : List.Forall₂ (fun x y=>y.code∈f.eval x.code) xs ys) :
    (Address.exponent ys).code∈(expWitnessCode (Encodable.encode f)).eval (Address.exponent xs).code := by
  rw [expWitnessCodeEval]
  unfold expMapRuntime
  rw [expWordPRExact]
  simp only [Nat.add_sub_cancel,unpack_pack]
  have hm : List.Forall₂ (fun x y=>y∈evalIndex (Encodable.encode f) x) (xs.map Address.code) (ys.map Address.code) := by
    induction h with
    | nil => exact .nil
    | cons he ht ih => exact .cons (by simpa only [evalIndexCode] using he) ih
  exact expOutputListExact ys ▸ Part.mem_map expOutputList (evidenceListGraph hm)
noncomputable def effectiveAddressImage {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) (x : Address) : Address := by
  classical
  exact if h : Admits a x then Classical.choose (hf.total x h) else .unit

theorem effectiveAddressImageCorrect {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) {x : Address} (h : Admits a x) :
    Admits b (effectiveAddressImage hf x) ∧ (effectiveAddressImage hf x).code∈f.eval x.code := by
  classical
  rw [effectiveAddressImage,dite_eq_left h]
  exact Classical.choose_spec (hf.total x h)

theorem effectiveExponentWord {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) (xs : List Address)
    (ha : ∀ x∈xs,Admits a x) (hs : xs.Pairwise (fun x y=>Address.before x y=false)) :
    Admits (.exp b) (Address.exponent (xs.map (effectiveAddressImage hf))) ∧
    (Address.exponent (xs.map (effectiveAddressImage hf))).code∈(expWitnessCode (Encodable.encode f)).eval (Address.exponent xs).code := by
  let img := effectiveAddressImage hf
  have hc : ∀ x∈xs,Admits b (img x) ∧ (img x).code∈f.eval x.code :=
    fun x hx=>effectiveAddressImageCorrect hf (ha x hx)
  refine ⟨.exponent ?_ ?_,expMapImage ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact (hc y hy).1
  · rw [List.pairwise_map]
    induction hs with
    | nil => exact .nil
    | @cons x xs h ht ih =>
      apply List.Pairwise.cons
      · intro y hy
        have h₁ := hc x (by simp)
        have h₂ := hc y (List.mem_cons_of_mem _ hy)
        rw [← hf.exact _ _ _ _ (ha x (by simp)) (ha y (List.mem_cons_of_mem _ hy)) h₁.1 h₂.1 h₁.2 h₂.2]
        exact h y hy
      · exact ih (fun x hx=>ha x (List.mem_cons_of_mem _ hx)) (fun x hx=>hc x (List.mem_cons_of_mem _ hx))
  · clear hs
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (hc x (by simp)).2 (ih (fun x hx=>ha x (List.mem_cons_of_mem _ hx)) (fun x hx=>hc x (List.mem_cons_of_mem _ hx)))

theorem effectiveImageEq {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) {x y : Address} (hx : Admits a x) (hy : Admits a y) :
    effectiveAddressImage hf x=effectiveAddressImage hf y ↔ x=y := by
  have h₁ := effectiveAddressImageCorrect hf hx
  have h₂ := effectiveAddressImageCorrect hf hy
  exact ⟨hf.injective _ _ _ _ hx hy h₁.1 h₂.1 h₁.2 h₂.2,fun e=>congrArg _ e⟩
theorem effectiveImageBefore {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) {x y : Address} (hx : Admits a x) (hy : Admits a y) :
    Address.before x y=Address.before (effectiveAddressImage hf x) (effectiveAddressImage hf y) := by
  have h₁ := effectiveAddressImageCorrect hf hx
  have h₂ := effectiveAddressImageCorrect hf hy
  exact hf.exact _ _ _ _ hx hy h₁.1 h₂.1 h₁.2 h₂.2

theorem effectiveExponentBefore {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) (xs ys : List Address)
    (hx : ∀ x∈xs,Admits a x) (hy : ∀ y∈ys,Admits a y) :
    Address.before (Address.exponent xs) (Address.exponent ys) =
    Address.before (Address.exponent (xs.map (effectiveAddressImage hf))) (Address.exponent (ys.map (effectiveAddressImage hf))) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Address.exponent,Address.before]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Address.exponent,Address.before]
    | cons y ys =>
      simp only [List.map_cons,Address.exponent,Address.before]
      rw [effectiveImageBefore hf (hx x (by simp)) (hy y (by simp)),
        ih ys (fun a ha=>hx a (List.mem_cons_of_mem _ ha)) (fun a ha=>hy a (List.mem_cons_of_mem _ ha))]
      simp [effectiveImageEq hf (hx x (by simp)) (hy y (by simp))]

theorem effectiveExponentInj {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) (xs ys : List Address)
    (hx : ∀ x∈xs,Admits a x) (hy : ∀ y∈ys,Admits a y) :
    xs.map (effectiveAddressImage hf)=ys.map (effectiveAddressImage hf) → xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq]
      rintro ⟨he,ht⟩
      exact ⟨(effectiveImageEq hf (hx x (by simp)) (hy y (by simp))).mp he,
        ih ys (fun z hz=>hx z (List.mem_cons_of_mem _ hz)) (fun z hz=>hy z (List.mem_cons_of_mem _ hz)) ht⟩

theorem effectiveExponentMap {a b : Value} {f : RCode}
    (hf : EffectiveAddressEmbedding a b f) :
    EffectiveAddressEmbedding (.exp a) (.exp b) (expWitnessCode (Encodable.encode f)) := by
  let c:=expWitnessCode (Encodable.encode f)
  have pick : ∀ xs : List Address,∀ z : Address,
      (∀ x∈xs,Admits a x)→xs.Pairwise (fun x y=>Address.before x y=false)→
      z.code∈c.eval (Address.exponent xs).code→z=Address.exponent (xs.map (effectiveAddressImage hf)) := by
    intro xs z ha hs hz
    exact Address.codeInjective (Part.mem_unique hz (effectiveExponentWord hf xs ha hs).2)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    cases hx with
    | @exponent _ xs ha hs =>
      have h := effectiveExponentWord hf xs ha hs
      exact ⟨_,h.1,h.2⟩
  · intro x x' y y' hx hx' hy hy' e e'
    cases hx with
    | @exponent _ xs ha hs =>
      cases hx' with
      | @exponent _ ys hb ht =>
        rw [pick xs y ha hs e,pick ys y' hb ht e']
        exact effectiveExponentBefore hf xs ys ha hb
  · intro x x' y y' hx hx' hy hy' e e' h
    cases hx with
    | @exponent _ xs ha hs =>
      cases hx' with
      | @exponent _ ys hb ht =>
        rw [pick xs y ha hs e,pick ys y' hb ht e'] at h
        rw [effectiveExponentInj hf xs ys ha hb (Address.exponentInj h)]
#print axioms effectiveExponentMap
#print axioms expWitnessCodePrim
#print axioms expMapImage
end NativeLongAsk.OrderSemantic
