import NativeRawTypePlugComputable

namespace NativeQuery.NativeRawTypeReductionComputable
open Aperture Aperture.Bridge Aperture.Code Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.OrderFormation
open NativeQuery.NativeSyntaxNumbers NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeRawScopeComputable NativeQuery.NativeRawTypePlugComputable
open ArithmeticCodingMathlib
open scoped NativeQuery.NativeSyntaxPrimcodable

/-- Course-of-values recursion with a total recursive rather than PR step. -/
theorem courseTableComp {A B : Type} [Primcodable A] [Primcodable B]
    (step : A→Nat→List B→B) (h : Computable (fun p : A×Nat×List B=>step p.1 p.2.1 p.2.2)) :
    Computable₂ (courseTable step) := by
  let s : Computable₂ (fun (a : A) (p : Nat×List B)=>step a p.1 p.2::p.2) :=
    Computable.list_cons.comp h (Computable.snd.comp Computable.snd)
  have e := Computable.nat_rec (Computable.snd : Computable (Prod.snd : A×Nat→Nat))
    (Computable.const []) (s.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  refine Computable₂.mk (e.of_eq ?_)
  intro p
  induction p.2 with
  | zero=>rfl
  | succ n ih=>exact congrArg (fun l=>step p.1 n l::l) ih

theorem courseValueComp {A B : Type} [Primcodable A] [Primcodable B]
    (step : A→Nat→List B→B) (h : Computable (fun p : A×Nat×List B=>step p.1 p.2.1 p.2.2)) :
    Computable₂ (courseValue step) :=
  h.comp (Computable.fst.pair (Computable.snd.pair (courseTableComp step h)))

def readTy (n : Nat) : Ty := (Encodable.decode n : Option Ty).getD (.var 0)
theorem readTyComp : Computable readTy := Computable.option_getD Computable.decode (Computable.const _)
theorem readTyExact (a : Ty) : readTy (tyCode a)=a := by
  change (Encodable.decode (Encodable.encode a) : Option Ty).getD _=_
  simp

def plugCodes (a b : Nat) : Nat := tyCode ((readTy a).plug (readTy b))
theorem plugCodesComp : Computable₂ plugCodes :=
  plugNumberComputable.comp (readTyComp.comp Computable.fst |>.pair (readTyComp.comp Computable.snd))
theorem plugCodesExact (a b : Ty) : plugCodes (tyCode a) (tyCode b)=tyCode (a.plug b) := by
  simp [plugCodes,readTyExact]

def redHead (f a : Nat) : List Nat :=
  if rawTag f=3 then [plugCodes (rightNat f) a] else []

theorem redHeadComp : Computable₂ redHead := by
  apply Computable₂.mk
  have h1 : Computable (fun p : Nat×Nat=>decide (rawTag p.1=3)) :=
    ((Primrec.eq.comp (tagPrim.comp Primrec.fst) (Primrec.const 3)).decide).to_comp
  exact (Computable.cond h1 (Computable.list_cons.comp
    (plugCodesComp.comp (rightPrim.to_comp.comp Computable.fst) Computable.snd) (Computable.const []))
    (Computable.const [])).of_eq (fun p=>by simp [redHead])

theorem redHeadExact (f a : Ty) :
    redHead (tyCode f) (tyCode a)=(headRed f a).map tyCode := by
  cases f <;> simp [redHead,headRed,plugCodesExact]

def redStep (_ : Unit) (n : Nat) (l : List (List Nat)) : List Nat :=
  let a := leftNat n
  let b := rightNat n
  let A := previous [] n l a
  let B := previous [] n l b
  if rawTag n=1 then A.map (fun x=>tyArr x b) ++ B.map (tyArr a) else
  if rawTag n=2 then B.map (tyAll a) else
  if rawTag n=3 then B.map (tyLam a) else
  if rawTag n=4 then redHead a b ++ A.map (fun x=>tyApp x b) ++ B.map (tyApp a) else []

theorem redStepComp : Computable (fun p : Unit×Nat×List (List Nat)=>redStep p.1 p.2.1 p.2.2) := by
  let X := Unit×Nat×List (List Nat)
  have hn : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have ha := leftPrim.comp hn
  have hb := rightPrim.comp hn
  have ht := tagPrim.comp hn
  have hA := (previous_prim ([] : List Nat)).comp (hn.pair ((Primrec.snd.comp Primrec.snd).pair ha))
  have hB := (previous_prim ([] : List Nat)).comp (hn.pair ((Primrec.snd.comp Primrec.snd).pair hb))
  have arrL := Primrec.list_map hA (tyArrPR.comp Primrec.snd (hb.comp Primrec.fst)).to₂
  have arrR := Primrec.list_map hB (tyArrPR.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  have allR := Primrec.list_map hB (tyAllPR.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  have lamR := Primrec.list_map hB (tyLamPR.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  have appL := Primrec.list_map hA (tyAppPR.comp Primrec.snd (hb.comp Primrec.fst)).to₂
  have appR := Primrec.list_map hB (tyAppPR.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  let eq (k : Nat) := ((Primrec.eq.comp ht (Primrec.const k)).decide).to_comp
  have h0 := redHeadComp.comp ha.to_comp hb.to_comp
  refine (Computable.cond (eq 1) (Computable.list_append.comp arrL.to_comp arrR.to_comp)
    (Computable.cond (eq 2) allR.to_comp
      (Computable.cond (eq 3) lamR.to_comp
        (Computable.cond (eq 4)
          (Computable.list_append.comp (Computable.list_append.comp h0 appL.to_comp) appR.to_comp)
          (Computable.const []))))).of_eq ?_
  intro p
  unfold redStep
  by_cases e1 : rawTag p.2.1=1 <;> by_cases e2 : rawTag p.2.1=2 <;>
    by_cases e3 : rawTag p.2.1=3 <;> by_cases e4 : rawTag p.2.1=4 <;> simp [e1,e2,e3,e4]

def redCode (n : Nat) := courseValue redStep () n
theorem redCodeComp : Computable redCode := (courseValueComp _ redStepComp).comp (Computable.const ()) Computable.id
theorem redPrev (n j : Nat) (h : j<n) :
    previous [] n (courseTable redStep () n) j=redCode j := previous_correct [] redStep () n j h

theorem tyLamExact (k : Kind) (b : Ty) : tyLam (kindCode k) (tyCode b)=tyCode (.lam k b) := by
  unfold tyLam binNode NativeSyntaxNumbers.atom fork
  rw [tyCode_lam,rawBin,atomPR_correct]
theorem tyAppExact (a b : Ty) : tyApp (tyCode a) (tyCode b)=tyCode (.app a b) := by
  unfold tyApp binNode NativeSyntaxNumbers.atom fork
  rw [tyCode_app,rawBin,atomPR_correct]

theorem redCodeExact (a : Ty) : redCode (tyCode a)=(reductions a).map tyCode := by
  induction a with
  | var i=>simp [redCode,courseValue,redStep,reductions]
  | arr a b ia ib=>
    have lt := child_lt (tyCode (.arr a b)) (by have := tyCode_pos (.arr a b);omega)
    simp only [tyArrL,tyArrR] at lt
    change redStep () (tyCode (.arr a b)) _=_
    simp only [redStep,tyArrL,tyArrR,tyTag_exact,tyTag,redPrev _ _ lt.1,redPrev _ _ lt.2]
    simp [ia,ib,reductions,List.map_map,Function.comp_def,tyArrExact]
  | all k b ih=>
    have lt := (child_lt (tyCode (.all k b)) (by have := tyCode_pos (.all k b);omega)).2
    rw [tyAllR] at lt
    change redStep () (tyCode (.all k b)) _=_
    simp only [redStep,tyAllL,tyAllR,tyTag_exact,tyTag,redPrev _ _ lt]
    simp [ih,reductions,List.map_map,Function.comp_def,tyAllExact]
  | lam k b ih=>
    have lt := (child_lt (tyCode (.lam k b)) (by have := tyCode_pos (.lam k b);omega)).2
    rw [tyLamR] at lt
    change redStep () (tyCode (.lam k b)) _=_
    simp only [redStep,tyLamL,tyLamR,tyTag_exact,tyTag,redPrev _ _ lt]
    simp [ih,reductions,List.map_map,Function.comp_def,tyLamExact]
  | app f a if' ia=>
    have lt := child_lt (tyCode (.app f a)) (by have := tyCode_pos (.app f a);omega)
    simp only [tyAppL,tyAppR] at lt
    change redStep () (tyCode (.app f a)) _=_
    simp only [redStep,tyAppL,tyAppR,tyTag_exact,tyTag,redPrev _ _ lt.1,redPrev _ _ lt.2]
    simp [if',ia,reductions,List.map_map,Function.comp_def,tyAppExact,redHeadExact]

attribute [local irreducible] redCode

def redAccept (a b : Ty) : Bool := (redCode (tyCode a)).any (fun x=>x==tyCode b)
theorem redAcceptComp : Computable₂ redAccept := by
  apply Computable₂.mk
  have h : Computable (fun p : Ty×Ty=>redCode (tyCode p.1)) :=
    redCodeComp.comp (Computable.encode.comp Computable.fst)
  have he := Primrec.list_any (Primrec.fst : Primrec (Prod.fst : List Nat×Nat→List Nat))
    ((Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)
  change Computable (fun p : Ty×Ty=> (redCode (tyCode p.1)).any (fun x=>x==tyCode p.2))
  exact he.to_comp.comp (h.pair (Computable.encode.comp Computable.snd))
theorem redAcceptExact (a b : Ty) : redAccept a b=true ↔ b∈reductions a := by
  rw [redAccept,redCodeExact,List.any_eq_true]
  constructor
  · rintro ⟨n,hn,hn'⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
    have eq := tyCode_inj (beq_iff_eq.mp hn')
    simpa [eq] using hc
  · intro h
    exact ⟨tyCode b,List.mem_map.mpr ⟨b,h,rfl⟩,by simp⟩

def convStep (s : Option Ty) (b : Ty) : Option Ty :=
  match s with
  | none=>none
  | some a=>if redAccept a b then some b else none

theorem convStepComp : Computable₂ convStep := by
  apply Computable₂.mk
  let X := Option Ty×Ty
  have h : Computable (fun p : X×Ty=>redAccept p.2 p.1.2) :=
    redAcceptComp.comp Computable.snd (Computable.snd.comp Computable.fst)
  exact (Computable.option_casesOn Computable.fst (Computable.const none)
    ((Computable.cond h (Computable.option_some.comp (Computable.snd.comp Computable.fst))
      (Computable.const none)).to₂)).of_eq (fun p=>by cases p.1 <;> simp [convStep])

def convMachine (a : Ty) (l : List Ty) : Option Ty := l.foldl convStep (some a)
theorem convMachineComp : Computable₂ convMachine := by
  apply Computable₂.mk
  exact Computable.listFoldl (fun p : Ty×List Ty=>p.2) (fun p=>some p.1) (fun _ s b=>convStep s b)
    Computable.snd (Computable.option_some.comp Computable.fst)
    (convStepComp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))

theorem convMachineExact (a : Ty) (l : List Ty) : convMachine a l=NativeQuery.NativeRawCertificate.conversion a l := by
  have hf : ∀ l : List Ty,l.foldl convStep none=none := by
    intro l; induction l with
    | nil=>rfl
    | cons b bs ih=>exact ih
  induction l generalizing a with
  | nil=>rfl
  | cons b bs ih=>
    simp only [convMachine,List.foldl_cons,convStep,NativeQuery.NativeRawCertificate.conversion]
    by_cases h : redAccept a b=true
    · simp [h,(redAcceptExact _ _).mp h]
      exact ih b
    · have hn : ¬ b∈reductions a := fun hb=>h ((redAcceptExact _ _).mpr hb)
      simp [h,hn,hf]

theorem conversionComputable : Computable₂ NativeQuery.NativeRawCertificate.conversion :=
  convMachineComp.of_eq (fun p=>convMachineExact p.1 p.2)

#print axioms conversionComputable
#print axioms redCodeComp
#print axioms redCodeExact
end NativeQuery.NativeRawTypeReductionComputable
