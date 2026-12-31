import ArithmeticCodingMathlib.CanonicalEncoding
import ArithmeticCodingMathlib.SerialPRFold
import NativeQueryComputability.CanonicalCoding
import AddressedTypeTranslation


/-! Canonical finite-tree encoding of the addressed graded type
annotations. This datatype previously had no numerical ABI. -/
namespace NativeQuery.AddressedTypeCoding
open Aperture.Batch Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Index
open NativeQuery.AddressedTypeTranslation
abbrev A := ATy

def code : A→Nat
  | .ground=>0
  | .var i=>encode 1 i
  | .arr a b=>encode 2 (encode (code a) (code b))
  | .all j b=>encode 3 (encode j (code b))
  | .app j f b=>encode 4 (encode j (encode f (code b)))

def readFuel : Nat→Nat→A
  | 0,_=>.ground
  | k+1,n=>
    let t := (decode n).1; let v := (decode n).2
    let a := (decode v).1; let b := (decode v).2
    match t with
    | 0=>.ground
    | 1=>.var v
    | 2=>.arr (readFuel k a) (readFuel k b)
    | 3=>.all a (readFuel k b)
    | 4=>.app a (decode b).1 (readFuel k (decode b).2)
    | _=>.ground

def read (n : Nat) := readFuel (n+1) n

theorem readFuelExact (a : A) (k : Nat) (h : code a<k) : readFuel k (code a)=a := by
  induction a generalizing k with
  | ground=>cases k <;> first | omega | rfl
  | var i=>
    cases k with
    | zero=>omega
    | succ k=>simp [code,readFuel,decoded]
  | arr a b ia ib=>
    cases k with | zero=>omega | succ k=>
    have h1:=FoldOps.pair_ge (code a) (code b)
    have h2:=FoldOps.pair_ge 2 (encode (code a) (code b))
    simp only [code,readFuel,decoded]; rw [ia k (by simp [code] at h;omega),ib k (by simp [code] at h;omega)]
  | all j b ih=>
    cases k with | zero=>omega | succ k=>
    have h1:=FoldOps.pair_ge j (code b)
    have h2:=FoldOps.pair_ge 3 (encode j (code b))
    simp only [code,readFuel,decoded]; rw [ih k (by simp [code] at h;omega)]
  | app j f b ih=>
    cases k with | zero=>omega | succ k=>
    have h1:=FoldOps.pair_ge f (code b)
    have h2:=FoldOps.pair_ge j (encode f (code b))
    have h3:=FoldOps.pair_ge 4 (encode j (encode f (code b)))
    simp only [code,readFuel,decoded]; rw [ih k (by simp [code] at h;omega)]

theorem readExact (a : A) : read (code a)=a := readFuelExact a _ (Nat.lt_succ_self _)

def normStep (l : List Nat) : Nat :=
  let t := (decode l.length).1; let v := (decode l.length).2
  let a := (decode v).1; let b := (decode v).2
  if t=1 then encode 1 v else
  if t=2 then encode 2 (encode (l.getD a 0) (l.getD b 0)) else
  if t=3 then encode 3 (encode a (l.getD b 0)) else
  if t=4 then encode 4 (encode a (encode (decode b).1 (l.getD (decode b).2 0))) else 0

def norm (n : Nat) : Nat := normStep (List.ofFn fun i : Fin n=>norm i.val)
termination_by n
decreasing_by exact i.isLt

theorem normEq (n : Nat) : norm n=normStep ((List.range n).map norm) := by
  rw [norm]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem normStepPrim : Primrec normStep := by
  let t := firstPrim.comp (Primrec.list_length : Primrec (@List.length Nat))
  let v := secondPrim.comp (Primrec.list_length : Primrec (@List.length Nat))
  let a := firstPrim.comp v; let b := secondPrim.comp v
  let d {f : List Nat→Nat} (hf : Primrec f) : Primrec (fun l : List Nat=>l.getD (f l) 0) := (Primrec.list_getD 0).comp Primrec.id hf
  unfold normStep
  exact Primrec.ite (Primrec.eq.comp t (Primrec.const 1)) (pairPrim.comp (Primrec.const 1) v)
    (Primrec.ite (Primrec.eq.comp t (Primrec.const 2)) (pairPrim.comp (Primrec.const 2) (pairPrim.comp (d a) (d b)))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 3)) (pairPrim.comp (Primrec.const 3) (pairPrim.comp a (d b)))
        (Primrec.ite (Primrec.eq.comp t (Primrec.const 4)) (pairPrim.comp (Primrec.const 4)
          (pairPrim.comp a (pairPrim.comp (firstPrim.comp b) (d (secondPrim.comp b))))) (Primrec.const 0))))

theorem normPrim : Primrec norm :=
  (Primrec.nat_strong_rec (fun (_ : Unit) n=>norm n)
    (Primrec.to₂ (Primrec.option_some.comp (normStepPrim.comp Primrec.snd))) (by intro _ n; rw [normEq])).comp (Primrec.const ()) Primrec.id

private theorem splitPair (n : Nat) : ∃ a b,n=encode a b := ⟨(decode n).1,(decode n).2,(encoded n).symm⟩

theorem normReadFuel (n k : Nat) (h : n<k) : norm n=code (readFuel k n) := by
  induction k generalizing n with
  | zero=>omega
  | succ k ih=>
    obtain ⟨t,v,rfl⟩ := splitPair n
    obtain ⟨a,b,rfl⟩ := splitPair v
    obtain ⟨f,u,rfl⟩ := splitPair b
    rw [normEq]
    have E (x : Nat) (hx : x<encode t (encode a (encode f u))) :
        ((List.range (encode t (encode a (encode f u)))).map norm).getD x 0=code (readFuel k x) := by
      rw [show ((List.range (encode t (encode a (encode f u)))).map norm).getD x 0=norm x by simp [List.getD,hx]]
      exact ih _ (by omega)
    have ab:=FoldOps.pair_ge a (encode f u)
    have fu:=FoldOps.pair_ge f u
    have tb:=FoldOps.pair_ge t (encode a (encode f u))
    rcases t with _ | _ | _ | _ | _ | t
    all_goals simp only [normStep,List.length_map,List.length_range,decoded,readFuel,code,Nat.reduceEqDiff,ite_true,ite_false]
    all_goals rw [E _ (by omega)]
    rw [E _ (by omega)]

theorem normExact (n : Nat) : norm n=code (read n) := normReadFuel n (n+1) (Nat.lt_succ_self _)

scoped instance atypePrimcodable : Primcodable A :=
  Aperture.ComputabilityBridge.canonicalPrimcodable code read readExact norm normPrim normExact

open scoped NativeQuery.AddressedTypeCoding

theorem varPrim : Primrec (fun i=>Aperture.Tier.Ty.var i) :=
  Primrec.encode_iff.mp (pairPrim.comp (Primrec.const 1) Primrec.id)
theorem arrPrim : Primrec₂ Aperture.Tier.Ty.arr :=
  Primrec₂.encode_iff.mp (pairPrim.comp (Primrec.const 2) (pairPrim.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
theorem allPrim : Primrec₂ Aperture.Tier.Ty.all :=
  Primrec₂.encode_iff.mp (pairPrim.comp (Primrec.const 3) (pairPrim.comp Primrec.fst (Primrec.encode.comp Primrec.snd)))
theorem appPrim : Primrec (fun p : Nat×Nat×A=>Aperture.Tier.Ty.app p.1 p.2.1 p.2.2) :=
  Primrec.encode_iff.mp (pairPrim.comp (Primrec.const 4) (pairPrim.comp Primrec.fst
    (pairPrim.comp (Primrec.fst.comp Primrec.snd) (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))

#print axioms atypePrimcodable
#print axioms normPrim
#print axioms normExact
end NativeQuery.AddressedTypeCoding


/-! Primitive recursive lookup and variable formation in the actual
finite-kind addressed type translation. -/
namespace NativeQuery.AddressedContextComputable
open NativeLongAsk
open NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeSyntaxNumbers NativeQuery.AddressedTypeTranslation
open scoped NativeQuery.NativeSyntaxPrimcodable

private theorem filterPrim {A B : Type} [Primcodable A] [Primcodable B]
    {l : A→List B} {p : A→B→Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a=>(l a).filter (p a)) := by
  have h : Primrec (fun a=>(l a).foldr (fun b s=> bif p a b then b::s else s) []) :=
    Primrec.list_foldr hl (Primrec.const []) (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))
  refine h.of_eq fun a=>?_ 
  induction l a with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.foldr_cons,List.filter_cons,ih]
    cases p a x <;> rfl

def positions (κ : List Nat) (j : Nat) := (List.range κ.length).filter fun i=>decide (κ[i]? = some j)

theorem positionsPrim : Primrec₂ positions :=
  Primrec₂.mk <| filterPrim (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec₂.mk <| (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))).decide)

theorem positionsCons (k : Nat) (κ : List Nat) (j : Nat) :
    positions (k::κ) j=(if k=j then [0] else []) ++ (positions κ j).map Nat.succ := by
  unfold positions
  rw [List.length_cons,List.range_succ_eq_map]
  simp [List.filter_cons,List.filter_map,Function.comp_def]
  split <;> simp_all

theorem locateExact (κ : List Nat) (j i : Nat) : locate κ j i=(positions κ j)[i]? := by
  induction κ generalizing i with
  | nil=>rfl
  | cons k κ ih=>
    change (if k=j then match i with | 0=>some 0 | i+1=>(locate κ j i).map Nat.succ
      else (locate κ j i).map Nat.succ)=(positions (k::κ) j)[i]?
    rw [positionsCons]
    by_cases h : k=j
    · cases i <;> simp [h,ih]
    · simp [h,ih]

theorem locatePrim : Primrec (fun p : List Nat×Nat×Nat=>locate p.1 p.2.1 p.2.2) :=
  (Primrec.list_getElem?.comp (positionsPrim.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).of_eq fun p=>(locateExact p.1 p.2.1 p.2.2).symm

theorem tyVarPrim : Primrec Ty.var :=
  Primrec.encode_iff.mp (varPR.of_eq fun n=>by
    change var n=tyCode (.var n)
    unfold var unNode atom fork
    rw [tyCode_var,rawVar,atomPR_correct,atomPR_correct])

theorem tyLamExact (k : NativeLongAsk.Kind) (a : Ty) :
    tyLam (kindCode k) (tyCode a)=tyCode (.lam k a) := by
  unfold tyLam binNode atom fork
  rw [tyCode_lam,rawBin,atomPR_correct]

theorem tyLamPrim : Primrec₂ Ty.lam :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (tyLamPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>tyLamExact a.1 a.2)

theorem tyAppExact (f a : Ty) : tyApp (tyCode f) (tyCode a)=tyCode (.app f a) := by
  unfold tyApp binNode atom fork
  rw [tyCode_app,rawBin,atomPR_correct]

theorem tyAppPrim : Primrec₂ Ty.app :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (tyAppPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>tyAppExact a.1 a.2)

theorem constantTypePrim : Primrec constantType := by
  exact (Primrec.nat_casesOn Primrec.id (Primrec.const CN)
    (Primrec.to₂ (tyLamPrim.comp (levelKindPR.comp Primrec.snd) (Primrec.const CN)))).of_eq fun n=>by cases n <;> rfl

theorem typeVarPrim : Primrec (fun p : List Nat×Nat×Nat=>typeVar p.1 p.2.1 p.2.2) :=
  (Primrec.option_casesOn (g:=fun (_ : List Nat×Nat×Nat) p=>Ty.var p) locatePrim
    (constantTypePrim.comp (Primrec.fst.comp Primrec.snd))
    ((tyVarPrim.comp Primrec.snd).to₂)).of_eq fun p=>by unfold typeVar; cases locate p.1 p.2.1 p.2.2 <;> rfl

#print axioms locatePrim
#print axioms typeVarPrim
end NativeQuery.AddressedContextComputable

