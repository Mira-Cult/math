import L2Logic.ArithmeticalRelations
import L2Logic.CodedACA0
import OrdinalAnalysisAdaptersGoodsteinMathlib436.CodedTowerFormula
import ArithmeticCodingMathlib.PrimrecBridge
import ArithmeticCoding.Word

/-! Actual arithmetic definitions for the coded Goodstein model's graph
closure operations. The only parameters are the already present coded
graphs of the input functions. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Arithmetic
open L2Logic.L2 Aperture.Bridge Aperture.Code
open OrdinalProperties.OmegaList BeeperPA.Ordinal BeeperPA.Ordinal.Coding

def v1 {A : Type} (a : A) : Fin 1→A := fun _=>a
def v2 {A : Type} (a b : A) : Fin 2→A := Fin.cases a (v1 b)
def v3 {A : Type} (a b c : A) : Fin 3→A := Fin.cases a (v2 b c)
def v4 {A : Type} (a b c d : A) : Fin 4→A := Fin.cases a (v3 b c d)

@[simp] theorem v2_0 {A : Type} (a b : A) : v2 a b 0=a := rfl
@[simp] theorem v2_1 {A : Type} (a b : A) : v2 a b 1=b := rfl
@[simp] theorem v3_0 {A : Type} (a b c : A) : v3 a b c 0=a := rfl
@[simp] theorem v3_1 {A : Type} (a b c : A) : v3 a b c 1=b := rfl
@[simp] theorem v3_2 {A : Type} (a b c : A) : v3 a b c 2=c := rfl
@[simp] theorem cs0 {n : Nat} (a : Nat) (xs : Fin n→Nat) : cons a xs 0=a := rfl
@[simp] theorem cs11 (a : Nat) (xs : Fin 1→Nat) : cons a xs 1=xs 0 := rfl
@[simp] theorem cs21 (a : Nat) (xs : Fin 2→Nat) : cons a xs 1=xs 0 := rfl
@[simp] theorem cs22 (a : Nat) (xs : Fin 2→Nat) : cons a xs 2=xs 1 := rfl
@[simp] theorem cs31 (a : Nat) (xs : Fin 3→Nat) : cons a xs 1=xs 0 := rfl
@[simp] theorem cs32 (a : Nat) (xs : Fin 3→Nat) : cons a xs 2=xs 1 := rfl
@[simp] theorem cs33 (a : Nat) (xs : Fin 3→Nat) : cons a xs 3=xs 2 := rfl

theorem toArith {R : Real} {B : Assignment} {P : Nat→Prop}
    (h : Defines R B (fun xs : Fin 1→Nat => P (xs 0))) :
    Arithmetical R P := by
  obtain ⟨p,hp,eq⟩ := h (v1 (.var 0))
  refine ⟨p,[],B,0,hp,fun a=>?_⟩
  simpa [v1,PALogic.Spec.PA.Term.eval,lookup] using eq [(0,a)]

theorem codePredicate {R : Real} {B : Assignment} {P : Nat→Nat→Prop}
    (h : Defines R B (fun xs : Fin 2→Nat => P (xs 0) (xs 1))) :
    Arithmetical R (fun p => P (unpair p).1 (unpair p).2) := by
  apply toArith
  apply (h.mapPR (v2 first second)).congr
  intro xs
  change P (unary first (xs 0)) (unary second (xs 0)) ↔ _
  rw [runFirst,runSecond]

theorem graphDefinable {R : Real} {f : Nat→Nat} (h : numGraph R f) :
    ∃ B : Assignment, Defines R B (fun xs : Fin 2→Nat => f (xs 0)=xs 1) := by
  obtain ⟨I,hI⟩ := (graphEquiv R f).mp h
  refine ⟨[(0,I)],(Defines.graphMember R [(0,I)] 0).congr ?_⟩
  intro xs
  simpa [lookup] using hI (xs 0) (xs 1)

theorem primitiveFormula (R : Real) (f : Nat→Nat) (h : Primrec f) :
    Arithmetical R (graphSet f) := by
  have h' : Primrec (fun a : Nat×Nat => f a.1) := h.comp Primrec.fst
  obtain ⟨p,hp⟩ := Aperture.ComputabilityBridge.literalPR₂ (f:=fun n (_:Nat) => f n) h'.to₂
  apply codePredicate (B:=[]) (P:=fun n y=>f n=y)
  let q : PR 1 := two p (.proj 0) .zero
  apply (Defines.prGraph R [] q |>.reindex (v2 1 0)).congr
  intro xs
  change q.eval (fun _ => xs 0)=xs 1 ↔ _
  dsimp only [q]
  rw [runTwo,PR.eval,PR.eval,hp]

theorem listCodePack (l : List Nat) : listCode l=Aperture.KB.pack l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listCode,Aperture.KB.pack,ih]

def getCode {n : Nat} (k w : PR n) : PR n := hd (two (iterate tails) k w)
def tailAt {n : Nat} (k w : PR n) : PR n := two (iterate tails) k w

theorem tailAtExact {n : Nat} (k w : PR n) (xs : Fin n→Nat) :
    (tailAt k w).eval xs = listCode ((Aperture.KB.unpack (w.eval xs)).drop (k.eval xs)) := by
  rw [tailAt,runTwo,listCodePack,←dropCode, Aperture.KB.pack_unpack]

theorem getCodeExact {n : Nat} (k w : PR n) (xs : Fin n→Nat) :
    (getCode k w).eval xs = (Aperture.KB.unpack (w.eval xs)).getD (k.eval xs) 0 := by
  unfold getCode
  rw [runHd,show (two (iterate tails) k w).eval xs=(tailAt k w).eval xs by rfl,tailAtExact,listCodePack]
  let l := Aperture.KB.unpack (w.eval xs)
  have headDrop (l : List Nat) (j : Nat) : (l.drop j).headD 0 = l.getD j 0 := by
    induction j generalizing l with
    | zero => cases l <;> rfl
    | succ j ih => cases l with
      | nil => rfl
      | cons a l => exact ih l
  have eq := headDrop l (k.eval xs)
  rw [←eq]
  cases h : l.drop (k.eval xs) with
  | nil => rfl
  | cons a t => simp [Aperture.KB.pack,Aperture.Batch.decoded]

theorem listCodeNonzero (l : List Nat) : listCode l≠0 ↔ l≠[] := by
  cases l <;> simp [listCode]

theorem tailAtNonempty {n : Nat} (k w : PR n) (xs : Fin n→Nat) :
    (tailAt k w).eval xs≠0 ↔ k.eval xs < (Aperture.KB.unpack (w.eval xs)).length := by
  rw [tailAtExact,listCodeNonzero]
  simp

theorem exponentCode (a : RawE0) : listCode ((exponents a).map code)=code a := by
  induction a with
  | zero => rfl
  | cons a r _ ih => simp [exponents,listCode,code_cons,ih]

theorem expandFormula {R : Real} {f : Nat→Nat} (hf : numGraph R f) :
    Arithmetical R (graphSet (fun n=>listCode (expandCodes f n))) := by
  obtain ⟨B,hB⟩ := graphDefinable hf
  apply codePredicate (B:=B) (P:=fun n y=>listCode (expandCodes f n)=y)
  apply hB.congr
  intro xs
  simp [expandCodes,exponentCode,code_read]

theorem coordinateFormula {R : Real} {s : Nat→List Nat} (hs : listGraph R s) (N k : Nat) :
    Arithmetical R (graphSet (fun j=>(s (N+j)).getD k 0)) := by
  obtain ⟨B,D⟩ := graphDefinable hs
  apply codePredicate (B:=B) (P:=fun j y=>(s (N+j)).getD k 0=y)
  let p : PR 3 := add (constant N) (.proj 1)
  let q : PR 3 := getCode (constant k) (.proj 0)
  have G := D.mapPR (v2 p (.proj 0))
  have H := Defines.prEq R B q (.proj 2)
  apply (G.and H).ex.congr
  intro xs
  change (∃ u, listCode (s (p.eval (cons u xs)))=u ∧ q.eval (cons u xs)=xs 1) ↔ _
  simp only [p,runAdd,runConstant,PR.eval,cs21,q,getCodeExact,cs0]
  constructor
  · rintro ⟨u,rfl,h⟩; simpa [listCodePack,Aperture.KB.unpack_pack] using h
  · intro h
    exact ⟨listCode (s (N+xs 0)),rfl,by simpa [listCodePack,Aperture.KB.unpack_pack] using h⟩

theorem stableFormula {R : Real} {s : Nat→List Nat} (hs : listGraph R s) :
    Arithmetical R (fun p => StableCoordinate s (unpair p).1 (unpair p).2) := by
  obtain ⟨B,D⟩ := graphDefinable hs
  -- variables are [word,n,k,v], then existentially forget word.
  have G := D.reindex (v2 (1:Fin 4) 0)
  have L := (Defines.prEq R B (tailAt (.proj (2:Fin 4)) (.proj 0)) .zero).neg
  have V := Defines.prEq R B (getCode (.proj (2:Fin 4)) (.proj 0)) (.proj 3)
  have Q : Defines R B (fun xs : Fin 3→Nat => xs 1 < (s (xs 0)).length ∧ (s (xs 0)).getD (xs 1) 0=xs 2) := by
    apply (G.and (L.and V)).ex.congr
    intro xs
    simp only [v2_0,v2_1,PR.eval,cs0,cs31,cs32,cs33,tailAtNonempty,getCodeExact]
    constructor
    · rintro ⟨w,rfl,h⟩; simpa [listCodePack,Aperture.KB.unpack_pack] using h
    · intro h; exact ⟨listCode (s (xs 0)),rfl,by simpa [listCodePack,Aperture.KB.unpack_pack] using h⟩
  -- [n,N,k,v] and bounded condition n≥N.
  have J := (Defines.prLt R B (.proj (0:Fin 4)) (.proj 1)).neg
  have H := Q.reindex (v3 (0:Fin 4) 2 3)
  apply codePredicate (B:=B) (P:=StableCoordinate s)
  apply ((J.imp H).all.ex).congr
  intro xs
  simp [PR.eval,StableCoordinate,not_lt]

theorem rawComparator (R : Real) (B : Assignment) :
    Defines R B (fun xs : Fin 2→Nat => rawR (xs 0) (xs 1)) := by
  apply (Defines.prValue R B rawLess 1).congr
  intro xs
  have eq : xs=cons (xs 0) (cons (xs 1) Fin.elim0) := by
    funext j; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k=>Fin.elim0 k) j) j
  have code : rawLess.eval xs = test rawLess (xs 0) (xs 1) := by
    conv_lhs => rw [eq]
    rfl
  rw [code,←code_read (xs 0),←code_read (xs 1),rawLess_exact]
  simp [rawR,read_code]

theorem functionComparator {R : Real} {B : Assignment} {f : Nat→Nat}
    (D : Defines R B (fun xs : Fin 2→Nat => f (xs 0)=xs 1)) :
    Defines R B (fun xs : Fin 2→Nat => rawR (f (xs 0)) (f (xs 1))) := by
  -- quantified [v,u,i,j], u=f(i), v=f(j)
  have U := D.reindex (v2 (2:Fin 4) 1)
  have V := D.reindex (v2 (3:Fin 4) 0)
  have L := (rawComparator R B).reindex (v2 (1:Fin 4) 0)
  apply ((U.and (V.and L)).ex.ex).congr
  intro xs
  simp

theorem nextDropDef {R : Real} {B : Assignment} {f : Nat→Nat}
    (D : Defines R B (fun xs : Fin 2→Nat => f (xs 0)=xs 1)) :
    Defines R B (fun xs : Fin 2→Nat => NextDrop rawR f (xs 0) (xs 1)) := by
  have F := functionComparator D
  have IJ := Defines.prLt R B (.proj (0:Fin 2)) (.proj 1)
  have cmp := F.reindex (v2 (1:Fin 2) 0)
  -- [k,i,j], no smaller witness to the strict drop.
  have IK := Defines.prLt R B (.proj (1:Fin 3)) (.proj 0)
  have KJ := Defines.prLt R B (.proj (0:Fin 3)) (.proj 2)
  have KI := (F.reindex (v2 (0:Fin 3) 1)).neg
  apply (IJ.and (cmp.and ((IK.imp (KJ.imp KI)).all))).congr
  intro xs
  simp [PR.eval,NextDrop]

theorem dropFormula {R : Real} {f : Nat→Nat} (hf : numGraph R f) :
    Arithmetical R (fun p => DropGraph rawR f (unpair p).1 (unpair p).2) := by
  obtain ⟨B,D⟩ := graphDefinable hf
  have next := nextDropDef D
  -- [path,n,y]. The exact length test is nonempty tail at n,
  -- empty tail at successor n.
  have low := (Defines.prEq R B (tailAt (.proj (1:Fin 3)) (.proj 0)) .zero).neg
  have high := Defines.prEq R B (tailAt (inc (.proj (1:Fin 3))) (.proj 0)) .zero
  have start := Defines.prEq R B (getCode .zero (.proj (0:Fin 3))) .zero
  -- [k,path,n,y].
  have steps := next.mapPR (v2 (getCode (.proj (0:Fin 4)) (.proj 1))
    (getCode (inc (.proj 0)) (.proj 1)))
  have bound := Defines.prLt R B (.proj (0:Fin 4)) (.proj 2)
  have allSteps := (bound.imp steps).all
  have finish := D.mapPR (v2 (getCode (.proj (1:Fin 3)) (.proj 0)) (.proj 2))
  apply codePredicate (B:=B) (P:=DropGraph rawR f)
  apply (low.and (high.and (start.and (allSteps.and finish)))).ex.congr
  intro xs
  simp only [PR.eval,v2_0,v2_1,runInc,tailAtNonempty,getCodeExact,cs0,cs21,cs22,cs31,cs32]
  constructor
  · rintro ⟨p,lp,hp,init,steps,finish⟩
    let path := Aperture.KB.unpack p
    change xs 0 < path.length at lp
    have hp' : path.length≤xs 0+1 := by
      by_contra h
      have nz := (tailAtNonempty (inc (.proj (1:Fin 3))) (.proj 0) (cons p xs)).mpr (by
        simpa only [runInc,PR.eval,cs21,cs0,path] using Nat.lt_of_not_ge h)
      exact nz hp
    exact ⟨path,by omega,init,steps,finish⟩
  · rintro ⟨path,len,init,steps,finish⟩
    let p := listCode path
    have read : Aperture.KB.unpack p=path := by simp [p,listCodePack,Aperture.KB.unpack_pack]
    refine ⟨p,by rw [read,len]; omega,?_ ,?_ ,?_ ,?_⟩
    · by_contra nz
      have lt := (tailAtNonempty (inc (.proj (1:Fin 3))) (.proj 0) (cons p xs)).mp nz
      simp only [runInc,PR.eval,cs21,cs0,read,len,Nat.lt_irrefl] at lt
    · simpa only [read] using init
    · simpa only [read] using steps
    · simpa only [read] using finish

theorem actualGraphFormulas (R : Real) : GraphFormulas R where
  coordinate := fun _s hs N k => coordinateFormula hs N k
  drops := fun _f hf => dropFormula hf
  stable := fun _s hs => stableFormula hs
  primitive := primitiveFormula R
  expand := fun _f hf => expandFormula hf

theorem modelGoodsteinClosed {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) : ∀ n, ∃ i, run n i=0 :=
  codedGoodstein h c (actualGraphFormulas R)

theorem zeroTestFormula : ∃ p : PALogic.Spec.PA.Form, ∀ a : PALogic.Spec.PA.Env,
    p.holds a ↔ run (a 0) (a 1)=0 := by
  obtain ⟨d,hd⟩ := Aperture.ComputabilityBridge.literalPR₂ runPR
  obtain ⟨p,hp⟩ := PALogic.PRRepresentation.allPR d
    (v2 (PALogic.Spec.PA.Term.var 0) (.var 1)) .zero
  refine ⟨p,fun a => ?_⟩
  rw [hp]
  have eq : (fun j => (v2 (PALogic.Spec.PA.Term.var 0) (.var 1) j).eval a)=
      cons (a 0) (cons (a 1) Fin.elim0) := by
    funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun i => Fin.elim0 i) k) j
  rw [eq]
  exact Iff.of_eq (congrArg (fun n => n=0) (hd (a 0) (a 1)))

/-- The SAME fixed genuine arithmetic sentence is satisfied in every
given real-coded arithmetical-comprehension omega-model with its
compositional satisfaction real. No arithmetic representation
predicate remains assumed. -/
theorem closedCodedTotality :
    ∃ p : PALogic.Spec.PA.Form,
      (∀ R S : Real, Compositional R S → Comprehension S R →
        Sat S [] [] (ofPA (totalityFormula p))) ∧
      ((totalityFormula p).holds (lookup []) ↔ ∀ n, ∃ i, run n i=0) := by
  obtain ⟨p,hp⟩ := zeroTestFormula
  have repr (n i : Nat) : p.holds (lookup [(1,i),(0,n)]) ↔ run n i=0 := by
    rw [hp]
    rfl
  exact ⟨p,fun R S h c => modelSatisfiesTotality h c (actualGraphFormulas R) p repr,
    totalityFormula_exact p repr⟩

theorem closedModelTotality :
    ∃ p : PALogic.Spec.PA.Form,
      (∀ R S : Real, Compositional R S → ModelArithmeticComprehension S →
        Sat S [] [] (ofPA (totalityFormula p))) ∧
      ((totalityFormula p).holds (lookup []) ↔ ∀ n, ∃ i, run n i=0) := by
  obtain ⟨p,hp,hq⟩ := closedCodedTotality
  exact ⟨p,fun R S h c=>hp R S h ((modelComprehension_iff h).mp c),hq⟩

#print axioms closedModelTotality
#print axioms actualGraphFormulas
#print axioms modelGoodsteinClosed
#print axioms closedCodedTotality
#print axioms stableFormula
#print axioms dropFormula
#print axioms primitiveFormula
#print axioms expandFormula
#print axioms coordinateFormula
end OrdinalProperties.Goodstein.Coded
