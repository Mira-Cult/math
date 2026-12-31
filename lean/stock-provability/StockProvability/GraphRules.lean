import StockProvability.GraphTemplate


/-! Fixed true graph-calculation laws in the actual source calculus.
A proof is obtained once for each fixed PR constructor schema, then
instantiated at arbitrary internal numerical codes. -/
namespace StockProvability.GraphSchemas
open Aperture.Bridge Aperture.Formula
open Aperture.Names Z3Source Z3Source.Diagram
open StockProvability.TemplateClosure StockProvability.TemplateProof
open StockProvability.GraphCode StockProvability.Logic
open Aperture.PRA
open Aperture.PRA.Finite.Checker

theorem schemaProv (g n : Nat) (f : Fm) (plane : Plane f) (ok : FormOK n 0 f)
    (shape : Shape (g+2) f)
    (h : ∀ (M : Henkin (g+2)) (xs : Terms n), M.truth (Assign.fm (env xs) f)) :
    Prov (⟨allVec n f,closedVec (by omega) n plane ok⟩ : Sentence (g+2)) :=
  truthProv fun M => (allVecTruth M (by omega) n shape).mpr (h M)

noncomputable def schema {M : Type} [Ops M] [Model M]
    (g n : Nat) (vals : Fin n→M) (f : Fm) (plane : Plane f) (ok : FormOK n 0 f)
    (shape : Shape (g+2) f)
    (h : ∀ (A : Henkin (g+2)) (xs : Terms n), A.truth (Assign.fm (env xs) f)) :
    Certified (initEnv (lit (g+2) : M)) (StockProvability.FormulaTemplate.formCode (envOf n vals) f) :=
  specializeFin g n vals f (closedVec (by omega) n plane ok)
    (schemaProv g n f plane ok shape h)

def baseArgs {n : Nat} : Terms n := fun i => .var (i.val+1)
def basePrem {n : Nat} (b : PR n) := represent b baseArgs (.var 0)
def baseGoal {n : Nat} (b : PR n) (s : PR (n+2)) :=
  represent (.recN b s) (terms .zero baseArgs) (.var 0)

theorem basePlane {n : Nat} (b : PR n) (s : PR (n+2)) :
    Plane (.imp (basePrem b) (baseGoal b s)) :=
  Plane.arrow (Plane.represented b _ _) (Plane.represented (.recN b s) _ _)

theorem baseWf {n : Nat} (b : PR n) (s : PR (n+2)) :
    FormOK (n+1) 0 (.imp (basePrem b) (baseGoal b s)) := by
  apply Aperture.Formula.implies
  · exact representOK b (fun i => varOK (by have := i.isLt; omega)) (varOK (by omega))
  · apply representOK (.recN b s) _ (varOK (by omega))
    intro i; cases i using Fin.cases with
    | zero => rfl
    | succ i => exact varOK (by have := i.isLt; omega)

theorem baseShape {n k : Nat} (hk : 2≤k) (b : PR n) (s : PR (n+2)) :
    Shape k (.imp (basePrem b) (baseGoal b s)) :=
  ⟨graphShape hk ..,graphShape hk ..⟩

theorem assignTerms {n : Nat} (q : Assign.Map) (x : NumTm) (xs : Terms n) :
    (fun i => Assign.num q.nv (terms x xs i)) =
      terms (Assign.num q.nv x) (fun i=>Assign.num q.nv (xs i)) := by
  funext i; cases i using Fin.cases <;> rfl

theorem baseTruth {n k : Nat} (hk : 2≤k) (b : PR n) (s : PR (n+2))
    (A : Henkin k) (xs : Terms (n+1)) :
    A.truth (Assign.fm (env xs) (.imp (basePrem b) (baseGoal b s))) := by
  rw [Assign.fm]
  apply (Says.arr (Says.same _) (Says.same _)
    (Shape.ready ⟨(graphShape hk b _ _).assign _, (graphShape hk (.recN b s) _ _).assign _⟩)).mpr
  intro h
  simp only [(numeric xs).form,assignTerms,Assign.num] at h ⊢
  exact Rec.start hk h

noncomputable def baseProof {M : Type} [Ops M] [Model M] (g : Nat)
    {n : Nat} (b : PR n) (s : PR (n+2)) (xs : Fin (n+1)→M) :=
  schema g (n+1) xs (.imp (basePrem b) (baseGoal b s))
    (basePlane b s) (baseWf b s) (baseShape (by omega) b s)
    (baseTruth (by omega) b s)

def stepArgs {n : Nat} : Terms n := fun i => .var (i.val+3)
def stepOld {n : Nat} (b : PR n) (s : PR (n+2)) :=
  represent (.recN b s) (terms (.var 1) stepArgs) (.var 2)
def stepValue {n : Nat} (s : PR (n+2)) :=
  represent s (terms (.var 2) (terms (.var 1) stepArgs)) (.var 0)
def stepGoal {n : Nat} (b : PR n) (s : PR (n+2)) :=
  represent (.recN b s) (terms (.succ (.var 1)) stepArgs) (.var 0)
def stepSchema {n : Nat} (b : PR n) (s : PR (n+2)) :=
  Fm.imp (.and (stepOld b s) (stepValue s)) (stepGoal b s)

theorem stepPlane {n : Nat} (b : PR n) (s : PR (n+2)) : Plane (stepSchema b s) :=
  Plane.arrow (Plane.both (Plane.represented (.recN b s) _ _) (Plane.represented s _ _)) (Plane.represented (.recN b s) _ _)

theorem stepWf {n : Nat} (b : PR n) (s : PR (n+2)) : FormOK (n+3) 0 (stepSchema b s) := by
  have va (i : Fin n) : TermOK (n+3) (stepArgs i) :=
    varOK (by have := i.isLt; omega)
  apply Aperture.Formula.implies (Aperture.Formula.both _ _) _
  · apply representOK (.recN b s) _ (varOK (by omega))
    intro i; cases i using Fin.cases with
    | zero => exact varOK (by omega)
    | succ i => exact va i
  · apply representOK s _ (varOK (by omega))
    intro i; cases i using Fin.cases with
    | zero => exact varOK (by omega)
    | succ i => cases i using Fin.cases with
      | zero => exact varOK (by omega)
      | succ i => exact va i
  · apply representOK (.recN b s) _ (varOK (by omega))
    intro i; cases i using Fin.cases with
    | zero => exact varOK (by omega)
    | succ i => exact va i

theorem stepShape {n k : Nat} (hk : 2≤k) (b : PR n) (s : PR (n+2)) :
    Shape k (stepSchema b s) :=
  ⟨⟨graphShape hk ..,graphShape hk ..⟩,graphShape hk ..⟩

theorem stepTruth {n k : Nat} (hk : 2≤k) (b : PR n) (s : PR (n+2))
    (A : Henkin k) (xs : Terms (n+3)) :
    A.truth (Assign.fm (env xs) (stepSchema b s)) := by
  unfold stepSchema
  rw [Assign.fm,Assign.fm]
  have shOld := (graphShape hk (.recN b s) (terms (.var 1) stepArgs) (.var 2)).assign (env xs)
  have shVal := (graphShape hk s (terms (.var 2) (terms (.var 1) stepArgs)) (.var 0)).assign (env xs)
  have shGoal := (graphShape hk (.recN b s) (terms (.succ (.var 1)) stepArgs) (.var 0)).assign (env xs)
  apply (Says.arr (Says.same _) (Says.same _) (Shape.ready (x:=.imp (.and _ _) _) ⟨⟨shOld,shVal⟩,shGoal⟩)).mpr
  intro h
  obtain ⟨h1,h2⟩ := (Says.conj (Says.same _) (Says.same _) (Shape.ready (x:=.and _ _) ⟨shOld,shVal⟩)).mp h
  simp only [(numeric xs).form,assignTerms,Assign.num] at h1 h2 ⊢
  exact Rec.advance hk h1 h2

noncomputable def stepProof {M : Type} [Ops M] [Model M] (g : Nat)
    {n : Nat} (b : PR n) (s : PR (n+2)) (xs : Fin (n+3)→M) :=
  schema g (n+3) xs (stepSchema b s)
    (stepPlane b s) (stepWf b s) (stepShape (by omega) b s)
    (stepTruth (by omega) b s)

#print axioms baseProof
#print axioms stepProof
end StockProvability.GraphSchemas


namespace StockProvability.CompSchema
open Aperture.Bridge Aperture.Formula Aperture.Names
open StockProvability.GraphSchemas
open Z3Source Z3Source.Diagram
open Aperture.PRA
open Aperture.PRA.Finite.Checker

def inputTerms {n : Nat} : Terms n := fun i => .var (i.val+1)
def intermediateTerms (n m : Nat) : Terms m := fun i => .var (i.val+n+1)
def compChildren {n m : Nat} (gs : Fin m→PR n) : Fin m→Fm :=
  fun i => represent (gs i) inputTerms (intermediateTerms n m i)
def compOuter {n m : Nat} (p : PR m) : Fm :=
  represent p (intermediateTerms n m) (.var 0)
def compGoal {n m : Nat} (p : PR m) (gs : Fin m→PR n) : Fm :=
  represent (.comp p gs) inputTerms (.var 0)
def compSchema {n m : Nat} (p : PR m) (gs : Fin m→PR n) : Fm :=
  .imp (.and (conjunction m (compChildren gs)) (compOuter (n:=n) p)) (compGoal p gs)

theorem compPlane {n m : Nat} (p : PR m) (gs : Fin m→PR n) : Plane (compSchema p gs) :=
  Plane.arrow (Plane.both (Plane.join (fun i => Plane.represented (gs i) _ _)) (Plane.represented p _ _))
    (Plane.represented (.comp p gs) _ _)

theorem compWf {n m : Nat} (p : PR m) (gs : Fin m→PR n) : FormOK (n+m+1) 0 (compSchema p gs) := by
  have va (i : Fin n) : TermOK (n+m+1) (inputTerms i) :=
    varOK (by have := i.isLt; omega)
  have vb (i : Fin m) : TermOK (n+m+1) (intermediateTerms n m i) :=
    varOK (by have := i.isLt; omega)
  exact Aperture.Formula.implies
    (Aperture.Formula.both (conjOK fun i=>representOK (gs i) va (vb i))
      (representOK p vb (varOK (by omega))))
    (representOK (.comp p gs) va (varOK (by omega)))

theorem compShape {n m k : Nat} (hk : 2≤k) (p : PR m) (gs : Fin m→PR n) :
    Shape k (compSchema p gs) :=
  ⟨⟨joinShape (fun i => graphShape hk (gs i) _ _),graphShape hk p _ _⟩,
    graphShape hk (.comp p gs) _ _⟩

theorem compTruth {n m k : Nat} (hk : 2≤k) (p : PR m) (gs : Fin m→PR n)
    (A : Henkin k) (ys : Terms (n+m+1)) :
    A.truth (Assign.fm (env ys) (compSchema p gs)) := by
  unfold compSchema
  rw [Assign.fm,Assign.fm]
  have childShape (i : Fin m) : Shape k (compChildren gs i) := graphShape hk (gs i) _ _
  have shChildren := (joinShape childShape).assign (env ys)
  have shOuter := (graphShape hk p (intermediateTerms n m) (.var 0)).assign (env ys)
  have shGoal := (graphShape hk (.comp p gs) inputTerms (.var 0)).assign (env ys)
  apply (Says.arr (Says.same _) (Says.same _)
    (Shape.ready (x:=.imp (.and _ _) _) ⟨⟨shChildren,shOuter⟩,shGoal⟩)).mpr
  intro h
  obtain ⟨h1,h2⟩ := (Says.conj (Says.same _) (Says.same _)
    (Shape.ready (x:=.and _ _) ⟨shChildren,shOuter⟩)).mp h
  have hChild := (joinOpen A childShape (env ys)).mp h1
  rw [(numeric ys).form]
  change Graph A (.comp p gs) (fun i => Assign.num (env ys).nv (inputTerms i)) (Assign.num (env ys).nv (.var 0))
  apply (compGraph hk p gs _ _).mpr
  refine ⟨fun i=>Assign.num (env ys).nv (intermediateTerms n m i), ?_,?_⟩
  · intro i
    have h := hChild i
    unfold compChildren at h
    rw [(numeric ys).form] at h
    exact h
  · change A.truth (Assign.fm (env ys) (represent p (intermediateTerms n m) (.var 0))) at h2
    rw [(numeric ys).form] at h2
    exact h2

noncomputable def compProof {M : Type} [Ops M] [Model M] (g : Nat)
    {n m : Nat} (p : PR m) (gs : Fin m→PR n) (xs : Fin (n+m+1)→M) :=
  schema g (n+m+1) xs (compSchema p gs) (compPlane p gs) (compWf p gs)
    (compShape (by omega) p gs) (compTruth (by omega) p gs)

#print axioms compProof
end StockProvability.CompSchema


/-! Data-valued raw proof constructors for PR graph rules in
arbitrary numerical models, deriving each actual literal
least-relation graph formula. -/
namespace StockProvability.GraphRules
open Aperture.Bridge Aperture.PRA Aperture.Formula
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open StockProvability.GraphCode StockProvability.GraphSchemas
open StockProvability.TemplateProof StockProvability.FormulaTemplate StockProvability.TemplateLogic
open StockProvability.Numerals StockProvability.Logic
open Z3Source (Fm NumTm)
open Z3Source.Diagram
variable {M : Type} [Ops M] [Model M]

def ctx (g : Nat) : M := initEnv (lit (g+2))
abbrev GCertified (g : Nat) {n : Nat} (p : PR n) (xs : Fin n→M) (y : M) :=
  Certified (ctx g) (graphCode p xs y)

theorem sort (g : Nat) : Z <ₚ F (ctx (M:=M) g) := by
  rw [ctx,initEnv,fstPair]
  exact Exec.ltLit (by omega : 0<g+2)

omit [Model M] in
theorem eqGraph (n y : M) (v : NumTm) (p : Nat→Atom M)
    (h : numCode p v=quote n) (t : NumTm) (ht : numCode p t=quote y) :
    formCode p (.eqN t v)=equality Z (pairN Z (quote y)) (pairN Z (quote n)) := by
  simp only [Fm.eqN,formCode,termCode,ht,h,equality,bin]
  rfl

def zeroRule (g : Nat) {n : Nat} (xs : Fin n→M) :
    GCertified g (.zero : PR n) xs Z := by
  unfold GCertified graphCode graphTemplate represent
  have e := eqGraph Z Z .zero (envOf (n+1) (Fin.cases Z xs))
    (by rw [numCode,quoteZero]) (.var 0) rfl
  rw [e]
  exact numeralReflexive _ _ (sort g)

def projRule (g : Nat) {n : Nat} (i : Fin n) (xs : Fin n→M) :
    GCertified g (.proj i) xs (xs i) := by
  unfold GCertified graphCode graphTemplate represent
  have hi : numCode (envOf (n+1) (Fin.cases (xs i) xs)) (.var (i.val+1))=quote (xs i) := by
    change atomCode (envOf (n+1) (Fin.cases (xs i) xs) i.succ)=_
    rw [envOfVal];rfl
  rw [eqGraph _ _ _ _ hi _ rfl]
  exact numeralReflexive _ _ (sort g)

def succRule (g : Nat) (xs : Fin 1→M) :
    GCertified g .succ xs (S (xs 0)) := by
  let e := envOf 2 (Fin.cases (S (xs 0)) xs)
  have hi : numCode e (.succ (.var 1))=quote (S (xs 0)) := by
    rw [numCode,quoteSucc]
    rfl
  have h : formCode e (.eqN (.var 0) (.succ (.var 1))) =
      equality Z (pairN Z (quote (S (xs 0)))) (pairN Z (quote (S (xs 0)))) :=
    eqGraph _ _ _ _ hi _ rfl
  have eq : graphCode .succ xs (S (xs 0)) =
      equality Z (pairN Z (quote (S (xs 0)))) (pairN Z (quote (S (xs 0)))) := by
    simp only [graphCode,graphTemplate,represent,Fin.val_zero,Nat.zero_add]
    exact h
  unfold GCertified
  rw [eq]
  exact numeralReflexive _ _ (sort g)

noncomputable def recBase (g : Nat) {n : Nat} (b : PR n) (s : PR (n+2))
    (xs : Fin n→M) (y : M) (h : GCertified g b xs y) :
    GCertified g (.recN b s) (Fin.cases Z xs) y := by
  let e := envOf (n+1) (Fin.cases y xs)
  let p := baseProof g b s (Fin.cases y xs)
  have hi (i : Fin n) : numCode e (baseArgs i)=quote (xs i) := by
    change atomCode (envOf (n+1) (Fin.cases y xs) i.succ)=_
    rw [envOfVal];rfl
  have hbase : formCode e (basePrem b)=graphCode b xs y :=
    graphCodeEq b xs y e baseArgs (.var 0) hi rfl
  have hgoal : formCode e (baseGoal b s)=graphCode (.recN b s) (Fin.cases Z xs) y := by
    apply graphCodeEq
    · intro i; cases i using Fin.cases with
      | zero => exact quoteZero.symm
      | succ i => exact hi i
    · rfl
  have q : Certified (ctx g) (bin 4 (formCode e (basePrem b)) (formCode e (baseGoal b s))) := p
  rw [hbase,hgoal] at q
  exact mp q h

noncomputable def recStep (g : Nat) {n : Nat} (b : PR n) (s : PR (n+2))
    (xs : Fin n→M) (i r z : M)
    (a : GCertified g (.recN b s) (Fin.cases i xs) r)
    (h : GCertified g s (Fin.cases r (Fin.cases i xs)) z) :
    GCertified g (.recN b s) (Fin.cases (S i) xs) z := by
  let vals : Fin (n+3)→M := Fin.cases z (Fin.cases i (Fin.cases r xs))
  let e := envOf (n+3) vals
  let p := stepProof g b s vals
  have hi (j : Fin n) : numCode e (stepArgs j)=quote (xs j) := by
    change atomCode (envOf (n+3) vals j.succ.succ.succ)=_
    rw [envOfVal];rfl
  have h0 : numCode e (.var 0)=quote z := rfl
  have h1 : numCode e (.var 1)=quote i := rfl
  have h2 : numCode e (.var 2)=quote r := rfl
  have h₁ : formCode e (stepOld b s)=graphCode (.recN b s) (Fin.cases i xs) r := by
    apply graphCodeEq
    · intro j; cases j using Fin.cases with
      | zero => exact h1
      | succ j => exact hi j
    · exact h2
  have h₂ : formCode e (stepValue s)=graphCode s (Fin.cases r (Fin.cases i xs)) z := by
    apply graphCodeEq
    · intro j; cases j using Fin.cases with
      | zero => exact h2
      | succ j => cases j using Fin.cases with
        | zero => exact h1
        | succ j => exact hi j
    · exact h0
  have h₃ : formCode e (stepGoal b s)=graphCode (.recN b s) (Fin.cases (S i) xs) z := by
    apply graphCodeEq
    · intro j; cases j using Fin.cases with
      | zero => change pairN (lit 2) (numCode e (.var 1)) = quote (S i)
                rw [quoteSucc,h1]
      | succ j => exact hi j
    · exact h0
  have q : Certified (ctx g) (bin 4 (bin 5 (formCode e (stepOld b s))
    (formCode e (stepValue s))) (formCode e (stepGoal b s))) := p
  rw [h₁,h₂,h₃] at q
  exact mp q (StockProvability.TemplateLogic.conjunction a h)

#print axioms zeroRule
#print axioms projRule
#print axioms succRule
#print axioms recBase
#print axioms recStep
end StockProvability.GraphRules


namespace StockProvability.CompRule
open Aperture.Bridge Aperture.PRA Aperture.Formula
open Aperture.PRA.Finite.Checker
open StockProvability.GraphCode StockProvability.CompSchema StockProvability.GraphRules
open StockProvability.TemplateProof StockProvability.TemplateLogic
open StockProvability.FormulaTemplate StockProvability.Logic
open StockProvability.Numerals
open Z3Source Z3Source.Diagram
variable {M : Type} [Ops M] [Model M]

noncomputable def trueCert (g : Nat) (e : Nat→StockProvability.FormulaTemplate.Atom M) :
    Certified (ctx g) (formCode e Fm.truth) := by
  let a : Sentence (g+2) := ⟨Fm.truth,rfl⟩
  have p : Prov a := by
    apply truthProv
    intro H
    have l : (Ctx.empty (g+2)).length=g+2 := by simp [Ctx.empty]
    exact ((H.laws l).neg (x:=.bot) rfl).mpr (H.laws l).zero
  change Certified (ctx g) (formCode (StockProvability.FormulaTemplate.Atom.var : Nat→StockProvability.FormulaTemplate.Atom M) Fm.truth)
  rw [formIdentity]
  exact fixed g a p

noncomputable def joinCert (g : Nat) {m : Nat} (e : Nat→StockProvability.FormulaTemplate.Atom M)
    (fs : Fin m→Fm) (h : ∀ i, Certified (ctx g) (formCode e (fs i))) :
    Certified (ctx g) (formCode e (conjunction m fs)) := by
  induction m with
  | zero => exact trueCert g e
  | succ m ih =>
    exact StockProvability.TemplateLogic.conjunction (h 0) (ih (fun i=>fs i.succ) (fun i=>h i.succ))

omit [Ops M] [Model M] in
def vals {n m : Nat} (xs : Fin n→M) (zs : Fin m→M) (y : M) (i : Fin (n+m+1)) : M :=
  if h0 : i.val=0 then y
  else if hl : i.val<n+1 then xs ⟨i.val-1,by omega⟩
  else zs ⟨i.val-(n+1),by have := i.isLt; omega⟩

omit [Ops M] [Model M] in
theorem valsZero {n m : Nat} (xs : Fin n→M) (zs : Fin m→M) (y : M) :
    vals xs zs y 0=y := by simp [vals]

omit [Ops M] [Model M] in
theorem valsInput {n m : Nat} (xs : Fin n→M) (zs : Fin m→M) (y : M) (i : Fin n) :
    vals xs zs y ⟨i.val+1,by have := i.isLt; omega⟩=xs i := by
  have h := i.isLt
  simp [vals,h]

omit [Ops M] [Model M] in
theorem valsIntermediate {n m : Nat} (xs : Fin n→M) (zs : Fin m→M) (y : M) (i : Fin m) :
    vals xs zs y ⟨i.val+n+1,by have := i.isLt; omega⟩=zs i := by
  unfold vals
  rw [dite_eq_right (by omega : i.val+n+1≠0),dite_eq_right (by omega : ¬i.val+n+1<n+1)]
  congr 1
  apply Fin.ext
  change i.val+n+1-(n+1)=i.val
  omega

noncomputable def compRule (g : Nat) {n m : Nat} (p : PR m) (gs : Fin m→PR n)
    (xs : Fin n→M) (zs : Fin m→M) (y : M)
    (hs : ∀ i, GCertified g (gs i) xs (zs i))
    (h : GCertified g p zs y) : GCertified g (.comp p gs) xs y := by
  let e := envOf (n+m+1) (vals xs zs y)
  let q := compProof g p gs (vals xs zs y)
  have hx (i : Fin n) : numCode e (inputTerms i)=quote (xs i) := by
    let j : Fin (n+m+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    change atomCode (envOf (n+m+1) (vals xs zs y) j)=_
    rw [envOfVal,valsInput]
    rfl
  have hz (i : Fin m) : numCode e (intermediateTerms n m i)=quote (zs i) := by
    let j : Fin (n+m+1) := ⟨i.val+n+1,by have := i.isLt; omega⟩
    change atomCode (envOf (n+m+1) (vals xs zs y) j)=_
    rw [envOfVal,valsIntermediate]
    rfl
  have hy : numCode e (.var 0)=quote y := by
    change quote (vals xs zs y 0)=_
    rw [valsZero]
  have hChild (i : Fin m) : formCode e (compChildren gs i)=graphCode (gs i) xs (zs i) :=
    graphCodeEq (gs i) xs _ e _ _ hx (hz i)
  have hOuter : formCode e (compOuter (n:=n) p)=graphCode p zs y :=
    graphCodeEq p zs y e _ _ hz hy
  have hGoal : formCode e (compGoal p gs)=graphCode (.comp p gs) xs y :=
    graphCodeEq (.comp p gs) xs y e _ _ hx hy
  have a := joinCert g e (compChildren gs) (fun i=> (hChild i).symm ▸ hs i)
  have b : Certified (ctx g) (formCode e (compOuter (n:=n) p)) := hOuter.symm ▸ h
  have c : Certified (ctx g) (bin 4
    (bin 5 (formCode e (conjunction m (compChildren gs))) (formCode e (compOuter (n:=n) p)))
    (formCode e (compGoal p gs))) := q
  rw [hGoal] at c
  exact mp c (StockProvability.TemplateLogic.conjunction a b)

#print axioms compRule
end StockProvability.CompRule

