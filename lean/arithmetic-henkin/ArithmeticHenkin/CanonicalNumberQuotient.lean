import ArithmeticHenkin.LogicalDiagram
import L2Logic.PRGraphCompose
import L2Logic.PRGraphSuccessor
import L2Logic.PRGraphFunctional
import PRALogic.Model

/-! Canonical numerical term model of the actual saturated ACA0
arithmetic diagram. Primitive-recursive operations are interpreted
by their original PA graph formulas and literal totality/functionality
derivations, not by a new arithmetic evaluator. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open L2Logic.ACA0.Context LogicCommon.Hilbert Aperture.Bridge
noncomputable section

variable {T : L2.Form→Prop} (Dg : LogicalDiagram T)

def numberRel (a b : Term) : Prop := Dg.Has (.eq a b)

theorem numberRefl (a : Term) : numberRel Dg a a :=
  Dg.proof (eqRefl a)
theorem numberSymm {a b : Term} (h : numberRel Dg a b) : numberRel Dg b a :=
  Dg.apply (Γ:=[.eq a b]) (eqSymm (hyp (by simp))) (by intro p hp; simp at hp; subst p; exact h)
theorem numberTrans {a b c : Term} (h : numberRel Dg a b) (k : numberRel Dg b c) : numberRel Dg a c :=
  Dg.apply (Γ:=[.eq a b,.eq b c]) (eqTrans (t:=a) (u:=b) (v:=c) (hyp (by simp)) (hyp (by simp)))
    (by intro p hp; simp at hp; rcases hp with rfl|rfl <;> assumption)

def numberSetoid : Setoid Term where
  r := numberRel Dg
  iseqv := ⟨numberRefl Dg,numberSymm Dg,numberTrans Dg⟩

abbrev Number := Quotient (numberSetoid Dg)
def mkNumber (a : Term) : Number Dg := Quotient.mk _ a
def representative (x : Number Dg) : Term := Classical.choose (Quotient.exists_rep x)
theorem representativeExact (x : Number Dg) : mkNumber Dg (representative Dg x)=x :=
  Classical.choose_spec (Quotient.exists_rep x)
theorem numberEqual (a b : Term) : mkNumber Dg a=mkNumber Dg b ↔ Dg.Has (.eq a b) :=
  ⟨Quotient.exact,fun h=>@Quotient.sound _ (numberSetoid Dg) a b h⟩

theorem graphWitness {m : Nat} (p : PR m) (ts : Fin m→Term) : ∃ u : Term, Dg.Has (graph p ts u) := by
  let y := freshVar ((List.ofFn ts).flatMap Term.vars)
  have hy (i : Fin m) : y∉(ts i).vars := by
    intro h; exact freshVar_not_mem _ (List.mem_flatMap.mpr ⟨ts i,by simp,h⟩)
  have h := Dg.proof (compileTotal (T:=T) p ts y hy)
  change Dg.Has (.ex0 y (graph p ts (.var y))) at h
  obtain ⟨v,_,_,hv,hd⟩ := Dg.witness h
  let P:=graph p ts (.var y)
  change Dg.Has (P.subst0 y (.var v)) at hd
  have safe : SafeSubst0 y (.var v) P := safeVarOfNoBind y v P hv
  have hargs : (fun i=>(ts i).subst y (.var v))=ts := by
    funext i; exact term_subst_of_not_mem _ _ _ (hy i)
  have eq := graphSubstDerives (T:=T) (Γ:=[P.subst0 y (.var v)]) p ts (.var y) y (.var v) safe
  have d := eq.mp (hyp (by change P.subst0 y (.var v) ∈ [P.subst0 y (.var v)]; simp))
  rw [hargs] at d
  simp only [Term.subst,ite_true] at d
  exact ⟨.var v,Dg.apply d (by intro a ha; simp at ha; subst a; exact hd)⟩

theorem graphFunctionalHas {m : Nat} (p : PR m) (ts : Fin m→Term) (a b : Term)
    (ha : Dg.Has (graph p ts a)) (hb : Dg.Has (graph p ts b)) : Dg.Has (.eq a b) := by
  let Γ:=[graph p ts a,graph p ts b]
  have d := compileFunctional (T:=T) p Γ ts a b (hyp (by simp [Γ])) (hyp (by simp [Γ]))
  exact Dg.apply d (by intro r hr; simp [Γ] at hr; rcases hr with rfl|rfl <;> assumption)

theorem graphArgsHas {m : Nat} (p : PR m) (ts us : Fin m→Term) (a : Term)
    (h : ∀ i, Dg.Has (.eq (ts i) (us i))) (ha : Dg.Has (graph p ts a)) :
    Dg.Has (graph p us a) := by
  let Γ := List.ofFn (fun i=>L2.Form.eq (ts i) (us i)) ++ [graph p ts a]
  have eq i : D T Γ (.eq (ts i) (us i)) := hyp (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have da : D T Γ (graph p ts a) := hyp (by simp [Γ])
  apply Dg.apply (graphEqArgs p ts us a eq da)
  intro r hr
  rcases List.mem_append.mp hr with h'|h'
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h'
    exact h i
  · simp at h'; subst r; exact ha

theorem graphOutputHas {m : Nat} (p : PR m) (ts : Fin m→Term) {a b : Term}
    (eq : Dg.Has (.eq a b)) (h : Dg.Has (graph p ts a)) : Dg.Has (graph p ts b) := by
  let Γ := [.eq a b,graph p ts a]
  apply Dg.apply (graphEqOutput (T:=T) (Γ:=Γ) p ts (a:=a) (b:=b) (hyp (by simp [Γ])) (hyp (by simp [Γ])))
  intro r hr
  simp [Γ] at hr
  rcases hr with rfl|rfl <;> assumption

def graphValue {m : Nat} (p : PR m) (xs : Fin m→Number Dg) : Term :=
  Classical.choose (graphWitness Dg p (fun i=>representative Dg (xs i)))
theorem graphValueHas {m : Nat} (p : PR m) (xs : Fin m→Number Dg) :
    Dg.Has (graph p (fun i=>representative Dg (xs i)) (graphValue Dg p xs)) :=
  Classical.choose_spec (graphWitness Dg p (fun i=>representative Dg (xs i)))

@[instance_reducible] def numberOps : Aperture.PRA.Ops (Number Dg) where
  eval := fun p xs=>mkNumber Dg (graphValue Dg p xs)

local instance : Aperture.PRA.Ops (Number Dg) := numberOps Dg

theorem evalGraphHas {m : Nat} (p : PR m) (ts : Fin m→Term) (u : Term) :
    Aperture.PRA.eval p (fun i=>mkNumber Dg (ts i))=mkNumber Dg u ↔ Dg.Has (graph p ts u) := by
  let xs : Fin m→Number Dg := fun i=>mkNumber Dg (ts i)
  have e i : Dg.Has (.eq (representative Dg (xs i)) (ts i)) :=
    (numberEqual Dg _ _).mp (representativeExact Dg (xs i))
  have h := graphArgsHas Dg p _ ts _ e (graphValueHas Dg p xs)
  change mkNumber Dg (graphValue Dg p xs)=mkNumber Dg u ↔ _
  rw [numberEqual]
  exact ⟨fun eq=>graphOutputHas Dg p ts eq h,
    fun hu=>graphFunctionalHas Dg p ts _ _ h hu⟩

theorem evalGraphRep {m : Nat} (p : PR m) (xs : Fin m→Number Dg) (u : Term) :
    Aperture.PRA.eval p xs=mkNumber Dg u ↔
    Dg.Has (graph p (fun i=>representative Dg (xs i)) u) := by
  have h := evalGraphHas Dg p (fun i=>representative Dg (xs i)) u
  simpa only [representativeExact] using h

theorem zeroValue {m : Nat} (xs : Fin m→Number Dg) :
    Aperture.PRA.eval .zero xs=mkNumber Dg .zero :=
  (evalGraphRep Dg .zero xs .zero).mpr (numberRefl Dg _)

theorem ZValue : Aperture.PRA.Z (M:=Number Dg)=mkNumber Dg .zero :=
  zeroValue Dg Fin.elim0

theorem succValue (a : Term) :
    Aperture.PRA.S (mkNumber Dg a)=mkNumber Dg (.succ a) := by
  let ts : Fin 1→Term := Fin.cases a Fin.elim0
  have hg : Dg.Has (graph .succ ts (.succ a)) := numberRefl Dg (.succ a)
  have h := (evalGraphHas Dg .succ ts (.succ a)).mpr hg
  have e : (fun i=>mkNumber Dg (ts i))=Aperture.PRA.push (mkNumber Dg a) Fin.elim0 := by
    funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [e] at h
  exact h

theorem compHas {m k : Nat} (f : PR k) (gs : Fin k→PR m) (ts : Fin m→Term)
    (zs : Fin k→Term) (u : Term)
    (hs : ∀ i,Dg.Has (graph (gs i) ts (zs i))) (hu : Dg.Has (graph f zs u)) :
    Dg.Has (graph (.comp f gs) ts u) := by
  let Γ:=List.ofFn (fun i=>graph (gs i) ts (zs i))++[graph f zs u]
  have ds i : D T Γ (graph (gs i) ts (zs i)) := hyp (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have du : D T Γ (graph f zs u) := hyp (by simp [Γ])
  apply Dg.apply (graphCompIntro f gs ts zs u ds du)
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h; exact hs i
  · simp at h;subst a;exact hu

theorem recZeroHas {m : Nat} (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) (u : Term)
    (h : Dg.Has (graph b ts u)) : Dg.Has (graph (.recN b s) (Fin.cases .zero ts) u) :=
  Dg.apply (Γ:=[graph b ts u]) (graphRecZeroIntro b s ts u (hyp (by simp)))
    (by intro p hp;simp at hp;subst p;exact h)

theorem recSuccHas {m : Nat} (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) (n v u : Term)
    (hp : Dg.Has (graph (.recN b s) (Fin.cases n ts) v))
    (hu : Dg.Has (graph s (Fin.cases v (Fin.cases n ts)) u)) :
    Dg.Has (graph (.recN b s) (Fin.cases (.succ n) ts) u) :=
  Dg.apply (Γ:=[graph (.recN b s) (Fin.cases n ts) v,graph s (Fin.cases v (Fin.cases n ts)) u])
    (graphRecSuccIntro b s ts n v u (hyp (by simp)) (hyp (by simp)))
    (by intro p h;simp at h;rcases h with rfl|rfl <;> assumption)

set_option maxHeartbeats 1000000 in
theorem numberNZ (x : Number Dg) : Aperture.PRA.S x ≠ Aperture.PRA.Z := by
  intro h
  let t := representative Dg x
  have e := representativeExact Dg x
  rw [←e,succValue,ZValue,numberEqual] at h
  have bad := Dg.proof (lift (T:=T) (Γ:=[]) (.ax (.pa1 t)))
  exact Dg.clash h bad

set_option maxHeartbeats 1000000 in
theorem numberInj (x y : Number Dg) (h : Aperture.PRA.S x = Aperture.PRA.S y) : x=y := by
  let a:=representative Dg x
  let b:=representative Dg y
  have ea:=representativeExact Dg x
  have eb:=representativeExact Dg y
  rw [←ea,←eb,succValue,succValue,numberEqual] at h
  rw [←ea,←eb,numberEqual]
  exact Dg.apply (Γ:=[.eq (.succ a) (.succ b)]) (succInject (hyp (by simp [a,b])))
    (by intro p hp;simp at hp;subst p;exact h)

set_option maxHeartbeats 1000000 in
theorem numberProj {n : Nat} (i : Fin n) (xs : Fin n→Number Dg) : Aperture.PRA.eval (.proj i) xs=xs i := by
  rw [←representativeExact Dg (xs i)]
  exact (evalGraphRep Dg (.proj i) xs (representative Dg (xs i))).mpr (numberRefl Dg _)

set_option maxHeartbeats 1000000 in
theorem numberComp {n m : Nat} (f : PR m) (gs : Fin m→PR n) (xs : Fin n→Number Dg) : Aperture.PRA.eval (.comp f gs) xs=Aperture.PRA.eval f (fun i=>Aperture.PRA.eval (gs i) xs) := by
  let ts := fun i=>representative Dg (xs i)
  let ys := fun i=>Aperture.PRA.eval (gs i) xs
  let zs := fun i=>representative Dg (ys i)
  let u := representative Dg (Aperture.PRA.eval f ys)
  have hs i := (evalGraphRep Dg (gs i) xs (zs i)).mp (representativeExact Dg (ys i)).symm
  have hu := (evalGraphRep Dg f ys u).mp (representativeExact Dg (Aperture.PRA.eval f ys)).symm
  exact ((evalGraphRep Dg (.comp f gs) xs u).mpr (compHas Dg f gs ts zs u hs hu)).trans (representativeExact Dg _)

set_option maxHeartbeats 1000000 in
theorem numberRecZ {n : Nat} (b : PR n) (s : PR (n+2)) (xs : Fin n→Number Dg) : Aperture.PRA.eval (.recN b s) (Aperture.PRA.push Aperture.PRA.Z xs)=Aperture.PRA.eval b xs := by
  let ts := fun i=>representative Dg (xs i)
  let u := representative Dg (Aperture.PRA.eval b xs)
  have hu := (evalGraphRep Dg b xs u).mp (representativeExact Dg (Aperture.PRA.eval b xs)).symm
  have h := (evalGraphHas Dg (.recN b s) (Fin.cases .zero ts) u).mpr (recZeroHas Dg b s ts u hu)
  have e : (fun i=>mkNumber Dg (Fin.cases .zero ts i))=Aperture.PRA.push Aperture.PRA.Z xs := by
    funext i
    exact Fin.cases (ZValue Dg).symm (fun j=>representativeExact Dg (xs j)) i
  rw [e] at h
  exact h.trans (representativeExact Dg _)

set_option maxHeartbeats 1000000 in
theorem numberRecS {n : Nat} (b : PR n) (s : PR (n+2)) (x : Number Dg) (xs : Fin n→Number Dg) : Aperture.PRA.eval (.recN b s) (Aperture.PRA.push (Aperture.PRA.S x) xs)=Aperture.PRA.eval s (Aperture.PRA.push (Aperture.PRA.eval (.recN b s) (Aperture.PRA.push x xs)) (Aperture.PRA.push x xs)) := by
  let ts := fun i=>representative Dg (xs i)
  let n := representative Dg x
  let ys := Aperture.PRA.push x xs
  let v := representative Dg (Aperture.PRA.eval (.recN b s) ys)
  let zs := Aperture.PRA.push (Aperture.PRA.eval (.recN b s) ys) ys
  let u := representative Dg (Aperture.PRA.eval s zs)
  have e1 : (fun i=>mkNumber Dg (Fin.cases n ts i))=ys := by
    funext i;exact Fin.cases (representativeExact Dg x) (fun j=>representativeExact Dg (xs j)) i
  have e2 : (fun i=>mkNumber Dg (Fin.cases v (Fin.cases n ts) i))=zs := by
    funext i;exact Fin.cases (representativeExact Dg (Aperture.PRA.eval (.recN b s) ys))
      (fun j=>congrFun e1 j) i
  have hp := (evalGraphHas Dg (.recN b s) (Fin.cases n ts) v).mp (by rw [e1];exact (representativeExact Dg _).symm)
  have hu := (evalGraphHas Dg s (Fin.cases v (Fin.cases n ts)) u).mp (by rw [e2];exact (representativeExact Dg _).symm)
  have h := (evalGraphHas Dg (.recN b s) (Fin.cases (.succ n) ts) u).mpr (recSuccHas Dg b s ts n v u hp hu)
  have e3 : (fun i=>mkNumber Dg (Fin.cases (.succ n) ts i))=Aperture.PRA.push (Aperture.PRA.S x) xs := by
    funext i
    refine Fin.cases ?_ (fun j=>representativeExact Dg (xs j)) i
    change mkNumber Dg (.succ n)=Aperture.PRA.S x
    exact (succValue Dg n).symm.trans (congrArg Aperture.PRA.S (representativeExact Dg x))
  rw [e3] at h
  exact h.trans (representativeExact Dg _)


theorem numberEquations : Aperture.PRA.Equations (Number Dg) where
  nz := numberNZ Dg
  inj := numberInj Dg
  zero xs := (zeroValue Dg xs).trans (ZValue Dg).symm
  proj := numberProj Dg
  comp := numberComp Dg
  recZ := numberRecZ Dg
  recS := numberRecS Dg

#print axioms numberEquations
#print axioms numberEqual
#print axioms graphWitness
#print axioms evalGraphHas
end
end L2Logic.ACA0.ArithmeticHenkin
