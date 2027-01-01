import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseBeta
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def mismatchPR {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term):PR 1:=
  eqIf (.comp p (fun i=>termPR (ts i))) (termPR out) .zero (constant 1)
theorem mismatchExact {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term)(e:M):
    at1 (mismatchPR p ts out) e=O↔eval p (fun i=>val (ts i) e)≠val out e := by
  unfold mismatchPR at1
  rw [eqIfE',Equations.comp,Equations.zero,constE]
  change (if eval p (fun i=>val (ts i) e)=val out e then Z else (O:M))=O↔_
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem mismatchFresh {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term)(x:Nat)(e v:M)
    (ht:∀ j,x∉(ts j).vars)(ho:x∉out.vars)(bad:at1 (mismatchPR p ts out) e=O):
    at1 (mismatchPR p ts out) (put x v e)=O := by
  apply (mismatchExact _ _ _ _).mpr
  have eq:(fun j=>val (ts j) (put x v e))=(fun j=>val (ts j) e):=funext fun j=>valPutFresh _ _ _ _ (ht j)
  rw [eq,valPutFresh _ _ _ _ ho]
  exact (mismatchExact _ _ _ _).mp bad
def castPlan {a b:Form}(eq:a=b)(P:Plan true a):Plan true b:=eq ▸ P
theorem castBad {a b:Form}(eq:a=b)(P:Plan true a)(e:M):Bad (castPlan eq P) e↔Bad P e:=by subst b;rfl
theorem castCorrect {a b:Form}(eq:a=b)(P:Plan true a)(h:P.Correct):(castPlan eq P).Correct:=by subst b;exact h

abbrev Package:=Sigma (fun p:Form=>Plan true p)
def listPlan : (xs:List Package)→Plan true (conjList (xs.map Sigma.fst))
  | []=>.eqPos .zero .zero
  | [x]=>x.2
  | x::y::ys=>andPlan x.2 (listPlan (y::ys))
theorem listCorrect (xs:List Package)(h:∀x∈xs,x.2.Correct):(listPlan xs).Correct:=by
  induction xs using listPlan.induct with
  |case1=>exact trivial
  |case2 x=>exact h x (by simp)
  |case3 x y ys ih=>
    change (andPlan x.2 (listPlan (y::ys))).Correct
    exact andCorrect (h x (by simp)) (ih (fun z hz=>h z (List.mem_cons_of_mem _ hz)))
theorem listBad (xs:List Package)(e:M)(h:∃x∈xs,Bad x.2 e):Bad (listPlan xs) e := by
  induction xs using listPlan.induct with
  |case1=>obtain ⟨x,h,_⟩:=h;contradiction
  |case2 x=>
    obtain ⟨y,h,b⟩:=h
    have eq:y=x:=by simpa using h
    subst y
    exact b
  |case3 x y ys ih=>
    change Bad (andPlan x.2 (listPlan (y::ys))) e
    apply (andBad _ _ _).mpr
    obtain ⟨z,h,b⟩:=h
    rcases List.mem_cons.mp h with eq|mem
    · subst z;exact Or.inl b
    · exact Or.inr (ih ⟨z,mem,b⟩)

def quantPlan (lo:Nat)(m:Nat){p:Form}(g:PR 1)(P:Plan true p):Plan true (quantify lo m p):=
  match m with
  |0=>P
  |m+1=>exPlan (x:=lo) g (quantPlan (lo+1) m g P)
theorem quantCorrect {p:Form}(lo m:Nat)(g:PR 1)(P:Plan true p)(corr:P.Correct)
    (stable:∀ (x:Nat),lo≤x→x<lo+m→∀ (M:Type) [Ops M] [Model M] (e v:M),at1 g e=O→at1 g (put x v e)=O)
    (bottom:∀ (M:Type) [Ops M] [Model M] (e:M),at1 g e=O→Bad P e):
    (quantPlan lo m g P).Correct∧
      ∀ (M:Type) [Ops M] [Model M] (e:M),at1 g e=O→Bad (quantPlan lo m g P) e:=by
  induction m generalizing lo with
  |zero=>exact ⟨corr,bottom⟩
  |succ m ih=>
    have q:=ih (lo+1) (fun x h1 h2=>stable x (by omega) (by omega))
    refine ⟨?_,?_⟩
    · change (exPlan (x:=lo) g (quantPlan (lo+1) m g P)).Correct
      exact exCorrect _ _ q.1 (fun M _ _ e v h=>q.2 M _ (stable lo (by omega) (by omega) M e v h))
    · intro M _ _ e h
      change Bad (exPlan (x:=lo) g (quantPlan (lo+1) m g P)) e
      exact (exBad _ _ _).mpr h

/-- Code-producing falsification for a concrete primitive-recursive
graph, specialized to its actual original graph compiler formula. -/
structure GraphPlan {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term):Type where
  plan :Plan true (compile p ts out)
  correct :plan.Correct
  wrong :∀ (M:Type) [Ops M] [Model M] (e:M),eval p (fun i=>val (ts i) e)≠val out e→Bad plan e

def zeroGraph {k:Nat}(ts:Fin k→Term)(out:Term):GraphPlan (.zero:PR k) ts out :=
  ⟨.eqPos .zero out,trivial,fun M _ _ e h=>(eqPosBad _ _ _).mpr (by rw [valZero];simpa only [Equations.zero] using h)⟩
def succGraph (ts:Fin 1→Term)(out:Term):GraphPlan PR.succ ts out :=
  ⟨.eqPos (.succ (ts 0)) out,trivial,fun M _ _ e h=>(eqPosBad _ _ _).mpr (by
    rw [valSucc]
    have eq:(fun i:Fin 1=>val (ts i) e)=Aperture.PRA.push (val (ts 0) e) Fin.elim0:=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
    rwa [eq] at h)⟩
def projGraph {k:Nat}(j:Fin k)(ts:Fin k→Term)(out:Term):GraphPlan (.proj j) ts out :=
  ⟨.eqPos (ts j) out,trivial,fun M _ _ e h=>(eqPosBad _ _ _).mpr (by simpa only [Equations.proj] using h)⟩

def compGraph {n m:Nat}(f:PR m)(args:Fin m→PR n)
    (F:∀ ts out,GraphPlan f ts out)(A:∀ i ts out,GraphPlan (args i) ts out)
    (ts:Fin n→Term)(out:Term):GraphPlan (.comp f args) ts out := by
  let lo:=bound ts out
  let zs:Fin m→Term:=fun i=>.var (lo+i.val)
  let rows:List Package:=List.ofFn (fun i:Fin m=>⟨compile (args i) ts (zs i),(A i ts (zs i)).plan⟩)
  have rowEq:rows.map Sigma.fst=List.ofFn (fun i=>compile (args i) ts (zs i)):=by simp [rows,List.map_ofFn];rfl
  let Q:=castPlan (congrArg conjList rowEq) (listPlan rows)
  let R:=(F zs out).plan
  let g:=mismatchPR (.comp f args) ts out
  let P:=andPlan Q R
  have rowGood:(listPlan rows).Correct:=by
    apply listCorrect
    intro x hx
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp hx
    rw [←eq]
    exact (A i ts (zs i)).correct
  have good:P.Correct:=andCorrect (castCorrect _ _ rowGood) (F zs out).correct
  have stable:∀ (x:Nat),lo≤x→x<lo+m→∀ (M:Type) [Ops M] [Model M] (e v:M),at1 g e=O→at1 g (put x v e)=O:=by
    intro x h _ M _ _ e v bad
    exact mismatchFresh _ _ _ _ _ _
      (fun j ht=>Nat.not_lt_of_ge h (boundArg ts out j _ ht))
      (fun ht=>Nat.not_lt_of_ge h (boundOut ts out _ ht)) bad
  have bottom:∀ (M:Type) [Ops M] [Model M] (e:M),at1 g e=O→Bad P e:=by
    intro M _ _ e bad
    have ne:eval (.comp f args) (fun i=>val (ts i) e)≠val out e:=(mismatchExact _ _ _ _).mp bad
    apply (andBad _ _ _).mpr
    by_cases cond:∀ i:Fin m,eval (args i) (fun j=>val (ts j) e)=val (zs i) e
    · apply Or.inr
      apply (F zs out).wrong M e
      intro eq;apply ne
      rw [Equations.comp]
      have funEq:(fun i=>eval (args i) (fun j=>val (ts j) e))=(fun i=>val (zs i) e):=funext cond
      rwa [funEq]
    · apply Or.inl
      apply (castBad _ _ _).mpr
      apply listBad rows e
      push Not at cond
      obtain ⟨i,hi⟩:=cond
      refine ⟨⟨_,(A i ts (zs i)).plan⟩,List.mem_ofFn.mpr ⟨i,rfl⟩,(A i ts (zs i)).wrong M e hi⟩
  have qr:=quantCorrect lo m g P good stable bottom
  exact ⟨quantPlan lo m g P,qr.1,fun M _ _ e h=>qr.2 M e ((mismatchExact _ _ _ _).mpr h)⟩
#print axioms compGraph
end PALogic.Spec.PA.Signed.FalsePlan
