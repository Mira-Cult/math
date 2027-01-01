import PRAL2BridgeMathlib436.Trajectory.Finite

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.ModelArithmetic
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def v5 {A:Type} (a b c d e:A):Fin 5→A:=Aperture.PRA.push a (v4 b c d e)

def functionalBody (r:Relation 2) : Relation 3 :=
  .imp (r.project (v2 2 1)) (.imp (r.project (v2 2 0)) (.check (eqFlag (.proj 1) (.proj 0))))

def functional (r:Relation 2) : Relation 0 := .all (.all (.all (functionalBody r)))

theorem functionalAt (r:Relation 2)(a b c:Term)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (ab:D T Γ (r.compile (v2 a b)))(ac:D T Γ (r.compile (v2 a c))):
    D T Γ (.eq b c) := by
  have h := allCompileElim (.all (.all (functionalBody r))) Fin.elim0 a fn
  have h' : D T Γ ((Relation.all (.all (functionalBody r))).compile (fun _=>a)) := by
    have eq:(Fin.cases a Fin.elim0 : Fin 1→Term)=(fun _=>a):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
    rwa [eq] at h
  have h2 := allCompileElim (.all (functionalBody r)) (fun _=>a) b h'
  have e2:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e2] at h2
  have h3 := allCompileElim (functionalBody r) (v2 b a) c h2
  have e3:(Fin.cases c (v2 b a):Fin 3→Term)=v3 c b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) k) j
  rw [e3] at h3
  change D T Γ (.imp ((r.project (v2 2 1)).compile (v3 c b a))
    (.imp ((r.project (v2 2 0)).compile (v3 c b a)) (graph (eqFlag (.proj 1) (.proj 0)) (v3 c b a) (.num 1)))) at h3
  have e1:=projectRead (T:=T) (Γ:=Γ) r (v2 (2:Fin 3) 1) (v3 c b a)
  have e2':=projectRead (T:=T) (Γ:=Γ) r (v2 (2:Fin 3) 0) (v3 c b a)
  rw [mapV2] at e1 e2'
  have d1 := e1.mpr ab
  have d2 := e2'.mpr ac
  exact (eqFlagRead (.proj 1) (.proj 0) (v3 c b a) b c (eqRefl _) (eqRefl _)).mp (mp (mp h3 d1) d2)

def checkedLookup {n:Nat} (a i:Fin n) : PR n := projectPR lookupLiteral (v2 a i)

def commonGuard : Relation 5 :=
  .and (.check (ltFlag (.proj 0) (inc (.proj 3)))) (.check (ltFlag (.proj 0) (inc (.proj 4))))

def equalPoint : Relation 5 :=
  .check (eqFlag (checkedLookup 1 0) (checkedLookup 2 0))

def agree : Relation 5 := .imp commonGuard equalPoint

theorem boundRead (i w v n m:Term) :
    D T Γ (commonGuard.compile (v5 i w v n m)) ↔
      (D T Γ (.lt i (.succ n)) ∧ D T Γ (.lt i (.succ m))) := by
  let ts:=v5 i w v n m
  have sn:D T Γ (graph (inc (.proj 3)) ts (.succ n)) :=
    graphCompIntro .succ (fun _=>.proj 3) ts (fun _=>n) _ (fun _=>eqRefl _) (eqRefl _)
  have sm:D T Γ (graph (inc (.proj 4)) ts (.succ m)) :=
    graphCompIntro .succ (fun _=>.proj 4) ts (fun _=>m) _ (fun _=>eqRefl _) (eqRefl _)
  have rn := ltFlagRead (.proj 0) (inc (.proj 3)) ts i (.succ n) (eqRefl _) sn
  have rm := ltFlagRead (.proj 0) (inc (.proj 4)) ts i (.succ m) (eqRefl _) sm
  constructor
  · intro h
    exact ⟨rn.mp (mp ((under T Γ).and_left _ _) h),rm.mp (mp ((under T Γ).and_right _ _) h)⟩
  · rintro ⟨hn,hm⟩
    exact (under T Γ).and_intro (rn.mpr hn) (rm.mpr hm)

theorem pointRead (i w v n m a b:Term)
    (ha:D T Γ (graph lookupLiteral (v2 w i) a))
    (hb:D T Γ (graph lookupLiteral (v2 v i) b)):
    D T Γ (equalPoint.compile (v5 i w v n m)) ↔ D T Γ (.eq a b) :=
  eqFlagRead (checkedLookup 1 0) (checkedLookup 2 0) (v5 i w v n m) a b
    ((projectGraphRead lookupLiteral (v2 1 0) (v5 i w v n m) a).mpr ha)
    ((projectGraphRead lookupLiteral (v2 2 0) (v5 i w v n m) b).mpr hb)

theorem agreeZero (w v n m s:Term)
    (h:D T Γ (graph lookupLiteral (v2 w .zero) s))
    (k:D T Γ (graph lookupLiteral (v2 v .zero) s)):
    D T Γ (agree.compile (v5 .zero w v n m)) := by
  apply introImp
  exact (pointRead .zero w v n m s s (weaken h (fun _ h=>List.mem_append_left _ h))
    (weaken k (fun _ h=>List.mem_append_left _ h))).mpr (eqRefl _)

theorem agreeStep (r:Relation 2)(i w v n m:Term)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (hw:D T Γ ((steps r).compile (v2 w n)))(hv:D T Γ ((steps r).compile (v2 v m)))
    (ih:D T Γ (agree.compile (v5 i w v n m))):
    D T Γ (agree.compile (v5 (.succ i) w v n m)) := by
  apply introImp
  let Δ:=Γ++[commonGuard.compile (v5 (.succ i) w v n m)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have st : D T Δ (commonGuard.compile (v5 (.succ i) w v n m)) := hyp (by simp [Δ])
  obtain ⟨lt1,lt2⟩:=(boundRead (.succ i) w v n m).mp st
  have lin:D T Δ (.lt i n):=mp ((under T Δ).iff_mp (lift (succLtSucc i n))) lt1
  have lim:D T Δ (.lt i m):=mp ((under T Δ).iff_mp (lift (succLtSucc i m))) lt2
  have pe : D T Δ (equalPoint.compile (v5 i w v n m)) :=
    mp (weaken ih ext) ((boundRead i w v n m).mpr ⟨ltSuccRight lin,ltSuccRight lim⟩)
  let goal:=equalPoint.compile (v5 (.succ i) w v n m)
  apply withGraphValue lookupLiteral (v2 w i) goal []
  intro a _ ga
  let Ψ:=Δ++[graph lookupLiteral (v2 w i) (.var a)]
  have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue lookupLiteral (v2 v i) goal []
  intro b _ gb
  let Θ:=Ψ++[graph lookupLiteral (v2 v i) (.var b)]
  have ex3:∀ f∈Ψ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  have ex4:∀ f∈Δ,f∈Θ:=fun f hf=>ex3 f (ex2 f hf)
  have eq:= (pointRead i w v n m (.var a) (.var b) (weaken ga ex3) gb).mp (weaken pe ex4)
  have gab := graphEqOutput lookupLiteral (v2 w i) eq (weaken ga ex3)
  apply withGraphValue lookupLiteral (v2 w (.succ i)) goal []
  intro c _ gc
  let Ω:=Θ++[graph lookupLiteral (v2 w (.succ i)) (.var c)]
  have ex5:∀ f∈Θ,f∈Ω:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue lookupLiteral (v2 v (.succ i)) goal []
  intro d _ gd
  let Φ:=Ω++[graph lookupLiteral (v2 v (.succ i)) (.var d)]
  have ex6:∀ f∈Ω,f∈Φ:=fun f hf=>List.mem_append_left _ hf
  have ex7:∀ f∈Θ,f∈Φ:=fun f hf=>ex6 f (ex5 f hf)
  have ex8:∀ f∈Δ,f∈Φ:=fun f hf=>ex7 f (ex4 f hf)
  have ex9:∀ f∈Γ,f∈Φ:=fun f hf=>ex8 f (ext f hf)
  have wc:=stepsAt r w n i (.var b) (.var c) (weaken hw ex9) (weaken lin ex8)
    (weaken gab ex7) (weaken gc ex6)
  have vd:=stepsAt r v m i (.var b) (.var d) (weaken hv ex9) (weaken lim ex8)
    (weaken gb ex7) gd
  have equality:=functionalAt r (.var b) (.var c) (.var d) (weaken fn ex9) wc vd
  exact (pointRead (.succ i) w v n m (.var c) (.var d) (weaken gc ex6) gd).mpr equality

theorem trajectoryAgreement (r:Relation 2)(w v n m s:Term)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (hw:D T Γ ((steps r).compile (v2 w n)))(hv:D T Γ ((steps r).compile (v2 v m)))
    (h:D T Γ (graph lookupLiteral (v2 w .zero) s))
    (k:D T Γ (graph lookupLiteral (v2 v .zero) s)):
    D T Γ ((Relation.all agree).compile (v4 w v n m)) := by
  have ee (a:Term):(Fin.cases a (v4 w v n m):Fin 5→Term)=v5 a w v n m:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) k) j
  apply compileInduction agree (v4 w v n m)
  · rw [ee]
    exact agreeZero w v n m s h k
  · intro i _ _
    rw [ee,ee]
    have ex:∀ f∈Γ,f∈Γ++[agree.compile (v5 (.var i) w v n m)]:=fun f hf=>List.mem_append_left _ hf
    exact agreeStep r (.var i) w v n m (weaken fn ex) (weaken hw ex) (weaken hv ex) (hyp (by simp))

#print axioms trajectoryAgreement
end L2Logic.Arithmetized.Trajectory
