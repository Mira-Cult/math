import PRAL2BridgeMathlib436.Trajectory.Rules
import L2Logic.RelationLeastRead
import L2Logic.ArithmeticTrichotomy

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def lessWitness : Relation 3 := .check (ltFlag (.proj 0) (.proj 1))
def leastPrefix (q:Relation 2) : Relation 2 :=
  .all (.imp lessWitness (.neg (q.project (v2 0 2))))
def leastChoice (q:Relation 2) : Relation 2 := .and q (leastPrefix q)

theorem leastGuardRead (c b a:Term):
    D T Γ (lessWitness.compile (v3 c b a))↔D T Γ (.lt c b) :=
  ltFlagRead (.proj 0) (.proj 1) (v3 c b a) c b (eqRefl _) (eqRefl _)

theorem rejectProjection (q:Relation 2)(c b a:Term):
    D T Γ ((q.project (v2 0 2)).compile (v3 c b a)) ↔ D T Γ (q.compile (v2 c a)) := by
  have h:=projectRead (T:=T) (Γ:=Γ) q (v2 (0:Fin 3) 2) (v3 c b a)
  rw [mapV2] at h
  exact h

theorem leastChoiceExists (q:Relation 2)(a:Term)
    (ne:D T Γ ((Relation.ex q).compile (fun _=>a))):
    D T Γ ((Relation.ex (leastChoice q)).compile (fun _=>a)) := by
  let goal:=(Relation.ex (leastChoice q)).compile (fun _=>a)
  apply withLeastRelationWitness q (fun _=>a) goal ne []
  intro Δ x y xy _ _ hx hy ext qy pp
  have ey:(Fin.cases (.var y) (fun _=>a):Fin 2→Term)=v2 (.var y) a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [ey] at qy
  apply existsCompileIntro (leastChoice q) (fun _=>a) (.var y)
  rw [ey]
  change D T Δ (.and (q.compile (v2 (.var y) a)) ((leastPrefix q).compile (v2 (.var y) a)))
  apply (under T Δ).and_intro qy
  let B:=L2.Form.imp (.lt (.var x) (.var y)) (.neg (q.compile (Fin.cases (.var x) (fun _=>a))))
  apply allCompileIntroFresh _ _ (boundNums B)
  intro z hz _ _
  apply introImp
  let Ξ:=Δ++[lessWitness.compile (v3 (.var z) (.var y) a)]
  have E:∀ f∈Δ,f∈Ξ:=fun f hf=>List.mem_append_left _ hf
  have lt : D T Ξ (.lt (.var z) (.var y)) :=
    (leastGuardRead (.var z) (.var y) a).mp (hyp (by simp [Ξ]))
  have nq := leastRelationRejectAtVar q (fun _=>a) x y z xy hx hz (weaken pp E) lt
  have ez:(Fin.cases (.var z) (fun _=>a):Fin 2→Term)=v2 (.var z) a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun u=>Fin.elim0 u) k) j
  rw [ez] at nq
  change D T Ξ (.neg ((q.project (v2 0 2)).compile (v3 (.var z) (.var y) a)))
  apply mp ((under T Ξ).contrapos ?_) nq
  apply introImp
  exact (rejectProjection q (.var z) (.var y) a).mp (hyp (by simp))

theorem leastChoiceMember (q:Relation 2)(a b:Term)(d:D T Γ ((leastChoice q).compile (v2 b a))):
    D T Γ (q.compile (v2 b a)) := by
  change D T Γ (.and (q.compile (v2 b a)) ((leastPrefix q).compile (v2 b a))) at d
  exact mp ((under T Γ).and_left _ _) d

theorem leastReject (q:Relation 2)(a b c:Term)(d:D T Γ ((leastChoice q).compile (v2 b a)))
    (lt:D T Γ (.lt c b)):
    D T Γ (.neg (q.compile (v2 c a))) := by
  change D T Γ (.and (q.compile (v2 b a)) ((leastPrefix q).compile (v2 b a))) at d
  have h:D T Γ ((leastPrefix q).compile (v2 b a)):=mp ((under T Γ).and_right _ _) d
  have h':=allCompileElim (.imp lessWitness (.neg (q.project (v2 0 2)))) (v2 b a) c h
  have e:(Fin.cases c (v2 b a):Fin 3→Term)=v3 c b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) k) j
  rw [e] at h'
  have hb:=mp h' ((leastGuardRead c b a).mpr lt)
  apply mp ((under T Γ).contrapos ?_) hb
  apply introImp
  exact (rejectProjection q c b a).mpr (hyp (by simp))

theorem leastChoiceSingle (q:Relation 2)(a b c:Term)
    (hb:D T Γ ((leastChoice q).compile (v2 b a)))
    (hc:D T Γ ((leastChoice q).compile (v2 c a))):
    D T Γ (.eq b c) := by
  let H:=under T Γ
  have cases:D T Γ (.or (.eq b c) (.or (.lt b c) (.lt c b))):=lift (compareTotal b c)
  apply mp (H.or_elim (H.imp_id _) ?_) cases
  apply H.or_elim
  · apply introImp
    let Δ:=Γ++[L2.Form.lt b c]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have no:=leastReject q a c b (weaken hc ext) (hyp (by simp [Δ]))
    exact mp (mp ((under T Δ).ex_falso _ _) no) (leastChoiceMember q a b (weaken hb ext))
  · apply introImp
    let Δ:=Γ++[L2.Form.lt c b]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have no:=leastReject q a b c (weaken hb ext) (hyp (by simp [Δ]))
    exact mp (mp ((under T Δ).ex_falso _ _) no) (leastChoiceMember q a c (weaken hc ext))

#print axioms leastChoiceExists
#print axioms leastChoiceSingle
end L2Logic.Arithmetized.Trajectory
