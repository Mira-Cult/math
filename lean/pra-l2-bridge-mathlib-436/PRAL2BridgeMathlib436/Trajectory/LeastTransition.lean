import PRAL2BridgeMathlib436.Trajectory.LeastChoice

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def selected (q:Relation 2):Relation 2 := (leastChoice q).project (v2 1 0)

def candidateTotal (q:Relation 2)(inv:Relation 1):Relation 0 := .all (.imp inv (.ex q))
def candidatePreservation (q:Relation 2)(inv:Relation 1):Relation 0 :=
  .all (.all (.imp q (inv.project (fun _=>0))))

theorem selectedRead (q:Relation 2)(a b:Term):
    D T Γ ((selected q).compile (v2 a b))↔D T Γ ((leastChoice q).compile (v2 b a)):=by
  have h:=projectRead (T:=T) (Γ:=Γ) (leastChoice q) (v2 (1:Fin 2) 0) (v2 a b)
  rw [mapV2] at h;exact h

theorem selectedCandidate (q:Relation 2)(a b:Term)
    (d:D T Γ ((selected q).compile (v2 a b))):
    D T Γ (q.compile (v2 b a)) :=
  leastChoiceMember q a b ((selectedRead q a b).mp d)

theorem candidateTotalAt (q:Relation 2)(inv:Relation 1)(a:Term)
    (d:D T Γ ((candidateTotal q inv).compile Fin.elim0))
    (ia:D T Γ (inv.compile (fun _=>a))):
    D T Γ ((Relation.ex q).compile (fun _=>a)) := by
  have h:=allCompileElim (.imp inv (.ex q)) Fin.elim0 a d
  have e:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at h
  exact mp h ia

theorem candidatePreservesAt (q:Relation 2)(inv:Relation 1)(a b:Term)
    (d:D T Γ ((candidatePreservation q inv).compile Fin.elim0))
    (hab:D T Γ (q.compile (v2 b a))):
    D T Γ (inv.compile (fun _=>b)) := by
  have h:=allCompileElim (.all (.imp q (inv.project (fun _=>0)))) Fin.elim0 a d
  have e:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at h
  have h2:=allCompileElim (.imp q (inv.project (fun _=>0))) (fun _=>a) b h
  have eb:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eb] at h2
  exact (projectRead inv (fun _=>0) (v2 b a)).mp (mp h2 hab)

theorem selectedTotalStep (q:Relation 2)(inv:Relation 1)
    (tot:D T Γ ((candidateTotal q inv).compile Fin.elim0))
    (pres:D T Γ ((candidatePreservation q inv).compile Fin.elim0)):
    D T Γ ((totalStep (selected q) inv).compile Fin.elim0) := by
  apply allCompileIntroFresh _ _ []
  intro av _ _ _
  have ea:(Fin.cases (.var av) Fin.elim0:Fin 1→Term)=(fun _=>.var av):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [ea]
  apply introImp
  let a:=Term.var av
  let Δ:=Γ++[inv.compile (fun _=>a)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have ia:D T Δ (inv.compile (fun _=>a)):=hyp (by simp [Δ])
  have ne:=candidateTotalAt q inv a (weaken tot ext) ia
  have ex:=leastChoiceExists q a ne
  let goal:=(Relation.ex (nextBody (selected q) inv)).compile (fun _=>a)
  apply existsCompileElimFresh (leastChoice q) (fun _=>a) goal ex []
  intro bv _ _ _ _
  let b:=Term.var bv
  have eb:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eb]
  let Ψ:=Δ++[(leastChoice q).compile (v2 b a)]
  have ex2:∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ (ext f hf)
  have h:D T Ψ ((leastChoice q).compile (v2 b a)):=hyp (by simp [Ψ])
  have ib:=candidatePreservesAt q inv a b (weaken pres ex2) (leastChoiceMember q a b h)
  have edge:=(selectedRead q a b).mpr h
  apply existsCompileIntro (nextBody (selected q) inv) (fun _=>a) b
  rw [eb]
  change D T Ψ (.and ((inv.project (fun _=>0)).compile (v2 b a)) (((selected q).project (v2 1 0)).compile (v2 b a)))
  have re:=projectRead (T:=T) (Γ:=Ψ) (selected q) (v2 (1:Fin 2) 0) (v2 b a)
  rw [mapV2] at re
  exact (under T Ψ).and_intro ((projectRead inv (fun _=>0) (v2 b a)).mpr ib) (re.mpr edge)

theorem selectedFunctional (q:Relation 2) :
    D T Γ ((functional (selected q)).compile Fin.elim0) := by
  apply allCompileIntroFresh _ _ []
  intro av _ _ _
  let a:=Term.var av
  have ea:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [ea]
  apply allCompileIntroFresh _ _ []
  intro bv _ _ _
  let b:=Term.var bv
  have eb:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eb]
  apply allCompileIntroFresh _ _ []
  intro cv _ _ _
  let c:=Term.var cv
  have ec:(Fin.cases c (v2 b a):Fin 3→Term)=v3 c b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) k) j
  rw [ec]
  apply introImp
  apply introImp
  let Δ:=Γ++[((selected q).project (v2 2 1)).compile (v3 c b a)]++[((selected q).project (v2 2 0)).compile (v3 c b a)]
  change D T Δ (graph (eqFlag (.proj 1) (.proj 0)) (v3 c b a) (.num 1))
  have h1:D T Δ (((selected q).project (v2 2 1)).compile (v3 c b a)):=hyp (by simp [Δ])
  have h2:D T Δ (((selected q).project (v2 2 0)).compile (v3 c b a)):=hyp (by simp [Δ])
  have r1:=projectRead (T:=T) (Γ:=Δ) (selected q) (v2 (2:Fin 3) 1) (v3 c b a)
  have r2:=projectRead (T:=T) (Γ:=Δ) (selected q) (v2 (2:Fin 3) 0) (v3 c b a)
  rw [mapV2] at r1 r2
  have eq:=leastChoiceSingle q a b c ((selectedRead q a b).mp (r1.mp h1)) ((selectedRead q a c).mp (r2.mp h2))
  exact (eqFlagRead (.proj 1) (.proj 0) (v3 c b a) b c (eqRefl _) (eqRefl _)).mpr eq

#print axioms selectedTotalStep
#print axioms selectedFunctional
end L2Logic.Arithmetized.Trajectory
