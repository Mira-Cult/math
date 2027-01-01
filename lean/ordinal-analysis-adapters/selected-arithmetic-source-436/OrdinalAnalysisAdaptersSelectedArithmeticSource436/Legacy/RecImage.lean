import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.RecClosure

/-! Arithmetic image of the actual primitive recursion graph under
an arbitrary fixed pairing, with literal intro/elimination rules. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2 p3)
variable {T:Form→Prop}{Γ:List Form}
attribute [local irreducible] graph graphValueCheck

def imageGraph {m:Nat}(p:PR (m+1)):Relation (m+3):=
  (Relation.check (graphValueCheck p)).project
    (Fin.cases 0 (Fin.cases 1 (fun i=>i.succ.succ.succ)))
def imagePair (q:PR 2)(m:Nat):Relation (m+3):=
  (Relation.check (graphValueCheck q)).project (p3 2 1 0)
def imageBody (q:PR 2){m:Nat}(p:PR (m+1)):Relation (m+3):=
  .and (imageGraph p) (imagePair q m)
def recImage (q:PR 2){m:Nat}(p:PR (m+1)):Relation (m+1):=
  .ex (.ex (imageBody q p))

private theorem checkGraphEq {k:Nat}(p:PR k)(ts:Fin k→Term) :
    (Relation.check p).compile ts=graph p ts (.num 1):=by unfold Relation.compile graph; rfl

theorem imageGraphRead {m:Nat}(p:PR (m+1))(r i z:Term)(ts:Fin m→Term):
    D T Γ ((imageGraph p).compile (Fin.cases r (Fin.cases i (Fin.cases z ts))))↔
    D T Γ (graph p (Fin.cases i ts) r):=by
  let idx:Fin (m+2)→Fin (m+3):=Fin.cases 0 (Fin.cases 1 (fun k=>k.succ.succ.succ))
  let us:Fin (m+3)→Term:=Fin.cases r (Fin.cases i (Fin.cases z ts))
  have h:=projectRead (T:=T) (Γ:=Γ) (.check (graphValueCheck p)) idx us
  have e:(fun j=>us (idx j))=Fin.cases r (Fin.cases i ts):=by
    funext j
    refine Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>rfl) k) j
  rw [e,checkGraphEq] at h
  exact h.trans (graphValueCheckRead p (Fin.cases i ts) r).symm

theorem imagePairRead {m:Nat}(q:PR 2)(r i z:Term)(ts:Fin m→Term):
    D T Γ ((imagePair q m).compile (Fin.cases r (Fin.cases i (Fin.cases z ts))))↔
    D T Γ (graph q (p2 i r) z):=by
  let idx:Fin 3→Fin (m+3):=p3 2 1 0
  let us:Fin (m+3)→Term:=Fin.cases r (Fin.cases i (Fin.cases z ts))
  have h:=projectRead (T:=T) (Γ:=Γ) (.check (graphValueCheck q)) idx us
  have e:(fun j=>us (idx j))=Fin.cases z (p2 i r):=by
    funext j
    refine Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.elim0 z) l) k) j
  rw [e,checkGraphEq] at h
  exact h.trans (graphValueCheckRead q (p2 i r) z).symm

theorem imageIntro {m:Nat}(q:PR 2)(p:PR (m+1))(r i z:Term)(ts:Fin m→Term)
    (g:D T Γ (graph p (Fin.cases i ts) r))(h:D T Γ (graph q (p2 i r) z)):
    D T Γ ((recImage q p).compile (Fin.cases z ts)):=by
  apply existsCompileIntro (.ex (imageBody q p)) (Fin.cases z ts) i
  apply existsCompileIntro (imageBody q p) (Fin.cases i (Fin.cases z ts)) r
  exact (under T Γ).and_intro ((imageGraphRead p r i z ts).mpr g) ((imagePairRead q r i z ts).mpr h)

theorem imageElim {m:Nat}(q:PR 2)(p:PR (m+1))(z:Term)(ts:Fin m→Term)(goal:Form)
    (d:D T Γ ((recImage q p).compile (Fin.cases z ts)))
    (branch:∀ Δ i r,(∀ f∈Γ,f∈Δ)→D T Δ (graph p (Fin.cases i ts) r)→
      D T Δ (graph q (p2 i r) z)→D T Δ goal):D T Γ goal:=by
  apply existsCompileElimFresh (.ex (imageBody q p)) (Fin.cases z ts) goal d []
  intro i _ _ _ _
  let Δ:=Γ++[(Relation.ex (imageBody q p)).compile (Fin.cases (.var i) (Fin.cases z ts))]
  have h:D T Δ ((Relation.ex (imageBody q p)).compile (Fin.cases (.var i) (Fin.cases z ts))) :=hyp (by simp [Δ])
  apply existsCompileElimFresh (imageBody q p) (Fin.cases (.var i) (Fin.cases z ts)) goal h []
  intro r _ _ _ _
  let us:Fin (m+3)→Term:=Fin.cases (.var r) (Fin.cases (.var i) (Fin.cases z ts))
  let Θ:=Δ++[(imageBody q p).compile us]
  let H:=under T Θ
  have both:D T Θ ((imageBody q p).compile us):=hyp (by simp [Θ])
  change D T Θ (.and ((imageGraph p).compile us) ((imagePair q m).compile us)) at both
  exact branch Θ (.var i) (.var r) (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf))
    ((imageGraphRead p (.var r) (.var i) z ts).mp (H.mp (H.and_left _ _) both))
    ((imagePairRead q (.var r) (.var i) z ts).mp (H.mp (H.and_right _ _) both))

#print axioms imageIntro
#print axioms imageElim
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
