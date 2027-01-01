import OrdinalAnalysisAdaptersACA0WOP436.OmegaWordSource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem relationCongr {m:Nat}(r:Relation m)(ts us:Fin m→Term)
    (eq:∀ i,D T Γ (.eq (ts i) (us i))):
    D T Γ (r.compile ts) ↔ D T Γ (r.compile us):=
  (mapPRRead r (fun i=>.proj i) ts ts (fun _=>eqRefl _)).symm.trans
    (mapPRRead r (fun i=>.proj i) ts us eq)

theorem orderAtEq {a b c d:Term}(h:D T Γ (orderedPair a b))
    (e:D T Γ (.eq a c))(f:D T Γ (.eq b d)):D T Γ (orderedPair c d) :=
  (relationCongr (lessX (.proj 0) (.proj 1)) (v2 a b) (v2 c d)
    (fun i=>Fin.cases e (fun j=>Fin.cases f (fun z=>Fin.elim0 z) j) i)).mp h

theorem inDomainRead {m:Nat}(p:PR m)(ts:Fin m→Term)(a:Term)
    (h:D T Γ (graph p ts a)):D T Γ ((inD p).compile ts) ↔ D T Γ (.mem a 1) :=
  memCompileValue p ts 1 a h

def irrPart : Relation 0 :=
  .all (.imp (inD (.proj 0)) (.neg (lessX (.proj 0) (.proj 0))))
def transPart : Relation 0 :=
  .all (.all (.all (.imp (inD (.proj 2)) (.imp (inD (.proj 1)) (.imp (inD (.proj 0))
    (.imp (lessX (.proj 2) (.proj 1)) (.imp (lessX (.proj 1) (.proj 0))
      (lessX (.proj 2) (.proj 0)))))))))
def triPart : Relation 0 :=
  .all (.all (.imp (inD (.proj 1)) (.imp (inD (.proj 0))
    (orR (eqR (.proj 1) (.proj 0)) (orR (lessX (.proj 1) (.proj 0)) (lessX (.proj 0) (.proj 1)))))))

theorem linearIrrefl (a:Term)(lin:D T Γ linearF)(da:D T Γ (.mem a 1)):
    D T Γ (.neg (orderedPair a a)) := by
  have h:D T Γ (irrPart.compile Fin.elim0):=mp ((under T Γ).and_left _ _) lin
  have h1:=allCompileElim (.imp (inD (.proj 0)) (.neg (lessX (.proj 0) (.proj 0)))) Fin.elim0 a h
  have e:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at h1
  have no:=mp h1 ((inDomainRead (.proj 0) (fun _=>a) a (eqRefl _)).mpr da)
  apply mp ((under T Γ).contrapos ?_) no
  apply introImp
  let Δ:=Γ++[orderedPair a a]
  exact (lessXRead (.proj 0) (.proj 0) (fun _=>a) a a (eqRefl _) (eqRefl _)).mpr
    (hyp (by simp [orderedPair]))

theorem linearTrans (a b c:Term)(lin:D T Γ linearF)
    (da:D T Γ (.mem a 1))(db:D T Γ (.mem b 1))(dc:D T Γ (.mem c 1))
    (ab:D T Γ (orderedPair a b))(bc:D T Γ (orderedPair b c)):
    D T Γ (orderedPair a c) := by
  let Q:Relation 3:=.imp (inD (.proj 2)) (.imp (inD (.proj 1)) (.imp (inD (.proj 0))
    (.imp (lessX (.proj 2) (.proj 1)) (.imp (lessX (.proj 1) (.proj 0)) (lessX (.proj 2) (.proj 0))))))
  have h:D T Γ (transPart.compile Fin.elim0):=mp ((under T Γ).and_left _ _) (mp ((under T Γ).and_right _ _) lin)
  have h1:=allCompileElim (.all (.all Q)) Fin.elim0 a h
  have e:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at h1
  have h2:=allCompileElim (.all Q) (fun _=>a) b h1
  have e2:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e2] at h2
  have h3:=allCompileElim Q (v2 b a) c h2
  have e3:(Fin.cases c (v2 b a):Fin 3→Term)=v3 c b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) k) j
  rw [e3] at h3
  have ad:=(inDomainRead (.proj 2) (v3 c b a) a (eqRefl _)).mpr da
  have bd:=(inDomainRead (.proj 1) (v3 c b a) b (eqRefl _)).mpr db
  have cd:=(inDomainRead (.proj 0) (v3 c b a) c (eqRefl _)).mpr dc
  have ab':=(lessXRead (.proj 2) (.proj 1) (v3 c b a) a b (eqRefl _) (eqRefl _)).mpr ab
  have bc':=(lessXRead (.proj 1) (.proj 0) (v3 c b a) b c (eqRefl _) (eqRefl _)).mpr bc
  apply (lessXRead (.proj 2) (.proj 0) (v3 c b a) a c (eqRefl _) (eqRefl _)).mp
  exact mp (mp (mp (mp (mp h3 ad) bd) cd) ab') bc'

theorem linearTri (a b:Term)(lin:D T Γ linearF)
    (da:D T Γ (.mem a 1))(db:D T Γ (.mem b 1)):
    D T Γ (.or (.eq a b) (.or (orderedPair a b) (orderedPair b a))) := by
  let Q:Relation 2:=.imp (inD (.proj 1)) (.imp (inD (.proj 0))
    (orR (eqR (.proj 1) (.proj 0)) (orR (lessX (.proj 1) (.proj 0)) (lessX (.proj 0) (.proj 1)))))
  have h:D T Γ (triPart.compile Fin.elim0):=mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) lin)
  have h1:=allCompileElim (.all Q) Fin.elim0 a h
  have e:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at h1
  have h2:=allCompileElim Q (fun _=>a) b h1
  have e2:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e2] at h2
  have ad:=(inDomainRead (.proj 1) (v2 b a) a (eqRefl _)).mpr da
  have bd:=(inDomainRead (.proj 0) (v2 b a) b (eqRefl _)).mpr db
  have tri:=mp (mp h2 ad) bd
  change D T Γ (.or (graph (eqFlag (.proj 1) (.proj 0)) (v2 b a) (.num 1))
    (.or ((lessX (.proj 1) (.proj 0)).compile (v2 b a)) ((lessX (.proj 0) (.proj 1)).compile (v2 b a)))) at tri
  apply mp ((under T Γ).or_elim ?_ ?_) tri
  · apply introImp
    exact (under T _).or_inl ((eqFlagRead (.proj 1) (.proj 0) (v2 b a) a b (eqRefl _) (eqRefl _)).mp (hyp (by simp)))
  · apply (under T Γ).or_elim
    · apply introImp
      exact (under T _).or_inr ((under T _).or_inl ((lessXRead (.proj 1) (.proj 0) (v2 b a) a b (eqRefl _) (eqRefl _)).mp (hyp (by simp))))
    · apply introImp
      exact (under T _).or_inr ((under T _).or_inr ((lessXRead (.proj 0) (.proj 1) (v2 b a) b a (eqRefl _) (eqRefl _)).mp (hyp (by simp))))

#print axioms linearIrrefl
#print axioms linearTrans
#print axioms linearTri
end L2Logic.OmegaExponent
