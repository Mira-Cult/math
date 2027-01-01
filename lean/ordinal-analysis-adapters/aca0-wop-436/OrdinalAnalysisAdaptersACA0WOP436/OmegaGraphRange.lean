import OrdinalAnalysisAdaptersACA0WOP436.OmegaRawEdges

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def rangePredicate (X:Nat):Relation 1 := .ex (graphRow X)
def rangeSpec (X A x:Nat):L2.Form:=relationFiberSpec (rangePredicate X) Fin.elim0 A x
def rangeAvoid (X A x:Nat):List Nat:=rawAvoid++boundNums (.iff (.mem (.var x) A)
  ((rangePredicate X).compile (Fin.cases (.var x) Fin.elim0)))

theorem rangeRead (X A x w:Nat)(h:D T Γ (rangeSpec X A x))(fr:w∉rangeAvoid X A x):
    D T Γ (.mem (.var w) A) ↔ D T Γ ((rangePredicate X).compile (fun _=>.var w)):=by
  have a:=relationFiberAtVar (rangePredicate X) Fin.elim0 A x w h (by intro j;exact Fin.elim0 j)
    (fun hm=>fr (List.mem_append_right _ hm))
  have e:(Fin.cases (.var w) Fin.elim0:Fin 1→Term)=(fun _=>.var w):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [e] at a
  exact a

theorem rangeAdd (X A x w:Nat)(i:Term)(spec:D T Γ (rangeSpec X A x))(fr:w∉rangeAvoid X A x)
    (row:D T Γ ((graphRow X).compile (v2 i (.var w)))):D T Γ (.mem (.var w) A):=by
  apply (rangeRead X A x w spec fr).mpr
  apply existsCompileIntro (graphRow X) (fun _=>.var w) i
  have e:(Fin.cases i (fun _=>.var w):Fin 2→Term)=v2 i (.var w):=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rwa [e]

theorem rangeNonempty (X A x:Nat)(h:D T Γ (rawBad X))(spec:D T Γ (rangeSpec X A x)):
    D T Γ ((Relation.ex (rangeMember A)).compile Fin.elim0):=by
  have ht:D T Γ (rawTotal X):=mp ((under T Γ).and_left _ _) h
  have rest:=mp ((under T Γ).and_right _ _) h
  have rest':=mp ((under T Γ).and_right _ _) rest
  have legal:D T Γ (rawLegal X):=mp ((under T Γ).and_left _ _) rest'
  have d:=rawTotalRead X .zero ht (by decide) (by decide)
  apply existsCompileElimFresh (graphRowAt X) (fun _=>.zero) _ d (rangeAvoid X A x)
  intro w fresh _ _ _
  have eq:(Fin.cases (.var w) (fun _=>.zero):Fin 2→Term)=v2 (.var w) .zero:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eq]
  let Δ:=Γ++[(graphRowAt X).compile (v2 (.var w) .zero)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have row:D T Δ ((graphRow X).compile (v2 .zero (.var w))):=(rowAtRead X .zero (.var w)).mp (hyp (by simp [Δ]))
  have fw:rawFresh (.var w):=rawFreshVar w (fun hm=>fresh (List.mem_append_left _ hm))
  have val:=rawLegalRead X .zero (.var w) rawFreshZero fw (weaken legal ext) row
  have mem:=rangeAdd X A x w .zero (weaken spec ext) fresh row
  apply existsCompileIntro (rangeMember A) Fin.elim0 (.var w)
  have e:(Fin.cases (.var w) Fin.elim0:Fin 1→Term)=(fun _=>.var w):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e]
  exact rangeIntro A (.var w) mem val

theorem rangeNoMinimum (X A x:Nat)(h:D T Γ (rawBad X))(spec:D T Γ (rangeSpec X A x)):
    D T Γ ((rangeNoLeast A).compile Fin.elim0):=by
  have ht:D T Γ (rawTotal X):=mp ((under T Γ).and_left _ _) h
  have rest:=mp ((under T Γ).and_right _ _) h
  have rest':=mp ((under T Γ).and_right _ _) rest
  have legal:D T Γ (rawLegal X):=mp ((under T Γ).and_left _ _) rest'
  have desc:D T Γ (rawDesc X):=mp ((under T Γ).and_right _ _) rest'
  apply allCompileIntroFresh (.imp (rangeMember A) (.ex (rangeDescBody A))) Fin.elim0 (rangeAvoid X A x)
  intro w fresh _ _
  have e:(Fin.cases (.var w) Fin.elim0:Fin 1→Term)=(fun _=>.var w):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e]
  apply introImp
  let Δ:=Γ++[(rangeMember A).compile (fun _=>.var w)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have mem:=rangeMem A (.var w) (hyp (by simp [Δ]) : D T Δ ((rangeMember A).compile (fun _=>.var w)))
  have ex:=(rangeRead X A x w (weaken spec ext) fresh).mp mem
  let goal:=(Relation.ex (rangeDescBody A)).compile (fun _=>.var w)
  apply existsCompileElimFresh (graphRow X) (fun _=>.var w) goal ex rawAvoid
  intro i fi _ _ _
  have ei:(Fin.cases (.var i) (fun _=>.var w):Fin 2→Term)=v2 (.var i) (.var w):=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [ei]
  let Θ:=Δ++[(graphRow X).compile (v2 (.var i) (.var w))]
  have ext2:∀ f∈Δ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  have ext3:∀ f∈Γ,f∈Θ:=fun f hf=>ext2 f (ext f hf)
  have iok:rawFresh (.var i):=rawFreshVar i fi
  have wok:rawFresh (.var w):=rawFreshVar w (fun hm=>fresh (List.mem_append_left _ hm))
  have row:D T Θ ((graphRow X).compile (v2 (.var i) (.var w))):=hyp (by simp [Θ])
  have d:=rawTotalRead X (.succ (.var i)) (weaken ht ext3) (rawFresh0123 iok 1 (by decide)) (rawFresh0123 iok 3 (by decide))
  apply existsCompileElimFresh (graphRowAt X) (fun _=>.succ (.var i)) goal d (rangeAvoid X A x)
  intro v fv _ _ _
  have ev:(Fin.cases (.var v) (fun _=>.succ (.var i)):Fin 2→Term)=v2 (.var v) (.succ (.var i)):=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [ev]
  let Ψ:=Θ++[(graphRowAt X).compile (v2 (.var v) (.succ (.var i)))]
  have ext4:∀ f∈Θ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have ext5:∀ f∈Γ,f∈Ψ:=fun f hf=>ext4 f (ext3 f hf)
  have row':D T Ψ ((graphRow X).compile (v2 (.succ (.var i)) (.var v))):=(rowAtRead X (.succ (.var i)) (.var v)).mp (hyp (by simp [Ψ]))
  have vok:rawFresh (.var v):=rawFreshVar v (fun hm=>fv (List.mem_append_left _ hm))
  have val:=rawLegalRead X (.succ (.var i)) (.var v) (rawFreshSucc iok) vok (weaken legal ext5) row'
  have lex:=rawDescRead X (.var i) (.var w) (.var v) iok wok vok (weaken desc ext5) (weaken row ext4) row'
  have mv:=rangeAdd X A x v (.succ (.var i)) (weaken spec ext5) fv row'
  have rv:=rangeIntro A (.var v) mv val
  apply existsCompileIntro (rangeDescBody A) (fun _=>.var w) (.var v)
  have e2:(Fin.cases (.var v) (fun _=>.var w):Fin 2→Term)=v2 (.var v) (.var w):=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e2]
  exact (under T Ψ).and_intro ((projectRead (rangeMember A) (fun _=>0) (v2 (.var v) (.var w))).mpr rv) lex

theorem rangeBad (X A x:Nat)(h:D T Γ (rawBad X))(spec:D T Γ (rangeSpec X A x)):
    D T Γ ((badRange A).compile Fin.elim0):=
  (under T Γ).and_intro (rangeNonempty X A x h spec) (rangeNoMinimum X A x h spec)

#print axioms rangeBad
end L2Logic.OmegaExponent
