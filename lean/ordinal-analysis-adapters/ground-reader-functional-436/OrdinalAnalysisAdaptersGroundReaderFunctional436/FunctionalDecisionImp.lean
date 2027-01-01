import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDecision
/-! Counterexample-guided decidability for implication: on a false
implication supply the good antecedent witness and refute the
consequent at the candidate transformer output. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def decisionF {Γ p q} (_a : Decision Γ p) (b : Decision Γ q) :
    Pack Γ ((shape q).witness.map (arrows (shape p).witness)) :=
  let W:=(shape p).witness
  Pack.abstract W Γ (b.witness.rename (liftRen W Γ))

def decisionG {Γ p q} (a : Decision Γ p) (_b : Decision Γ q) :
    Pack Γ ((shape p).counter.map (arrows ((shape p).witness++(shape q).counter))) :=
  let W:=(shape p).witness
  let C:=(shape q).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  Pack.abstract (W++C) Γ (Pack.call W (shape p).counter (a.reject.rename r)
    (Pack.split W (Pack.args (W++C) Γ)).1)

def impReject {Γ p q} (a : Decision Γ p) (b : Decision Γ q) :
    Pack Γ ((shape (.imp p q)).counter.map (arrows (shape (.imp p q)).witness)) :=
  let W:=(shape (.imp p q)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let aw:=a.witness.rename r
  let qw:=impOut (Pack.args W Γ) aw
  Pack.abstract W Γ (aw.append (Pack.call (shape q).witness (shape q).counter (b.reject.rename r) qw))

def Decision.imp {Γ p q} (a : Decision Γ p) (b : Decision Γ q) : Decision Γ (.imp p q) :=
  ⟨bin impTest a.test b.test,(decisionF a b).append (decisionG a b),impReject a b⟩

theorem decisionFExact {Γ p q} (a : Decision Γ p) (b : Decision Γ q) (f : Nat→Nat) (ρ : DEnv Γ)
    (w : Values (shape p).witness) :
    Values.call (shape p).witness (shape q).witness ((decisionF a b).den f ρ) w=b.witness.den f ρ := by
  unfold decisionF
  rw [Pack.abstract_den,Pack.rename_den (liftRen (shape p).witness Γ) b.witness f ρ
    (bindEnv _ ρ w) (fun {_} i=>liftRen_den _ Γ ρ w i)]

theorem decisionGExact {Γ p q} (a : Decision Γ p) (b : Decision Γ q) (f : Nat→Nat) (ρ : DEnv Γ)
    (w : Values (shape p).witness) (c : Values (shape q).counter) :
    Values.call ((shape p).witness++(shape q).counter) (shape p).counter
      ((decisionG a b).den f ρ) (w.append c)=a.refute w f ρ := by
  let W:=(shape p).witness
  let C:=(shape q).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let δ : DEnv (bindCtx (W++C) Γ):=bindEnv (W++C) ρ (w.append c)
  let args:=Pack.args (W++C) Γ
  have sp:=Pack.den_split W f δ args
  rw [Pack.args_den,Values.split_append] at sp
  have eq : (Pack.split W args).1.den f δ=w:=congrArg Prod.fst sp
  change Values.call (W++C) (shape p).counter
    ((Pack.abstract (W++C) Γ (Pack.call W (shape p).counter (a.reject.rename r)
      (Pack.split W args).1)).den f ρ) (w.append c)=_
  rw [Pack.abstract_den]
  change (Pack.call W (shape p).counter (a.reject.rename r) (Pack.split W args).1).den f δ=_
  rw [Pack.den_call,eq,Pack.rename_den r a.reject f ρ δ (fun {_} i=>liftRen_den (W++C) Γ ρ (w.append c) i)]
  rfl

theorem rejectImpExact {Γ p q} (a : Decision Γ p) (b : Decision Γ q) (f : Nat→Nat) (ρ : DEnv Γ)
    (v : Values (shape (.imp p q)).witness) :
    (a.imp b).refute v f ρ =
      (a.witness.den f ρ).append (b.refute (impOutV v (a.witness.den f ρ)) f ρ) := by
  let W:=(shape (.imp p q)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ v
  let aw:=a.witness.rename r
  let qw:=impOut (Pack.args W Γ) aw
  change Values.call W ((shape p).witness++(shape q).counter)
    ((Pack.abstract W Γ (aw.append (Pack.call (shape q).witness (shape q).counter (b.reject.rename r) qw))).den f ρ) v=_
  have h:=Pack.abstract_den W Γ (aw.append (Pack.call (shape q).witness (shape q).counter (b.reject.rename r) qw)) f ρ v
  rw [h]
  change (aw.append (Pack.call (shape q).witness (shape q).counter (b.reject.rename r) qw)).den f δ=_
  rw [Pack.den_append,Pack.den_call]
  unfold aw qw
  rw [impOutExact,Pack.args_den,Pack.rename_den r a.witness f ρ δ (fun {_} i=>liftRen_den W Γ ρ v i)]
  rw [Pack.rename_den r b.reject f ρ δ (fun {_} i=>liftRen_den W Γ ρ v i)]
  rfl

theorem witnessImpExact {Γ p q} (a : Decision Γ p) (b : Decision Γ q) (e : Env Γ)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (shape p).witness) (c : Values (shape q).counter) :
    holds (e.den f ρ) (.imp p q) ((a.imp b).witness.den f ρ) (w.append c) ↔
      (holds (e.den f ρ) p w (a.refute w f ρ)→holds (e.den f ρ) q (b.witness.den f ρ) c) := by
  change holds (e.den f ρ) (.imp p q) (((decisionF a b).append (decisionG a b)).den f ρ) (w.append c)↔_
  have eq:=Pack.den_append f ρ (decisionF a b) (decisionG a b)
  have t:=holdsImp (e.den f ρ) (((decisionF a b).den f ρ).append ((decisionG a b).den f ρ)) w c
  apply Iff.trans (Iff.of_eq (congrArg (fun v : Values (shape (.imp p q)).witness=>
    holds (e.den f ρ) (.imp p q) v (w.append c)) eq))
  apply t.trans
  unfold impOutV impChallengeV
  rw [Values.split_append,decisionFExact,decisionGExact]

theorem Decision.imp_valid {Γ p q} (a : Decision Γ p) (b : Decision Γ q) (e : Env Γ)
    (ha : a.Valid e) (hb : b.Valid e) : (a.imp b).Valid e := by
  constructor
  · intro f ρ
    change (bin impTest a.test b.test).den f ρ=0 ↔ (truth (e.den f ρ) p→truth (e.den f ρ) q)
    rw [bin_den,impTestExact,ha.exact,hb.exact]
  · intro f ρ c t
    change (bin impTest a.test b.test).den f ρ=0 at t
    rw [bin_den,impTestExact] at t
    let x:=(Values.split (shape p).witness c).1
    let y:=(Values.split (shape p).witness c).2
    have eq : x.append y=c:= Values.append_split _ c
    apply Eq.mp (congrArg (fun z : Values (shape (.imp p q)).counter=>
      holds (e.den f ρ) (.imp p q) ((a.imp b).witness.den f ρ) z) eq)
    apply (witnessImpExact a b e f ρ x y).mpr
    intro h
    by_cases z:a.test.den f ρ=0
    · exact hb.good f ρ y (t z)
    · exact False.elim ((ha.bad f ρ x z) h)
  · intro f ρ w t h
    change (bin impTest a.test b.test).den f ρ≠0 at t
    rw [bin_den,ne_eq,impTestExact] at t
    have pa : a.test.den f ρ=0 := Classical.byContradiction (fun k=>t (fun h=>False.elim (k h)))
    have qb : b.test.den f ρ≠0 := fun k=>t (fun _=>k)
    rw [rejectImpExact] at h
    have k:=(holdsImp (e.den f ρ) w (a.witness.den f ρ)
      (b.refute (impOutV w (a.witness.den f ρ)) f ρ)).mp h
    exact hb.bad f ρ _ qb (k (ha.good f ρ _ pa))

#print axioms Decision.imp
#print axioms Decision.imp_valid
end Ground.Elementary.Functional
