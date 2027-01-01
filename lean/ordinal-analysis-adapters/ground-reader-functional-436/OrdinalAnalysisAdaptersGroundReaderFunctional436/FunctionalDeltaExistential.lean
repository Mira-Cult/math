import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalBinderAppend
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2

abbrev deltaGoal (x X : Nat) (p : Form) := Form.ex1 X (deltaBody x X p)
abbrev deltaExC (x X : Nat) (p : Form) := (shape (deltaGoal x X p)).counter

def DeltaRows.rename {Γ Δ p q x X} (d : DeltaRows Γ p q x X) (r : Ren Γ Δ) : DeltaRows Δ p q x X :=
  ⟨d.set.rename r,d.out.rename r.under,d.backward.rename r.under,d.forward.rename r.under⟩

theorem DeltaRows.allOutRename {Γ Δ p q x X} (d : DeltaRows Γ p q x X) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (d.rename r).allOut.den f δ=d.allOut.den f ρ := by
  apply Values.call_ext [.nat] (shape (Form.iff (memberAt x X) p)).witness
  intro z
  cases z with
  | cons n tail=>
    cases tail
    unfold DeltaRows.allOut DeltaRows.rename
    erw [Pack.abstract_den,Pack.abstract_den]
    exact Pack.rename_den r.under d.out f (extendD ρ n) (extendD δ n)
      (by intro A i; cases i with | here=>rfl | there i=>exact h i)

def deltaExOut {Γ p q x X} (d : DeltaRows Γ p q x X) : Pack Γ (shape (deltaGoal x X p)).witness :=
  let C:=deltaExC x X p
  Pack.abstract C Γ ((Pack.cons d.set d.allOut).rename (liftRen C Γ))

def deltaDemand {Γ p q x X} (d : DeltaRows Γ p q x X) (c : Pack Γ (deltaExC x X p)) :
    Pack Γ (shape (deltaBody x X p)).counter :=
  let B:=shape (deltaBody x X p)
  let z:=Pack.call [FTy] (negShape B).witness c (Pack.one d.set)
  Pack.call B.witness B.counter z d.allOut

def deltaExRequestAt {Γ p q x X} (d : DeltaRows Γ p q x X) (c : Pack Γ (deltaExC x X p)) :
    Pack Γ (contextCounter [deltaFor x p q,deltaFor x q p]) :=
  let y:=deltaDemand d c
  (d.forwardAt (headPack y) (tailPack y)).append ((d.backAt (headPack y)).append .nil)

def deltaExRequest {Γ p q x X} (d : DeltaRows Γ p q x X) :
    Pack Γ ((contextCounter [deltaFor x p q,deltaFor x q p]).map (arrows (deltaExC x X p))) :=
  let C:=deltaExC x X p
  let r : Ren Γ (bindCtx C Γ):=liftRen C Γ
  Pack.abstract C Γ (deltaExRequestAt (d.rename r) (Pack.args C Γ))

theorem deltaExOutExact {Γ p q x X} (d : DeltaRows Γ p q x X) (f : Nat→Nat) (ρ : DEnv Γ)
    (c : Values (deltaExC x X p)) :
    Values.call (deltaExC x X p) (FTy::(shape (deltaBody x X p)).witness) ((deltaExOut d).den f ρ) c=
      .cons (d.set.den f ρ) (d.allOut.den f ρ) := by
  unfold deltaExOut
  erw [Pack.abstract_den,Pack.rename_den _ _ f ρ (bindEnv (deltaExC x X p) ρ c)
    (fun {_} i=>liftRen_den (deltaExC x X p) Γ ρ c i)]
  rfl

theorem deltaDemandRename {Γ Δ p q x X} (d : DeltaRows Γ p q x X) (r : Ren Γ Δ)
    (c : Pack Δ (deltaExC x X p)) (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaDemand (d.rename r) c).den f δ =
      Values.call (shape (deltaBody x X p)).witness (shape (deltaBody x X p)).counter
        (Values.call [FTy] (negShape (shape (deltaBody x X p))).witness (c.den f δ) (.cons (d.set.den f ρ) .nil))
        (d.allOut.den f ρ) := by
  unfold deltaDemand
  erw [Pack.den_call,Pack.den_call,DeltaRows.allOutRename d r f ρ δ h]
  change Values.call _ _ (Values.call [FTy] _ (c.den f δ) (.cons (A:=FTy) ((d.rename r).set.den f δ) .nil)) (d.allOut.den f ρ)=_
  change Values.call _ _ (Values.call [FTy] _ (c.den f δ) (.cons (A:=FTy) ((d.set.rename r).den f δ) .nil)) (d.allOut.den f ρ)=_
  rw [Term.rename_den r d.set f ρ δ h]
  rfl

theorem deltaExRequestExact {Γ p q x X} (d : DeltaRows Γ p q x X) (f : Nat→Nat) (ρ : DEnv Γ)
    (c : Values (deltaExC x X p)) :
    Values.call (deltaExC x X p) (contextCounter [deltaFor x p q,deltaFor x q p])
      ((deltaExRequest d).den f ρ) c=
      let B:=shape (deltaBody x X p)
      let y:=Values.call B.witness B.counter
        (Values.call [FTy] (negShape B).witness c (.cons (d.set.den f ρ) .nil)) (d.allOut.den f ρ)
      let n:=headVal y
      let z:=tailVal y
      let fw:=Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
        (d.forward.den f (extendD ρ n)) z
      (Values.cons (A:=.nat) n fw).append ((Values.cons (A:=.nat) n (d.backward.den f (extendD ρ n))).append .nil) := by
  let C:=deltaExC x X p
  let r : Ren Γ (bindCtx C Γ):=liftRen C Γ
  let δ : DEnv (bindCtx C Γ):=bindEnv C ρ c
  let dr:=d.rename r
  let y:=deltaDemand dr (Pack.args C Γ)
  let nt:=headPack y
  let ct:=tailPack y
  have h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun i=>liftRen_den C Γ ρ c i
  have eq:=deltaDemandRename d r (Pack.args C Γ) f ρ δ h
  have cc : (Pack.args C Γ).den f δ=c:=Pack.args_den C Γ f ρ c
  erw [cc] at eq
  unfold deltaExRequest
  erw [Pack.abstract_den]
  change (deltaExRequestAt dr (Pack.args C Γ)).den f δ=_
  unfold deltaExRequestAt
  change ((dr.forwardAt nt ct).append ((dr.backAt nt).append Pack.nil)).den f δ=_
  erw [Pack.den_append,Pack.den_append,DeltaRows.forwardAtExact,DeltaRows.backAtExact]
  have ne: nt.den f δ=headVal (y.den f δ):=headPackExact y f δ
  have ce: ct.den f δ=tailVal (y.den f δ):=tailPackExact y f δ
  have ar : ∀ {A} (i : Var (.nat::Γ) A),(extendD (A:=.nat) δ (nt.den f δ)) (r.under i)=
      (extendD (A:=.nat) ρ (nt.den f δ)) i := by
    intro A i
    cases i with | here=>rfl | there i=>exact h i
  change (Values.cons (A:=.nat) (nt.den f δ)
    (Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
      ((d.forward.rename r.under).den f (extendD δ (nt.den f δ))) (ct.den f δ))).append
    ((Values.cons (A:=.nat) (nt.den f δ) ((d.backward.rename r.under).den f (extendD δ (nt.den f δ)))).append .nil)=_
  rw [Pack.rename_den r.under d.forward f (extendD ρ (nt.den f δ)) (extendD δ (nt.den f δ)) ar,
    Pack.rename_den r.under d.backward f (extendD ρ (nt.den f δ)) (extendD δ (nt.den f δ)) ar,
    ne,ce]
  change _=_
  unfold y dr at *
  erw [eq]

theorem deltaEx_valid {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q)
    (fp : X∉p.freeSetVars) (fq : X∉q.freeSetVars)
    (u : Pack Γ (shape (deltaFor x p q)).witness) (v : Pack Γ (shape (deltaFor x q p)).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (c : Values (deltaExC x X p))
    (premises : contextHolds (e.den f ρ) [deltaFor x p q,deltaFor x q p]
      ((u.den f ρ).append ((v.den f ρ).append .nil))
      (Values.call (deltaExC x X p) (contextCounter [deltaFor x p q,deltaFor x q p])
        ((deltaExRequest (deltaRows e x X hp hq u v)).den f ρ) c)) :
    holds (e.den f ρ) (deltaGoal x X p) ((deltaExOut (deltaRows e x X hp hq u v)).den f ρ) c := by
  let d:=deltaRows e x X hp hq u v
  let B:=shape (deltaBody x X p)
  let y:=Values.call B.witness B.counter
    (Values.call [FTy] (negShape B).witness c (.cons (d.set.den f ρ) .nil)) (d.allOut.den f ρ)
  let n:=headVal y
  let z:=tailVal y
  let fw:=Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
    (d.forward.den f (extendD ρ n)) z
  have eq : y=Values.cons (A:=.nat) n z:=by
    unfold n z
    generalize y=yy
    cases yy
    rfl
  erw [deltaExRequestExact] at premises
  change contextHolds (e.den f ρ) [deltaFor x p q,deltaFor x q p]
    ((u.den f ρ).append ((v.den f ρ).append .nil))
    ((Values.cons (A:=.nat) n fw).append ((Values.cons (A:=.nat) n (d.backward.den f (extendD ρ n))).append .nil)) at premises
  simp only [contextHolds] at premises
  erw [Values.split_append,Values.split_append] at premises
  have fwd := premises.1
  have rest := premises.2
  change contextHolds (e.den f ρ) [deltaFor x q p] ((v.den f ρ).append .nil)
    ((Values.cons (A:=.nat) n (d.backward.den f (extendD ρ n))).append .nil) at rest
  simp only [contextHolds] at rest
  erw [Values.split_append,Values.split_append] at rest
  have back := rest.1
  have t:=deltaRows_valid e x X hp hq fp fq u v f ρ n z back fwd
  change ¬holds (e.den f ρ) (.all1 X (.neg (deltaBody x X p))) c
    (Values.call (deltaExC x X p) (FTy::B.witness) ((deltaExOut d).den f ρ) c)
  rw [deltaExOutExact]
  change ¬¬holds ((e.den f ρ).withSet X (d.set.den f ρ)) (deltaBody x X p) (d.allOut.den f ρ) y
  erw [eq]
  exact fun bad=>bad t

#print axioms deltaEx_valid
end Ground.Elementary.Functional
