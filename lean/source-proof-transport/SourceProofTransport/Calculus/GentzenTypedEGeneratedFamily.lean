import SourceProofTransport.Calculus.GentzenTypedEMutualGen

namespace Aperture.Tier.GentzenTypedECompositional.Scoped.GeneratedFamily
open Aperture.Pure.Oracle (E Data Dialogue Eval Has)
open Aperture.Pure (extend)
open Native.Ask (Check)
open Growth (T U)
open Fork (A1 A2)
open Generated (Born Capture)
open Mutual (gen closure)

private def firstAt (Γ : List Ty) (a : Ty) :
    Check 0 (a::U::U::Γ) (.ret 1) (.arr (A1 a) (A1 a)) :=
  .spec (g:=0) (j:=0) (m:=.ret 1) (a:=.arr T T) (A1 a) (by decide) trivial (.ret rfl)

private def secondAt (Γ : List Ty) (a : Ty) :
    Check 0 (A1 a::A1 a::(.arr (A1 a) (A1 a))::a::U::U::Γ)
      (.ret 5) (.arr (A2 a) (A2 a)) :=
  .spec (g:=0) (j:=0) (m:=.ret 5) (a:=.arr T T) (A2 a) (by decide) trivial (.ret rfl)

def openGen (Γ : List Ty) : Check 0 Γ gen (.arr U (.arr U U)) :=
  .lam (.lam (.gen trivial (.lam
    (.bind (firstAt _ T)
      (.bind (a := A1 T) (.lam (.ret rfl))
        (.bind (a := A1 T) (.call (a := A1 T) rfl rfl)
          (.bind (secondAt _ T)
            (.bind (a := A2 T) (.lam (.ret rfl))
              (.bind (a := A2 T) (.call (a := A2 T) rfl rfl)
                (.bind (a := A1 T) (.call (a := A1 T) rfl rfl)
                  (.call (a := T) rfl rfl)))))))))))

inductive Plan where
  | id
  | joint (first second : Plan)
  | share (once : Plan)

def both : E := .bind gen (.bind (.call 0 1) (.call 0 3))
def one : E := .bind gen (.bind (.call 0 1) (.call 0 2))

def Plan.source : Plan → E
  | .id => .lam (.ret 0)
  | .joint left right => .bind left.source (.bind right.source both)
  | .share prior => .bind prior.source one

def Plan.typed (p : Plan) (Γ : List Ty) : Check 0 Γ p.source U :=
  match p with
  | .id => .gen trivial (.lam (.ret rfl))
  | .joint l r => .bind (l.typed Γ) (.bind (r.typed (U::Γ))
      (.bind (openGen _) (.bind (.call (a:=U) rfl rfl) (.call (a:=U) rfl rfl))))
  | .share t => .bind (t.typed Γ)
      (.bind (openGen _) (.bind (.call (a:=U) rfl rfl) (.call (a:=U) rfl rfl)))

/-- The formed parent records the two true no-thinning saved slots.
Two equal children in the share clause are the same came-from value
and ancestry, not two independently rebuilt offers. -/
def Plan.build : Plan → Env → Born
  | .id,ρ => .make (.clos (.ret 0) ρ) .empty
  | .joint left right,ρ =>
    let l := left.build ρ
    let r := right.build (extend l.value ρ)
    .make (closure l.value r.value (extend r.value (extend l.value ρ)))
      (.cons l (.cons r .empty))
  | .share p,ρ =>
    let old := p.build ρ
    .make (closure old.value old.value (extend old.value ρ))
      (.cons old (.cons old .empty))

def Plan.quote : Plan → Nat
  | .id => 2
  | .joint l r => l.quote+r.quote+20
  | .share p => p.quote+p.quote+20

private theorem bindLeaf {ρ : Env} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k:=fun _ => d) e ?_
  intro y hy
  cases hy
  exact k

private theorem makeBoth (l r : Data) (ρ : Env) :
    Eval (.run both (extend r (extend l ρ)))
      (.leaf (closure l r (extend r (extend l ρ)))) := by
  unfold both gen
  apply bindLeaf (v:=.clos (.lam (.lam Mutual.body)) (extend r (extend l ρ))) .lam
  apply bindLeaf (v:=.clos (.lam Mutual.body) (extend r (extend r (extend l ρ))))
    (.call (.beta .lam))
  exact .call (.beta .lam)

private theorem makeOne (l : Data) (ρ : Env) :
    Eval (.run one (extend l ρ)) (.leaf (closure l l (extend l ρ))) := by
  unfold one gen
  apply bindLeaf (v:=.clos (.lam (.lam Mutual.body)) (extend l ρ)) .lam
  apply bindLeaf (v:=.clos (.lam Mutual.body) (extend l (extend l ρ)))
    (.call (.beta .lam))
  exact .call (.beta .lam)

theorem Plan.formation (p : Plan) (ρ : Env) :
    Eval (.run p.source ρ) (.leaf (p.build ρ).value) := by
  induction p generalizing ρ with
  | id => exact .lam
  | joint l r ml mr => exact bindLeaf (ml ρ) (bindLeaf (mr _) (makeBoth _ _ ρ))
  | share p ih => exact bindLeaf (ih ρ) (makeOne _ ρ)

def Uniform (n : Nat) (v : Data) := ∀ P : Candidate, BFn n P P v

theorem compose_uniform {m n u v ρ} (p : Uniform m u) (q : Uniform n v) :
    Uniform (m+n+20) (closure u v ρ) := by
  intro P x hx
  have joined := Mutual.joint_scope (u:=u) (v:=v) (ρ:=ρ) (a:=m) (b:=n) (f:=2) (g:=2)
    hx (by decide) (by decide) (p _) (q _)
  have cost : m+n+2+2+16 = m+n+20 := by omega
  exact cost ▸ joined

theorem Plan.quantitative (p : Plan) (ρ : Env) :
    Uniform p.quote (p.build ρ).value := by
  induction p generalizing ρ with
  | id =>
    intro P x hx
    exact Budget.leaf (.beta .ret) hx
  | joint l r ml mr => exact compose_uniform (ml ρ) (mr _)
  | share t ih => exact compose_uniform (ih ρ) (ih ρ)

theorem Plan.same_older (p : Plan) (ρ : Env) :
    Capture.Pick ((Plan.share p).build ρ).captures 0 (p.build ρ) ∧
    Capture.Pick ((Plan.share p).build ρ).captures 1 (p.build ρ) ∧
    (p.build ρ).height < ((Plan.share p).build ρ).height :=
  ⟨.here,.there .here,Generated.older_of_lexical_slot (i:=0) .here⟩

/-- Two mutually referring procedures at each generation, each built
only from the preceding generation's providers. The static mutual
names pose no problem; the expanded source-capture edges are older. -/
def mutualPlans : Nat → Plan × Plan
  | 0 => (.id,.id)
  | n+1 =>
    let (a,b) := mutualPlans n
    (.joint a b,.joint b a)

theorem mixed_family (n : Nat) (ρ : Env) :
    ∀ p ∈ [(mutualPlans n).1,(mutualPlans n).2],
      Eval (.run p.source ρ) (.leaf (p.build ρ).value) ∧ Uniform p.quote (p.build ρ).value :=
  fun p _ => ⟨p.formation ρ,p.quantitative ρ⟩

#print axioms Plan.formation
#print axioms Plan.quantitative
#print axioms Plan.same_older
#print axioms mixed_family
end Aperture.Tier.GentzenTypedECompositional.Scoped.GeneratedFamily
