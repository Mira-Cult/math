import SourceProofTransport.Calculus.GentzenTypedEGeneratedRoute

namespace Aperture.Tier.GentzenTypedECompositional.Scoped.Mutual
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Native.Ask (Check)
open Growth (T U)
open Fork (A1 A2)

def body : E :=
  .bind (.ret 1) (.bind (.lam (.ret 2)) (.bind (.call 1 0)
    (.bind (.ret 5) (.bind (.lam (.ret 2)) (.bind (.call 1 0)
      (.bind (.call 0 3) (.call 0 7)))))))

def gen : E := .lam (.lam (.lam body))

def first (a : Ty) : Check 0 [a,U,U] (.ret 1) (.arr (A1 a) (A1 a)) :=
  .spec (g:=0) (j:=0) (m:=.ret 1) (a:=.arr T T) (A1 a) (by decide) trivial (.ret rfl)

def second (a : Ty) : Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,U,U]
    (.ret 5) (.arr (A2 a) (A2 a)) :=
  .spec (g:=0) (j:=0) (m:=.ret 5) (a:=.arr T T) (A2 a) (by decide) trivial (.ret rfl)

def typed : Check 0 [] gen (.arr U (.arr U U)) :=
  .lam (.lam (.gen trivial (.lam
    (.bind (first T)
      (.bind (a := A1 T) (.lam (.ret rfl))
        (.bind (a := A1 T) (.call (a := A1 T) rfl rfl)
          (.bind (second T)
            (.bind (a := A2 T) (.lam (.ret rfl))
              (.bind (a := A2 T) (.call (a := A2 T) rfl rfl)
                (.bind (a := A1 T) (.call (a := A1 T) rfl rfl)
                  (.call (a := T) rfl rfl)))))))))))

def oldEnv (u v : Data) (ρ : Env) : Env := extend u (extend v ρ)
def closure (u v : Data) (ρ : Env) : Data := .clos body (oldEnv u v ρ)
def input (u v x : Data) (ρ : Env) : Env := extend x (oldEnv u v ρ)

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q :=
  h.chain more Bill.bind

/-- Two authentic returned-function interfaces may quote different
work. The second adapter captures the first actual return. Neither is
required to return its argument or implement a particular recurrence.
All possible addressed leaves are covered by the same local promises. -/
theorem joint_scope {P : Candidate} {u v x : Data} {ρ : Env} {a b f g : Nat}
    (inputGood : P x) (min1 : 2 ≤ f) (min2 : 2 ≤ g)
    (left : BFn a (BFn f P P) (BFn f P P) u)
    (right : BFn b (BFn g (BFn f P P) (BFn f P P))
      (BFn g (BFn f P P) (BFn f P P)) v) :
    Budget (.invoke (closure u v ρ) x) (a+b+f+g+16) P := by
  let E0 := input u v x ρ
  let C := BFn f P P
  let H := BFn g C C
  have firstPort : Budget (.run (.ret 1) E0) 1 (BFn a C C) := Budget.leaf .ret left
  have firstAdapter (s : Data) :
      Budget (.run (.lam (.ret 2)) (extend s E0)) 1 C := by
    apply Budget.leaf .lam
    intro z hz
    have ret : Budget (.invoke (.clos (.ret 2) (extend s E0)) z) 2 P :=
      Budget.leaf (.beta .ret) inputGood
    exact ret.weaken min1
  have full1 := seq firstPort (fun s hs => seq (firstAdapter s) (fun k1 hk1 => by
    let E1 := extend k1 (extend s E0)
    have firstCall : Budget (.run (.call 1 0) E1) (a+1) C :=
      (hs k1 hk1).map (Bill.call (ρ:=E1) (i:=1) (j:=0)) (fun _ h => h)
    exact seq firstCall (fun o ho => by
      let E2 := extend o E1
      have secondPort : Budget (.run (.ret 5) E2) 1 (BFn b H H) :=
        Budget.leaf .ret right
      exact seq secondPort (fun t ht => by
        let E3 := extend t E2
        have secondAdapter : Budget (.run (.lam (.ret 2)) E3) 1 H := by
          apply Budget.leaf .lam
          intro z hz
          have ret : Budget (.invoke (.clos (.ret 2) E3) z) 2 C :=
            Budget.leaf (.beta .ret) ho
          exact ret.weaken min2
        exact seq secondAdapter (fun k2 hk2 => by
          let E4 := extend k2 E3
          have secondCall : Budget (.run (.call 1 0) E4) (b+1) H :=
            (ht k2 hk2).map (Bill.call (ρ:=E4) (i:=1) (j:=0)) (fun _ h => h)
          exact seq secondCall (fun v2 hv2 => by
            let E5 := extend v2 E4
            have paired : Budget (.run (.call 0 3) E5) (g+1) C :=
              (hv2 _ ho).map (Bill.call (ρ:=E5) (i:=0) (j:=3)) (fun _ h => h)
            exact seq paired (fun w hw => by
              let E6 := extend w E5
              exact (hw x inputGood).map (Bill.call (ρ:=E6) (i:=0) (j:=7)) (fun _ h => h))))))))
  have full := full1.map (Bill.beta (b:=body) (ρ:=oldEnv u v ρ) (x:=x)) (fun _ h => h)
  have count : 1 + (1 + (a + 1 + (1 + (1 + (b + 1 + (g + 1 + (f + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 + 1 =
      a+b+f+g+16 := by omega
  exact count ▸ full

/-- The finite source generation chooses which prior caller value
occupies each lexical seat. Clause names can alternate mutually, but
each fixed call still targets an authentically older birth from the
captured frame. No arithmetic relation on post-Spec types is used. -/
theorem source_fork_ranks {k l α β Γ Δ ρ σ parent i j i' j' a b a' b'}
    (left : Generated.CaptureRead (k:=k) (α:=α) (Γ:=Γ) ρ parent i j a b)
    (right : Generated.CaptureRead (k:=l) (α:=β) (Γ:=Δ) σ parent i' j' a' b') :
    left.callee.height < parent.height ∧ right.callee.height < parent.height ∧
      Budget (.run (.call i j) ρ) (k+1) (M k α b) ∧
      Budget (.run (.call i' j') σ) (l+1) (M l β b') :=
  ⟨(Generated.actually_delegated left).1,(Generated.actually_delegated right).1,
    (Generated.actually_delegated left).2.2,(Generated.actually_delegated right).2.2⟩

#print axioms joint_scope
#print axioms source_fork_ranks

end Aperture.Tier.GentzenTypedECompositional.Scoped.Mutual
