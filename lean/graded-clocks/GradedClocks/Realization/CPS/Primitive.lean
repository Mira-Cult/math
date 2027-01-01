import GradedClocks.Realization.CPS.Pairs
import ArithmeticCoding.Primitive
namespace Aperture.Pure.LazyCPS
open Aperture.Bridge
set_option autoImplicit false
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

abbrev Arg (n : Nat) := Fin n→Nat→S

def stepArgs {n : Nat} (xs : Arg (n+1)) (d : Nat) : Arg (n+2) :=
  Fin.cases (fun k=>v[k]) (Fin.cases (fun k=>v[k+1]) (fun i k=>xs i.succ (d+4+k)))

/-- Structural Church compilation of the original PR language.
Argument syntax carries its offset under fresh binders. Recursion is
homogeneous iteration at the continuation type used in loopTerm. -/
def prExpr {n : Nat} : PR n → Arg n → Nat → S
  | .zero, _, _ => numeral 0
  | .succ, xs, d => succTerm @s xs 0 d
  | .proj i, xs, d => xs i d
  | .comp f as, xs, d => prExpr f (fun i k=>prExpr (as i) xs k) d
  | .recN b s, xs, d =>
    (λs ((λs ((λs loopTerm) @s (λs λs prExpr s (stepArgs xs d) 0))) @s
      prExpr b (fun i k=>xs i.succ k) (d+1))) @s xs 0 d

def ArgRep {n : Nat} (g : Nat→Nat) (xs : Arg n) (d : Nat)
    (ρ : Nat→BValue) (ns : Fin n→Nat) : Prop :=
  ∀ k (η : Nat→BValue), (∀ i, η (k+i)=ρ i) →
    ∀ i q, ∃ v, BEval g (xs i (d+k)) η q v q ∧ BNum g (ns i) v

theorem ArgRep.weaken {n : Nat} {g : Nat→Nat} {xs : Arg n} {d k : Nat}
    {ρ η : Nat→BValue} {ns : Fin n→Nat}
    (h : ArgRep g xs d ρ ns) (e : ∀ i, η (k+i)=ρ i) :
    ArgRep g xs (d+k) η ns := by
  intro j θ hθ i q
  have hcombine : ∀ t, θ (k+j+t)=ρ t := by
    intro t
    rw [show k+j+t=j+(k+t) by omega,hθ,e]
  simpa only [Nat.add_assoc] using h (k+j) θ hcombine i q

theorem ArgRep.atBase {n : Nat} {g : Nat→Nat} {xs : Arg n} {d : Nat}
    {ρ : Nat→BValue} {ns : Fin n→Nat} (h : ArgRep g xs d ρ ns) (i : Fin n) (q : Nat) :
    ∃ v, BEval g (xs i d) ρ q v q ∧ BNum g (ns i) v := by
  simpa using h 0 ρ (by simp) i q

theorem ArgRep.extend {n : Nat} {g : Nat→Nat} {xs : Arg n} {d : Nat}
    {ρ : Nat→BValue} {ns : Fin n→Nat} (h : ArgRep g xs d ρ ns) (v : BValue) :
    ArgRep g xs (d+1) (bExtend v ρ) ns := h.weaken (by intro i; rw [show 1+i=i+1 by omega]; rfl)

theorem stepArgRep {n : Nat} {g : Nat→Nat} {xs : Arg (n+1)} {d : Nat}
    {ρ : Nat→BValue} {ns : Fin (n+1)→Nat} {a b idx acc : BValue} {i r : Nat}
    (h : ArgRep g xs d ρ ns) (hi : BNum g i idx) (hr : BNum g r acc) :
    ArgRep g (stepArgs xs d) 0
      (bExtend acc (bExtend idx (bExtend b (bExtend a ρ))))
      (cons r (cons i (fun j=>ns j.succ))) := by
  intro k η hη j q
  refine Fin.cases ?_ (fun j=> Fin.cases ?_ ?_ j) j
  · exact ⟨_,.var _ _ _,by simp only [cons, Fin.cases_zero, Nat.zero_add]; rw [← Nat.add_zero k, hη 0]; exact hr⟩
  · exact ⟨_,.var _ _ _,by simp only [cons, Fin.cases_succ, Fin.cases_zero, Nat.zero_add]; rw [hη 1]; exact hi⟩
  · intro j
    have he : ∀ t, η (4+k+t)=ρ t := by
      intro t
      rw [show 4+k+t=k+(4+t) by omega,hη]
      rw [show 4+t=t+1+1+1+1 by omega]; rfl
    simpa [stepArgs,cons,Nat.add_assoc] using h (4+k) η he j.succ q

theorem prLoopElabEval {g : Nat→Nat} {n z s : S} {ρ : Nat→BValue} {q r u w j k : Nat}
    {a f nv : BValue} {P : BValue→Prop}
    (hn : BEval g n ρ q nv r) (hz : BEval g z (bExtend nv ρ) r a u) (hs : BEval g s (bExtend a (bExtend nv ρ)) u f w)
    (hnum : BNum g k nv) (hi : BIndexed g f 0 k a w P j) :
    ∃ v, BEval g ((λs ((λs ((λs loopTerm) @s s)) @s z)) @s n) ρ q v j ∧ P v := by
  obtain ⟨v,hv,hP⟩ := loopTermEval (ρ:=bExtend f (bExtend a (bExtend nv ρ))) hnum hi
  exact ⟨v,.app (.lam _ _ _) hn (.beta (.app (.lam _ _ _) hz (.beta (.app (.lam _ _ _) hs (.beta hv))))),hP⟩

theorem prExprRep {n : Nat} (p : PR n) :
    ∀ (g : Nat→Nat) (xs : Arg n) (d : Nat) (ρ : Nat→BValue) (ns : Fin n→Nat),
      ArgRep g xs d ρ ns → ∀ q, ∃ v, BEval g (prExpr p xs d) ρ q v q ∧ BNum g (p.eval ns) v := by
  induction p with
  | zero =>
    intro g xs d ρ ns h q
    exact ⟨_,.gen _ _ _,numeralRep _ _ _⟩
  | succ =>
    intro g xs d ρ ns h q
    obtain ⟨v,hv,hr⟩ := h.atBase 0 q
    exact succEval hv hr
  | proj i =>
    intro g xs d ρ ns h q
    exact h.atBase i q
  | comp f as ihf iha =>
    intro g xs d ρ ns h q
    apply ihf g _ d ρ _ _ q
    intro k η hη i q
    simpa only [Nat.add_assoc] using iha i g xs (d+k) η ns (h.weaken hη) q
  | @recN n b s ihb ihs =>
    intro g xs d ρ ns h q
    obtain ⟨nv,hn,hnr⟩:=h.atBase 0 q
    let rest : Fin n→Nat := fun i=>ns i.succ
    have hrest : ArgRep g (fun i k=>xs i.succ k) (d+1) (bExtend nv ρ) rest := by
      intro k η hη i q
      exact (h.extend nv) k η hη i.succ q
    obtain ⟨bv,hb,hbr⟩:=ihb g _ _ _ _ hrest q
    let f := BValue.clos (λs prExpr s (stepArgs xs d) 0) (bExtend bv (bExtend nv ρ))
    let run : Nat→Nat := Nat.rec (b.eval rest) (fun i r=>s.eval (cons r (cons i rest)))
    have iteration : ∀ k i a, BNum g (run i) a →
        BIndexed g f i k a q (BNum g (run (i+k))) q := by
      intro k
      induction k with
      | zero => intro i a ha; exact ⟨by simpa using ha,rfl⟩
      | succ k ih =>
        intro i a ha idx hi
        obtain ⟨v,hv,hr⟩:=ihs g (stepArgs xs d) 0 _ _
          (stepArgRep (a:=nv) (b:=bv) h hi ha) q
        refine ⟨_,v,q,q,.beta (.lam _ _ _),.beta hv,?_⟩
        have hh : BNum g (run (i+1)) v := hr
        simpa only [show i+1+k=i+(k+1) by omega] using ih (i+1) v hh
    have hiter : BIndexed g f 0 (ns 0) bv q (BNum g ((PR.recN b s).eval ns)) q := by
      simpa only [Nat.zero_add,PR.eval] using iteration (ns 0) 0 bv hbr
    exact prLoopElabEval hn hb (.lam _ _ _) hnr hiter

#print axioms prExprRep
end Aperture.Pure.LazyCPS
