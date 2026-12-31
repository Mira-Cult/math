import ArithmeticCodingMathlib.ExplicitUniversalMachine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Aperture.ComputabilityBridge.RecursiveReceipt
open Nat.Partrec.Code Denumerable

/-- A depth-bounded interpreter. Unlike Mathlib's diagonal bounded
numeric evaluator, a large input does not exhaust the depth budget.
All recursive descent consumes one unit; failed subcomputations stop
rather than skipping a minimization candidate. -/
def fastFuel : Nat → Machine → Nat → Option Nat
  | 0, _, _ => none
  | _k+1, .zero, _ => some 0
  | _k+1, .succ, n => some (n+1)
  | _k+1, .left, n => some n.unpair.1
  | _k+1, .right, n => some n.unpair.2
  | k+1, .pair f g, n => do
    let a ← fastFuel k f n
    let b ← fastFuel k g n
    return Nat.pair a b
  | k+1, .comp f g, n => do
    let a ← fastFuel k g n
    fastFuel k f a
  | k+1, .prec f g, n =>
    match n.unpair.2 with
    | 0 => fastFuel k f n.unpair.1
    | m+1 => do
      let a ← fastFuel k (.prec f g) (Nat.pair n.unpair.1 m)
      fastFuel k g (Nat.pair n.unpair.1 (Nat.pair m a))
  | k+1, .rfind' f, n => do
    let a ← fastFuel k f n
    if a=0 then some n.unpair.2
    else fastFuel k (.rfind' f) (Nat.pair n.unpair.1 (n.unpair.2+1))

theorem fastFuelSound {k : Nat} {c : Machine} {n x : Nat}
    (h : fastFuel k c n=some x) : x∈c.eval n := by
  induction k generalizing c n x with
  | zero => simp [fastFuel] at h
  | succ k ih =>
    cases c with
    | zero => simpa [fastFuel,eval,pure,PFun.pure] using h.symm
    | succ => simpa [fastFuel,eval] using h.symm
    | left => simpa [fastFuel,eval] using h.symm
    | right => simpa [fastFuel,eval] using h.symm
    | pair f g =>
      simp only [fastFuel,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨a,ha,b,hb,e⟩:=h
      have ee : Nat.pair a b=x:=Option.some.inj e
      subst x
      change Nat.pair a b∈((f.eval n).map Nat.pair).bind (fun p=>(g.eval n).map p)
      exact Part.mem_bind (Part.mem_map _ (ih ha)) (Part.mem_map _ (ih hb))
    | comp f g =>
      simp only [fastFuel,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨a,ha,hb⟩:=h
      exact Part.mem_bind (ih ha) (ih hb)
    | prec f g =>
      obtain ⟨a,m,e⟩ : ∃ a m,n=Nat.pair a m :=
        ⟨n.unpair.1,n.unpair.2,(Nat.pair_unpair _).symm⟩
      subst n
      cases m with
      | zero =>
        rw [eval_prec_zero]
        apply ih
        simpa [fastFuel,Nat.unpair_pair] using h
      | succ m =>
        simp only [fastFuel,Nat.unpair_pair,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨u,hu,hv⟩:=h
        rw [eval_prec_succ]
        exact Part.mem_bind (ih hu) (ih hv)
    | rfind' f =>
      obtain ⟨a,m,e⟩ : ∃ a m,n=Nat.pair a m :=
        ⟨n.unpair.1,n.unpair.2,(Nat.pair_unpair _).symm⟩
      subst n
      simp only [fastFuel,Nat.unpair_pair,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨u,hu,hv⟩:=h
      by_cases e : u=0
      · subst u
        simp at hv
        subst x
        exact evalFindStop (ih hu)
      · simp only [e,ite_false] at hv
        exact evalFindContinue (ih hu) e (ih hv)

theorem fastFuelMono {k l : Nat} (hkl:k≤l) {c : Machine} {n x : Nat}
    (h : fastFuel k c n=some x) : fastFuel l c n=some x := by
  induction k generalizing l c n x with
  | zero=>simp [fastFuel] at h
  | succ k ih =>
    cases l with
    | zero=>omega
    | succ l =>
      have hk:k≤l:=by omega
      cases c <;> simp only [fastFuel] at h ⊢
      case zero => exact h
      case succ => exact h
      case left => exact h
      case right => exact h
      case pair f g =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a,ha,b,hb,e⟩:=h
        exact ⟨a,ih hk ha,b,ih hk hb,e⟩
      case comp f g =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a,ha,hb⟩:=h
        exact ⟨a,ih hk ha,ih hk hb⟩
      case prec f g =>
        cases e : n.unpair.2 with
        | zero => exact ih hk (by simpa only [e] using h)
        | succ m =>
          simp only [e,Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
          obtain ⟨a,ha,hb⟩:=h
          exact ⟨a,ih hk ha,ih hk hb⟩
      case rfind' f =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a,ha,hb⟩:=h
        refine ⟨a,ih hk ha,?_⟩
        by_cases e:a=0
        · simpa only [e,ite_true] using hb
        · simp only [e,ite_false] at hb ⊢
          exact ih hk hb

theorem evalnHasFast {k : Nat} {c : Machine} {n x : Nat}
    (h : x∈evaln k c n) : ∃ l,fastFuel l c n=some x := by
  induction k generalizing c n x with
  | zero=>simp [evaln] at h
  | succ k ih =>
    induction c generalizing n x with
    | zero=>have e : x=0 := by
              simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',exists_const] at h
              exact Option.some.inj h.2.symm
            exact ⟨1,by simp [fastFuel,e]⟩
    | succ=>have e : x=n+1 := by
              simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',exists_const] at h
              exact Option.some.inj h.2.symm
            exact ⟨1,by simp [fastFuel,e]⟩
    | left=>have e : x=n.unpair.1 := by
              simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',exists_const] at h
              exact Option.some.inj h.2.symm
            exact ⟨1,by simp [fastFuel,e]⟩
    | right=>have e : x=n.unpair.2 := by
              simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',exists_const] at h
              exact Option.some.inj h.2.symm
             exact ⟨1,by simp [fastFuel,e]⟩
    | pair f g iff ig =>
      simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.guard_eq_some',exists_const,Seq.seq,Option.map_eq_map,Option.map_eq_some_iff,
        exists_exists_and_eq_and] at h
      obtain ⟨_,a,ha,b,hb,rfl⟩:=h
      obtain ⟨u,hu⟩:=iff ha
      obtain ⟨v,hv⟩:=ig hb
      exact ⟨max u v+1,by simp [fastFuel,fastFuelMono (le_max_left _ _) hu,fastFuelMono (le_max_right _ _) hv]⟩
    | comp f g iff ig =>
      simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.guard_eq_some',exists_const] at h
      obtain ⟨_,a,ha,hb⟩:=h
      obtain ⟨u,hu⟩:=ig ha
      obtain ⟨v,hv⟩:=iff hb
      exact ⟨max u v+1,by simp [fastFuel,fastFuelMono (le_max_left _ _) hu,fastFuelMono (le_max_right _ _) hv]⟩
    | prec f g iff ig =>
      obtain ⟨a,m,e⟩ : ∃ a m,n=Nat.pair a m := ⟨n.unpair.1,n.unpair.2,(Nat.pair_unpair _).symm⟩
      subst n
      simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.guard_eq_some',exists_const,Nat.unpaired,Nat.unpair_pair] at h
      cases m with
      | zero =>
        obtain ⟨l,hl⟩:=iff h.2
        exact ⟨l+1,by simpa [fastFuel,Nat.unpair_pair] using hl⟩
      | succ m =>
        have h' := h.2
        simp only [Option.bind_eq_some_iff] at h'
        obtain ⟨a',ha',hb'⟩:=h'
        obtain ⟨u,hu⟩:=ih ha'
        obtain ⟨v,hv⟩:=ig hb'
        exact ⟨max u v+1,by simp [fastFuel,Nat.unpair_pair,fastFuelMono (le_max_left _ _) hu,fastFuelMono (le_max_right _ _) hv]⟩
    | rfind' f iff =>
      obtain ⟨a,m,e⟩ : ∃ a m,n=Nat.pair a m := ⟨n.unpair.1,n.unpair.2,(Nat.pair_unpair _).symm⟩
      subst n
      simp only [evaln,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.guard_eq_some',exists_const,Nat.unpaired,Nat.unpair_pair] at h
      obtain ⟨_,u,hu,hv⟩:=h
      obtain ⟨l,hl⟩:=iff hu
      by_cases e:u=0
      · exact ⟨l+1,by simpa [fastFuel,Nat.unpair_pair,hl,e] using hv⟩
      · simp only [e,ite_false] at hv
        obtain ⟨j,hj⟩:=ih hv
        exact ⟨max l j+1,by simp [fastFuel,Nat.unpair_pair,fastFuelMono (le_max_left _ _) hl,e,fastFuelMono (le_max_right _ _) hj]⟩

theorem fastFuelComplete {c : Machine} {n x : Nat} (h : x∈c.eval n) :
    ∃ k,fastFuel k c n=some x := by
  obtain ⟨l,hl⟩:=evaln_complete.mp h
  exact evalnHasFast hl

/-- The fast backend decodes the exact standard numerical code and
runs it directly. Its observable partial graph is identical to the
independently constructed universal receipt machine. -/
def universalFast (fuel w n : Nat) : Option Nat :=
  fastFuel fuel (ofNat Machine w) n

theorem universalFastExact (w n x : Nat) :
    x∈explicitUniversalMachine.eval (Nat.pair w n) ↔ ∃ fuel,universalFast fuel w n=some x := by
  rw [explicitUniversalMachineExact]
  exact ⟨fastFuelComplete,fun ⟨_,h⟩=>fastFuelSound h⟩

#print axioms universalFastExact
#print axioms fastFuelSound
#print axioms fastFuelMono
end Aperture.ComputabilityBridge.RecursiveReceipt
