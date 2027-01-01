import GradedClocks.Realization.CPS.Trace

namespace Aperture.Pure.LazyCPS
set_option autoImplicit false

/-- Linear finite trace, ending at the actual terminal constructor. -/
inductive Finish (g : Nat→Nat) : T→Nat→Nat→Prop where
  | stop (q : Nat) : Finish g .z q q
  | beta {m n q r} : Head m n → Finish g n q r → Finish g m q r
  | ask {k q r} : Finish g (.app k (church (g q))) (q+1) r → Finish g (.q k) q r

theorem Trace.finish {g : Nat→Nat} {m n : T} {q r s : Nat}
    (h : Trace g m q n r) (e : Finish g n r s) : Finish g m q s := by
  induction h generalizing s with
  | refl => exact e
  | beta h => exact .beta h e
  | ask => exact .ask e
  | trans h1 h2 ih1 ih2 => exact ih1 (ih2 e)

theorem Finish.le {g : Nat→Nat} {m : T} {q r : Nat} (h : Finish g m q r) : q≤r := by
  induction h with
  | stop => exact Nat.le_refl _
  | beta _ _ ih => exact ih
  | ask _ ih => omega

theorem Finish.noAsk {g : Nat→Nat} {m : T} {q r : Nat} (h : Finish g m q r)
    (e : q=r) : Sees m .leaf := by
  induction h with
  | stop => exact .stop
  | beta h _ ih => exact .beta h (ih e)
  | ask h _ => have := h.le; omega

theorem Finish.head {g : Nat→Nat} {m n : T} {q r : Nat}
    (h : Head m n) (e : Finish g m q r) : Finish g n q r := by
  cases e with
  | stop => cases h
  | beta k e => cases Head.det h k; exact e
  | ask => cases h

theorem Finish.stopEnd {g : Nat→Nat} {q r : Nat} (h : Finish g .z q r) : r=q := by
  cases h with
  | stop => rfl
  | beta h _ => cases h

theorem Finish.unask {g : Nat→Nat} {k : T} {q r : Nat}
    (h : Finish g (.q k) q r) :
    Finish g (.app k (church (g q))) (q+1) r := by
  cases h with
  | beta e _ => cases e
  | ask h => exact h

theorem Finish.agree {g g' : Nat→Nat} {m : T} {q r : Nat}
    (h : Finish g m q r) (e : ∀ i≥q, g i=g' i) : Finish g' m q r := by
  induction h with
  | stop => exact .stop _
  | beta h _ ih => exact .beta h (ih e)
  | @ask k q r h ih =>
    apply Finish.ask
    rw [←e q (Nat.le_refl _)]
    exact ih (fun i hi=> e i (by omega))

theorem endIndexLe (t : Tree Nat) (g : Nat→Nat) (q : Nat) :
    q≤endIndex t g q := by
  induction t generalizing q with
  | leaf => exact Nat.le_refl _
  | node f ih => have h:=ih (g q) (q+1); simp only [endIndex]; omega

theorem endIndexAgree (t : Tree Nat) (g g' : Nat→Nat) (q : Nat)
    (h : ∀ i≥q, g i=g' i) : endIndex t g q=endIndex t g' q := by
  induction t generalizing q with
  | leaf => rfl
  | node f ih =>
    simp only [endIndex]
    rw [h q (Nat.le_refl _)]
    exact ih (g' q) (q+1) (fun i hi=>h i (by omega))

/-- A full well-founded numerical source tree and matching exact
stream length of every terminating target execution give an actual
target observation of that tree. No prior target typing or termination premise. -/
theorem seesOfFinishes (t : Tree Nat) (m : T) (q : Nat)
    (h : ∀ g, Finish g m q (endIndex t g q)) : Sees m t := by
  induction t generalizing m q with
  | leaf => exact (h (fun _=>0)).noAsk rfl
  | node f ih =>
    let g0 : Nat→Nat := fun _=>0
    have h0 := h g0
    have aux : ∀ {m q r}, Finish g0 m q r →
        (∀ g, Finish g m q (endIndex (.node f) g q)) → Sees m (.node f) := by
      intro m q r tr
      induction tr with
      | stop q =>
        intro all
        have e := all g0
        have he := e.stopEnd
        have hh := endIndexLe (f (g0 q)) g0 (q+1)
        change endIndex (f (g0 q)) g0 (q+1)=q at he
        omega
      | beta h tr ind => intro all; exact .beta h (ind (fun g=>(all g).head h))
      | @ask k q r tr ind =>
        intro all
        apply Sees.ask
        intro n
        apply ih n _ (q+1)
        intro g
        let g' : Nat→Nat := fun i=>if i=q then n else g i
        have e : g' q=n := by simp [g']
        have agree : ∀ i≥q+1, g' i=g i := by intro i hi; simp [g',show i≠q by omega]
        have ht := (all g').unask
        simp only [endIndex,e] at ht
        rw [endIndexAgree (f n) g' g (q+1) agree] at ht
        exact ht.agree agree
    exact aux h0 h

theorem seesOfTraces (t : Tree Nat) (m : T) (q : Nat)
    (h : ∀ g, Trace g m q .z (endIndex t g q)) : Sees m t :=
  seesOfFinishes t m q (fun g=>(h g).finish (.stop _))

#print axioms seesOfFinishes
#print axioms seesOfTraces
end Aperture.Pure.LazyCPS
