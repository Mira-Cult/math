import ParameterFreeReaders.BuchholzUTransport
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz

theorem legalTailLT (i : Nat) (a t : Term) (h : Legal (.cons i a t)) :
    LT t (.cons i a t) := by
  induction t generalizing i a with
  | zero=>exact .zero
  | cons j b u ib iu=>
    rcases h.2.2.2 with hij|⟨e,hb⟩
    · exact .index hij
    · subst j
      rcases hb with ha|e
      · exact .arg ha
      · subst b
        exact .tail (iu _ _ h.2.1)

theorem D1Above {a : Term} (hb : Bounded 1 a) (h : O 1 a) : LT a (D 1 a) := by
  cases a with
  | zero=>exact .zero
  | cons i b t=>
    by_cases e:i=0
    · subst i;exact .index (by decide)
    · have hi:i=1:=by have hh:=hb.1;omega
      subst i
      exact .arg (h b (by simp [G]))

theorem legalOneO (a : Term) (h : Legal a) (hb : Bounded 1 a) : O 1 a := by
  induction a with
  | zero=>simp [O,G]
  | cons i b t ib it=>
    intro q hq
    simp only [G,List.mem_append] at hq
    rcases hq with hq|hq
    · by_cases hi:i<1
      · simp [hi] at hq
      · have e:i=1:=by have hh:=hb.1;omega
        subst i
        have hbb:=D1Above hb.2.1 (ib h.1 hb.2.1)
        have hba : LT b (.cons 1 b t) := by
          rcases trichotomy t .zero with ht|rfl|ht
          · cases ht
          · exact hbb
          · exact trans hbb (.tail ht)
        simp only [Nat.lt_irrefl,ite_false,List.mem_cons] at hq
        rcases hq with rfl|hq
        · exact hba
        · exact trans (ib h.1 hb.2.1 q hq) hba
    · exact trans (it h.2.1 hb.2.2 q hq) (legalTailLT _ _ _ h)

theorem legalD1 {a : Term} (h : Legal a) (hb : Bounded 1 a) :
    Legal (D 1 a) := ⟨h,trivial,legalOneO a h hb,trivial⟩
#print axioms legalOneO
end ParameterFreeReaders.Buchholz
