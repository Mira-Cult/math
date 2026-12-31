import ParameterFreeReaders.Comparison

namespace ParameterFreeReaders

/-- Computable private transition, relative to the numerical primitive
operation. Stuck and finished configurations return none. -/
def privateNext (op : Op) : Config → Option Config
  | .eval (.var i) e k => (e[i]?).map fun v => .ret v k
  | .eval (.num n) _ k => some (.ret (.num n) k)
  | .eval (.lam t) e k => some (.ret (.lam t e) k)
  | .eval (.app f x) e k => some (.eval f e (.arg x e k))
  | .eval (.gen t) e k => some (.ret (.poly t e) k)
  | .eval (.spec t) e k => some (.eval t e (.opening k))
  | .eval .draw _ _ => none
  | .eval (.recur n z s) e k => some (.eval n e (.recN z s e k))
  | .eval (.prim c t u) e k => some (.eval t e (.primL c u e k))
  | .ret _ .done => none
  | .ret f (.arg x e k) => some (.eval x e (.fn f k))
  | .ret v (.fn f k) => some (.call f v k)
  | .ret (.poly t e) (.opening k) => some (.eval t e k)
  | .ret _ (.opening _) => none
  | .ret (.num n) (.recN z s e k) => some (.eval z e (.recZ n s e k))
  | .ret _ (.recN _ _ _ _) => none
  | .ret z (.recZ n s e k) => some (.eval s e (.recS n z k))
  | .ret f (.recS n z k) => some (.loop 0 n z f k)
  | .ret g (.recAt i n z f k) => some (.call g z (.recNext i n f k))
  | .ret z (.recNext i n f k) => some (.loop (i+1) n z f k)
  | .ret (.num a) (.primL c u e k) => some (.eval u e (.primR c a k))
  | .ret _ (.primL _ _ _ _) => none
  | .ret (.num b) (.primR c a k) => some (.ret (.num (op c a b)) k)
  | .ret _ (.primR _ _ _) => none
  | .call (.lam t e) v k => some (.eval t (v::e) k)
  | .call _ _ _ => none
  | .loop _ 0 z _ k => some (.ret z k)
  | .loop i (n+1) z f k => some (.call f (.num i) (.recAt i n z f k))

/-- At draws accept the supplied label. Otherwise only zero is legal. -/
def next (op : Op) (c : Config) (digit : Nat) : Option Config :=
  match c with
  | .eval .draw _ k => some (.ret (.num digit) k)
  | c => if digit=0 then privateNext op c else none

theorem label_computes {op c i d} (h : LabelStep op c i d) :
    next op c i = some d := by
  obtain ⟨hs,hi⟩ := h
  cases hs <;> simp_all [next,privateNext]

theorem private_label {op c d} (h : privateNext op c = some d) :
    LabelStep op c 0 d := by
  fun_cases privateNext op c <;> simp_all [privateNext,LabelStep]
  all_goals try (subst d; constructor)
  obtain ⟨a,ha,rfl⟩ := h
  exact .var ha

theorem computes_label {op c i d} (h : next op c i = some d) :
    LabelStep op c i d := by
  unfold next at h
  split at h
  · simp at h
    subst d
    exact ⟨Step.draw,rfl⟩
  · split at h
    · rename_i hi
      subst i
      exact private_label h
    · contradiction

theorem next_iff {op c i d} : next op c i = some d ↔ LabelStep op c i d :=
  ⟨computes_label,label_computes⟩

/-- Execute a list of labels from an actual configuration. -/
def run (op : Op) (c : Config) : List Nat → Option Config
  | [] => some c
  | i::xs => (next op c i).bind fun d => run op d xs

theorem run_legal (op : Op) (c : Config) (xs : List Nat) :
    (∃ d, run op c xs = some d) ↔ History.Legal (LabelStep op) c xs := by
  induction xs generalizing c with
  | nil => simp [run,History.Legal]
  | cons i xs ih =>
    simp only [run,History.Legal]
    cases h : next op c i with
    | none =>
      constructor
      · simp
      · rintro ⟨c',hc',_⟩
        rw [← next_iff,h] at hc'
        contradiction
    | some c' =>
      constructor
      · intro hd
        exact ⟨c',next_iff.mp h,(ih c').mp hd⟩
      · rintro ⟨d,hd,ht⟩
        have e := labelStepDet (next_iff.mp h) hd
        subst d
        exact (ih c').mpr ht

def valid (op : Op) (c : Config) (xs : List Nat) : Bool :=
  (run op c xs).isSome

theorem valid_iff (op : Op) (c : Config) (xs : List Nat) :
    valid op c xs = true ↔ History.Legal (LabelStep op) c xs := by
  rw [← run_legal]
  unfold valid
  cases run op c xs <;> simp

/-- The decoder is constructive relative to the supplied enumeration of
finite words and primitive operations. -/
def decodeLegal (op : Op) (t : Term) (xs : List Nat) :
    Option (LegalHistory op t) :=
  if h : valid op (.eval t [] .done) xs then
    some ⟨xs,(valid_iff op _ _).mp h⟩
  else none

theorem decodeLegal_some {op t xs p}
    (h : decodeLegal op t xs = some p) : p.val=xs := by
  unfold decodeLegal at h
  split at h <;> simp_all
  subst p
  rfl

theorem decodeLegal_complete {op t xs}
    (h : History.Legal (LabelStep op) (.eval t [] .done) xs) :
    ∃ p, decodeLegal op t xs = some p ∧ p.val=xs := by
  have hv := (valid_iff op (.eval t [] .done) xs).mpr h
  unfold decodeLegal
  simp [hv]

#print axioms next_iff
#print axioms run_legal
#print axioms valid_iff
#print axioms decodeLegal_complete

end ParameterFreeReaders
