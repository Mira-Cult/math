import PAStockSource

/-! Bidirectional syntax transport with executable rejection. Readback
of every source AST is proved; an imported raw proof is admitted only
when its exact raw bytes (syntax tree) are recovered, separately from
logical inference. -/
set_option autoImplicit false
namespace PAStock
open Z3Source

def Formula.ofRaw : Fm → Option Formula
  | .bot => some .bot
  | .eq .nat (.num s) (.num t) => some (.eq s t)
  | .mem .nat (.num t) (.setVar .nat i) => some (.pred i t)
  | .neg a => (ofRaw a).map .neg
  | .imp a b => do return .imp (← ofRaw a) (← ofRaw b)
  | .and a b => do return .and (← ofRaw a) (← ofRaw b)
  | .or a b => do return .or (← ofRaw a) (← ofRaw b)
  | .all .nat a => (ofRaw a).map .all
  | .ex .nat a => (ofRaw a).map .ex
  | _ => none

@[simp] theorem Formula.readback (a : Formula) : ofRaw a.raw = some a := by
  induction a <;> simp [Formula.ofRaw,Formula.raw,Fm.eqN,Fm.memN, *]

def Formula.listOfRaw : List Fm → Option (List Formula)
  | [] => some []
  | a::as => do return (← ofRaw a) :: (← listOfRaw as)

def Sequent.ofRaw (s : Seq) : Option Sequent := do
  return ⟨← Formula.listOfRaw s.ant,← Formula.listOfRaw s.suc⟩

private theorem readList (xs : List Formula) :
    Formula.listOfRaw (xs.map Formula.raw) = some xs := by
  induction xs <;> simp [Formula.listOfRaw, *]

@[simp] theorem Sequent.readback (s : Sequent) : ofRaw s.raw = some s := by
  cases s <;> simp [Sequent.ofRaw,Sequent.raw,readList]

def Proof.ofRaw : Pf → Option Proof
  | .id a => (Formula.ofRaw a).map .id
  | .botL => some .botL
  | .wkL a p => do return .wkL (← Formula.ofRaw a) (← ofRaw p)
  | .wkR a p => do return .wkR (← Formula.ofRaw a) (← ofRaw p)
  | .ctrL p => (ofRaw p).map .ctrL
  | .ctrR p => (ofRaw p).map .ctrR
  | .unfocusL k p => (ofRaw p).map (.unfocusL k)
  | .unfocusR k p => (ofRaw p).map (.unfocusR k)
  | .cut a p q => do return .cut (← Formula.ofRaw a) (← ofRaw p) (← ofRaw q)
  | .negL p => (ofRaw p).map .negL
  | .negR p => (ofRaw p).map .negR
  | .impL p q => do return .impL (← ofRaw p) (← ofRaw q)
  | .impR p => (ofRaw p).map .impR
  | .andL1 a p => do return .andL1 (← Formula.ofRaw a) (← ofRaw p)
  | .andL2 a p => do return .andL2 (← Formula.ofRaw a) (← ofRaw p)
  | .andR p q => do return .andR (← ofRaw p) (← ofRaw q)
  | .orL p q => do return .orL (← ofRaw p) (← ofRaw q)
  | .orR1 a p => do return .orR1 (← Formula.ofRaw a) (← ofRaw p)
  | .orR2 a p => do return .orR2 (← Formula.ofRaw a) (← ofRaw p)
  | .allL .nat a (.num w) p => do return .allL (← Formula.ofRaw a) w (← ofRaw p)
  | .allR .nat a s p => do return .allR (← Formula.ofRaw a) (← Sequent.ofRaw s) (← ofRaw p)
  | .exR .nat a (.num w) p => do return .exR (← Formula.ofRaw a) w (← ofRaw p)
  | .exL .nat a s p => do return .exL (← Formula.ofRaw a) (← Sequent.ofRaw s) (← ofRaw p)
  | .ind a => (Formula.ofRaw a).map .ind
  | .eqRefl .nat (.num t) => some (.eqRefl t)
  | .eqSubst .nat (.num t) (.num u) a => (Formula.ofRaw a).map (.eqSubst t u)
  | .pa a => some (.pa a)
  | _ => none

@[simp] theorem Proof.readback (p : Proof) : ofRaw p.raw = some p := by
  induction p <;> simp [Proof.ofRaw,Proof.raw, *]

def Proof.importChecked (p : Pf) : Option Proof :=
  match ofRaw p with
  | none => none
  | some q => if q.raw = p then some q else none

@[simp] theorem Proof.import_readback (p : Proof) : importChecked p.raw = some p := by
  simp [importChecked]

theorem Proof.import_exact {p : Pf} {q : Proof}
    (h : importChecked p = some q) : q.raw = p := by
  unfold importChecked at h
  cases e : ofRaw p with
  | none => simp [e] at h
  | some x =>
    simp only [e] at h
    split at h
    · rename_i hx
      injection h with hq
      subst q
      exact hx
    · contradiction

theorem Proof.import_infer {p : Pf} {q : Proof}
    (h : importChecked p = some q) (n r : Nat) :
    q.infer n r = Z3Source.infer [n,r] p := by
  simp [Proof.infer,Proof.import_exact h]

theorem Formula.raw_injective {a b : Formula} (h : a.raw = b.raw) : a = b := by
  have e := congrArg Formula.ofRaw h
  simpa using e

theorem Sequent.raw_injective {a b : Sequent} (h : a.raw = b.raw) : a = b := by
  have e := congrArg Sequent.ofRaw h
  simpa using e

theorem Proof.raw_injective {a b : Proof} (h : a.raw = b.raw) : a = b := by
  have e := congrArg Proof.ofRaw h
  simpa using e

theorem Proof.import_domain (p : Pf) :
    (importChecked p).isSome = true ↔ ∃ q : Proof, q.raw = p := by
  constructor
  · intro hp
    cases e : importChecked p with
    | none => simp [e] at hp
    | some q => exact ⟨q,import_exact e⟩
  · rintro ⟨q,rfl⟩
    simp

#print axioms Formula.raw_injective
#print axioms Sequent.raw_injective
#print axioms Proof.raw_injective
#print axioms Proof.import_domain
#print axioms Formula.readback
#print axioms Sequent.readback
#print axioms Proof.readback
#print axioms Proof.import_exact
#print axioms Proof.import_infer
end PAStock
