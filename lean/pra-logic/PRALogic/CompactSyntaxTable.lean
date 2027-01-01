import PRALogic.CompactProofTable

/-! Compact shared syntax tables, followed by proof rows. Formula, term,
program and context references are explicit numerical indices; every
arity and backward-reference condition is checked on decoding. No legacy
formula or proof pairing code is used. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact
open Bridge

abbrev PackedPR := Σ n : Nat, PR n

def vecOf {α : Type} (n : Nat) (xs : List α) : Option (Fin n → α) :=
  if h:xs.length=n then some (fun i=>xs.get (Fin.cast h.symm i)) else none

def readVec {α : Type} (n : Nat) (lookup : Nat→Option α) (indices : List Nat) :
    Option (Fin n→α) := do
  let xs ← indices.mapM lookup
  vecOf n xs

def readProgram (ps : Array PackedPR) (n i : Nat) : Option (PR n) := do
  let p ← ps[i]?
  if h:p.1=n then some (h ▸ p.2) else none

inductive PRNode where
  | zero (n : Nat)
  | succ
  | proj (n i : Nat)
  | comp (n head : Nat) (args : List Nat)
  | recN (base step : Nat)
  deriving BEq

def PRNode.decode (prior : Array PackedPR) : PRNode→Option PackedPR
  | .zero n=>some ⟨n,.zero⟩
  | .succ=>some ⟨1,.succ⟩
  | .proj n i=>if h:i<n then some ⟨n,.proj ⟨i,h⟩⟩ else none
  | .comp n head args=>do
    let f ← prior[head]?
    let as ← readVec f.1 (readProgram prior n) args
    pure ⟨n,.comp f.2 as⟩
  | .recN base step=>do
    let b ← prior[base]?
    let r ← readProgram prior (b.1+2) step
    pure ⟨b.1+1,.recN b.2 r⟩

inductive TermNode where
  | var (i : Nat)
  | op (program : Nat) (args : List Nat)
  deriving BEq

def TermNode.decode (programs : Array PackedPR) (prior : Array Tm) :
    TermNode→Option Tm
  | .var i=>some (.var i)
  | .op f as=>do
    let p ← programs[f]?
    let args ← readVec p.1 (fun i=>prior[i]?) as
    pure (.op p.2 args)

inductive FormNode where
  | eq (a b : Nat)
  | bot
  | imp (a b : Nat)
  deriving BEq

def FormNode.decode (terms : Array Tm) (prior : Array Fm) :
    FormNode→Option Fm
  | .eq a b=>do pure (.eq (←terms[a]?) (←terms[b]?))
  | .bot=>some .bot
  | .imp a b=>do pure (.imp (←prior[a]?) (←prior[b]?))

def decodeTable {A B : Type} (decode : Array B → A → Option B)
    (rows : List A) (prior : Array B := #[]) : Option (Array B) :=
  match rows with
  | []=>some prior
  | r::rs=>do
    let value ← decode prior r
    decodeTable decode rs (prior.push value)

structure Catalog where
  programs : Array PackedPR
  terms : Array Tm
  forms : Array Fm
  contexts : Array (List Fm)

structure SyntaxTables where
  programs : List PRNode
  terms : List TermNode
  forms : List FormNode
  contexts : List (List Nat)

def SyntaxTables.decode (s : SyntaxTables) : Option Catalog := do
  let ps ← decodeTable PRNode.decode s.programs
  let ts ← decodeTable (TermNode.decode ps) s.terms
  let fs ← decodeTable (FormNode.decode ts) s.forms
  let cs ← s.contexts.mapM (fun is=>is.mapM (fun i=>fs[i]?))
  pure ⟨ps,ts,fs,cs.toArray⟩

/-- All original rule parameters represented by references. Arity
information is taken from the program table, never asserted by the caller. -/
inductive RuleRef where
  | hyp (ctx p : Nat)
  | weaken (ctx ctx' p : Nat)
  | refl (ctx t : Nat)
  | symm (ctx t u : Nat)
  | trans (ctx t u v : Nat)
  | cong (ctx f : Nat) (v w : List Nat)
  | nz (ctx t : Nat)
  | inj (ctx t u : Nat)
  | zero (ctx : Nat) (v : List Nat)
  | proj (ctx i : Nat) (v : List Nat)
  | comp (ctx f : Nat) (args v : List Nat)
  | recZ (ctx base step : Nat) (v : List Nat)
  | recS (ctx base step t : Nat) (v : List Nat)
  | falseE (ctx p : Nat)
  | impI (ctx p q : Nat)
  | impE (ctx p q : Nat)
  | classical (ctx p : Nat)
  | induction (ctx p t k : Nat)
  deriving BEq

def RuleRef.decode (c : Catalog) : RuleRef→Option Rule
  | .hyp Γ p=>do pure (.hyp (←c.contexts[Γ]?) (←c.forms[p]?))
  | .weaken Γ Δ p=>do pure (.weaken (←c.contexts[Γ]?) (←c.contexts[Δ]?) (←c.forms[p]?))
  | .refl Γ t=>do pure (.refl (←c.contexts[Γ]?) (←c.terms[t]?))
  | .symm Γ t u=>do pure (.symm (←c.contexts[Γ]?) (←c.terms[t]?) (←c.terms[u]?))
  | .trans Γ t u v=>do pure (.trans (←c.contexts[Γ]?) (←c.terms[t]?) (←c.terms[u]?) (←c.terms[v]?))
  | .cong Γ f v w=>do
    let f ← c.programs[f]?
    let v ← readVec f.1 (fun i=>c.terms[i]?) v
    let w ← readVec f.1 (fun i=>c.terms[i]?) w
    pure (.cong (←c.contexts[Γ]?) f.2 v w)
  | .nz Γ t=>do pure (.nz (←c.contexts[Γ]?) (←c.terms[t]?))
  | .inj Γ t u=>do pure (.inj (←c.contexts[Γ]?) (←c.terms[t]?) (←c.terms[u]?))
  | .zero Γ v=>do
    let v ← readVec v.length (fun i=>c.terms[i]?) v
    pure (.zero (←c.contexts[Γ]?) v)
  | .proj Γ i v=>do
    let v' ← readVec v.length (fun j=>c.terms[j]?) v
    if h:i<v.length then pure (.proj (←c.contexts[Γ]?) ⟨i,h⟩ v') else none
  | .comp Γ f args v=>do
    let f ← c.programs[f]?
    let as ← readVec f.1 (readProgram c.programs v.length) args
    let v ← readVec v.length (fun i=>c.terms[i]?) v
    pure (.comp (←c.contexts[Γ]?) f.2 as v)
  | .recZ Γ b r v=>do
    let b ← c.programs[b]?
    let r ← readProgram c.programs (b.1+2) r
    let v ← readVec b.1 (fun i=>c.terms[i]?) v
    pure (.recZ (←c.contexts[Γ]?) b.2 r v)
  | .recS Γ b r t v=>do
    let b ← c.programs[b]?
    let r ← readProgram c.programs (b.1+2) r
    let v ← readVec b.1 (fun i=>c.terms[i]?) v
    pure (.recS (←c.contexts[Γ]?) b.2 r (←c.terms[t]?) v)
  | .falseE Γ p=>do pure (.falseE (←c.contexts[Γ]?) (←c.forms[p]?))
  | .impI Γ p q=>do pure (.impI (←c.contexts[Γ]?) (←c.forms[p]?) (←c.forms[q]?))
  | .impE Γ p q=>do pure (.impE (←c.contexts[Γ]?) (←c.forms[p]?) (←c.forms[q]?))
  | .classical Γ p=>do pure (.classical (←c.contexts[Γ]?) (←c.forms[p]?))
  | .induction Γ p t k=>do pure (.induction (←c.contexts[Γ]?) (←c.forms[p]?) (←c.terms[t]?) k)

structure PackedRow where
  rule : RuleRef
  refs : List Nat
  deriving BEq

structure PackedTable where
  syntaxTables : SyntaxTables
  rows : List PackedRow
  root : Nat
  targetContext : Nat
  targetFormula : Nat

def PackedTable.decode (t : PackedTable) : Option (List Row × Judgment) := do
  let c ← t.syntaxTables.decode
  let rs ← t.rows.mapM (fun r=>do pure (⟨←r.rule.decode c,r.refs⟩:Row))
  pure (rs,⟨←c.contexts[t.targetContext]?,←c.forms[t.targetFormula]?⟩)

def PackedTable.check (t : PackedTable) : Bool :=
  match t.decode with
  | none=>false
  | some (rs,j)=>checkTable rs t.root j

theorem PackedTable.sound (t : PackedTable) (h:t.check=true) :
    ∃ rs j,t.decode=some (rs,j) ∧ j.derivable := by
  unfold check at h
  cases e:t.decode with
  | none=>simp [e] at h
  | some p=>
    rcases p with ⟨rs,j⟩
    rw [e] at h
    exact ⟨rs,j,rfl,checkTableSound _ _ _ h⟩

theorem PackedTable.treeAgreement (t : PackedTable) (h:t.check=true) :
    ∃ rs j p,t.decode=some (rs,j) ∧
      (expandRows rs #[])[t.root]?=some p ∧ Accepted p j := by
  unfold check at h
  cases e:t.decode with
  | none=>simp [e] at h
  | some q=>
    rcases q with ⟨rs,j⟩
    rw [e] at h
    obtain ⟨p,ep,hp⟩:=checkTableTreeAgreement _ _ _ h
    exact ⟨rs,j,p,rfl,ep,hp⟩

#print axioms PackedTable.sound
#print axioms PackedTable.treeAgreement
end Aperture.PRA.Object.Certificates.Compact
