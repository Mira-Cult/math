import PRALogic.CompactSyntaxTable

/-! Executable compact proof-table producer. Local rule construction and
syntax interning produce backward references, then the direct checker
validates the final code and original requested judgment. No giant legacy
code, no semantic proof oracle. An optional tree importer consumes actual
Type-valued Checked data; it is not extraction from a proof of existence. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact
open Bridge

structure BuildState where
  programs : Array PRNode := #[]
  terms : Array TermNode := #[]
  forms : Array FormNode := #[]
  contexts : Array (List Nat) := #[]
  rows : Array PackedRow := #[]
  deriving Inhabited

abbrev Builder := StateM BuildState

private def intern {α : Type} [BEq α] (xs : Array α) (x : α) : Array α × Nat :=
  match xs.toList.idxOf? x with
  | some i=>(xs,i)
  | none=>(xs.push x,xs.size)

private def addPR (x : PRNode) : Builder Nat := do
  let s ← get
  let (ps,i):=intern s.programs x
  set {s with programs:=ps}
  pure i

private def addTerm (x : TermNode) : Builder Nat := do
  let s ← get
  let (ts,i):=intern s.terms x
  set {s with terms:=ts}
  pure i

private def addForm (x : FormNode) : Builder Nat := do
  let s ← get
  let (fs,i):=intern s.forms x
  set {s with forms:=fs}
  pure i

def emitPR : {n : Nat}→PR n→Builder Nat
  | n,.zero=>addPR (.zero n)
  | _,.succ=>addPR .succ
  | n,.proj i=>addPR (.proj n i.val)
  | n,.comp f args=>do
    let h←emitPR f
    let as←(List.ofFn (fun i=>emitPR (args i))).mapM id
    addPR (.comp n h as)
  | _,.recN b r=>do
    let b←emitPR b
    let r←emitPR r
    addPR (.recN b r)
termination_by structural _ p => p

def emitTerm : Tm→Builder Nat
  | .var i=>addTerm (.var i)
  | .op f vs=>do
    let h←emitPR f
    let args←(List.ofFn (fun i=>emitTerm (vs i))).mapM id
    addTerm (.op h args)
termination_by structural t => t

def emitForm : Fm→Builder Nat
  | .eq t u=>do addForm (.eq (←emitTerm t) (←emitTerm u))
  | .bot=>addForm .bot
  | .imp p q=>do addForm (.imp (←emitForm p) (←emitForm q))

def emitContext (Γ : List Fm) : Builder Nat := do
  let fs←Γ.mapM emitForm
  let s←get
  let (cs,i):=intern s.contexts fs
  set {s with contexts:=cs}
  pure i

def emitRule : Rule→Builder RuleRef
  | .hyp g p=>do pure (.hyp (←emitContext g) (←emitForm p))
  | .weaken g d p=>do pure (.weaken (←emitContext g) (←emitContext d) (←emitForm p))
  | .refl g t=>do pure (.refl (←emitContext g) (←emitTerm t))
  | .symm g t u=>do pure (.symm (←emitContext g) (←emitTerm t) (←emitTerm u))
  | .trans g t u v=>do pure (.trans (←emitContext g) (←emitTerm t) (←emitTerm u) (←emitTerm v))
  | .cong g f v w=>do pure (.cong (←emitContext g) (←emitPR f)
    (←(List.ofFn v).mapM emitTerm) (←(List.ofFn w).mapM emitTerm))
  | .nz g t=>do pure (.nz (←emitContext g) (←emitTerm t))
  | .inj g t u=>do pure (.inj (←emitContext g) (←emitTerm t) (←emitTerm u))
  | .zero g v=>do pure (.zero (←emitContext g) (←(List.ofFn v).mapM emitTerm))
  | .proj g i v=>do pure (.proj (←emitContext g) i.val (←(List.ofFn v).mapM emitTerm))
  | .comp g f as v=>do pure (.comp (←emitContext g) (←emitPR f)
    (←(List.ofFn as).mapM emitPR) (←(List.ofFn v).mapM emitTerm))
  | .recZ g b r v=>do pure (.recZ (←emitContext g) (←emitPR b) (←emitPR r) (←(List.ofFn v).mapM emitTerm))
  | .recS g b r t v=>do pure (.recS (←emitContext g) (←emitPR b) (←emitPR r) (←emitTerm t) (←(List.ofFn v).mapM emitTerm))
  | .falseE g p=>do pure (.falseE (←emitContext g) (←emitForm p))
  | .impI g p q=>do pure (.impI (←emitContext g) (←emitForm p) (←emitForm q))
  | .impE g p q=>do pure (.impE (←emitContext g) (←emitForm p) (←emitForm q))
  | .classical g p=>do pure (.classical (←emitContext g) (←emitForm p))
  | .induction g p t k=>do pure (.induction (←emitContext g) (←emitForm p) (←emitTerm t) k)

/-- Emit one node with references to earlier rows. A repeated identical
rule/reference tuple is interned, enabling explicit subproof reuse. -/
def emitRow (rule : Rule) (refs : List Nat) : Builder Nat := do
  let ref←emitRule rule
  let s←get
  let (rs,i):=intern s.rows ⟨ref,refs⟩
  set {s with rows:=rs}
  pure i

/-- Optional structural traversal of an existing abstract proof tree.
Callers constructing large proofs should instead use emitRow and reuse
the returned row indices directly, to avoid repeated tree traversal. -/
def emitProof : Proof→Builder Nat
  | .node r children=>do
    let refs←(List.ofFn (fun i=>emitProof (children i))).mapM id
    emitRow r refs
termination_by structural p => p

def finishTable (root : Nat) (j : Judgment) : Builder PackedTable := do
  let g←emitContext j.context
  let f←emitForm j.conclusion
  let s←get
  pure ⟨⟨s.programs.toList,s.terms.toList,s.forms.toList,s.contexts.toList⟩,s.rows.toList,root,g,f⟩

def produce (b : Builder Nat) (j : Judgment) : PackedTable :=
  ((do let root←b;finishTable root j).run {}).1

/-- A successfully compiled output certifies the exact requested judgment,
not merely the judgment self-declared by the table. -/
structure CheckedPacked (j : Judgment) where
  table : PackedTable
  accepted : table.check=true
  target : ∀ rs q,table.decode=some (rs,q)→q=j

def certify (t : PackedTable) (j : Judgment) : Option (CheckedPacked j) :=
  if h:t.check=true then
    match e:t.decode with
    | none=>none
    | some (rs,q)=>
      if eq:judgmentEq q j=true then
        some ⟨t,h,fun rs' q' e' => by
          rw [e,Option.some.injEq,Prod.mk.injEq] at e'
          exact e'.2.symm.trans (judgmentEqExact _ _ |>.mp eq)⟩
      else none
  else none

def compileBuilder (b : Builder Nat) (j : Judgment) : Option (CheckedPacked j) :=
  certify (produce b j) j

def compileChecked {j : Judgment} (p : Checked j) : Option (CheckedPacked j) :=
  compileBuilder (emitProof p.proof) j

theorem CheckedPacked.derives {j : Judgment} (p : CheckedPacked j) : j.derivable := by
  obtain ⟨rs,q,h,d⟩:=p.table.sound p.accepted
  rw [←p.target rs q h]
  exact d

#print axioms CheckedPacked.derives
end Aperture.PRA.Object.Certificates.Compact
