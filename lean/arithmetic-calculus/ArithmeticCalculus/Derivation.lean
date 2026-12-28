import ArithmeticCalculus.Syntax

namespace Z3Source

/-! ### 4. Classical sequents and checked proof derivations (`Pf`) -/

/-- Classical two-sided sequent `ant ⊢ suc`. -/
structure Seq where
  ant : List Fm
  suc : List Fm
  deriving DecidableEq, Repr

def Seq.wf (ctx : Ctx) (s : Seq) : Bool :=
  s.ant.all (Fm.wf ctx) && s.suc.all (Fm.wf ctx)

def Seq.lift (s : SortTy) (k : Nat) (q : Seq) : Seq :=
  ⟨q.ant.map (Fm.lift s k), q.suc.map (Fm.lift s k)⟩

/-- Insert element `a` at index `k` if `k ≤ xs.length`. -/
def insertAt? {α : Type} : Nat → α → List α → Option (List α)
  | 0, a, xs => some (a :: xs)
  | k + 1, a, x :: xs => (insertAt? k a xs).map (x :: ·)
  | _ + 1, _, [] => none

/-- Source occurrence path inside a derivation tree. -/
abbrev Site := List Nat

/-- Classical LK derivations for finite-level arithmetic (`Z_k`). -/
inductive Pf where
  | id (a : Fm)
  | botL
  | wkL (a : Fm) (p : Pf)
  | wkR (a : Fm) (p : Pf)
  | ctrL (p : Pf)
  | ctrR (p : Pf)
  | unfocusL (k : Nat) (p : Pf)
  | unfocusR (k : Nat) (p : Pf)
  | cut (a : Fm) (pL pR : Pf)
  | negL (p : Pf)
  | negR (p : Pf)
  | impL (p1 p2 : Pf)
  | impR (p : Pf)
  | andL1 (b : Fm) (p : Pf)
  | andL2 (a : Fm) (p : Pf)
  | andR (p1 p2 : Pf)
  | orL (p1 p2 : Pf)
  | orR1 (b : Fm) (p : Pf)
  | orR2 (a : Fm) (p : Pf)
  | allL (s : SortTy) (body : Fm) (w : Tm) (p : Pf)
  | allR (s : SortTy) (body : Fm) (side : Seq) (p : Pf)
  | exR (s : SortTy) (body : Fm) (w : Tm) (p : Pf)
  | exL (s : SortTy) (body : Fm) (side : Seq) (p : Pf)
  | comp (elem : SortTy) (phi : Fm)
  | ext (elem : SortTy)
  | ind (phi : Fm)
  | eqRefl (s : SortTy) (t : Tm)
  | eqSubst (s : SortTy) (t1 t2 : Tm) (phi : Fm)
  | pa (ax : PAAxiom)
  deriving DecidableEq, Repr

/-- Executable sequent checker for `Z_k` derivations.
Enforces sort bounds (`ctx.allows`), term/formula scoping, and eigen-variable non-escape. -/
def infer (ctx : Ctx) : Pf → Option Seq
  | .id a =>
      if a.wf ctx then some ⟨[a], [a]⟩ else none
  | .botL =>
      some ⟨[.bot], []⟩
  | .wkL a p =>
      if a.wf ctx then
        match infer ctx p with
        | some q => some ⟨a :: q.ant, q.suc⟩
        | none => none
      else none
  | .wkR a p =>
      if a.wf ctx then
        match infer ctx p with
        | some q => some ⟨q.ant, a :: q.suc⟩
        | none => none
      else none
  | .ctrL p =>
      match infer ctx p with
      | some q =>
        match q.ant with
        | a :: b :: rest => if a = b then some ⟨a :: rest, q.suc⟩ else none
        | _ => none
      | none => none
  | .ctrR p =>
      match infer ctx p with
      | some q =>
        match q.suc with
        | a :: b :: rest => if a = b then some ⟨q.ant, a :: rest⟩ else none
        | _ => none
      | none => none
  | .unfocusL k p =>
      match infer ctx p with
      | some q =>
        match q.ant with
        | a :: rest => (insertAt? k a rest).map (fun ant' => ⟨ant', q.suc⟩)
        | [] => none
      | none => none
  | .unfocusR k p =>
      match infer ctx p with
      | some q =>
        match q.suc with
        | a :: rest => (insertAt? k a rest).map (fun suc' => ⟨q.ant, suc'⟩)
        | [] => none
      | none => none
  | .cut a pL pR =>
      if a.wf ctx then
        match infer ctx pL, infer ctx pR with
        | some qL, some qR =>
          match qL.suc, qR.ant with
          | aL :: dL, aR :: gR =>
            if aL = a && aR = a && qL.ant = gR && dL = qR.suc then
              some ⟨gR, dL⟩
            else none
          | _, _ => none
        | _, _ => none
      else none
  | .negL p =>
      match infer ctx p with
      | some q =>
        match q.suc with
        | a :: rest => some ⟨.neg a :: q.ant, rest⟩
        | [] => none
      | none => none
  | .negR p =>
      match infer ctx p with
      | some q =>
        match q.ant with
        | a :: rest => some ⟨rest, .neg a :: q.suc⟩
        | [] => none
      | none => none
  | .impL p1 p2 =>
      match infer ctx p1, infer ctx p2 with
      | some q1, some q2 =>
        match q1.suc, q2.ant with
        | a :: d1, b :: g2 =>
          if q1.ant = g2 && d1 = q2.suc then some ⟨.imp a b :: g2, d1⟩ else none
        | _, _ => none
      | _, _ => none
  | .impR p =>
      match infer ctx p with
      | some q =>
        match q.ant, q.suc with
        | a :: restA, b :: restS => some ⟨restA, .imp a b :: restS⟩
        | _, _ => none
      | none => none
  | .andL1 b p =>
      if b.wf ctx then
        match infer ctx p with
        | some q =>
          match q.ant with
          | a :: rest => some ⟨.and a b :: rest, q.suc⟩
          | [] => none
        | none => none
      else none
  | .andL2 a p =>
      if a.wf ctx then
        match infer ctx p with
        | some q =>
          match q.ant with
          | b :: rest => some ⟨.and a b :: rest, q.suc⟩
          | [] => none
        | none => none
      else none
  | .andR p1 p2 =>
      match infer ctx p1, infer ctx p2 with
      | some q1, some q2 =>
        match q1.suc, q2.suc with
        | a :: d1, b :: d2 =>
          if q1.ant = q2.ant && d1 = d2 then some ⟨q1.ant, .and a b :: d1⟩ else none
        | _, _ => none
      | _, _ => none
  | .orL p1 p2 =>
      match infer ctx p1, infer ctx p2 with
      | some q1, some q2 =>
        match q1.ant, q2.ant with
        | a :: g1, b :: g2 =>
          if g1 = g2 && q1.suc = q2.suc then some ⟨.or a b :: g1, q1.suc⟩ else none
        | _, _ => none
      | _, _ => none
  | .orR1 b p =>
      if b.wf ctx then
        match infer ctx p with
        | some q =>
          match q.suc with
          | a :: rest => some ⟨q.ant, .or a b :: rest⟩
          | [] => none
        | none => none
      else none
  | .orR2 a p =>
      if a.wf ctx then
        match infer ctx p with
        | some q =>
          match q.suc with
          | b :: rest => some ⟨q.ant, .or a b :: rest⟩
          | [] => none
        | none => none
      else none
  | .allL s body w p =>
      if ctx.allows s && body.wf (ctx.push s) && w.has ctx s then
        match infer ctx p with
        | some q =>
          match q.ant with
          | inst :: rest =>
            if inst = body.subst s 0 w then some ⟨.all s body :: rest, q.suc⟩ else none
          | [] => none
        | none => none
      else none
  | .allR s body side p =>
      if ctx.allows s && body.wf (ctx.push s) && side.wf ctx then
        match infer (ctx.push s) p with
        | some q =>
          let lifted := side.lift s 0
          if q = ⟨lifted.ant, body :: lifted.suc⟩ then
            some ⟨side.ant, .all s body :: side.suc⟩
          else none
        | none => none
      else none
  | .exR s body w p =>
      if ctx.allows s && body.wf (ctx.push s) && w.has ctx s then
        match infer ctx p with
        | some q =>
          match q.suc with
          | inst :: rest =>
            if inst = body.subst s 0 w then some ⟨q.ant, .ex s body :: rest⟩ else none
          | [] => none
        | none => none
      else none
  | .exL s body side p =>
      if ctx.allows s && body.wf (ctx.push s) && side.wf ctx then
        match infer (ctx.push s) p with
        | some q =>
          let lifted := side.lift s 0
          if q = ⟨body :: lifted.ant, lifted.suc⟩ then
            some ⟨.ex s body :: side.ant, side.suc⟩
          else none
        | none => none
      else none
  | .comp elem phi =>
      if ctx.allows (.set elem) && phi.wf (ctx.push elem) then
        some ⟨[], [compFormula elem phi]⟩
      else none
  | .ext elem =>
      if ctx.allows (.set elem) then
        some ⟨[], [extFormula elem]⟩
      else none
  | .ind phi =>
      if ctx.allows .nat && phi.wf (ctx.push .nat) then
        some ⟨[], [indFormula phi]⟩
      else none
  | .eqRefl s t =>
      if ctx.allows s && t.has ctx s then
        some ⟨[], [.eq s t t]⟩
      else none
  | .eqSubst s t1 t2 phi =>
      if ctx.allows s && t1.has ctx s && t2.has ctx s && phi.wf (ctx.push s) then
        some ⟨[.eq s t1 t2, phi.subst s 0 t1], [phi.subst s 0 t2]⟩
      else none
  | .pa ax =>
      if ctx.allows .nat then
        some ⟨[], [ax.formula]⟩
      else none

/-! ### 5. Derived helpers and `letSet` surface elaboration -/

/-- Weaken a proof with a list of extra antecedents (on the left) and succedents (on the right). -/
def Pf.wkManyL (gs : List Fm) (p : Pf) : Pf :=
  gs.foldr Pf.wkL p

def Pf.wkManyR (ds : List Fm) (p : Pf) : Pf :=
  ds.foldr Pf.wkR p

/-- Weakens `[] ⊢ [f]` to `side.ant ⊢ f :: side.suc`. -/
def Pf.wkAxiom (side : Seq) (axPf : Pf) : Pf :=
  Pf.wkManyL side.ant (side.suc.foldr (fun d acc => .unfocusR 1 (.wkR d acc)) axPf)

/-- Surface generative comprehension binder:
`letset C, spec = { x : elem | phi } in body`
Elaborated via `cut`, `comp`, and `exL` with the exact non-escape check. -/
def Pf.letSet (elem : SortTy) (phi : Fm) (side : Seq) (body : Pf) : Pf :=
  .cut (compFormula elem phi)
    (Pf.wkAxiom side (.comp elem phi))
    (.exL (.set elem) (specFormula elem phi) side body)

/-- `compIntro`: given `spec :: Γ ⊢ phi[w] :: Δ`, produces `spec :: Γ ⊢ (w ∈ C) :: Δ`
for `C = setVar elem cIdx` using `spec = specFormula elem phi` (lifted appropriately).
Provided as a pure proof combinator (no extra axiom). -/
def Pf.iffElimR (a b : Fm) (side : Seq) (pIff : Pf) (pB : Pf) : Pf :=
  -- From `Γ ⊢ (a ↔ b) :: Δ` and `Γ ⊢ b :: Δ`, derive `Γ ⊢ a :: Δ`.
  .cut (.imp b a)
    (.cut (.iff a b) pIff (.andL2 (.imp a b) (Pf.wkManyL side.ant (Pf.wkManyR side.suc (.id (.imp b a))))))
    (.impL pB (Pf.wkManyL side.ant (Pf.wkManyR side.suc (.id a))))

end Z3Source
