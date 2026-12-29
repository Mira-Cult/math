import Lean
import GuardedSequent.Certificate.Printer

/-! Opt-in draft. From this directory: `python3 check-transport.py --draft StockCanonicalSpec`.
Literal material proof for the canonical Comp specification; no Good proof,
source ownership, old-runtime coverage, or acceptance-score claim. -/

/-! Literal local canonical Comp specification, independently of witness Good
and of Native/source occurrence selection.  No use of RichGentzen.Stock.run,
a cut-bearing tree, semantic conversion, or a proof search. -/
namespace StockCanonicalSpec
open RichGentzen RichGentzen.Signed

private theorem keep {m : Signed} {C : Br} (h : m ∈ C) (x : Signed) :
    m ∈ x :: C := List.Mem.tail x h

private theorem nT {k : Nat} {C : Br} {a : E} {p : Tree}
    (m : pos (.neg a) ∈ C) (h : p.check k (neg a :: C) = true) :
    (Tree.notT a p).check k C = true := by simp [Tree.check, m, h]

private theorem nF {k : Nat} {C : Br} {a : E} {p : Tree}
    (m : neg (.neg a) ∈ C) (h : p.check k (pos a :: C) = true) :
    (Tree.notF a p).check k C = true := by simp [Tree.check, m, h]

private theorem aT {k : Nat} {C : Br} {a b : E} {p : Tree}
    (m : pos (.conj a b) ∈ C) (h : p.check k (pos a :: pos b :: C) = true) :
    (Tree.andT a b p).check k C = true := by simp [Tree.check, m, h]

private theorem aF {k : Nat} {C : Br} {a b : E} {p q : Tree}
    (m : neg (.conj a b) ∈ C) (h : p.check k (neg a :: C) = true)
    (j : q.check k (neg b :: C) = true) :
    (Tree.andF a b p q).check k C = true := by simp [Tree.check, m, h, j]

private theorem qT {k s : Nat} {C : Br} {a u : E} {p : Tree}
    (m : pos (.all s a) ∈ C) (uOK : OK k [] u (.obj s))
    (h : p.check k (pos (E.plug u 0 a) :: C) = true) :
    (Tree.allT s a u p).check k C = true := by simp [Tree.check, m, uOK.check, h]

private theorem qF {k s n : Nat} {C : Br} {a : E} {p : Tree}
    (m : neg (.all s a) ∈ C) (fresh : bound C ≤ n)
    (h : p.check k (neg (E.plug (.p s n) 0 a) :: C) = true) :
    (Tree.fresh s a n p).check k C = true := by simp [Tree.check, m, fresh, h]

private theorem bT {k s : Nat} {C : Br} {a u : E} {p : Tree}
    (m : pos (.ap (.abs s a) u) ∈ C)
    (h : p.check k (pos (E.plug u 0 a) :: C) = true) :
    (Tree.betaT s a u p).check k C = true := by simp [Tree.check, m, h]

private theorem bF {k s : Nat} {C : Br} {a u : E} {p : Tree}
    (m : neg (.ap (.abs s a) u) ∈ C)
    (h : p.check k (neg (E.plug u 0 a) :: C) = true) :
    (Tree.betaF s a u p).check k C = true := by simp [Tree.check, m, h]

private def Nominal (ρ : Nat → E) : Prop := ∀ j, ∃ s n, ρ j = .p s n
private def seed : Nat → E := fun _ => .p 0 0

private theorem nominalSeed : Nominal seed := fun _ => ⟨0, 0, rfl⟩

private theorem nominalCons {ρ : Nat → E} (h : Nominal ρ) (s n : Nat) :
    Nominal (E.cons (.p s n) ρ) := by
  intro j
  cases j with
  | zero => exact ⟨s, n, rfl⟩
  | succ j => exact h j

private theorem inertNominal {ρ : Nat → E} (h : Nominal ρ) :
    ∀ j w d, E.plug w d (ρ j) = ρ j := by
  intro j w d
  obtain ⟨s, n, e⟩ := h j
  rw [e]
  rfl

/-- Computation is on the original E subterm, never on an instantiated formula
which might have grown. Objects in App are not inspected by identity. -/
private def idGo (a : E) (ρ : Nat → E) (C : Br) : Tree :=
  match a with
  | .bot => .bot
  | .eq x y => .clashE (.hyp (E.close ρ 0 x) (E.close ρ 0 y))
  | .ap x y => .clash (E.close ρ 0 x) (E.close ρ 0 y)
  | .neg a =>
      let A := E.close ρ 0 a
      .notT A (.notF A (idGo a ρ (pos A :: neg A :: C)))
  | .conj a b =>
      let A := E.close ρ 0 a
      let B := E.close ρ 0 b
      let D := pos A :: pos B :: C
      .andT A B (.andF A B (idGo a ρ (neg A :: D)) (idGo b ρ (neg B :: D)))
  | .all s a =>
      let A := E.close ρ 1 a
      let n := bound C
      let u := E.p s n
      let A' := E.plug u 0 A
      .fresh s A n (.allT s A u
        (idGo a (E.cons u ρ) (pos A' :: neg A' :: C)))
  | _ => .bot
termination_by structural a

private theorem idGo_check (a : E) {k : Nat} :
    ∀ {Γ : List Nat} {ρ : Nat → E}, OK k Γ a .fm → Nominal ρ →
    ∀ {C : Br}, pos (E.close ρ 0 a) ∈ C → neg (E.close ρ 0 a) ∈ C →
      (idGo a ρ C).check k C = true := by
  induction a with
  | slot | p | zero | succ | add | mul | abs =>
      intro Γ ρ h
      cases h
  | bot =>
      intro Γ ρ h hρ C hp hn
      change decide (pos .bot ∈ C) = true
      exact decide_eq_true hp
  | eq x y _ _ =>
      intro Γ ρ h hρ C hp hn
      change (Tree.clashE (.hyp (E.close ρ 0 x) (E.close ρ 0 y))).check k C = true
      simp [Tree.check, Line.check, Line.ends, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hp,?_⟩
      apply decide_eq_true
      exact hn
  | ap x y _ _ =>
      intro Γ ρ h hρ C hp hn
      change (Tree.clash (E.close ρ 0 x) (E.close ρ 0 y)).check k C = true
      simpa [Tree.check, Bool.and_eq_true, decide_eq_true_eq, E.close] using And.intro hp hn
  | neg a ih =>
      intro Γ ρ h hρ C hp hn
      cases h with
      | neg ha =>
          let A := E.close ρ 0 a
          change (Tree.notT A (.notF A (idGo a ρ (pos A :: neg A :: C)))).check k C = true
          exact nT hp (nF (keep hn _) (ih ha hρ (.head _) (.tail _ (.head _))))
  | conj a b ih jh =>
      intro Γ ρ h hρ C hp hn
      cases h with
      | conj ha hb =>
          let A := E.close ρ 0 a
          let B := E.close ρ 0 b
          let D := pos A :: pos B :: C
          change (Tree.andT A B (.andF A B (idGo a ρ (neg A :: D))
            (idGo b ρ (neg B :: D)))).check k C = true
          exact aT hp (aF (keep (keep hn _) _) (ih ha hρ (.tail _ (.head _)) (.head _))
                         (jh hb hρ (.tail _ (.tail _ (.head _))) (.head _)))
  | all s a ih =>
      intro Γ ρ h hρ C hp hn
      cases h with
      | all hs ha =>
          let A := E.close ρ 1 a
          let u := E.p s (bound C)
          let A' := E.plug u 0 A
          have inst : A' = E.close (E.cons u ρ) 0 a :=
            E.beta_close ρ (inertNominal hρ) 0 u a
          change (Tree.fresh s A (bound C) (.allT s A u
            (idGo a (E.cons u ρ) (pos A' :: neg A' :: C)))).check k C = true
          refine qF hn (Nat.le_refl _) (qT (keep hp _) (OK.p hs) ?_)
          apply ih ha (nominalCons hρ s (bound C))
          · rw [← inst]
            exact .head _
          · rw [← inst]
            exact .tail _ (.head _)

/-- Ordinary signed identity for an arbitrary typed closed target formula.
Only free parameters, not escaping bound slots, may appear in the formula. -/
def identity (a : E) (C : Br) : Tree := idGo a seed C

theorem identity_check {k : Nat} {a : E} {C : Br}
    (h : OK k [] a .fm) (hp : pos a ∈ C) (hn : neg a ∈ C) :
    (identity a C).check k C = true := by
  have e : E.close seed 0 a = a := h.close_self seed 0 (by simp)
  apply idGo_check a h nominalSeed
  · rw [e]
    exact hp
  · rw [e]
    exact hn

def impContext (a b : E) (C : Br) : Br :=
  neg b :: pos a :: pos (.neg b) :: pos (.conj a (.neg b)) :: C

def impF (a b : E) (p : Tree) : Tree :=
  .notF (.conj a (.neg b)) (.andT a (.neg b) (.notT b p))

theorem impF_check {k : Nat} {a b : E} {C : Br} {p : Tree}
    (m : neg (.arr a b) ∈ C) (h : p.check k (impContext a b C) = true) :
    (impF a b p).check k C = true := by
  exact nF m (aT (by simp) (nT (by simp) h))

def witness (s : Nat) (g a : E) : E := .abs s (.conj g a)
def specBody (w g a : E) : E := .arr g (.iff (.ap w (.slot 0)) a)
def canonicalSpec (s : Nat) (g a : E) : E :=
  .all s (specBody (witness s g a) g a)

def outCore (s : Nat) (g a u : E) (C : Br) : Tree :=
  let G := E.plug u 0 g
  let A := E.plug u 0 a
  .betaT s (.conj g a) u (.andT G A
    (identity A (pos G :: pos A :: pos (.conj G A) :: C)))

theorem outCore_check {k s : Nat} {g a u : E} {C : Br}
    (aOK : OK k [] (E.plug u 0 a) .fm)
    (m : pos (.ap (witness s g a) u) ∈ C) (n : neg (E.plug u 0 a) ∈ C) :
    (outCore s g a u C).check k C = true := by
  exact bT m (aT (by simp [E.plug])
    (identity_check aOK (by simp) (by simp [n])))

def inCore (s : Nat) (g a u : E) (C : Br) : Tree :=
  let G := E.plug u 0 g
  let A := E.plug u 0 a
  let D := neg (.conj G A) :: C
  .betaF s (.conj g a) u (.andF G A (identity G (neg G :: D)) (identity A (neg A :: D)))

theorem inCore_check {k s : Nat} {g a u : E} {C : Br}
    (gOK : OK k [] (E.plug u 0 g) .fm) (aOK : OK k [] (E.plug u 0 a) .fm)
    (m : neg (.ap (witness s g a) u) ∈ C)
    (pg : pos (E.plug u 0 g) ∈ C) (pa : pos (E.plug u 0 a) ∈ C) :
    (inCore s g a u C).check k C = true := by
  exact bF m (aF (by simp [E.plug])
    (identity_check gOK (by simp [pg]) (by simp))
    (identity_check aOK (by simp [pa]) (by simp)))

def specAt (w g a u : E) : E := .arr (E.plug u 0 g) (.iff (.ap w u) (E.plug u 0 a))

private theorem plug_specBody {k r : Nat} {w : E} (h : OK k [] w (.obj r))
    (g a u : E) : E.plug u 0 (specBody w g a) = specAt w g a u := by
  have e := h.plug_inert u 0 (by simp)
  simp [specBody, specAt, E.arr, E.iff, E.plug, e]

def specCore (s : Nat) (g a u : E) (C : Br) : Tree :=
  let G := E.plug u 0 g
  let A := E.plug u 0 a
  let M := E.ap (witness s g a) u
  let L := E.arr M A
  let R := E.arr A M
  let I := E.conj L R
  let D := impContext G I C
  impF G I (.andF L R
    (impF M A (outCore s g a u (impContext M A (neg L :: D))))
    (impF A M (inCore s g a u (impContext A M (neg R :: D)))))

theorem specCore_check {k s : Nat} {g a u : E} {C : Br}
    (hg : OK k [] (E.plug u 0 g) .fm) (ha : OK k [] (E.plug u 0 a) .fm)
    (h : neg (specAt (witness s g a) g a u) ∈ C) :
    (specCore s g a u C).check k C = true := by
  simp only [specCore]
  apply impF_check h
  refine aF (.head _) (impF_check (by simp) ?_)
    (impF_check (by simp) ?_)
  · exact outCore_check ha (by simp [impContext]) (by simp [impContext])
  · exact inCore_check hg ha (by simp [impContext]) (by simp [impContext])
      (by simp [impContext])

private theorem openedOK {k s : Nat} {a u : E}
    (h : OK k [s] a .fm) (hu : OK k [] u (.obj s)) :
    OK k [] (E.plug u 0 a) .fm := by
  have old : E.close seed 1 a = a := h.close_self seed 1 (by simp)
  have e := E.beta_close seed (inertNominal nominalSeed) 0 u a
  rw [old] at e
  rw [e]
  apply h.close_aux [] [s] rfl (E.cons u seed)
  intro j t hj
  cases j with
  | zero =>
      have et : s = t := by simpa using hj
      subst t
      exact hu
  | succ j => simp at hj

/-- The exact first retained head is a negative universal. The only beta
operations occur at its two marked witness applications. -/
def buildCanonicalSpec (s : Nat) (g a : E) (C : Br) : Tree :=
  let A := specBody (witness s g a) g a
  let D := neg (canonicalSpec s g a) :: C
  let n := bound D
  let u := E.p s n
  .fresh s A n (specCore s g a u (neg (E.plug u 0 A) :: D))

theorem buildCanonicalSpec_check {k s : Nat} {g a : E} {C : Br}
    (hs : s+1 < k) (hg : OK k [s] g .fm) (ha : OK k [s] a .fm) :
    (buildCanonicalSpec s g a C).check k (neg (canonicalSpec s g a) :: C) = true := by
  let D := neg (canonicalSpec s g a) :: C
  let u := E.p s (bound D)
  let A := specBody (witness s g a) g a
  have hw : OK k [] (witness s g a) (.obj (s+1)) := .abs hs (.conj hg ha)
  have hu : OK k [] u (.obj s) := .p (by omega)
  change (Tree.fresh s A (bound D) (specCore s g a u (neg (E.plug u 0 A) :: D))).check k D = true
  refine qF (show neg (.all s A) ∈ D from List.mem_cons_self) (Nat.le_refl _) ?_
  apply specCore_check (openedOK hg hu) (openedOK ha hu)
  rw [show E.plug u 0 A = specAt (witness s g a) g a u from plug_specBody hw g a u]
  exact List.mem_cons_self

private theorem arrOK {k : Nat} {Γ : List Nat} {a b : E}
    (ha : OK k Γ a .fm) (hb : OK k Γ b .fm) : OK k Γ (.arr a b) .fm :=
  .neg (.conj ha (.neg hb))

theorem canonicalSpec_ok {k s : Nat} {g a : E}
    (hs : s+1 < k) (hg : OK k [s] g .fm) (ha : OK k [s] a .fm) :
    OK k [] (canonicalSpec s g a) .fm := by
  have hs' : s < k := by omega
  have hw : OK k [] (witness s g a) (.obj (s+1)) := .abs hs (.conj hg ha)
  have hm : OK k [s] (.ap (witness s g a) (.slot 0)) .fm :=
    .ap (hw.extend [s]) (.slot rfl hs')
  exact .all hs' (arrOK hg (.conj (arrOK hm ha) (arrOK ha hm)))

theorem buildCanonicalSpec_audit {k s : Nat} {g a : E} {C : Br}
    (hs : s+1 < k) (hg : OK k [s] g .fm) (ha : OK k [s] a .fm)
    (hC : well k C = true) :
    (buildCanonicalSpec s g a C).audit k (neg (canonicalSpec s g a) :: C) = true := by
  have w := (canonicalSpec_ok hs hg ha).check
  have wd : well k (neg (canonicalSpec s g a) :: C) = true := by
    change (decide ((canonicalSpec s g a).kind k [] = some .fm) && well k C) = true
    simp [w, hC]
  simp [Tree.audit, wd, buildCanonicalSpec_check hs hg ha]

/-- The Stock adapter must supply its exact named formula equation; neither
arbitrary typed terms nor an actual Native event are equated by this lemma. -/
theorem audit_of_exact_translation {k s : Nat} {g a translated : E} {C : Br}
    (hs : s+1 < k) (hg : OK k [s] g .fm) (ha : OK k [s] a .fm)
    (hC : well k C = true) (eqv : translated = canonicalSpec s g a) :
    (buildCanonicalSpec s g a C).audit k (neg translated :: C) = true := by
  rw [eqv]
  exact buildCanonicalSpec_audit hs hg ha hC

/-! Stable syntax quotation boundary for the checked private implementations.
The semantic declarations remain private; consumers request only an exact
owner-local resolved name, and unsupported selectors are rejected. -/
open Lean in
def internalName (n : Name) : Option Name :=
  if n == `idGo then some ``idGo else
  if n == `seed then some ``seed else
  none

open Lean in
def internalIdent (n : Name) : MacroM Ident := do
  let some name := internalName n | Macro.throwError s!"Unsupported private selector: {n}"
  pure (mkIdent name)

end StockCanonicalSpec

#print axioms StockCanonicalSpec.audit_of_exact_translation
