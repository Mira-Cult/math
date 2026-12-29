import NativeOneAskOrder
import NativeValueRootStock
namespace NativeLongAsk.FinitePlan.Numeric

open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress

noncomputable section

def imageRange (B : Base) (G : Nat) (p : PR 1) (x : Q B) :=
  ∃ i : NumTm, ∃ t : NumTm, B.table.truth (record G i t) ∧ Aperture.PRA.at1 p (Numerics.lit B t) = x

def fiberRange (B : Base) (G : Nat) (p r : PR 1) (c x : Q B) :=
  ∃ i : NumTm, ∃ t : NumTm, B.table.truth (record G i t) ∧
    Aperture.PRA.at1 p (Numerics.lit B t) = c ∧ Aperture.PRA.at1 r (Numerics.lit B t) = x

theorem imagePredicate (B : Base) (G : Nat) (p : PR 1) : Predicate B (imageRange B G p) := by
  unfold Predicate imageRange
  refine Form.some (s := .nat) (F := fun i (y : NumTm × Unit) => ∃ t : NumTm,
    B.table.truth (record G i t) ∧ Aperture.PRA.at1 p (Numerics.lit B t) = Numerics.lit B y.1) B.low ?_
  refine Form.some (s := .nat) (F := fun t (y : NumTm × (NumTm × Unit)) =>
    B.table.truth (record G y.1 t) ∧ Aperture.PRA.at1 p (Numerics.lit B t) = Numerics.lit B y.2.1) B.low ?_
  apply Form.conj
  · exact Form.mem (s:=.nat) B.table B.enough
      (Atom.pair ((Atom.fresh .nat (ext .nat base)).old) (Atom.fresh .nat _))
      (((root.next .nat).next .nat).next .nat (.set .nat) G)
  · exact same ((Term.here B _).one p) ((Term.here B base).old.old)

theorem fiberPredicate (B : Base) (G : Nat) (p r : PR 1) (c : Q B) :
    Predicate B (fiberRange B G p r c) := by
  unfold Predicate fiberRange
  refine Form.some (s := .nat) (F := fun i (y : NumTm × Unit) => ∃ t : NumTm,
    B.table.truth (record G i t) ∧ Aperture.PRA.at1 p (Numerics.lit B t) = c ∧
    Aperture.PRA.at1 r (Numerics.lit B t) = Numerics.lit B y.1) B.low ?_
  refine Form.some (s := .nat) (F := fun t (y : NumTm × (NumTm × Unit)) =>
    B.table.truth (record G y.1 t) ∧ Aperture.PRA.at1 p (Numerics.lit B t) = c ∧
    Aperture.PRA.at1 r (Numerics.lit B t) = Numerics.lit B y.2.1) B.low ?_
  apply Form.conj
  · exact Form.mem (s:=.nat) B.table B.enough
      (Atom.pair ((Atom.fresh .nat (ext .nat base)).old) (Atom.fresh .nat _))
      (((root.next .nat).next .nat).next .nat (.set .nat) G)
  · apply Form.conj
    · exact same ((Term.here B _).one p) (((Term.fixed (root.next _) c).old).old)
    · exact same ((Term.here B _).one r) ((Term.here B base).old.old)

theorem graphStep (B : Base) (G : Nat) (ord : PR 2)
    (h : Chain B.table ord G) (i t : NumTm) (ht : B.table.truth (record G i t)) :
    ∃ u : NumTm, B.table.truth (record G i.succ u) ∧
      Aperture.PRA.at2 ord (Numerics.lit B u) (Numerics.lit B t) = Aperture.PRA.O := by
  obtain ⟨u,hu⟩ := h.1.1 i.succ
  have hrel := h.2 i t u ht hu
  have he := (correct (B:=B) (p:=ord)
    (xs:=terms u (terms t Fin.elim0)) (y:=NumTm.zero.succ)).mp hrel
  rw [liftArgs,liftArgs,lit_next,lit_zero] at he
  have he0 : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [he0] at he
  refine ⟨u,hu,?_⟩
  rw [Aperture.PRA.O,praSucc,praZero]
  exact he

/-- Reusable same-sort lexicographic order derivability: a literal
arithmetical relation on numbers that admits two PR descending keys
has no source-internal descending set graph. -/
theorem lexHenkinTerminates (M : Henkin 2) (ord : PR 2) (p r : PR 1)
    (hd : let B : Base := ⟨2,by decide,M⟩
      ∀ a b : Q B, Aperture.PRA.at2 ord a b = Aperture.PRA.O →
        Aperture.PRA.at1 p a < Aperture.PRA.at1 p b ∨
          Aperture.PRA.at1 p a = Aperture.PRA.at1 p b ∧ Aperture.PRA.at1 r a < Aperture.PRA.at1 r b) :
    Terminates M ord := by
  by_cases hterm : Terminates M ord
  · exact hterm
  exfalso
  obtain ⟨G,hg⟩ := chain.mp hterm
  let B : Base := ⟨2,by decide,M⟩
  have none : ∀ a : Q B, ¬ imageRange B G p a := by
    apply strongQ (P:=fun a : Q B => ¬ imageRange B G p a) (Form.neg (imagePredicate B G p))
    intro a ih h
    have fiberNone : ∀ b : Q B, ¬ fiberRange B G p r a b := by
      apply strongQ (P:=fun b : Q B => ¬ fiberRange B G p r a b) (Form.neg (fiberPredicate B G p r a))
      intro b ihb hb
      obtain ⟨i,t,ht,ep,er⟩ := hb
      obtain ⟨u,hu,he⟩ := graphStep B G ord hg i t ht
      rcases hd _ _ he with e|⟨e1,e2⟩
      · rw [ep] at e
        exact ih _ e ⟨i.succ,u,hu,rfl⟩
      · rw [ep] at e1
        rw [er] at e2
        exact ihb _ e2 ⟨i.succ,u,hu,e1,rfl⟩
    obtain ⟨i,t,ht,ep⟩ := h
    exact fiberNone (Aperture.PRA.at1 r (Numerics.lit B t)) ⟨i,t,ht,ep,rfl⟩
  obtain ⟨t,ht⟩ := hg.1.1 .zero
  exact none (Aperture.PRA.at1 p (Numerics.lit B t)) ⟨.zero,t,ht,rfl⟩


/-- Historical encTy/encTerm encodings for the polymorphic Church
integer type, identity on that type, and one genuine observer query. -/
def cnCode : Nat := forkLit 0 (forkLit
  (forkLit arrow0Code (forkLit arrow0Code (atomLit 1))) (atomLit 2))
def idCode : Nat := forkLit cnCode (forkLit var0Code (atomLit 1))
def oneAskCode : Nat := forkLit idCode (atomLit 5)

theorem oneAskShape {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X] :
    tagN (Aperture.PRA.lit oneAskCode : X) = Aperture.PRA.lit 5 ∧
      idShape (l (Aperture.PRA.lit oneAskCode : X)) := by
  unfold oneAskCode
  rw [← modelForkLit,← modelAtomLit,unaryTag,leftFork]
  refine ⟨rfl,?_⟩
  unfold idCode
  rw [← modelForkLit,← modelForkLit,← modelAtomLit]
  unfold idShape
  rw [binaryTag,rightFork,leftFork]
  unfold var0Code
  rw [← modelForkLit]
  change Aperture.PRA.lit 1 = Aperture.PRA.lit 1 ∧
    tagN (forkN Aperture.PRA.Z Aperture.PRA.Z : X) = Aperture.PRA.lit 0 ∧
      half (l (forkN Aperture.PRA.Z Aperture.PRA.Z : X)) = Aperture.PRA.Z
  rw [show (Aperture.PRA.Z:X) = dbl Aperture.PRA.Z from (by unfold dbl; rw [Aperture.PRA.addZ])]
  rw [unaryTag,leftFork,halfEven]
  refine ⟨rfl,rfl,?_⟩
  unfold dbl
  rw [Aperture.PRA.addZ]

@[irreducible] def oneAskOrder (qu tf cf : PR 1) : PR 2 :=
    beforeCodePR (nativeInterface (macroPR qu sourceRelPR) tf cf) oneAskCode

@[irreducible] def oneAskPhase (qu tf cf : PR 1) : PR 1 :=
  askPhasePR (nativeInterface (macroPR qu sourceRelPR) tf cf) oneAskCode

@[irreducible] def oneAskKey (qu tf cf : PR 1) : PR 1 :=
  askKeyPR (nativeInterface (macroPR qu sourceRelPR) tf cf) oneAskCode

theorem oneAskHenkinTerminates (M : Henkin 2) (qu tf cf : PR 1) :
    Terminates M (oneAskOrder qu tf cf) := by
  apply lexHenkinTerminates M (oneAskOrder qu tf cf) (oneAskPhase qu tf cf) (oneAskKey qu tf cf)
  dsimp only
  intro a b h
  rw [oneAskOrder] at h
  rw [oneAskPhase,oneAskKey]
  have hs := oneAskShape (X:=Q ⟨2,by decide,M⟩)
  rcases askBefore qu tf cf oneAskCode a b hs.1 hs.2 h with e|⟨e1,e2⟩
  · exact .inl ((praLtBridge _ _).mp e)
  · exact .inr ⟨e1,(praLtBridge _ _).mp e2⟩

/-- Same-grade original-source derivability for all internal paths
of ask (λ n : CN. n), including arbitrary nonstandard replies.
No operational calibration, restricted strategy, or semantic soundness
premise is passed to the theorem. -/
theorem oneAskRootStock (qu tf cf : PR 1) :
    ∃ p : Pf, infer (Ctx.empty 2) p = some ⟨[],[WO (formula (oneAskOrder qu tf cf))]⟩ :=
  (iffStock (oneAskOrder qu tf cf) (by decide : 2 ≤ 2)).mpr
    (fun M => oneAskHenkinTerminates M qu tf cf)

#print axioms oneAskShape
#print axioms lexHenkinTerminates
#print axioms oneAskRootStock
end
end NativeLongAsk.FinitePlan.Numeric
