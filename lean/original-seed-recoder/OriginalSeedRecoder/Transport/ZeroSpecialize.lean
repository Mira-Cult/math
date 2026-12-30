import OriginalSeedRecoder.Transport.ZeroSpecialRow

/-! All-model specialization of a static certificate. No universal
quantifier over future terms, substitutions or model elements occurs
in the induction invariant: the three dynamic parameters and the
whole checking context are ordinary arithmetic coordinates. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open BoolCode (either no)
variable {M : Type} [Ops M] [Model M]

def cutN (K : Channels) (e c T i v : M) :=
  either (no (changeN (namesOf e) T i v)) (either (no (judged K e c))
    (typedN K (dOf e) T (slots (typesOf e) i v) (ticketOf e)
      (machine.plug (outOf e) i v) (special c i v)))

def cutAll (K : Channels) (x p : M) :=
  cutN K (F p) x (F (G p)) (F (G (G p))) (G (G (G p)))

def indexLeft (x p : M) :=
  let h := head x
  let k := kOf h
  pairN (leftScope h (F p)) (pairN (childNames k (F (G p)))
    (pairN (childIndex k (F (G (G p)))) (G (G (G p)))))
def indexRight (x p : M) := pairN (rightScope (head x) (F p)) (G p)

theorem cutN_iff {K : Channels} {e c T i v : M} :
    cutN K e c T i v = O ↔ atCut K e c T i v := by
  simp only [cutN,BoolCode.either_iff,BoolCode.no_iff,atCut,Typed,Change]
  exact ⟨fun h x y => (h.resolve_left (fun n => n x)).resolve_left (fun n => n y),
    fun h => Classical.or_iff_not_imp_left.mpr (fun x =>
      Classical.or_iff_not_imp_left.mpr (fun y => h (Classical.byContradiction x)
        (Classical.byContradiction y)))⟩

@[omega_quote] theorem qZcutN (K : Channels) (e c T i v : PR 1) (u : M) :
    at1 (cutN K e c T i v) u =
    cutN K (at1 e u) (at1 c u) (at1 T u) (at1 i u) (at1 v u) := by
  simp only [cutN,changeN,omega_quote]

theorem allCuts {K : Channels} (u : Preserves K M) (x p : M) : cutAll K x p = O := by
  refine byNodes (fun x p => cutAll K x p = O)
    ⟨cutAll K (F sym) (G sym),?_⟩ indexLeft indexRight
    ⟨indexLeft (F sym) (G sym),?_⟩ ⟨indexRight (F sym) (G sym),?_⟩ ?_ ?_ x p
  · intro y;simp only [cutAll,sym,omega_quote]
  · intro y;simp only [indexLeft,childNames,sym,omega_quote]
  · intro y;simp only [indexRight,sym,omega_quote]
  · intro e;unfold cutAll
    apply cutN_iff.mpr
    intro _ bad
    have b : judged K (F e) Z = Z := by
      rw [judged,Recursor.leaf]
      simp only [staticCheck,omega_quote]
    rw [b] at bad;exact False.elim (Equations.nz _ bad.symm)
  · intro h l r e hl hr
    simp only [cutAll,cutN_iff,indexLeft,indexRight,tagTree,fstPair,sndPair] at hl hr ⊢
    have w := specializeBranch u (dOf (F e)) (namesOf (F e)) (typesOf (F e))
      (ticketOf (F e)) (outOf (F e)) (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h)
      l r (F (G e)) (F (G (G e))) (G (G (G e))) hl hr
    rw [showScope,showMark] at w;exact w

theorem Typed.plug {K : Channels} (u : Preserves K M) {d D g p t c T i v : M}
    (a : Typed K d D g p t c) (b : Change D T i v) :
    Typed K d T (slots g i v) p (machine.plug t i v) (special c i v) := by
  have w := allCuts u c (pairN (scope d D g p t) (pairN T (pairN i v)))
  simp only [cutAll,fstPair,sndPair,cutN_iff,atScope] at w
  exact w b a

theorem Typed.openA {K : Channels} (u : Preserves K M) {d g p a b c i : M}
    (f : Typed K d (consN O Z) (consN a (weak g)) p b c)
    (n : Neat g) (v : Numeric Z i) :
    Typed K d Z (consN (opened a i) g) p (opened b i) (special c Z i) := by
  have h := f.plug u (.point v.closed)
  rw [slotsCons,openWeak n] at h;exact h

theorem Typed.openU {K : Channels} (u : Preserves K M) {d g p a c : M}
    (f : Typed K d (consN Z Z) (lift (weak g)) p a c)
    (n : Neat g) (m : Movable g) (i : M) :
    Typed K d Z (lift g) p (opened a i) (special c Z i) := by
  have h := f.plug u (.name i)
  rw [slotsLift m.weakOf,openWeak n] at h;exact h

#print axioms Typed.plug
#print axioms Typed.openA
#print axioms Typed.openU
end Aperture.PRA.Finite.Expr
