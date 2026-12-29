import GuardedSequent.Semantics.Translate
import GuardedSequent.Certificate.Printer
import GuardedSequentEditor.Occurrence.Envelope
import SourceProofTransport.Source.StockCanonicalSpec

/-! Independent, unrun Comp consequence of the ground shift theorem.
The typed ground target lemma does not assume the witness is canonical.
The source-parametric endpoint states the exact lone lift equation imported
from the generic ground-source proof, rather than repeating that proof.
No Stock normalizer, semantic coercion, runtime or funding. -/
namespace StockCompGroundPlug
open Z3Source RichGentzen RichGentzen.Signed

theorem up_inert {k : Nat} {Γ : List Nat} {t : E} {κ : Kind}
    (h : OK k Γ t κ) (d : Nat) (hd : Γ.length ≤ d) : E.up d t = t := by
  induction h generalizing d with
  | @slot Γ j s g _ =>
    have lj := (List.getElem?_eq_some_iff.mp g).choose
    simp [E.up, show j < d by omega]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.up, ih d hd]
  | abs _ _ ih | all _ _ ih => simp [E.up, ih _ (Nat.succ_le_succ hd)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.up, ih d hd, jh d hd]

theorem lower_pair_ok {k : Nat} {s : SortTy}
    (hk : 1 < k) (hs : s.level < k) :
    OK k [s.level,s.level] (E.equality s (.slot 1) (.slot 0)) .fm := by
  let B := RichGentzen.plain k
  let x := (OT.first B (s := s) hs).push (t := s) hs
  let y := OT.first (B.more s hs) (s := s) hs
  exact (OT.eqGuard hk hs x y).wf

/-- Good's relation shell binds two lower-sort observables. Literal plug
inserts w at depth 2; written Good(w) uses w.up2. Equal only by ground
inertness, not by a substitution convention about escaping slots. -/
theorem good_plug {k : Nat} {s : SortTy} {w : E} (hk : 1 < k)
    (hs : s.level < k) (hw : OK k [] w (.obj ((.set s : SortTy).level))) :
    E.plug w 0 (E.guard (.set s) (.slot 0)) = E.guard (.set s) w := by
  have hu : E.up 0 w = w := up_inert hw 0 (by simp)
  have hq : E.plug w 2 (E.equality s (.slot 1) (.slot 0)) =
      E.equality s (.slot 1) (.slot 0) :=
    (lower_pair_ok hk hs).plug_inert w 2 (by simp)
  simp [E.guard,E.equality,E.arr,E.iff,E.plug,E.up2,E.up,hu,hq]

def shell (s : SortTy) (g a : E) : E :=
  .conj (E.guard (.set s) (.slot 0))
    (.all s.level (.arr g (.iff (.ap (.slot 1) (.slot 0)) a)))

/-- Unlike Good, Spec puts the witness under only one element binder:
the only substituted member head was slot 1. Both unary inputs are inert
there and the queried slot 0 remains untouched. -/
theorem shell_plug {k : Nat} {s : SortTy} {w g a : E} (hk : 1 < k)
    (hs : s.level < k) (hw : OK k [] w (.obj ((.set s : SortTy).level)))
    (hg : OK k [s.level] g .fm) (ha : OK k [s.level] a .fm) :
    E.plug w 0 (shell s g a) =
      .conj (E.guard (.set s) w) (.all s.level (StockCanonicalSpec.specBody w g a)) := by
  have ug := hg.plug_inert w 1 (by simp)
  have ua := ha.plug_inert w 1 (by simp)
  change E.conj (E.plug w 0 (E.guard (.set s) (.slot 0)))
      (.all s.level (E.plug w 1 (E.arr g (.iff (.ap (.slot 1) (.slot 0)) a)))) = _
  rw [good_plug hk hs hw]
  simp [StockCanonicalSpec.specBody,E.arr,E.iff,E.plug,ug,ua]

private theorem ne_set (s : SortTy) : s ≠ .set s := by
  intro e
  have q := congrArg SortTy.level e
  change s.level = s.level+1 at q
  omega

private theorem obj_var0 (ν : Names) (s : SortTy) : obj ν (Tm.var0 s) = ν s 0 := by
  cases s <;> rfl

def matAt (ν : Names) (s : SortTy) (χ : Fm) : E := form (enter ν s) χ

def matLiftAt (ν : Names) (s : SortTy) (χ : Fm) : E :=
  form (enter (enter ν (.set s)) s) (χ.lift (.set s) 0)

/-- Literal guarded translation of the original Comp formula, before
choosing any witness or collapsing the two independently checked names. -/
theorem source_shape (ν : Names) (s : SortTy) (χ : Fm) :
    form ν (compFormula s χ) =
      E.ex (s.level+1) (shell s (E.guard s (.slot 0)) (matLiftAt ν s χ)) := by
  have e : enter (enter ν (.set s)) s (.set s) 0 = .slot 1 := by
    simp [enter,Ne.symm (ne_set s),E.up]
  have z : enter (enter ν (.set s)) s s 0 = .slot 0 := by simp [enter]
  simp only [compFormula,specFormula,Fm.iff,form,shell,matLiftAt,SortTy.level]
  simp only [obj_var0]
  simp [obj,e,z,E.iff]

/-- Writing the actual ordered target extension as a data operation avoids
claiming that either Good or Spec is derivable from the other branch. -/
def packRoof (C : Br) (s : SortTy) (body w : E) : Br :=
  let U := E.all (s.level+1) (.neg body)
  [neg (E.plug w 0 body),pos (E.plug w 0 (.neg body)),pos U] ++ C

theorem canonical_parts {k : Nat} {s : SortTy} {g a w : E} {C : Br}
    (hk : 1 < k) (hs : s.level < k) (hw : OK k [] w (.obj ((.set s : SortTy).level)))
    (hg : OK k [s.level] g .fm) (ha : OK k [s.level] a .fm) :
    packRoof C s (shell s g a) w =
      [neg (.conj (E.guard (.set s) w) (.all s.level (StockCanonicalSpec.specBody w g a))),
       pos (.neg (.conj (E.guard (.set s) w) (.all s.level (StockCanonicalSpec.specBody w g a)))),
       pos (.all (s.level+1) (.neg (shell s g a)))] ++ C := by
  unfold packRoof
  change [neg (E.plug w 0 (shell s g a)),pos (.neg (E.plug w 0 (shell s g a))),
    pos (.all (s.level+1) (.neg (shell s g a)))] ++ C = _
  rw [shell_plug hk hs hw hg ha]

/-- Source-compilation cutout: the matrix-shift input is the named
ground-source lift theorem for this actual scoped environment, and the
rest produces the precise comparison in prepareRequest. -/
theorem translated_open {k : Nat} {ν : Names} {s : SortTy} {χ : Fm}
    (hk : 1 < k) (hs : s.level+1 < k)
    (ha : OK k [s.level] (matAt ν s χ) .fm)
    (shifted : matLiftAt ν s χ = matAt ν s χ) :
    let a := matAt ν s χ
    let g := E.guard s (.slot 0)
    let w := StockCanonicalSpec.witness s.level g a
    form ν (compFormula s χ) = E.ex (s.level+1) (shell s g a) ∧
    E.plug w 0 (shell s g a) =
      .conj (E.guard (.set s) w) (StockCanonicalSpec.canonicalSpec s.level g a) := by
  have hs' : s.level < k := by omega
  have hg : OK k [s.level] (E.guard s (.slot 0)) .fm :=
    ((OT.first (RichGentzen.plain k) (s := s) hs').good hk hs').wf
  have hw : OK k [] (StockCanonicalSpec.witness s.level (E.guard s (.slot 0))
        (matAt ν s χ)) (.obj ((.set s : SortTy).level)) := .abs hs (.conj hg ha)
  dsimp only
  exact ⟨by rw [source_shape,shifted],shell_plug hk hs' hw hg ha⟩

/-- The actual source envelope contains only sorted ground nominals, even
under previous evaluator-independent Fresh scopes. -/
def Nominal (ν : Names) : Prop := ∀ t i, ∃ n, ν t i = .p t.level n

private theorem pushNominal {ν : Names} (h : Nominal ν)
    (b : StockTheoryLeafEnvelope.Binder) :
    Nominal (StockNominalShells.push ν b.sort (.p b.sort.level b.nominal)) := by
  intro t i
  by_cases e : t = b.sort
  · subst t
    cases i with
    | zero => exact ⟨b.nominal,by simp [StockNominalShells.push]⟩
    | succ i =>
      obtain ⟨n,hn⟩ := h b.sort i
      exact ⟨n,by simpa [StockNominalShells.push] using hn⟩
  · obtain ⟨n,hn⟩ := h t i
    exact ⟨n,by simpa [StockNominalShells.push,e] using hn⟩

private theorem foldNominal (bs : List StockTheoryLeafEnvelope.Binder)
    (ν : Names) (h : Nominal ν) :
    Nominal (bs.foldl (fun V b =>
      StockNominalShells.push V b.sort (.p b.sort.level b.nominal)) ν) := by
  induction bs generalizing ν with
  | nil => exact h
  | cons b bs ih =>
    rw [List.foldl_cons]
    exact ih _ (pushNominal h b)

theorem sealed_nominal (bs : List StockTheoryLeafEnvelope.Binder) :
    Nominal (StockTheoryLeafEnvelope.nominal bs) :=
  foldNominal bs names (fun _ i => ⟨i,rfl⟩)

private def indexOfName : E → Nat
  | .p _ i => i
  | _ => 0

private def valued (k : Nat) (ν : Names) : Env k :=
  fun t i => RichGentzen.fresh k t (indexOfName (ν t i))

theorem typed_matrix {c : Ctx} {ν : Names} {s : SortTy} {χ : Fm}
    (hk : 1 < c.length) (hn : Nominal ν) (allow : c.allows s = true)
    (input : χ.wf (c.push s) = true) :
    OK c.length [s.level] (matAt ν s χ) .fm := by
  let ρ := valued c.length ν
  have e : namesOf ρ = ν := by
    funext t i
    obtain ⟨n,eq⟩ := hn t i
    simp [namesOf,ρ,valued,RichGentzen.fresh_tag,eq,indexOfName]
  have F : Fits (RichGentzen.plain c.length) c ν (fun _ => ρ) := by
    rw [← e]
    exact RichGentzen.baseFits ρ rfl
  have hs := RichGentzen.allowed (k := c.length) rfl allow
  exact ((F.more hs).form hk (Ctx.push_length c s) input).wf

theorem infer_inputs {c : Ctx} {s : SortTy} {χ : Fm} {q : Seq}
    (h : infer c (.comp s χ) = some q) :
    c.allows (.set s) = true ∧ χ.wf (c.push s) = true := by
  have p : (c.allows (.set s) && χ.wf (c.push s)) = true := by
    cases he : (c.allows (.set s) && χ.wf (c.push s)) with
    | false => simp [infer,he] at h
    | true => rfl
  exact Bool.and_eq_true_iff.mp p

/-- All authored nominal scopes. The only outstanding proof input is
literally the general source shift theorem, specialized to χ. -/
theorem scoped_source_open {c : Ctx} {s : SortTy} {χ : Fm} {q : Seq}
    (bs : List StockTheoryLeafEnvelope.Binder)
    (hk : 1 < c.length) (src : infer c (.comp s χ) = some q)
    (e : matLiftAt (StockTheoryLeafEnvelope.nominal bs) s χ =
      matAt (StockTheoryLeafEnvelope.nominal bs) s χ) :
    let ν := StockTheoryLeafEnvelope.nominal bs
    let a := matAt ν s χ
    let g := E.guard s (.slot 0)
    let w := StockCanonicalSpec.witness s.level g a
    form ν (compFormula s χ) = E.ex (s.level+1) (shell s g a) ∧
    E.plug w 0 (shell s g a) =
      .conj (E.guard (.set s) w) (StockCanonicalSpec.canonicalSpec s.level g a) := by
  obtain ⟨hSet,hχ⟩ := infer_inputs src
  have j := RichGentzen.allowed (k := c.length) rfl hSet
  have hs : s.level+1 < c.length := by simpa [SortTy.level] using j
  have ha := typed_matrix hk (sealed_nominal bs) (OpenWf.below hSet) hχ
  exact translated_open hk hs ha e

-- Raw Plug is not capture-avoiding for unclosed arguments. Slot0 is a
-- legitimate open Real term but cannot be inserted as a ground W here.
#guard decide (E.plug (.slot 0) 0 (E.guard (.set .nat) (.slot 0)) ≠
  E.guard (.set .nat) (.slot 0))

end StockCompGroundPlug

#print axioms StockCompGroundPlug.shell_plug
#print axioms StockCompGroundPlug.translated_open
#print axioms StockCompGroundPlug.scoped_source_open
