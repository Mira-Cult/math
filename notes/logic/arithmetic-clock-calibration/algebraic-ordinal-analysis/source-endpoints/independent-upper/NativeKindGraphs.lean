import NativeFRootStock
import FiniteOrderAnalysis.Internal.ApertureDiagramDecode
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def towerSort : Nat → SortTy
  | 0 => .nat
  | n+1 => .set (towerSort n)

def kindSort (n : Nat) : SortTy := .set (towerSort n)

theorem towerSortLevel (n : Nat) : (towerSort n).level = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [towerSort,SortTy.level,ih]

theorem kindSortLevel (n : Nat) : (kindSort n).level = n+1 := by
  simp [kindSort,SortTy.level,towerSortLevel]

theorem kindSucc (n : Nat) : kindSort (n+1) = .set (kindSort n) := rfl

def Admitted (B : Base) (n : Nat) := (kindSort n).level < B.level

theorem admittedZero (B : Base) : Admitted B 0 := B.enough

theorem admittedPrev (n : Nat) (h : Admitted B (n+1)) : Admitted B n := by
  unfold Admitted at *
  rw [kindSortLevel] at h ⊢
  omega

theorem admittedMember (n : Nat) (h : Admitted B (n+1)) : (kindSort n).level+1 < B.level := by
  exact h

def tagV (n : Nat) (A : Nat) (v : Q B) (z : Nat) :=
  Tag B.table (kindSort n) A (raw v) z

theorem witnessTagV (n : Nat) (h : Admitted B n) {Y : Type} {a : Y → Assign.Map}
    {A Z : Y → Nat} {v : Y → Q B} (_rich : Rich a) (c : Atom a (kindSort n) A)
    (tv : Aperture.Names.Mixed.Numerics.Term a v) (tz : Atom a (kindSort n) Z) :
    Form B.table a (fun y => tagV n (A y) (v y) (Z y)) := by
  have hf : Form B.table a (fun y => ∃ x : NumTm, Numerics.lit B x = v y ∧
      Tag B.table (kindSort n) (A y) x (Z y)) := by
    apply Form.some (s := .nat) B.low
    exact Form.conj (tv.emit (Lift.next _ .nat) (.fresh _ _))
      (Form.tag B.table h c.old (.fresh _ _) tz.old)
  exact hf.iffOf (fun y => ⟨fun ⟨x,hx,ht⟩ => Tag.change B.enough h ht (Same.refl h _) (lit_eq.mp (hx.trans (lit_raw _).symm)),
    fun ht => ⟨raw _,lit_raw _,ht⟩⟩)

def kindLookup (n : Nat) (F A : Nat) (v : Q B) :=
    ∃ z : Nat, Member B.table (kindSort n) z F ∧ tagV n A v z

theorem witnessKindLookup (n : Nat) (h : Admitted B (n+1)) {Y : Type} {a : Y → Assign.Map}
    {F A : Y → Nat} {v : Y → Q B} (rich : Rich a) (tf : Atom a (kindSort (n+1)) F)
    (ta : Atom a (kindSort n) A) (tv : Aperture.Names.Mixed.Numerics.Term a v) :
    Form B.table a (fun y => kindLookup n (F y) (A y) (v y)) := by
  apply Form.some (s := kindSort n) (admittedPrev n h)
  exact Form.conj (Form.mem B.table (admittedMember n h) (.fresh _ _) tf.old)
    (witnessTagV n (admittedPrev n h) (fun t n => (rich t n).old) ta.old tv.old (.fresh _ _))

def kindValid (B : Base) : Nat → Nat → Prop
  | 0, A => ClosedCandidate (B:=B) A
  | n+1, F => ∀ z : Nat, Member B.table (kindSort n) z F →
      ∃ A : Nat, kindValid B n A ∧ ∃ v : Q B, ClosedValue v ∧ tagV n A v z

theorem witnessKindValid (n : Nat) (h : Admitted B n) {Y : Type} {a : Y → Assign.Map}
    {A : Y → Nat} (rich : Rich a) (ta : Atom a (kindSort n) A) :
    Form B.table a (fun y => kindValid B n (A y)) := by
  induction n generalizing Y with
  | zero => exact witnessClosedCandidate rich ta
  | succ n ih =>
    apply Form.every (s:=kindSort n) (admittedPrev n h)
    apply Form.arr
    · exact Form.mem B.table (admittedMember n h) (.fresh _ _) ta.old
    · apply Form.some (s:=kindSort n) (admittedPrev n h)
      apply Form.conj
      · exact ih (admittedPrev n h) (fun t n => (rich t n).old.old) (.fresh _ _)
      · apply someQ
        exact Form.conj (witnessClosedValue (fun t n => (rich t n).old.old.old)
            (Aperture.Names.Mixed.Numerics.Term.here B _))
          (witnessTagV n (admittedPrev n h) (fun t n => (rich t n).old.old.old)
            (Atom.fresh (kindSort n) (ext (kindSort n) a)).old
            (Aperture.Names.Mixed.Numerics.Term.here B _) (Atom.fresh (kindSort n) a).old.old)

theorem kindValidReplace (n : Nat) (h : Admitted B n) (A A' : Nat)
    (he : Same B.table (kindSort n) A A') (ha : kindValid B n A) : kindValid B n A' :=
  Test.subst h (witnessKindValid n h (root.next _) (.fresh _ _)) he ha

theorem tagVExists (n : Nat) (h : Admitted B n) (A : Nat) (v : Q B) :
    ∃ z : Nat, tagV n A v z :=
  tagExists B.table B.enough h A (raw v)

theorem kindLookupCongr (n : Nat) (h : Admitted B (n+1)) (F A A' : Nat) (v : Q B)
    (he : Same B.table (kindSort n) A A') :
    kindLookup n F A v ↔ kindLookup n F A' v := by
  constructor
  · rintro ⟨z,hz,hv⟩
    exact ⟨z,hz,Tag.change B.enough (admittedPrev n h) hv he (Equal.refl B.enough _)⟩
  · rintro ⟨z,hz,hv⟩
    exact ⟨z,hz,Tag.change B.enough (admittedPrev n h) hv (Same.symm (admittedPrev n h) he) (Equal.refl B.enough _)⟩

theorem kindLookupReplace (n : Nat) (h : Admitted B (n+1)) (F F' A : Nat) (v : Q B)
    (he : Same B.table (kindSort (n+1)) F F') :
    kindLookup n F A v ↔ kindLookup n F' A v := by
  constructor
  · rintro ⟨z,hz,hv⟩
    exact ⟨z,Member.replace (admittedMember n h) he hz,hv⟩
  · rintro ⟨z,hz,hv⟩
    exact ⟨z,Member.replace (admittedMember n h) (Same.symm h he) hz,hv⟩

theorem kindLookupValue (n : Nat) (h : Admitted B (n+1)) (F A : Nat)
    (hF : kindValid B (n+1) F) (v : Q B) (hv : kindLookup n F A v) : ClosedValue v := by
  obtain ⟨z,hz,ht⟩ := hv
  obtain ⟨A',_,w,hw,ht'⟩ := hF z hz
  have he := (Tag.inj B.enough (admittedPrev n h) ht ht').2
  have eq : v=w := by simpa only [lit_raw] using (lit_eq.mpr he)
  exact eq ▸ hw

theorem kindSetExt (n : Nat) (h : Admitted B (n+1)) (F G : Nat)
    (hf : kindValid B (n+1) F) (hg : kindValid B (n+1) G)
    (he : ∀ A : Nat, kindValid B n A → ∀ v : Q B, kindLookup n F A v ↔ kindLookup n G A v) :
    Same B.table (kindSort (n+1)) F G := by
  have step (F G : Nat) (hf : kindValid B (n+1) F)
      (h' : ∀ A : Nat, kindValid B n A → ∀ v : Q B, kindLookup n F A v → kindLookup n G A v)
      (z : Nat) (hz : Member B.table (kindSort n) z F) :
      Member B.table (kindSort n) z G := by
    obtain ⟨A,hA,v,_,ht⟩ := hf z hz
    obtain ⟨z',hz',ht'⟩ := h' A hA v ⟨z,hz,ht⟩
    exact Member.change (admittedMember n h) (Tag.unique B.enough (admittedPrev n h) ht' ht) hz'
  exact sameSets B.table (admittedMember n h) F G (fun z =>
    ⟨step F G hf (fun A hA v => (he A hA v).mp) z,
     step G F hg (fun A hA v => (he A hA v).mpr) z⟩)

#print axioms witnessKindValid
#print axioms witnessKindLookup
#print axioms kindSetExt
end
end NativeLongAsk.FinitePlan.Numeric
