import OperationalCommon.WOCursor.StockSponsorLiveWOCursor


/-!
**Search terms** · explicit focused cut-free rules for graph demand. The tree
measures number openings. ExLω is the standard-numeral left rule,
sound for standard numbers. Ground refutation is a finitarily admissible
arithmetic leaf. The two premises of andR at a ground answer contain
no further queries.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Names (numeral)

variable {k : Nat}

inductive Normal (k : Nat) : Ctx → Z3Source.Seq → Tree Nat → Prop where
  | id {c a} : Fm.wf c a = true → Normal k c ⟨[a],[a]⟩ .leaf
  | refute {p x y} : 2 ≤ k → test p y x ≠ 1 →
      Normal k (context k) ⟨[],[negated p x y]⟩ .leaf
  | wkL {c a xs ys t} : Fm.wf c a = true → Normal k c ⟨xs,ys⟩ t →
      Normal k c ⟨a::xs,ys⟩ t
  | unfocusL {c a xs ys t n l} : insertAt? n a xs = some l → Normal k c ⟨a::xs,ys⟩ t →
      Normal k c ⟨l,ys⟩ t
  | ctrL {c a xs ys t} : Normal k c ⟨a::a::xs,ys⟩ t → Normal k c ⟨a::xs,ys⟩ t
  | andL1 {c a b xs ys t} : Fm.wf c b = true → Normal k c ⟨a::xs,ys⟩ t →
      Normal k c ⟨.and a b::xs,ys⟩ t
  | andR {c a b xs ys} : Normal k c ⟨xs,a::ys⟩ .leaf → Normal k c ⟨xs,b::ys⟩ .leaf →
      Normal k c ⟨xs,.and a b::ys⟩ .leaf
  | impR {c a b xs ys t} : Normal k c ⟨a::xs,b::ys⟩ t →
      Normal k c ⟨xs,.imp a b::ys⟩ t
  | allR {c s a t} : Ctx.allows c s = true → Fm.wf (c.push s) a = true →
      Normal k (c.push s) ⟨[],[a]⟩ t → Normal k c ⟨[],[.all s a]⟩ t
  | allL {c s a w xs ys t} : Ctx.allows c s = true → Fm.wf (c.push s) a = true →
      Tm.has c s w = true → Normal k c ⟨a.subst s 0 w::xs,ys⟩ t →
      Normal k c ⟨.all s a::xs,ys⟩ t
  | exR {c s a w xs ys t} : Fm.wf c (.ex s a) = true → Tm.has c s w = true →
      Normal k c ⟨xs,a.subst s 0 w::ys⟩ t → Normal k c ⟨xs,.ex s a::ys⟩ t
  | exLOmega {c a xs ys f} : Fm.wf c (.ex .nat a) = true →
      Z3Source.Seq.wf c ⟨xs,ys⟩ = true →
      (∀ x, Normal k c ⟨a.subst .nat 0 (.num (numeral x)) :: xs,ys⟩ (f x)) →
      Normal k c ⟨.ex .nat a::xs,ys⟩ (.node f)

namespace Normal

theorem swap {c a b xs ys t} (h : Normal k c ⟨a::b::xs,ys⟩ t) :
    Normal k c ⟨b::a::xs,ys⟩ t := .unfocusL (n := 1) rfl h

theorem third {c a b d xs ys t} (h : Normal k c ⟨a::b::d::xs,ys⟩ t) :
    Normal k c ⟨b::d::a::xs,ys⟩ t := .unfocusL (n := 2) rfl h

theorem witness (g : 2 ≤ k) (p : PR 2) (n x y : Nat) (bad : test p y x ≠ 1) :
    Normal k (context k) (Cursor.goal p (.edge n x y)) .leaf := by
  have a : (Fm.ex .nat (firstBody p)).wf (context k) = true := (scope g p).2
  have b : (Fm.ex .nat (secondBody p n)).wf (context k) = true := instanceOK g n a
  have c : (Fm.ex .nat (thirdBody p n x)).wf (context k) = true := instanceOK g x b
  apply exR a (witnessOK g n)
  apply exR b (witnessOK g x)
  apply exR c (witnessOK g y)
  rw [instantiate]
  have l := entryOK g n x
  have r := entryOK g (n+1) y
  have w := packetOK g
  exact .andR (.wkL r (.wkL w (.id l))) (.andR
    (swap (.wkL w (swap (.wkL l (.id r)))))
    (.wkL r (.wkL w (.wkL l (.refute g bad)))))

theorem restore (g : 2 ≤ k) (p : PR 2) (c : Cursor) {t}
    (h : Normal k (context k) (c.side p) t) : Normal k (context k) (c.goal p) t := by
  cases c with
  | start => exact h
  | first x => exact swap h
  | edge n x y => exact third (.wkL (entryOK g n x) (swap h))

theorem request (g : 2 ≤ k) (p : PR 2) (c : Cursor) {f}
    (h : ∀ y, Normal k (context k) ((c.read y).goal p) (f y)) :
    Normal k (context k) (c.goal p) (.node f) := by
  have a := Cursor.parts g
  apply restore g
  apply ctrL
  apply andL1 a.2
  apply allL (natOK g) a.1 (witnessOK g c.index)
  rw [Cursor.instanceAt]
  apply exLOmega (Cursor.cellOK g _) (Cursor.sideOK g p c)
  intro x
  rw [Cursor.instantiateAt,← Cursor.reply]
  exact h x

theorem outer (g : 2 ≤ k) (p : PR 2) {t}
    (h : Normal k (context k) (Cursor.goal p .start) t) :
    Normal k (Ctx.empty k) ⟨[],[sentence p]⟩ t :=
  .allR (realOK g) (bodyOK g p) (.impR h)

end Normal

end StockSponsor.Live.WOEditor
