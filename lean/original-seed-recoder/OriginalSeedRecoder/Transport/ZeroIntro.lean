import OriginalSeedRecoder.Transport.ZeroRule

/-! The eight local inversions and matching introduction rules for
the PR checker. An ordinal or a global well-foundedness hypothesis is
not part of any of these rules. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open Exec (eqvLit litEq)
variable {M : Type} [Ops M] [Model M]
variable {K : Channels} {d D g p t a b i q r l z : M}

theorem row0 :
    Typed K d D g p t (tree (mark (lit 0) a b i q r) l z) ↔
    Exec.Select d (width g) p (F p) (Exec.Action.pick i) ∧
    At i g t := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,false_and,true_and,or_false]

theorem row1 :
    Typed K d D g p t (tree (mark (lit 1) a b i q r) l z) ↔
    Typed K d (consN O D) (consN a (weak g)) q b l ∧
    Exec.Select d (width g) p (F p) (Exec.Action.bind q (F q)) ∧
    t = arrow a b ∧
    Neat g ∧
    valid a ∧
    valid b ∧
    height a <ₚ d ∧
    height b <ₚ d := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,leftField,eqvLit,ite_true,ite_false,false_and,true_and,false_or,or_false]
  rfl

theorem row2 :
    Typed K d D g p t (tree (mark (lit 2) a b i q r) l z) ↔
    Typed K d (consN Z D) (lift (weak g)) q a l ∧
    Exec.Select d (width g) p (F p) (Exec.Action.bind q (F q)) ∧
    t = uni a ∧
    Neat g ∧
    Movable g ∧
    valid a ∧
    height a <ₚ d := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,leftField,eqvLit,ite_true,ite_false,false_and,true_and,false_or,or_false]
  rfl

theorem row3 :
    Typed K d D g p t (tree (mark (lit 3) a b i q r) l z) ↔
    Typed K d D g q (arrow a b) l ∧
    Typed K d D g r (opened a i) z ∧
    Exec.Select d (width g) p (F p) (Exec.Action.feed q (F q) r (F q)) ∧
    t = opened b i ∧
    Numeric D i := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,leftField,eqvLit,ite_true,ite_false,false_and,true_and,false_or,or_false]
  rfl

theorem row4 :
    Typed K d D g p t (tree (mark (lit 4) a b i q r) l z) ↔
    Typed K d D g q (uni a) l ∧
    Exec.Select d (width g) p (F p) (Exec.Action.seal q (F q) r d) ∧
    machine.normal i ∧
    K.Wires d r Z Z (opened a i) t := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,leftField,eqvLit,ite_false,false_and,true_and,false_or,or_false]
  rfl

theorem row5 :
    Typed K d D g p t (tree (mark (lit 5) a b i q r) l z) ↔
    Typed K d D g q (uni a) l ∧
    Exec.Select d (width g) p (F p) (Exec.Action.replay q (F q)) ∧
    machine.normal i ∧
    K.Moves d (Exec.gapAt O) O (opened a i) t := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,leftField,eqvLit,ite_false,false_and,true_and,false_or,or_false]
  rfl

theorem row6 :
    Typed K d D g p t (tree (mark (lit 6) a b i q r) l z) ↔
    Typed K d D g p a l ∧
    Cast D g a t i := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,leftField,eqvLit,ite_true,ite_false,false_and,true_and,false_or,or_false]
  rfl

theorem row7 :
    Typed K d D g p t (tree (mark (lit 7) a b i q r) l z) ↔
    At i g bot := by
  rw [typeAt]
  simp (config := {decide := true}) only [Claims,litEq,false_and,true_and,false_or]


theorem Typed.var (s : Exec.Select d (width g) p (F p) (Exec.Action.pick i)) (v : At i g t) :
    Typed K d D g p t (varCert i) := row0.mpr ⟨s,v⟩

theorem Typed.bindA (s : Exec.Select d (width g) p (F p) (Exec.Action.bind q (F q)))
    (n : Neat g) (v : valid a) (w : valid b) (ha : height a <ₚ d) (hb : height b <ₚ d)
    (c : Typed K d (consN O D) (consN a (weak g)) q b l) :
    Typed K d D g p (arrow a b) (bindACert a b q l) := row1.mpr ⟨c,s,rfl,n,v,w,ha,hb⟩

theorem Typed.bindU (s : Exec.Select d (width g) p (F p) (Exec.Action.bind q (F q)))
    (n : Neat g) (m : Movable g) (v : valid a) (ha : height a <ₚ d)
    (c : Typed K d (consN Z D) (lift (weak g)) q a l) :
    Typed K d D g p (uni a) (bindUCert a q l) := row2.mpr ⟨c,s,rfl,n,m,v,ha⟩

theorem Typed.feed
    (s : Exec.Select d (width g) p (F p) (Exec.Action.feed q (F q) r (F q)))
    (n : Numeric D i) (f : Typed K d D g q (arrow a b) l) (x : Typed K d D g r (opened a i) z) :
    Typed K d D g p (opened b i) (feedCert a b i q r l z) := row3.mpr ⟨f,x,s,rfl,n⟩

theorem Typed.seal
    (s : Exec.Select d (width g) p (F p) (Exec.Action.seal q (F q) r d))
    (n : machine.normal i) (u : Typed K d D g q (uni a) l)
    (w : K.Wires d r Z Z (opened a i) t) :
    Typed K d D g p t (sealCert a i q r l) := row4.mpr ⟨u,s,n,w⟩

theorem Typed.replay (s : Exec.Select d (width g) p (F p) (Exec.Action.replay q (F q)))
    (n : machine.normal i) (u : Typed K d D g q (uni a) l)
    (w : K.Moves d (Exec.gapAt O) O (opened a i) t) :
    Typed K d D g p t (replayCert a i q l) := row5.mpr ⟨u,s,n,w⟩

theorem Typed.cvt (h : Cast D g a t i) (v : Typed K d D g p a l) :
    Typed K d D g p t (castCert i a l) := row6.mpr ⟨v,h⟩

theorem Typed.absurd (h : At i g bot) : Typed K d D g p t (absurdCert i) := row7.mpr h

#print axioms Typed.bindU
#print axioms Typed.seal
end Aperture.PRA.Finite.Expr
