import FiniteOrderAnalysis.Internal.ApertureDiagramGraph
import FiniteOrderAnalysis.Internal.ApertureTopCertificate

/-! Arithmetic needed for the represented recursor. The pairing
lemma is recovered by soundness of a concrete stock proof, not
by arithmetic on standard Lean indices. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram
variable {k n : Nat} {M : Henkin k} {x y z i j : NumTm}

def tag (x y : NumTm) : NumTm := .add (.mul (.add x y) (.add x y)) x

theorem Equal.refl (g : 2 ≤ k) (x : NumTm) : Equal M x x := by
  have h : Shape k (.eqN x x) := ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) g,rfl,rfl⟩
  obtain ⟨c,l,u⟩ := h.ready
  simp only [Fm.eqN,Fm.wf,Bool.and_eq_true] at u
  exact (M.laws l).eqR u.1.1 u.2

theorem Equal.symm (g : 2 ≤ k) (e : Equal M x y) : Equal M y x :=
  replaceTerm (P := fun z => Equal M z x) g
    (Defined.eq M g (.var 0) (.param x)) e (Equal.refl g x)

theorem Equal.trans (g : 2 ≤ k) (e : Equal M x y) (f : Equal M y z) : Equal M x z :=
  replaceTerm (P := fun a => Equal M x a) g
    (Defined.eq M g (.param x) (.var 0)) f e

theorem Equal.atNext (g : 2 ≤ k) (e : Equal M x y) : Equal M x.succ y.succ :=
  replaceTerm (P := fun a => Equal M x.succ a.succ) g
    (Defined.eq M g (.param x.succ) (.next (.var 0))) e (Equal.refl g x.succ)

theorem Equal.tagged (g : 2 ≤ k) (e : Equal M x i) (f : Equal M y j) :
    Equal M (tag x y) (tag i j) := by
  have a : Computed 1 (fun w => .add (w 0) y) := .add (.var 0) (.param y)
  have b : Computed 1 (fun w => .add i (w 0)) := .add (.param i) (.var 0)
  have q := replaceTerm (P := fun w => Equal M (tag x y) (tag w y)) g
    (Defined.eq M g (.param _) (.add (.mul a a) (.var 0))) e (Equal.refl g _)
  exact replaceTerm (P := fun w => Equal M (tag x y) (tag i w)) g
    (Defined.eq M g (.param _) (.add (.mul b b) (.param i))) f q

theorem typedPair (g : 2 ≤ k) :
    LK.needPair.wf (Ctx.empty k) = true ∧
      infer (Ctx.empty k) LK.first = some ⟨[],[LK.needPair]⟩ := by
  induction g with
  | refl => exact ⟨by decide +kernel,LK.checkedPair⟩
  | @step n _ h =>
    have w := Fm.wf_embedNext h.1
    have u := infer_embedNext h.2
    simpa only [Ctx.empty,Ctx.embedNext,List.replicate_succ'] using And.intro w u

theorem strip3 (x y : NumTm) : slot 2 ((y.lift 0).lift 0)
    (((x.lift 0).lift 0).lift 0) = (x.lift 0).lift 0 := by
  rw [raised,strip2]

theorem tagInjective (M : Henkin k) (g : 2 ≤ k) :
    ∀ x y i j, Equal M (tag x y) (tag i j) → Equal M x i ∧ Equal M y j := by
  have w := typedPair g
  have t := justified M (show (Ctx.empty k).length = k by simp [Ctx.empty]) w.1 w.2
  have s : Says M LK.needPair (∀ x y i j, Equal M (tag x y) (tag i j) →
      Equal M x i ∧ Equal M y j) := by
    apply Says.everyN
    intro a
    apply Says.everyN
    intro b
    apply Says.everyN
    intro u
    apply Says.everyN
    intro v
    let A := slot 0 v (slot 1 (u.lift 0)
      (slot 2 ((b.lift 0).lift 0) (((a.lift 0).lift 0).lift 0)))
    let B := slot 0 v (slot 1 (u.lift 0) ((b.lift 0).lift 0))
    let I := slot 0 v (u.lift 0)
    change Says M (.imp (.eqN (tag A B) (tag I v))
      (.and (.eqN A I) (.eqN B v))) _
    simp only [A,B,I,strip3,strip2,strip]
    exact Says.arr (.same _) (Says.conj (.same _) (.same _))
  exact (s ⟨_,by simp [Ctx.empty],w.1⟩).mp t

theorem Equal.before (g : 2 ≤ k) (e : Equal M x.succ y.succ) : Equal M x y := by
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  have n : (Ctx.empty k).allows .nat = true := by
    simp only [Ctx.allows,l,SortTy.level,decide_eq_true_eq]; omega
  have h : Says M PAAxiom.succInj.formula
      (∀ a b : NumTm, Equal M a.succ b.succ → Equal M a b) := by
    apply Says.everyN
    intro a
    apply Says.everyN
    intro b
    change Says M (.imp (.eqN (slot 0 b (a.lift 0)).succ b.succ)
      (.eqN (slot 0 b (a.lift 0)) b)) _
    rw [strip]
    exact Says.arr (.same _) (.same _)
  exact (h ⟨_,l,paFits n _⟩).mp ((M.laws l).pa n _) x y e

theorem notZero (M : Henkin k) (g : 2 ≤ k) : ∀ x : NumTm, ¬Equal M x.succ .zero := by
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  have n : (Ctx.empty k).allows .nat = true := by
    simp only [Ctx.allows,l,SortTy.level,decide_eq_true_eq]; omega
  have h : Says M PAAxiom.succNeZero.formula (∀ a : NumTm, ¬Equal M a.succ .zero) := by
    apply Says.everyN
    intro a
    exact Says.neg (.same (.eqN a.succ .zero))
  exact (h ⟨_,l,paFits n _⟩).mp ((M.laws l).pa n _)

theorem Graph.output {p : PR n} {xs : Terms n}
    (h : Graph M p xs x) (g : 2 ≤ k) (e : Equal M x y) : Graph M p xs y :=
  replaceTerm (P := fun z => Graph M p xs z) g
    (Defined.graph M g p (fun _ => .param _) (.var 0)) e h

theorem Graph.input {p : PR n} {xs ys : Terms n} (h : Graph M p xs x) (g : 2 ≤ k)
    (e : ∀ t, Equal M (xs t) (ys t)) : Graph M p ys x := by
  let mix (r : Nat) : Terms n := fun i => if i.val < r then ys i else xs i
  have a (r) (b : r ≤ n) : Graph M p (mix r) x := by
    induction r with
    | zero => simpa [mix] using h
    | succ r j =>
      let t : Fin n := ⟨r,b⟩
      let zs (w : NumTm) : Terms n := fun i => if i = t then w else mix r i
      have body : Unary M (fun w => Graph M p (zs w) x) := by
        apply Defined.graph M g p _ (.param x)
        intro i
        by_cases a : i = t
        · simp only [zs,a,ite_true]; exact .var 0
        · simp only [zs,a,ite_false]; exact .param _
      have l : zs (xs t) = mix r := by
        funext i
        by_cases a : i = t
        · subst i; simp [zs,t,mix]
        · simp [zs,a]
      have v : zs (ys t) = mix (r+1) := by
        funext i
        by_cases a : i = t
        · subst i; simp [zs,t,mix]
        · have u : i.val ≠ r := fun z => a (Fin.ext z)
          simp only [zs,mix,ite_eq_right a,show i.val < r+1 ↔ i.val < r by omega]
      rw [←v]
      apply replaceTerm g body (e t)
      rw [l]; exact j (Nat.le_of_succ_le b)
  have endEq : mix n = ys := by funext i; simp [mix]
  rw [←endEq]; exact a _ (Nat.le_refl _)

end Aperture.Names

