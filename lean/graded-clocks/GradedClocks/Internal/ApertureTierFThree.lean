import GradedClocks.Internal.ApertureTierDelivery
import GradedClocks.Internal.ApertureTypedSeed

/-! Embed the baseline two-namespace F₃ judgments into the all-grade
clock. The translation changes no pure term. In particular, the operand
of a bare specialization keeps its old family index; only its proper
parameter is new. -/
namespace Aperture.Tier.F3

open Aperture.Syntax (Proper Argument shift weaken instantiate normalize)
open Aperture.Tier.Scan (ht)
open Aperture.Pure (T)

def level (b : Bool) := if b then 1 else 0

def annotation : Proper → Ty
  | .ground => .ground
  | .var i => .var i
  | .app f x => .app 0 f (annotation x)
  | .arr u v => .arr (annotation u) (annotation v)
  | .all b u => .all (level b) (annotation u)

theorem size (u : Proper) : ht (annotation u) ≤ 5 * Syntax.size u := by
  induction u <;> simp only [annotation,ht,Syntax.size] <;> omega

def Moves (r : Rename) (p o c d p' o' : Nat) :=
  (∀ n, r 0 (shift c p n) = shift c p' n) ∧
  (∀ n, r 1 (shift d o n) = shift d o' n)

variable {r : Rename} {p o c d p' o' : Nat}

theorem upMoves {f : Nat → Nat} (e : ∀ n, f (shift c p n) = shift c p' n) :
    ∀ n, up f (shift (c+1) p n) = shift (c+1) p' n := by
  intro n
  cases n with
  | zero => simp [shift,up]
  | succ n =>
    have h (q) : shift (c+1) q (n+1) = shift c q n + 1 := by
      unfold shift; split <;> split <;> omega
    rw [h,h,up,e]

theorem Moves.real (e : Moves r p o c d p' o') :
    Moves (lift r 0) p o (c+1) d p' o' := ⟨upMoves e.1,e.2⟩

theorem Moves.family (e : Moves r p o c d p' o') :
    Moves (lift r 1) p o c (d+1) p' o' := ⟨e.1,upMoves e.2⟩

theorem adjusted (e : Moves r p o c d p' o') (u : Proper) :
    rename r (annotation (weaken p o c d u)) = annotation (weaken p' o' c d u) := by
  induction u generalizing r c d with
  | ground => rfl
  | var => simp only [weaken,annotation,rename,e.1]
  | app f x ih => simp only [weaken,annotation,rename,under,e.2,ih e]
  | arr u v l h => simp only [weaken,annotation,rename,l e,h e]
  | all b u ih =>
    cases b with
    | false => exact congrArg (Ty.all 0) (ih e.real)
    | true => exact congrArg (Ty.all 1) (ih e.family)

theorem weakId (u : Proper) (c d : Nat) : weaken 0 0 c d u = u := by
  induction u generalizing c d with
  | all b u ih => cases b <;> simp [weaken,ih]
  | _ => simp_all [weaken,shift]

theorem bumped (b : Bool) (u : Proper) :
    rename (bump (level b)) (annotation u) = annotation (Pure.bump b u) := by
  unfold Pure.bump
  rw [← adjusted (r:=bump (level b)) (p:=0) (o:=0) _ u,weakId]
  cases b <;> simp [Moves,bump,level,shift]

theorem newer0 (p o : Nat) (u : Proper) :
    operand 0 0 (annotation (weaken p o 0 0 u)) =
      annotation (weaken (p+1) o 0 0 u) := by
  apply adjusted
  simp [Moves,under,bump,shift,Nat.add_assoc]

theorem older0 (p o : Nat) (u : Proper) :
    operand 0 1 (annotation (weaken p o 0 0 u)) =
      annotation (weaken p (o+1) 0 0 u) := by
  apply adjusted
  simp [Moves,under,bump,shift,Nat.add_assoc]

theorem newer1 (p o : Nat) (u : Proper) :
    operand 1 0 (annotation (weaken p o 1 0 u)) =
      annotation (weaken (p+1) o 1 0 u) := by
  apply adjusted
  apply Moves.real
  simp [Moves,bump,shift,Nat.add_assoc]

theorem older1 (p o : Nat) (u : Proper) :
    operand 1 1 (annotation (weaken p o 1 0 u)) =
      annotation (weaken p (o+1) 1 0 u) := by
  apply adjusted
  apply Moves.real
  simp [Moves,bump,shift,Nat.add_assoc]

theorem graft (x : Proper) (p o : Nat) (u : Proper) :
    inst 0 p (annotation (weaken p o 0 0 x)) (annotation u) =
      annotation (Syntax.insert x p o u) := by
  induction u generalizing p o with
  | ground => rfl
  | var i =>
    rw [annotation,Graded.Live.instVar,Syntax.insert,ite_eq_left rfl]
    split <;> rfl
  | app f x ih => exact congrArg (Ty.app 0 f) (ih _ _)
  | arr u v l h => rw [annotation,Graded.Live.instArr,Syntax.insert,annotation,l,h]
  | all b u ih =>
    cases b with
    | false =>
      rw [annotation,Graded.Live.instAll,level,Syntax.insert,annotation,level]
      simp only [Bool.false_eq_true,ite_false,newer0,raised,ite_true]
      rw [ih]
    | true =>
      rw [annotation,Graded.Live.instAll,level,Syntax.insert,annotation,level]
      simp only [ite_true,older0,raised,Nat.zero_ne_one,ite_false]
      rw [ih]

theorem family (x : Proper) (p o : Nat) (u : Proper) :
    inst 1 o (annotation (weaken p o 1 0 x)) (annotation u) =
      annotation (instantiate x p o u) := by
  induction u generalizing p o with
  | ground | var => rfl
  | app f x ih =>
    rw [annotation,Graded.Live.instApp,instantiate]
    simp only [localCut,argOperand,ite_true,Graded.Live.plug,Graded.ParametricLive.plug,ih]
    split
    · simpa only [weakId] using graft (instantiate _ p o x) 0 0 (weaken p o 1 0 _)
    · rfl
  | arr u v l h => rw [annotation,Graded.Live.instArr,instantiate,annotation,l,h]
  | all b u ih =>
    cases b with
    | false =>
      rw [annotation,Graded.Live.instAll,level,instantiate,annotation,level]
      simp only [Bool.false_eq_true,ite_false,newer1,raised,Nat.one_ne_zero]
      rw [ih]
    | true =>
      rw [annotation,Graded.Live.instAll,level,instantiate,annotation,level]
      simp only [ite_true,older1,raised]
      rw [ih]

theorem specialized (x : Argument) (u : Proper) :
    inst (level x.operator) 0 (annotation x.body) (annotation u) = annotation (normalize x u) := by
  cases x with
  | proper a => have h := graft a 0 0 u; rw [weakId] at h; exact h
  | lambda a => have h := family a 0 0 u; rw [weakId] at h; exact h
  | bare f => have h := family (.app f (.var 0)) 0 0 u; rw [weakId] at h; exact h

variable {Γ Δ : List Proper} {t : T} {u : Proper}

theorem context (Γ : List Proper) (b : Bool) :
    (Γ.map (Pure.bump b)).map annotation = (Γ.map annotation).map (rename (bump (level b))) := by
  simp [List.map_map,Function.comp_def,bumped]

def exchange {Γ Δ : List Ty} {a u : Ty}
    (ctx : Γ = Δ) (eq : a = u) (d : Deriv Γ t a) : Deriv Δ t u :=
  ctx ▸ eq ▸ d

@[simp] theorem uses {Γ Δ : List Ty} {a u : Ty}
    (ctx : Γ = Δ) (eq : a = u) (d : Deriv Γ t a) :
    Factor.used (exchange ctx eq d) = Factor.used d := by
  subst Δ u; rfl

@[simp] theorem markedExchange {Γ Δ : List Ty} {a u : Ty}
    (ctx : Γ = Δ) (eq : a = u) (d : Deriv Γ t a) :
    Scan.Small.marked (exchange ctx eq d) = Scan.Small.marked d := by
  subst Δ u; rfl

def convert {Γ t u} : Pure.Deriv Γ t u → Deriv (Γ.map annotation) t (annotation u)
  | .var (i:=i) e => .var (i:=i) (by rw [List.getElem?_map,e]; rfl)
  | .lam d => .lam (convert d)
  | .app d e => .app (convert d) (convert e)
  | .z => .z
  | .q d => .q (convert d)
  | @Pure.Deriv.gen Γ b _ _ d =>
      .gen (exchange (context Γ b) rfl (convert d))
  | @Pure.Deriv.spec _ _ a x d =>
      exchange rfl (specialized x a) (.spec (annotation x.body) (convert d))

/-- Exact colour budget from the existing row list. Type occurrences
without specialization make no contribution. -/
def rowLevel : List Syntax.Judgment → Nat
  | [] => 0
  | r::rs => max ((r.specialize.map fun s => level s.arg.operator).getD 0) (rowLevel rs)

theorem rowAppend (a b : List Syntax.Judgment) :
    rowLevel (a ++ b) = max (rowLevel a) (rowLevel b) := by
  induction a with
  | nil => simp [rowLevel]
  | cons x a i => rw [List.cons_append,rowLevel,i,rowLevel,Nat.max_assoc]

theorem menu (D : Pure.Deriv Γ t u) : Factor.used (convert D) = rowLevel D.rows := by
  induction D with
  | var | z => rfl
  | lam d ih | q d ih | gen d ih =>
    simp only [convert,annotation,Factor.used,uses,Pure.Deriv.rows,rowLevel,Option.map,
      Option.getD,Nat.zero_max]
    exact ih
  | app d e f g =>
    simp only [convert,Factor.used,Pure.Deriv.rows,rowLevel,Option.map,Option.getD,
      Nat.zero_max,rowAppend]
    exact (congrArg (fun n => max n (Factor.used (convert e))) f).trans
      (congrArg (max (rowLevel d.rows)) g)
  | spec x d ih =>
    simp only [convert,uses,Factor.used,Pure.Deriv.rows,Syntax.specialized,Syntax.specializeAt,
      rowLevel,Option.map,Option.getD]
    exact congrArg (max (level x.operator)) ih

theorem used (D : Pure.Deriv Γ t u) : Factor.used (convert D) ≤ 1 := by
  rw [menu]
  suffices ∀ rs, rowLevel rs ≤ 1 from this D.rows
  intro rs
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r _ h =>
    rw [rowLevel]
    refine Nat.max_le.mpr ⟨?_,h⟩
    cases r.specialize with
    | none => exact Nat.zero_le _
    | some x => simp [level]; split <;> decide

theorem append (a c : List Syntax.Judgment) :
    Syntax.H (a++c) = max (Syntax.H a) (Syntax.H c) := by
  induction a with
  | nil =>
    have low : 5 ≤ Syntax.H c := by induction c <;> rw [Syntax.H] <;> omega
    rw [List.nil_append,Syntax.H]; omega
  | cons a t ih =>
    rw [List.cons_append,Syntax.H,ih,Syntax.H]
    omega

theorem marked (D : Pure.Deriv Γ t u) :
    Scan.Small.marked (convert D) ≤ 5 * Syntax.H D.rows := by
  induction D with
  | @var Γ i a e =>
    have := size a
    simp only [convert,Scan.Small.marked,Pure.Deriv.rows,Syntax.H,Syntax.maximum]; omega
  | @lam Γ t a u d ih =>
    have := size (.arr a u)
    rw [annotation] at this
    simp only [convert,annotation,Scan.Small.marked,Pure.Deriv.rows,Syntax.H,Syntax.maximum]; omega
  | @app Γ f x a b d e i j =>
    have := size b
    simp only [convert,Scan.Small.marked,Pure.Deriv.rows,Syntax.H,Syntax.maximum,append]
    exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr ⟨Nat.le_trans i (by omega),Nat.le_trans j (by omega)⟩⟩
  | z => exact Nat.zero_le _
  | q d ih =>
    simp only [convert,annotation,Scan.Small.marked,Pure.Deriv.rows,Syntax.H]
    exact Nat.le_trans ih (by omega)
  | @gen Γ b t a d ih =>
    have := size (.all b a)
    rw [annotation] at this
    simp only [convert,annotation,Scan.Small.marked,markedExchange,Pure.Deriv.rows,Syntax.H,Syntax.maximum]; omega
  | @spec Γ t a x d ih =>
    have l := size x.body
    have r := size a
    have v := size (normalize x a)
    simp only [convert,markedExchange,Scan.Small.marked,specialized]
    simp only [Pure.Deriv.rows,Syntax.H,Syntax.specialized,Syntax.maximum,Option.map,
      Option.getD,Syntax.specSize,Syntax.specializeAt]
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega,
      Nat.max_le.mpr ⟨by omega,Nat.le_trans ih (by omega)⟩⟩⟩

theorem properScan {Γ : List Ty} {m : T} {a : Ty} (D : Deriv Γ m a)
    (g : Factor.used D = 0) : Scan.height D = Scan.Small.marked D := by
  induction D with
  | var | z => rfl
  | lam d i | gen d i | q d i =>
    simp only [Scan.height,Scan.Small.marked,i g]
  | app d e i l =>
    rw [Factor.used] at g
    rw [Scan.height,Scan.Small.marked,i (by omega),l (by omega)]
  | @spec Γ m j a x d i =>
    rw [Factor.used] at g
    have z : j = 0 := by omega
    subst j
    rw [Scan.height,Scan.Small.marked,i (by omega)]
    obtain ⟨h,k,l⟩ := Scan.Req.bounds (j:=0) (c:=0) (a:=x) (u:=a)
      (H:=Scan.scan 0 0 x a) (Nat.le_refl _)
    have t := Scan.Small.zero (c:=0) (a:=x) (u:=a)
      (H:=max (ht x) (ht (inst 0 0 x a))) (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega

theorem properGuard (D : Pure.Deriv [] t .ground) (g : rowLevel D.rows = 0) :
    guardFor (convert D) ≤ 15 * Syntax.H D.rows + 6 := by
  have := marked D
  have ok := properScan (convert D) ((menu D).trans g)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_trans (Nat.le_of_eq ok) this)) 6)
    (by omega)

theorem scan (D : Pure.Deriv Γ t u) :
    Scan.height (convert D) ≤ 10 * Syntax.H D.rows := by
  have m := marked D
  have s := Scan.Small.total (convert D) (Nat.le_trans (used D) (by decide))
  omega

theorem guard (D : Pure.Deriv [] t .ground) :
    guardFor (convert D) ≤ 30 * Syntax.H D.rows + 6 := by
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (scan D)) 6) (by omega)

theorem original (D : Pure.Deriv [] t .ground) :
    guardFor (convert D) ≤ 32 * (Syntax.H D.rows + 1) := by
  have := guard D
  omega

open Factor (program)
open Aperture.Descent (Stream reads)

theorem properFamily (H : Nat) (D : Pure.Deriv [] t .ground) (g : rowLevel D.rows = 0)
    (h : Syntax.H D.rows ≤ H) :
    let d := 15 * H + 6
    let e := convert D
    let ok := admits e (Nat.le_trans (properGuard D g)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 15 h) 6))
    let tree := Graded.Raw.runTree (program e) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e) ok)) Graded.start ∧
      Pure.Sees t tree ∧ (∀ u, Pure.Sees t u ↔ u = tree) ∧
      Tree.Below tree (Graded.cap 0 d false) ∧
      Tree.Below (Graded.Raw.runTree (program e) ok true) (Graded.cap 0 d true) :=
  bounded (convert D) (Nat.le_of_eq ((menu D).trans g))
    (Nat.le_trans (properGuard D g) (Nat.add_le_add_right (Nat.mul_le_mul_left 15 h) 6))

theorem sourceBudget (D : Pure.Deriv [] t .ground) :
    let d := 32 * (Syntax.H D.rows + 1)
    let e := convert D
    let ok := admits e (original D)
    let tree := Graded.Raw.runTree (program e) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e) ok)) Graded.start ∧
      Pure.Sees t tree ∧ (∀ u, Pure.Sees t u ↔ u = tree) ∧
      Tree.Below tree (Graded.cap 1 d false) ∧
      Tree.Below (Graded.Raw.runTree (program e) ok true) (Graded.cap 1 d true) :=
  bounded (convert D) (used D) (original D)

theorem atCommonWidth (D : Pure.Deriv [] t .ground) (h : Syntax.H D.rows ≤ p) :
    let d := 30 * p + 6
    let e := convert D
    let ok := admits e (Nat.le_trans (guard D) (Nat.add_le_add_right (Nat.mul_le_mul_left 30 h) 6))
    let tree := Graded.Raw.runTree (program e) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e) ok)) Graded.start ∧
      Pure.Sees t tree ∧ (∀ u, Pure.Sees t u ↔ u = tree) ∧
      Tree.Below tree (Graded.cap 1 d false) ∧
      Tree.Below (Graded.Raw.runTree (program e) ok true) (Graded.cap 1 d true) :=
  bounded (convert D) (used D) (Nat.le_trans (guard D) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 30 h) 6))

theorem sourceTrace (D : Pure.Deriv [] t .ground) (g : Stream) :
    let d := 32 * (Syntax.H D.rows + 1)
    let e := convert D
    let ok := admits e (original D)
    let tree := Graded.Raw.runTree (program e) ok false
    let body := Graded.Raw.annotate (program e) ok
    Pure.Sees t tree ∧
    ∃ (x : Graded.Raw.Value (Factor.used e) d) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock 1 d) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (reads tree g) g ∧
      xs.flatMap Event.answers = Graded.prefixOf (reads tree g) g :=
  everyDelivery (convert D) (used D) (original D) g

theorem cbv {m : Pure.S} (e : Pure.CBV [] m u) :
    let D := Pure.typedSeed e
    let d := 32 * (Syntax.H D.rows + 1)
    let t := Graded.Raw.runTree (program (convert D)) (admits _ (original D)) false
    Pure.Sees (Pure.seed m) t ∧ Tree.Below t (Graded.cap 1 d false) := by
  obtain ⟨_,seen,_,cap,_⟩ := sourceBudget (Pure.typedSeed e)
  exact ⟨seen,cap⟩

end Aperture.Tier.F3
