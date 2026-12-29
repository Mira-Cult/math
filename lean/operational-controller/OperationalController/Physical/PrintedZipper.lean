import OperationalController.Physical.PrintedCore
import GuardedSequent.CutProof.InternalNames
/-! Capture-free printed proof transport and exact guarded zipper. -/


/-!
**Search terms** · weakening under a selected guarded proof edit, lift
eigenparameters above the new side context, transport arithmetic lines.
The map need only clear the fresh names of each source sequent.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed Internal

abbrev Map := Nat → Nat

def tag (r : Map) : Ren := fun s n => .p s (r n)

abbrev act (r : Map) := paint (tag r)

def sign (r : Map) : Signed → Signed
  | .pos a => .pos (act r a)
  | .neg a => .neg (act r a)

structure Into (r : Map) (C D : Br) : Prop where
  mem : ∀ {a}, a ∈ C → sign r a ∈ D
  room : ∀ n, bound C ≤ n → bound D ≤ r n

variable {k s : Nat} {r : Map} {C D : Br} {a b : E}

def Rising (r : Map) := ∀ i j, i < j → r i < r j

theorem below (h : Rising r) (a : E) (n : Nat) (w : a.roof ≤ n) :
    (act r a).roof ≤ r n := by
  induction a with
  | p _ i => exact h _ _ w
  | slot | zero | bot => exact Nat.zero_le _
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => exact ih w
  | add _ _ ih jh | mul _ _ ih jh | conj _ _ ih jh | ap _ _ ih jh | eq _ _ ih jh =>
    exact Nat.max_le.mpr ⟨ih (Nat.le_trans (Nat.le_max_left _ _) w),
      jh (Nat.le_trans (Nat.le_max_right _ _) w)⟩

theorem Into.cons (h : Into r C D) (g : Rising r) (m : Signed) :
    Into r (m::C) (sign r m::D) where
  mem := by
    intro a e
    rcases List.mem_cons.mp e with rfl|v
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (h.mem v)
  room := by
    intro n w
    cases m with
    | pos a | neg a =>
      simp only [bound,sign,Nat.max_le] at w ⊢
      exact ⟨below g _ n w.1,h.room n w.2⟩

theorem opened (r : Map) (t a : E) (d : Nat) :
    act r (E.plug t d a) = E.plug (act r t) d (act r a) := by
  induction a generalizing d <;> simp_all only [act,E.plug,paint,tag]
  split <;> rfl

theorem checked (r : Map) (h : a.kind k [] = some (.obj s)) :
    (act r a).kind k [] = some (.obj s) :=
  (repaint (OK.ofCheck h) (r := tag r) (fun _ _ l => .p l)).check

def line (r : Map) : Line → Line
  | .hyp x y => .hyp (act r x) (act r y)
  | .refl x => .refl (act r x)
  | .sym d => .sym (line r d)
  | .trans d e => .trans (line r d) (line r e)
  | .succ d => .succ (line r d)
  | .add d e => .add (line r d) (line r e)
  | .mul d e => .mul (line r d) (line r e)
  | .inj x y d => .inj (act r x) (act r y) (line r d)
  | .addZ x => .addZ (act r x)
  | .mulZ x => .mulZ (act r x)
  | .addS x y => .addS (act r x) (act r y)
  | .mulS x y => .mulS (act r x) (act r y)

theorem ends (r : Map) (d : Line) :
    (line r d).ends = (act r d.ends.1,act r d.ends.2) := by
  induction d <;> simp_all only [line,Line.ends,act,paint]

theorem Into.line_ok (h : Into r C D) (d : Line) (w : d.check k C = true) :
    (line r d).check k D = true := by
  induction d <;> simp only [line,Line.check,Bool.and_eq_true,decide_eq_true_eq,ends] at w ⊢
  case hyp => exact h.mem w
  case refl | addZ | mulZ => exact checked _ w
  case addS | mulS => exact ⟨checked _ w.1,checked _ w.2⟩
  case sym ih | succ ih => exact ih w
  case add ih jh | mul ih jh => exact ⟨ih w.1,jh w.2⟩
  case trans ih jh => exact ⟨⟨ih w.1.1,jh w.1.2⟩,congrArg (act r) w.2⟩
  case inj ih => exact ⟨ih w.1,by rw [w.2]; rfl⟩

#print axioms Into.line_ok
end StockSponsor.Live.Gentzen



/-!
**Search terms** · capture-free insertion of any guarded normal form under
any side formulas, renaming a finite printed cut-free tree without search.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed Internal

variable {k : Nat} {r : Map} {C D : Br} {t : Tree}

def move (r : Map) : Tree → Tree
  | .bot => .bot
  | .clash x y => .clash (act r x) (act r y)
  | .clashE d => .clashE (line r d)
  | .impossible x d => .impossible (act r x) (line r d)
  | .notT a p => .notT (act r a) (move r p)
  | .notF a p => .notF (act r a) (move r p)
  | .andT a b p => .andT (act r a) (act r b) (move r p)
  | .andF a b p q => .andF (act r a) (act r b) (move r p) (move r q)
  | .allT s a w p => .allT s (act r a) (act r w) (move r p)
  | .fresh s a n p => .fresh s (act r a) (r n) (move r p)
  | .betaT s a w p => .betaT s (act r a) (act r w) (move r p)
  | .betaF s a w p => .betaF s (act r a) (act r w) (move r p)

theorem Into.tree (h : Into r C D) (g : Rising r) (w : t.check k C = true) :
    (move r t).check k D = true := by
  induction t generalizing C D <;>
    simp only [move,Tree.check,Bool.and_eq_true,decide_eq_true_eq,ends] at w ⊢
  case bot => exact h.mem w
  case clash => exact ⟨h.mem w.1,h.mem w.2⟩
  case clashE => exact ⟨h.line_ok _ w.1,h.mem w.2⟩
  case impossible => exact ⟨h.line_ok _ w.1,by rw [w.2]; rfl⟩
  case notT a _ ih => exact ⟨h.mem w.1,ih (h.cons g (neg a)) w.2⟩
  case notF a _ ih => exact ⟨h.mem w.1,ih (h.cons g (pos a)) w.2⟩
  case andT a b _ ih =>
    exact ⟨h.mem w.1,ih ((h.cons g (pos b)).cons g (pos a)) w.2⟩
  case andF a b _ _ ih jh =>
    exact ⟨⟨h.mem w.1.1,ih (h.cons g (neg a)) w.1.2⟩,jh (h.cons g (neg b)) w.2⟩
  case allT s a x _ ih =>
    exact ⟨⟨h.mem w.1.1,checked r w.1.2⟩,by rw [← opened]; exact ih (h.cons g (pos _)) w.2⟩
  case fresh s a n _ ih =>
    refine ⟨⟨h.mem w.1.1,h.room _ w.1.2⟩,?_⟩
    change (move r _).check k (neg (E.plug (act r (.p s n)) 0 (act r a))::D) = true
    rw [← opened]
    exact ih (h.cons g (neg _)) w.2
  case betaT s a x _ ih =>
    exact ⟨h.mem w.1,by rw [← opened]; exact ih (h.cons g (pos _)) w.2⟩
  case betaF s a x _ ih =>
    exact ⟨h.mem w.1,by rw [← opened]; exact ih (h.cons g (neg _)) w.2⟩

def clear (C D : Br) : Map := fun i => if i < bound C then i else i + bound D

theorem clear_rising (C D : Br) : Rising (clear C D) := by
  intro i j g
  unfold clear
  split <;> split <;> omega

theorem fixed (D : Br) {m : Signed} (w : m ∈ C) : sign (clear C D) m = m := by
  have roof : ∀ {A : Br}, m ∈ A → (match m with | pos a | neg a => a.roof) ≤ bound A := by
    intro A
    induction A with
    | nil => simp
    | cons b B ih =>
      intro e
      rcases List.mem_cons.mp e with rfl|v
      · cases m <;> exact Nat.le_max_left _ _
      · cases b <;> exact Nat.le_trans (ih v) (Nat.le_max_right _ _)
  have h := roof w
  cases m with
  | pos a | neg a =>
    simp only [sign,act]
    rw [paint_congr (q := E.p) a (by
      intro s i e
      simp only [tag,clear,Nat.lt_of_lt_of_le e h, ↓reduceIte]),paint_id]

def weaken (C D : Br) := move (clear C D)

theorem weaken_ok (h : C ⊆ D) (w : t.check k C = true) :
    (weaken C D t).check k D = true := by
  apply Into.tree _ (clear_rising C D) w
  constructor
  · intro a p
    rw [fixed D p]
    exact h p
  · intro n e
    simp [clear,Nat.not_lt.mpr e]

#print axioms Into.tree
#print axioms weaken_ok
end StockSponsor.Live.Gentzen



/-!
**Search terms** · remove structural thinning from the displayed proof |
same eigenname shifts as the terminal assembler. Only cut-free inputs
are read out as normal proofs. The check below excludes the cut case.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}
namespace Printed

def press (C : Br) : CutTree → Tree
  | .bot => .bot
  | .clash a b => .clash a b
  | .clashE l => .clashE l
  | .impossible a l => .impossible a l
  | .notT a t => .notT a (press (neg a::C) t)
  | .notF a t => .notF a (press (pos a::C) t)
  | .andT a b t => .andT a b (press (pos a::pos b::C) t)
  | .andF a b t u => .andF a b (press (neg a::C) t) (press (neg b::C) u)
  | .allT s a w t => .allT s a w (press (pos (E.plug w 0 a)::C) t)
  | .fresh s a n t => .fresh s a n (press (neg (E.plug (.p s n) 0 a)::C) t)
  | .betaT s a w t => .betaT s a w (press (pos (E.plug w 0 a)::C) t)
  | .betaF s a w t => .betaF s a w (press (neg (E.plug w 0 a)::C) t)
  | .thin R t => weaken R C (press R t)
  | .cut .. => .bot

theorem same (C : Br) (t : Tree) : press C (embed t) = t := by
  induction t generalizing C <;> simp only [embed,press, *]

theorem pressed (h : t.check k C = true) (e : cuts t = 0) :
    (press C t).check k C = true := by
  induction t generalizing C <;>
    simp only [CutTree.check,cuts,press,Tree.check,Bool.and_eq_true] at h e ⊢
  case thin R t ih =>
    exact weaken_ok (fun _ a => of_decide_eq_true (List.all_eq_true.mp h.1 _ a)) (ih h.2 e)
  case andF ih jh =>
    obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp e
    exact ⟨⟨h.1.1,ih h.1.2 x⟩,jh h.2 y⟩
  case cut => omega
  case notT ih | notF ih | andT ih | allT ih | fresh ih | betaT ih | betaF ih =>
    exact ⟨h.1,ih h.2 e⟩
  all_goals exact h

theorem normal (h : t.audit k C = true) (e : cuts t = 0) : (press C t).audit k C = true := by
  rw [CutTree.audit,Bool.and_eq_true] at h
  exact (Bool.and_eq_true ..).mpr ⟨h.1,pressed h.2 e⟩

theorem thin (s : C ⊆ D) (h : t.check k C = true) : (CutTree.thin C t).check k D = true :=
  (Bool.and_eq_true ..).mpr ⟨List.all_eq_true.mpr (fun _ m => decide_eq_true (s m)),h⟩

#print axioms same
#print axioms normal
#print axioms thin
end Printed
end StockSponsor.Live.Gentzen



/-!
**Search terms** · context closure of guarded proof edits |
reversible proof zipper for cut trees, either premise, arbitrary
ordered siblings including other cuts and explicit weakening.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}

inductive Outer where
  | notT (a : E)
  | notF (a : E)
  | andT (a b : E)
  | left (a b : E) (q : CutTree)
  | right (a b : E) (p : CutTree)
  | allT (s : Nat) (a t : E)
  | fresh (s : Nat) (a : E) (n : Nat)
  | betaT (s : Nat) (a t : E)
  | betaF (s : Nat) (a t : E)
  | thin (R : Br)
  | cutL (a : E) (q : CutTree)
  | cutR (a : E) (p : CutTree)

namespace Outer

def put (z : Outer) (t : CutTree) := match z with
  | .notT a => CutTree.notT a t
  | .notF a => .notF a t
  | .andT a b => .andT a b t
  | .left a b q => .andF a b t q
  | .right a b p => .andF a b p t
  | .allT s a x => .allT s a x t
  | .fresh s a n => .fresh s a n t
  | .betaT s a x => .betaT s a x t
  | .betaF s a x => .betaF s a x t
  | .thin R => .thin R t
  | .cutL a q => .cut a t q
  | .cutR a p => .cut a p t

def enter (z : Outer) (C : Br) : Br := match z with
  | .notT a | .left a _ _ | .cutL a _ => neg a::C
  | .notF a | .cutR a _ => pos a::C
  | .andT a b => pos a::pos b::C
  | .right _ b _ => neg b::C
  | .allT _ a t | .betaT _ a t => pos (E.plug t 0 a)::C
  | .fresh s a n => neg (E.plug (.p s n) 0 a)::C
  | .betaF _ a t => neg (E.plug t 0 a)::C
  | .thin R => R

def valid (z : Outer) (k : Nat) (C : Br) : Prop := match z with
  | .notT a => pos (.neg a) ∈ C
  | .notF a => neg (.neg a) ∈ C
  | .andT a b => pos (.conj a b) ∈ C
  | .left a b q => neg (.conj a b) ∈ C ∧ q.check k (neg b::C) = true
  | .right a b p => neg (.conj a b) ∈ C ∧ p.check k (neg a::C) = true
  | .allT s a t => pos (.all s a) ∈ C ∧ t.kind k [] = some (.obj s)
  | .fresh s a n => neg (.all s a) ∈ C ∧ bound C ≤ n
  | .betaT s a t => pos (.ap (.abs s a) t) ∈ C
  | .betaF s a t => neg (.ap (.abs s a) t) ∈ C
  | .thin R => R ⊆ C
  | .cutL a q => a.kind k [] = some .fm ∧ q.check k (pos a::C) = true
  | .cutR a p => a.kind k [] = some .fm ∧ p.check k (neg a::C) = true

theorem check (z : Outer) (k : Nat) (C : Br) (t : CutTree) :
    (z.put t).check k C = true ↔ z.valid k C ∧ t.check k (z.enter C) = true := by
  cases z <;> simp only [put,CutTree.check,Bool.and_eq_true,decide_eq_true_eq,valid,enter,
    List.all_eq_true]
  case thin => rfl
  all_goals exact and_right_comm

def count : Outer → Nat
  | .left _ _ t | .right _ _ t => cuts t
  | .cutL _ t | .cutR _ t => cuts t + 1
  | _ => 0

theorem cost (z : Outer) (t : CutTree) : cuts (z.put t) = z.count + cuts t := by
  cases z <;> simp only [put,cuts,count] <;> omega

def side : Outer → Nat
  | .right .. | .cutR .. => 1
  | _ => 0

def split (t : CutTree) (b : Nat) : Option (Outer × CutTree) := match t,b with
  | .notT a t,0 => some (.notT a,t)
  | .notF a t,0 => some (.notF a,t)
  | .andT a b t,0 => some (.andT a b,t)
  | .andF a b t q,0 => some (.left a b q,t)
  | .andF a b p t,1 => some (.right a b p,t)
  | .allT s a x t,0 => some (.allT s a x,t)
  | .fresh s a n t,0 => some (.fresh s a n,t)
  | .betaT s a x t,0 => some (.betaT s a x,t)
  | .betaF s a x t,0 => some (.betaF s a x,t)
  | .thin R t,0 => some (.thin R,t)
  | .cut a t q,0 => some (.cutL a q,t)
  | .cut a p t,1 => some (.cutR a p,t)
  | _,_ => none

theorem get (z : Outer) (t : CutTree) : split (z.put t) z.side = some (z,t) := by
  cases z <;> rfl

theorem recover {z : Outer} {b : Nat} (h : split t b = some (z,u)) :
    t = z.put u ∧ b = z.side := by
  unfold split at h
  split at h <;> cases h <;> exact ⟨rfl,rfl⟩

#print axioms check
#print axioms cost
#print axioms get
#print axioms recover
end Outer
end StockSponsor.Live.Gentzen



/-!
**Search terms** · exact cut count at a subproof address | read
and write back the literal selected occurrence | context closure
preserves and reflects proof changes and strict decreases.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}

abbrev Zipper := List Outer
namespace Zipper

def put (z : Zipper) (t : CutTree) := z.foldr Outer.put t
def goal (z : Zipper) (C : Br) := z.foldl (fun D j => j.enter D) C
def cost (z : Zipper) := (z.map Outer.count).sum
def path (z : Zipper) := z.map Outer.side

def Ready (k : Nat) (C : Br) : Zipper → Prop
  | [] => True
  | z::l => z.valid k C ∧ Ready k (z.enter C) l

def atPath (t : CutTree) : List Nat → Option (Zipper × CutTree)
  | [] => some ([],t)
  | b::l => do
    let (z,u) ← Outer.split t b
    let (w,q) ← atPath u l
    pure (z::w,q)

theorem check (z : Zipper) (k : Nat) (C : Br) (t : CutTree) :
    (put z t).check k C = true ↔ Ready k C z ∧ t.check k (goal z C) = true := by
  induction z generalizing C with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | cons j z ih =>
    change (j.put (put z t)).check k C = true ↔ _
    rw [Outer.check,ih,←and_assoc]
    rfl

theorem count (z : Zipper) (t : CutTree) : cuts (put z t) = cost z + cuts t := by
  induction z with
  | nil => exact (Nat.zero_add _).symm
  | cons a z ih =>
    change cuts (a.put (put z t)) = (a.count + cost z) + cuts t
    rw [Outer.cost,ih,Nat.add_assoc]

theorem get (z : Zipper) (t : CutTree) : atPath (put z t) (path z) = some (z,t) := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change atPath (a.put (put z t)) (a.side::path z) = _
    simp only [atPath,Outer.get,bind,Option.bind_some,ih]
    rfl

theorem recover {l : List Nat} {z : Zipper} (h : atPath t l = some (z,u)) :
    t = put z u ∧ l = path z := by
  induction l generalizing t z with
  | nil => rw [atPath] at h; cases h; exact ⟨rfl,rfl⟩
  | cons b l ih =>
    rw [atPath] at h
    obtain ⟨⟨a,q⟩,x,d⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,v⟩,f,c⟩ := Option.bind_eq_some_iff.mp d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj c)
    obtain ⟨rfl,rfl⟩ := Outer.recover x
    obtain ⟨rfl,rfl⟩ := ih f
    exact ⟨rfl,rfl⟩

theorem faithful (z : Zipper) : put z t = put z u ↔ t = u := by
  refine ⟨fun h => ?_,congrArg _⟩
  have e := get z t
  rw [h,get] at e
  exact (Prod.mk.inj (Option.some.inj e)).2.symm

theorem decrease (z : Zipper) : cuts (put z u) < cuts (put z t) ↔ cuts u < cuts t := by
  rw [count,count,Nat.add_lt_add_iff_left]

theorem replace {z : Zipper} {l : List Nat} {r : CutTree}
    (a : r.audit k C = true) (e : atPath r l = some (z,t)) (h : u.check k (goal z C) = true) :
    (put z u).audit k C = true ∧ atPath (put z u) l = some (z,u) ∧
      (cuts (put z u) < cuts r ↔ cuts u < cuts t) := by
  obtain ⟨rfl,rfl⟩ := recover e
  rw [CutTree.audit,Bool.and_eq_true,check] at a
  rw [CutTree.audit,Bool.and_eq_true,check]
  exact ⟨⟨a.1,a.2.1,h⟩,get ..,decrease _⟩

theorem append (z l : Zipper) (t : CutTree) : put (z++l) t = put z (put l t) :=
  List.foldr_append ..

#print axioms check
#print axioms count
#print axioms get
#print axioms recover
#print axioms faithful
#print axioms replace
end Zipper
end StockSponsor.Live.Gentzen
