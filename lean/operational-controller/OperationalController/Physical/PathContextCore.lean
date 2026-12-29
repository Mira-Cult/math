import OperationalController.Physical.ShiftReserve
import SourceProofTransport.Source.StockGroundSource
import SourceProofTransport.Source.StockPA6NumberTotal
import FiniteOrderAnalysis.Internal.ApertureDiagramStandard
/-! Exact guarded numeral instantiation contexts, literal branch zipper
and proof-preserving response embedding. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed

/-- One enclosing rule. The unselected premise is stored verbatim. -/
inductive Surround where
  | notT (a : E)
  | notF (a : E)
  | andT (a b : E)
  | left (a b : E) (q : Tree)
  | right (a b : E) (p : Tree)
  | allT (s : Nat) (a t : E)
  | fresh (s : Nat) (a : E) (n : Nat)
  | betaT (s : Nat) (a t : E)
  | betaF (s : Nat) (a t : E)

namespace Surround

def put (f : Surround) (u : Tree) : Tree := match f with
  | .notT a => .notT a u
  | .notF a => .notF a u
  | .andT a b => .andT a b u
  | .left a b q => .andF a b u q
  | .right a b p => .andF a b p u
  | .allT s a t => .allT s a t u
  | .fresh s a n => .fresh s a n u
  | .betaT s a t => .betaT s a t u
  | .betaF s a t => .betaF s a t u

def enter (f : Surround) (C : Br) : Br := match f with
  | .notT a => neg a::C
  | .notF a => pos a::C
  | .andT a b => pos a::pos b::C
  | .left a _ _ => neg a::C
  | .right _ b _ => neg b::C
  | .allT _ a t | .betaT _ a t => pos (E.plug t 0 a)::C
  | .fresh s a n => neg (E.plug (.p s n) 0 a)::C
  | .betaF _ a t => neg (E.plug t 0 a)::C

def admits (f : Surround) (k : Nat) (C : Br) : Prop := match f with
  | .notT a => pos (.neg a) ∈ C
  | .notF a => neg (.neg a) ∈ C
  | .andT a b => pos (.conj a b) ∈ C
  | .left a b q => neg (.conj a b) ∈ C ∧ q.check k (neg b::C) = true
  | .right a b p => neg (.conj a b) ∈ C ∧ p.check k (neg a::C) = true
  | .allT s a t => pos (.all s a) ∈ C ∧ t.kind k [] = some (.obj s)
  | .fresh s a n => neg (.all s a) ∈ C ∧ bound C ≤ n
  | .betaT s a t => pos (.ap (.abs s a) t) ∈ C
  | .betaF s a t => neg (.ap (.abs s a) t) ∈ C

theorem check (f : Surround) (k : Nat) (C : Br) (u : Tree) :
    (f.put u).check k C = true ↔ f.admits k C ∧ u.check k (f.enter C) = true := by
  cases f <;> simp only [put,Tree.check,Bool.and_eq_true,decide_eq_true_eq,admits,enter]
  exact and_right_comm

theorem keeps (f : Surround) (C : Br) : C ⊆ f.enter C := by
  intro a e
  cases f <;> simp only [enter,List.mem_cons] <;> simp [e]

end Surround

abbrev Path := List Surround
namespace Path

def put (f : Path) (u : Tree) := f.foldr Surround.put u
def goal (f : Path) (C : Br) := f.foldl (fun D j => j.enter D) C

def Ready (k : Nat) (C : Br) : Path → Prop
  | [] => True
  | j::l => j.admits k C ∧ Ready k (j.enter C) l

variable {k : Nat} {C : Br} {f l : Path} {u v : Tree}

theorem check (f : Path) (k : Nat) (C : Br) (u : Tree) :
    (put f u).check k C = true ↔ Ready k C f ∧ u.check k (goal f C) = true := by
  induction f generalizing C with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | cons j f ih =>
    change (j.put (put f u)).check k C = true ↔ _
    rw [Surround.check,ih,← and_assoc]
    rfl

theorem keeps (f : Path) (C : Br) : C ⊆ goal f C := by
  induction f generalizing C with
  | nil => exact List.Subset.refl _
  | cons j f ih => exact (j.keeps C).trans (ih _)

theorem put_append (f l : Path) (u : Tree) : put (f++l) u = put f (put l u) :=
  List.foldr_append ..

theorem goal_append (f l : Path) (C : Br) : goal (f++l) C = goal l (goal f C) :=
  List.foldl_append ..

theorem Ready.comp (w : Ready k C f) (h : Ready k (goal f C) l) :
    Ready k C (f++l) := by
  induction f generalizing C with
  | nil => exact h
  | cons j f ih => exact ⟨w.1,ih w.2 h⟩

theorem inject (f : Path) (h : put f u = put f v) : u = v := by
  induction f with
  | nil => exact h
  | cons j f ih =>
    change j.put (put f u) = j.put (put f v) at h
    cases j <;> simp only [Surround.put] at h <;> injection h <;> exact ih (by assumption)

theorem replace (h : (put f u).audit k C = true) (p : v.check k (goal f C) = true) :
    (put f v).audit k C = true := by
  simp only [Tree.audit,Bool.and_eq_true,check] at h ⊢
  exact ⟨h.1,h.2.1,p⟩

end Path
#print axioms Path.replace
#print axioms Path.inject
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source RichGentzen Signed
open StockGroundTarget StockPA6NumberTotal
open Aperture.Names (numeral)

def value (n : Nat) := num names (numeral n)
def specialize (a : Fm) (n : Nat) := a.subst .nat 0 (.num (numeral n))
def body (a : Fm) := E.neg (.conj (.guard .nat (.slot 0)) (form (enter names .nat) a))
def instanceBody (a : Fm) (n : Nat) :=
  E.conj (.number (value n)) (form names (specialize a n))

theorem symbolic (n : Nat) (C : Br) : Symbolic C (value n) := by
  induction n with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem instantiate (a : Fm) (n : Nat) :
    E.plug (value n) 0 (body a) = .neg (instanceBody a n) := by
  have q : ClosedAt 0 (value n) :=
    closedOfOK (symbolicOK (k := 2) (by decide) (symbolic n []))
  have g : E.plug (value n) 0 (.guard .nat (.slot 0)) = .number (value n) :=
    mapGuard (plugAction (value n) q) .nat 0 (.slot 0)
  have h : E.plug (value n) 0 (form (enter names .nat) a) =
      form names (specialize a n) :=
    StockGroundSource.formInstantiate names (fun _ _ => trivial) (.num (numeral n)) rfl a
  simp only [body,instanceBody,E.plug,g,h]

def provisional (a : Fm) (n : Nat) (C : Br) : Br :=
  neg (instanceBody a n) :: pos (.neg (instanceBody a n)) :: pos (.all 0 (body a)) :: C

def guardProof (a : Fm) (n : Nat) (C : Br) :=
  StockPALeavesSymbolicSix.number
    (neg (.number (value n)) :: provisional a n C) (value n)

def trial (a : Fm) (n : Nat) (C : Br) : Path :=
  [.notF (.all 0 (body a)),.allT 0 (body a) (value n),.notT (instanceBody a n),
   .right (.number (value n)) (form names (specialize a n)) (guardProof a n C)]

theorem trial_goal (a : Fm) (n : Nat) (C : Br) :
    Path.goal (trial a n C) C = neg (form names (specialize a n)) :: provisional a n C := by
  simp only [Path.goal,trial,List.foldl_cons,List.foldl_nil,Surround.enter,instantiate,provisional]

variable {k : Nat} {a : Fm} {C : Br}

theorem trial_ready (g : 1 < k) (w : neg (form names (.ex .nat a)) ∈ C) (n : Nat) :
    Path.Ready k C (trial a n C) := by
  have guard : (guardProof a n C).check k
      (neg (.number (value n))::provisional a n C) = true :=
    numberChecked g (symbolic _ _) List.mem_cons_self
  refine ⟨w,⟨List.mem_cons_self,(symbolicOK (Nat.lt_trans (by decide) g) (symbolic n [])).check⟩,?_⟩
  simp only [Surround.enter,instantiate]
  exact ⟨List.mem_cons_self,⟨List.mem_cons_self,guard⟩,trivial⟩

theorem trial_at (a : Fm) (n : Nat) (C : Br) :
    neg (form names (specialize a n)) ∈ Path.goal (trial a n C) C := by
  rw [trial_goal]
  exact List.mem_cons_self

#print axioms instantiate
#print axioms trial_ready
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}
open Printed (press)

def Surround.outer : Surround → Outer
  | .notT a => .notT a
  | .notF a => .notF a
  | .andT a b => .andT a b
  | .left a b t => .left a b (embed t)
  | .right a b t => .right a b (embed t)
  | .allT s a x => .allT s a x
  | .fresh s a n => .fresh s a n
  | .betaT s a x => .betaT s a x
  | .betaF s a x => .betaF s a x

namespace Surround
theorem enter_outer (f : Surround) (C : Br) : f.outer.enter C = f.enter C := by
  cases f <;> rfl

theorem count_outer (f : Surround) : f.outer.count = 0 := by
  cases f <;> simp only [outer,Outer.count,Printed.clear]

theorem valid (f : Surround) (C : Br) (k : Nat) :
    f.outer.valid k C ↔ f.admits k C := by
  cases f <;> simp only [outer,Outer.valid,admits,embed_check]

theorem clean (f : Surround) (C : Br) (t : CutTree) :
    press C (f.outer.put t) = f.put (press (f.enter C) t) := by
  cases f <;> simp only [outer,Outer.put,put,press,Printed.same,enter]
end Surround

namespace Path

def outer (z : Path) : Zipper := z.map Surround.outer
def plug (z : Path) (t : CutTree) := Zipper.put (outer z) t

theorem compatible (z : Path) (C : Br) : Zipper.goal (outer z) C = goal z C := by
  induction z generalizing C with
  | nil => rfl
  | cons f z ih =>
    change Zipper.goal (outer z) (f.outer.enter C) = _
    rw [Surround.enter_outer,ih]; rfl

theorem enabled (z : Path) (C : Br) (k : Nat) : Zipper.Ready k C (outer z) ↔ Ready k C z := by
  induction z generalizing C with
  | nil => exact Iff.rfl
  | cons f z ih =>
    change (f.outer.valid k C ∧ Zipper.Ready k (f.outer.enter C) (outer z)) ↔ _
    rw [Surround.enter_outer,Surround.valid,ih]; rfl

theorem accepted (z : Path) (C : Br) (k : Nat) (t : CutTree) :
    (plug z t).check k C = true ↔ Ready k C z ∧ t.check k (goal z C) = true := by
  rw [plug,Zipper.check,enabled,compatible]

theorem transparent (z : Path) (t : CutTree) : cuts (plug z t) = cuts t := by
  induction z with
  | nil => rfl
  | cons f z ih =>
    change cuts (f.outer.put (plug z t)) = _
    rw [Outer.cost,Surround.count_outer,Nat.zero_add,ih]

theorem clean (z : Path) (C : Br) (t : CutTree) :
    press C (plug z t) = put z (press (goal z C) t) := by
  induction z generalizing C with
  | nil => rfl
  | cons f z ih =>
    change press C (f.outer.put (plug z t)) = _
    rw [Surround.clean,ih]; rfl

#print axioms accepted
#print axioms transparent
#print axioms clean
end Path
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen
open RichGentzen Signed Z3Source
open WOEditor (entry)
namespace Tight
def item (i x : Nat) : E :=
  .add (.mul (.add (value i) (value x)) (.add (value i) (value x))) (value i)

def idAt (i x : Nat) := Tree.clash (.p 1 0) (item i x)


variable {k : Nat} {C : Br}
theorem id_ok (m i : Nat) (h : pos (form names (entry i m)) ∈ C) :
    (idAt i m).check k (neg (form names (entry i m))::C) = true :=
  (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (List.mem_cons_of_mem _ h),
    decide_eq_true List.mem_cons_self⟩


end Tight
namespace Use
def label (z : Nat × Nat) := pos (form names (WOEditor.entry z.1 z.2))
end Use
namespace Support
variable {C D F : Br}
theorem both : C ++ D ⊆ F ↔ C ⊆ F ∧ D ⊆ F :=
  ⟨fun h => ⟨fun _ m => h (List.mem_append_left _ m),
    fun _ m => h (List.mem_append_right _ m)⟩,
    fun h _ m => (List.mem_append.mp m).elim (fun u => h.1 u) (fun u => h.2 u)⟩


end Support
namespace Cover
variable {C : Br}
theorem includeHead {D : Br} {x : Signed} (a : x ∈ D) (h : C ⊆ D) : x :: C ⊆ D :=
  List.cons_subset.mpr ⟨a,h⟩


end Cover
end StockSponsor.Live.Gentzen
