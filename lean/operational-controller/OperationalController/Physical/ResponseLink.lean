import OperationalController.Physical.ProgressSchema



/-!
**Search terms** · guarded elimination of a positive implication
and a positive universal formula at a numeral. Build a literal proof
context for the remaining premise. Lift the previously completed
obligation under the new signed assumptions without capturing names.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source RichGentzen Signed
open StockGroundTarget StockPA6NumberTotal
open Aperture.Names (numeral)
variable {k : Nat} {a b : E} {t : Tree} {C : Br} {q : Fm}

def useAt (a b : E) (C : Br) (t : Tree) : Path :=
  [.notT (.conj a (.neg b)), .right a (.neg b)
    (weaken (neg a :: C) (neg a :: neg (.conj a (.neg b)) :: C) t),
    .notF b]

theorem use_ready (e : pos (.arr a b) ∈ C) (h : t.check k (neg a :: C) = true) :
    Path.Ready k C (useAt a b C t) :=
  ⟨e,⟨List.mem_cons_self,weaken_ok
    (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))) h⟩,
    List.mem_cons_self,trivial⟩

theorem use_here (a b : E) (C : Br) (t : Tree) :
    pos b ∈ Path.goal (useAt a b C t) C := List.mem_cons_self

def schema (q : Fm) := E.arr (.guard .nat (.slot 0)) (form (enter names .nat) q)

theorem opened (q : Fm) (n : Nat) :
    E.plug (value n) 0 (schema q) = .arr (.number (value n)) (form names (specialize q n)) := by
  have h : ClosedAt 0 (value n) :=
    closedOfOK (symbolicOK (k := 2) (by decide) (symbolic n []))
  have g : E.plug (value n) 0 (.guard .nat (.slot 0)) = .number (value n) :=
    mapGuard (plugAction (value n) h) .nat 0 (.slot 0)
  have v : E.plug (value n) 0 (form (enter names .nat) q) =
      form names (specialize q n) :=
    StockGroundSource.formInstantiate names (fun _ _ => trivial) (.num (numeral n)) rfl q
  simp only [schema,E.arr,E.plug,g,v]

def entered (q : Fm) (n : Nat) (C : Br) :=
  pos (E.plug (value n) 0 (schema q)) :: C

def numeralProof (q : Fm) (n : Nat) (C : Br) :=
  StockPALeavesSymbolicSix.number
    (neg (.number (value n)) :: entered q n C) (value n)

def positiveAt (q : Fm) (n : Nat) (C : Br) : Path :=
  .allT 0 (schema q) (value n) ::
    useAt (.number (value n)) (form names (specialize q n)) (entered q n C) (numeralProof q n C)

theorem positive_ready (g : 1 < k) (e : pos (form names (.all .nat q)) ∈ C) (n : Nat) :
    Path.Ready k C (positiveAt q n C) := by
  refine ⟨⟨e,(symbolicOK (Nat.lt_trans (by decide) g) (symbolic n [])).check⟩,?_⟩
  apply use_ready (C:=entered q n C)
  · rw [entered,opened]; exact List.mem_cons_self
  · exact numberChecked g (symbolic _ _) List.mem_cons_self

theorem positive_here (q : Fm) (n : Nat) (C : Br) :
    pos (form names (specialize q n)) ∈ Path.goal (positiveAt q n C) C := use_here ..

#print axioms use_ready
#print axioms opened
#print axioms positive_ready
#print axioms positive_here
end StockSponsor.Live.Gentzen.Cover

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source RichGentzen Signed
variable {k : Nat}
def atom (i : Input k) (j : Nat) := E.ap (.p 1 (index i)) (value j)
def literal (i : Input k) (j : Nat) := form names (Package.claim i j)
def clause (i : Input k) := Fm.imp (duty i) (Schema.next (invariant i))
def ruleAt (i : Input k) (j : Nat) := E.arr (atom i j) (atom i (j+1))

theorem clauseAt (i : Input k) (j : Nat) :
    form names (specialize (clause i) j) = .arr (literal i j) (ruleAt i j) := rfl

end StockSponsor.Live.Gentzen.Cover

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Observed
open Z3Source RichGentzen Signed
open WOEditor.Dialogue (History Facts)
open Use (label)
variable {c : Ctx} {a : Fm} {H : History}
def goal (c : Ctx) (H : History) (a : Fm) := translate c ⟨Facts H,[a]⟩
theorem occurs {b : Signed} : b ∈ goal c H a ↔
    (b ∈ freeGuards c ∨ b = neg (form names a)) ∨ ∃ z ∈ H, label z = b := by
  simp only [goal,translate,Facts,List.map_map,List.mem_append,List.mem_map,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  exact or_right_comm

end StockSponsor.Live.Gentzen.Observed

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open RichGentzen Signed
open WOEditor.Dialogue (History)
variable {k : Nat} {i : Input k} {j x : Nat} {H : History} {C : Br}
structure Givens (i : Input k) (H : History) (C : Br) : Prop where
  guards : freeGuards (Package.scope i) ⊆ C
  zero : pos (atom i 0) ∈ C
  next : pos (form names (step i)) ∈ C
  cells : ∀ z ∈ H, Use.label z ∈ C

theorem Givens.weaker {L : History} (h : Givens i H C) (a : L ⊆ H) :
    Givens i L C :=
  ⟨h.guards,h.zero,h.next,fun z e => h.cells z (a e)⟩

theorem includeDuty (g : Givens i H C) (e : (j,x) ∈ H) :
    (Package.respond i j x).goal ⊆ neg (literal i j)::C := by
  intro b a
  change b ∈ Observed.goal (Package.scope i) [(j,x)] (Package.claim i j) at a
  rcases Observed.occurs.mp a with (h|rfl) | ⟨z,m,rfl⟩
  · exact List.mem_cons_of_mem _ (g.guards h)
  · exact List.mem_cons_self
  · cases List.mem_singleton.mp m
    exact List.mem_cons_of_mem _ (g.cells _ e)

end StockSponsor.Live.Gentzen.Cover



/-!
**Search terms** · online proof of progress, both current and
previous duties still open | exact preservation of the number of cuts
in checked instances under implication and universal elimination.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}
open Printed (press)
open Cover (Givens atom ruleAt clause literal)
open WOEditor.Dialogue (History Facts)
namespace Online
variable {i : Input k} {j x : Nat} {a b : E} {H : History} {w : List Nat}

def imp (a b : E) (C : Br) (t u : CutTree) :=
  CutTree.notT (.conj a (.neg b))
    (.andF a (.neg b) (.thin (neg a::C) t) (.notF b (.thin (pos b::C) u)))

theorem imp_ok (e : pos (.arr a b) ∈ C) (h : t.check k (neg a::C) = true)
    (v : u.check k (pos b::C) = true) : (imp a b C t u).check k C = true := by
  have x := Printed.thin (List.cons_subset_cons (neg a)
    (List.subset_cons_of_subset (neg (.conj a (.neg b))) (List.Subset.refl C))) h
  have y := Printed.thin (List.cons_subset_cons (pos b) (List.subset_cons_of_subset (neg (.neg b))
    (List.subset_cons_of_subset (neg (.conj a (.neg b))) (List.Subset.refl C)))) v
  exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true e,(Bool.and_eq_true ..).mpr
    ⟨(Bool.and_eq_true ..).mpr ⟨decide_eq_true List.mem_cons_self,x⟩,
      (Bool.and_eq_true ..).mpr ⟨decide_eq_true List.mem_cons_self,y⟩⟩⟩

theorem imp_cost (a b : E) (C : Br) (t u : CutTree) :
    cuts (imp a b C t u) = cuts t + cuts u := rfl

def left (a b : E) (C : Br) (u : CutTree) : Zipper :=
  [.notT (.conj a (.neg b)),.left a (.neg b) (.notF b (.thin (pos b::C) u)),.thin (neg a::C)]

def right (a b : E) (C : Br) (t : CutTree) : Zipper :=
  [.notT (.conj a (.neg b)),.right a (.neg b) (.thin (neg a::C) t),.notF b,.thin (pos b::C)]

theorem pair (a b : E) (C : Br) (t u : CutTree) :
    Zipper.put (left a b C u) t = imp a b C t u ∧
      Zipper.put (right a b C t) u = imp a b C t u := ⟨rfl,rfl⟩

def theory (q : Z3Source.Fm) (j : Nat) (C : Br) (t : CutTree) :=
  Path.plug (Cover.positiveAt q j C) (.thin (pos (form names (specialize q j))::C) t)

theorem theory_ok {q : Z3Source.Fm} (g : 1 < k)
    (e : pos (form names (.all .nat q)) ∈ C)
    (h : t.check k (pos (form names (specialize q j))::C) = true) :
    (theory q j C t).check k C = true :=
  (Path.accepted ..).mpr ⟨Cover.positive_ready g e j,
    Printed.thin (Cover.includeHead (Cover.positive_here ..) (Path.keeps ..)) h⟩

theorem theory_cost (q : Z3Source.Fm) (j : Nat) (C : Br) (t : CutTree) :
    cuts (theory q j C t) = cuts t := (Path.transparent ..).trans rfl

def outer (q : Z3Source.Fm) (j : Nat) (C : Br) : Zipper :=
  Path.outer (Cover.positiveAt q j C) ++ [.thin (pos (form names (specialize q j))::C)]

theorem enter (q : Z3Source.Fm) (j : Nat) (C : Br) (t : CutTree) :
    Zipper.put (outer q j C) t = theory q j C t := Zipper.append ..

#print axioms imp_ok
#print axioms theory_ok
end Online
end StockSponsor.Live.Gentzen



/-!
**Search terms** · online inference composing two actual partial
proofs | exact address of each premise and additive cut price |
no use of later responses or predicted normal forms.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}
open Printed (press)
open Cover (Givens atom ruleAt clause)
open WOEditor.Dialogue (History Facts)
namespace Online
variable {i : Input k} {j x : Nat} {a b : E} {H : History} {w : List Nat}

def endAt (i : Input k) (j : Nat) (C : Br) := neg (atom i j)::C
def stepAt (i : Input k) (j : Nat) (C : Br) :=
  pos (.arr (Cover.literal i j) (ruleAt i j))::endAt i (j+1) C
def modus (i : Input k) (j : Nat) (C : Br) := pos (ruleAt i j)::stepAt i j C
def last (i : Input k) (j : Nat) := CutTree.clash (.p 1 (Cover.index i)) (value (j+1))

def prior (i : Input k) (j : Nat) (C : Br) (u : CutTree) :=
  imp (atom i j) (atom i (j+1)) (modus i j C) (.thin (endAt i j C) u) (last i j)

def duty (i : Input k) (j x : Nat) (C : Br) (t : CutTree) :=
  CutTree.thin (neg (Cover.literal i j)::C) (.thin (Package.respond i j x).goal t)

def rung (i : Input k) (j x : Nat) (C : Br) (t u : CutTree) :=
  theory (clause i) j (endAt i (j+1) C)
    (imp (Cover.literal i j) (ruleAt i j) (stepAt i j C) (duty i j x C t) (prior i j C u))

theorem checked (g : Givens i H C) (m : (j,x) ∈ H)
    (h : t.check k (Package.respond i j x).goal = true)
    (v : u.check k (endAt i j C) = true) :
    (rung i j x C t u).check k (endAt i (j+1) C) = true := by
  apply theory_ok (q:=clause i) i.level (List.mem_cons_of_mem _ g.next)
  rw [Cover.clauseAt]
  apply imp_ok (a:=Cover.literal i j) (b:=ruleAt i j) List.mem_cons_self
  · exact Printed.thin (List.cons_subset_cons _ (by
      intro _ b; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)))
      (Printed.thin (Cover.includeDuty g m) h)
  apply imp_ok (a:=atom i j) (b:=atom i (j+1)) List.mem_cons_self
  · exact Printed.thin (List.cons_subset_cons _ (by
      intro _ b; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)))) v
  exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true List.mem_cons_self,decide_eq_true
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem cost (i : Input k) (j x : Nat) (C : Br) (t u : CutTree) :
    cuts (rung i j x C t u) = cuts t + cuts u := by
  rw [rung,theory_cost,imp_cost,prior,imp_cost]
  rfl

#print axioms checked
#print axioms cost
end Online
end StockSponsor.Live.Gentzen
