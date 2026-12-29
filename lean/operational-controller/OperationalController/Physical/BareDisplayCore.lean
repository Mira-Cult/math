import OperationalController.Physical.PathContextCore
/-! Exact original reply context and whole unmodified source proof
embedding; readCell theorem deferred to actual observed graph decoder. -/
section

/-!
**Search terms** · direct Stock response with no instance cut |
literal unmodified derivation at an explicit ordered occurrence |
cut inventory preserved for every predicate on cut formulas.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open Z3Source RichGentzen Signed
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor (entry)
open Shift (reserve)
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
  {a b : Fm} {Γ Δ : List Fm}
open WOEditor.Pivot renaming count → cutsIn
open Package (question)

def room (i : Input k) := Package.scope (reserve i)
def task (i : Input k) (j : Nat) := Package.claim (reserve i) j

theorem extra (i : Input k) : Diagram.Ren.Sound i.root.context (room i) Diagram.Ren.idMap := by
  have v := Package.extra i.root.context .nat
  have u := Package.extra (Shift.more i).root.context .nat
  have w := Package.extra (reserve i).root.context .real
  refine ⟨i.len.trans (Package.len (reserve i)).symm,?_⟩
  intro t h j m
  exact w.2 _ ((Diagram.Ren.ok (v.1.trans u.1) _).symm.trans h) _
    (u.2 _ ((Diagram.Ren.ok v.1 _).symm.trans h) _ (v.2 _ h _ m))

theorem specialize (i : Input k) (j x : Nat) :
    Gentzen.specialize (question (reserve i) j) x = .and (entry j x) (Package.body i) :=
  congr (congrArg Fm.and (WOEditor.Cursor.instantiateAt j x)) (Shift.openPair i j x)

def call (i : Input k) (j x : Nat) :=
  Pf.exR .nat (question (reserve i) j) (Package.num x)
    (.andR (.id (entry j x)) (.wkL (entry j x) (Package.proof i)))

theorem accepted (i : Input k) (j x : Nat) :
    infer (room i) (call i j x) = some ⟨[entry j x],[task i j]⟩ := by
  have h := WOEditor.Room.grow (extra i) (Package.checked i)
  have e : (entry j x).wf (room i) = true := WOEditor.Room.formula
    (Package.embedding (reserve i)) (WOEditor.entryOK i.level j x)
  have w := Package.demand (reserve i) j
  rw [Package.claim,Fm.wf,Bool.and_eq_true] at w
  have a : (question (reserve i) j).subst .nat 0 (Package.num x) =
      .and (entry j x) (Package.body i) := specialize ..
  have u : (Package.num x).has (room i) .nat = true := Package.witness ..
  rw [call,infer,infer,infer,infer,h]
  rw [← show Package.scope (reserve i) = room i from rfl] at e u ⊢
  simp only [e,w.1,w.2,u,a,Bool.and_self,decide_true,↓reduceIte]
  rfl

def input (i : Input k) (j x : Nat) : Input k :=
  ⟨i.level,⟨room i,call i j x⟩,Package.len _,⟨[entry j x],[task i j]⟩,accepted ..⟩

theorem same (i : Input k) (j x : Nat) :
    (input i j x).goal = (Package.respond (reserve i) j x).goal := rfl

theorem address (i : Input k) (j x : Nat) :
    lookupScope (input i j x).root (0::1::0::Package.route i) =
      some (room i,i.root.original) := Package.original ..

theorem inventory (i : Input k) (j x : Nat) (P : Fm → Bool) :
    cutsIn P (call i j x) = cutsIn P i.root.original := by
  simp only [call,cutsIn,Package.cost,Nat.zero_add]

#print axioms extra
#print axioms specialize
#print axioms accepted
#print axioms same
#print axioms address
#print axioms inventory
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · guarded sequent abstraction as a cut-free proof
context | uncurry arbitrary ordered antecedents and succedents |
no renaming of the input subtree, including captured parameters.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open Z3Source RichGentzen Signed
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor (entry)
open Shift (reserve)
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
  {a b : Fm} {Γ Δ : List Fm}

def yes (a : Fm) := pos (form names a)
def no (a : Fm) := neg (form names a)

def arrow (a b : Fm) : Path :=
  [.notF (.conj (form names a) (.neg (form names b))),
    .andT (form names a) (.neg (form names b)),.notT (form names b)]

theorem implication (h : no (.imp a b) ∈ C) :
    Path.Ready k C (arrow a b) ∧
    yes a ∈ Path.goal (arrow a b) C ∧ no b ∈ Path.goal (arrow a b) C :=
  ⟨⟨h,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,trivial⟩,
    List.mem_cons_of_mem _ List.mem_cons_self,List.mem_cons_self⟩

def openLeft : List Fm → Fm → Path
  | [], _ => []
  | a::l, b => openLeft l (.imp a b) ++ arrow a b

theorem leftSide (h : no (Package.curry Γ b) ∈ C) :
    Path.Ready k C (openLeft Γ b) ∧
    Γ.map yes ⊆ Path.goal (openLeft Γ b) C ∧
    no b ∈ Path.goal (openLeft Γ b) C := by
  induction Γ generalizing b with
  | nil => exact ⟨trivial,List.nil_subset _,h⟩
  | cons a l ih =>
    obtain ⟨u,v,w⟩ := ih (b:=.imp a b) h
    obtain ⟨x,y,z⟩ := implication (k:=k) w
    rw [openLeft,List.map_cons,Path.goal_append]
    exact ⟨u.comp x,Cover.includeHead y (v.trans (Path.keeps ..)),z⟩

def openRight : List Fm → Path
  | [] => []
  | a::l => .notT (form names a) :: openRight l

theorem rightSide (h : (Package.oppose Γ Δ).map yes ⊆ C) :
    Path.Ready k C (openRight Δ) ∧ Γ.map yes ++ Δ.map no ⊆ Path.goal (openRight Δ) C := by
  have h₁ (Γ Δ : List Fm) : Γ.map yes ⊆ (Package.oppose Γ Δ).map yes := by
    induction Δ generalizing Γ with
    | nil => exact List.Subset.refl _
    | cons a l ih =>
      exact (List.subset_cons_of_subset (yes (.neg a)) (List.Subset.refl _)).trans (ih (.neg a::Γ))
  induction Δ generalizing Γ C with
  | nil => rw [List.map_nil,List.append_nil]; exact ⟨trivial,h⟩
  | cons a l ih =>
    have y : yes (.neg a) ∈ C := h (h₁ (.neg a::Γ) l List.mem_cons_self)
    obtain ⟨e,z⟩ := ih (Γ:=.neg a::Γ) (C:=no a::C) (List.subset_cons_of_subset _ h)
    refine ⟨⟨y,e⟩,?_⟩
    rw [List.map_cons]
    obtain ⟨v,w⟩ := Support.both.mp z
    exact Support.both.mpr ⟨(List.cons_subset.mp v).2,
      Cover.includeHead (Path.keeps (openRight l) (no a::C) List.mem_cons_self) w⟩

def opening (i : Input k) :=
  openLeft (Package.spine i) .bot ++ openRight i.sequent.suc

theorem opens (h : no (Package.body i) ∈ C) (v : freeGuards i.root.context ⊆ C) :
    Path.Ready k C (opening i) ∧ i.goal ⊆ Path.goal (opening i) C := by
  obtain ⟨a,b,_⟩ := leftSide (k:=k) (Γ:=Package.spine i) h
  obtain ⟨d,e⟩ := rightSide (k:=k) (Γ:=i.sequent.ant) (Δ:=i.sequent.suc) b
  refine ⟨a.comp d,?_⟩
  unfold Input.goal translate
  rw [List.append_assoc]
  refine Support.both.mpr ⟨v.trans (Path.keeps ..),?_⟩
  rw [opening,Path.goal_append]
  exact e

#print axioms implication
#print axioms leftSide
#print axioms rightSide
#print axioms opens
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · literal embedding of the unmodified guarded proof
board inside a reply proof | all surrounding inferences cut-free |
the response is read from the proof and applies to open sequents.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open Z3Source RichGentzen Signed
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor (entry)
open Shift (reserve)
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
  {a b : Fm} {Γ Δ : List Fm}

def goal (i : Input k) (j x : Nat) := (input i j x).goal

def context (i : Input k) (j x : Nat) : Path :=
  trial (Package.question (reserve i) j) x (goal i j x) ++
    (.right (form names (entry j x)) (form names (Package.body i)) (Tight.idAt j x) :: opening i)

theorem guards (i : Input k) : freeGuards i.root.context ⊆ freeGuards (room i) := by
  intro m h
  obtain ⟨r,v,d⟩ := List.mem_flatMap.mp h
  obtain ⟨z,c,rfl⟩ := List.mem_map.mp d
  have f : i.root.context.allows (SortTy.ofLevel r) = true := by
    simp [Ctx.allows,SortTy.level_ofLevel,List.mem_range.mp v]
  exact free_mem ((Diagram.Ren.ok (extra i).1 _).symm.trans f)
    ((extra i).2 _ f z (List.mem_range.mp c))

theorem ready (i : Input k) (j x : Nat) :
    Path.Ready k (goal i j x) (context i j x) ∧
    i.goal ⊆ Path.goal (context i j x) (goal i j x) := by
  let a := trial (Package.question (reserve i) j) x (goal i j x)
  let D := Path.goal a (goal i j x)
  let C := no (Package.body i)::D
  have d : neg (form names (.and (entry j x) (Package.body i))) ∈ D := by
    rw [←specialize]
    exact trial_at ..
  have v := Path.keeps a (goal i j x)
  have z : Use.label (j,x) ∈ D := v (List.mem_append_left _
    (List.mem_append_right _ List.mem_cons_self))
  have c : freeGuards i.root.context ⊆ C := by
    intro _ h
    exact List.mem_cons_of_mem _ (v (List.mem_append_left _ (List.mem_append_left _ (guards i h))))
  have h : Path.Ready k (goal i j x) a := trial_ready i.level (List.mem_append_right _
    List.mem_cons_self) _
  obtain ⟨g,b⟩ := opens (i:=i) List.mem_cons_self c
  rw [context,Path.goal_append]
  exact ⟨h.comp ⟨⟨d,Tight.id_ok _ _ z⟩,g⟩,b⟩

def place (i : Input k) (j x : Nat) (t : CutTree) :=
  Path.plug (context i j x) (.thin i.goal t)

def hole (i : Input k) (j x : Nat) := Path.outer (context i j x) ++ [.thin i.goal]

theorem inside (i : Input k) (j x : Nat) (t : CutTree) :
    Zipper.put (hole i j x) t = place i j x t := Zipper.append ..

theorem untouched (i : Input k) (j x : Nat) (t : CutTree) :
    Zipper.atPath (place i j x t) (Zipper.path (hole i j x)) = some (hole i j x,t) ∧
      cuts (place i j x t) = cuts t := by
  refine ⟨?_,(Path.transparent ..).trans rfl⟩
  rw [←inside,Zipper.get]

theorem checked (j x : Nat) (h : t.check k i.goal = true) :
    (place i j x t).audit k (Package.respond (reserve i) j x).goal = true :=
  (Bool.and_eq_true ..).mpr ⟨((Bool.and_eq_true _ _ |>.mp (input i j x).audited).1),
    (Path.accepted ..).mpr ⟨(ready i j x).1,Printed.thin (ready i j x).2 h⟩⟩

def print (i : Input k) (j x : Nat) (z : Tree) :=
  Path.put (context i j x) (weaken i.goal (Path.goal (context i j x) (goal i j x)) z)

theorem printed (i : Input k) (j x : Nat) (z : Tree) :
    press (goal i j x) (place i j x (embed z)) = print i j x z := by
  rw [place,Path.clean,Printed.press,Printed.same]; rfl

theorem audited (j x : Nat) {z : Tree} (h : z.audit k i.goal = true) :
    (print i j x z).audit k (Package.respond (reserve i) j x).goal = true := by
  rw [←printed]
  have e := internalized h
  have a := checked j x ((Bool.and_eq_true _ _ |>.mp e).2)
  exact Printed.normal a (((untouched ..).2).trans (Printed.clear _))

#print axioms ready
#print axioms untouched
#print axioms checked
#print axioms printed
#print axioms audited
end StockSponsor.Live.Gentzen.Bare

end
