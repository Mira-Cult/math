import OperationalController.Physical.PaidEventCore
/-! Original terminal two-job suffix and capture-free output assembly. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
namespace Script
variable {g : Nat} {E F A : Type} {m t : Mark g}
def relabel (f : E → F) : {x : Mark g} → Script g E A x → Script g F A x
  | _, .stop a => .stop a
  | _, .tick e h u => .tick (f e) h (fun _ => relabel f (u ()))
  | _, .ask j e y h u => .ask j (fun x => f (e x)) y h (fun x => relabel f (u x))

theorem Front.relabeled (f : E → F) {p : Script g E A m} {q : Script g E A t} {l : List E}
    (h : Front p l q) : Front (p.relabel f) (l.map f) (q.relabel f) := by
  induction h with
  | nil => exact .nil _
  | cons _ ih => exact .cons ih


end Script
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Wrapper
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open Printed (cuts)
variable {k : Nat} {C D R F : Br} {t u : CutTree} {a : E}

def conditions : Br → E
  | [] => .neg .bot
  | .pos a :: C => .conj a (conditions C)
  | .neg a :: C => .conj (.neg a) (conditions C)

def clause (C : Br) : E := .neg (conditions C)

theorem typedConditions (h : typed k C) : OK k [] (conditions C) .fm := by
  induction C with
  | nil => exact .neg .bot
  | cons a C ih =>
    have b := ih (fun m u => h m (List.mem_cons_of_mem _ u))
    cases a with
    | pos a => exact .conj (h _ List.mem_cons_self) b
    | neg a => exact .conj (.neg (h _ List.mem_cons_self)) b

theorem typedClause (h : well k C = true) : OK k [] (clause C) .fm :=
  .neg (typedConditions (well_iff.mp h))

/-- R is the entire original signed list and C is its remaining suffix.
The final weakening restores literal order and all duplicates. -/
def unpack (R : Br) : Br → Zipper
  | [] => [.thin R]
  | .pos a :: C => .andT a (conditions C) :: unpack R C
  | .neg a :: C => .andT (.neg a) (conditions C) :: .notT a :: unpack R C

def pack (C : Br) : Zipper := .notF (conditions C) :: unpack C C

theorem target (R C D : Br) : Zipper.goal (unpack R C) D = R := by
  induction C generalizing D with
  | nil => rfl
  | cons a C ih => cases a <;> exact ih _

theorem site (C D : Br) : Zipper.goal (pack C) D = C := target ..

theorem free (R C : Br) : Zipper.cost (unpack R C) = 0 := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    cases a <;> simp only [unpack,Zipper.cost,List.map_cons,List.sum_cons,Outer.count,
      Nat.zero_add] <;> exact ih

theorem transparent (C : Br) : Zipper.cost (pack C) = 0 := by
  change 0 + Zipper.cost (unpack C C) = 0
  rw [free]

theorem ready (h : R ⊆ C ++ D) (p : pos (conditions C) ∈ D) :
    Zipper.Ready k D (unpack R C) := by
  induction C generalizing D with
  | nil => exact ⟨h,trivial⟩
  | cons a C ih =>
    cases a with
    | pos a =>
      refine ⟨p,ih ?_ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      intro b m
      have f := h m
      simp only [Outer.enter,List.cons_append,List.mem_cons,List.mem_append] at f ⊢
      exact f.elim (fun e => .inr (.inl e))
        (fun e => e.imp_right (fun y => .inr (.inr y)))
    | neg a =>
      refine ⟨p,List.mem_cons_self,ih ?_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      intro b m
      have f := h m
      simp only [Outer.enter,List.cons_append,List.mem_cons,List.mem_append] at f ⊢
      exact f.elim (fun e => .inr (.inl e))
        (fun e => e.imp_right (fun y => .inr (.inr (.inr y))))

theorem inside (p : neg (clause C) ∈ D) : Zipper.Ready k D (pack C) :=
  ⟨p,ready (List.subset_append_left ..) List.mem_cons_self⟩

theorem checked (p : neg (clause C) ∈ D) (h : t.check k C = true) :
    (Zipper.put (pack C) t).check k D = true :=
  (Zipper.check ..).mpr ⟨inside p,by rw [site]; exact h⟩

#print axioms typedClause
#print axioms site
#print axioms transparent
#print axioms ready
#print axioms checked
end StockSponsor.Live.Gentzen.Bare.Wrapper

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Wrapper
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open Printed (cuts)
variable {k : Nat} {C D R F : Br} {t u : CutTree} {a : E}

open StockLogicalBase (embed)

def goal (C D : Br) : Br := [neg (.conj (clause C) (clause D))]

def put (C D : Br) (t u : CutTree) :=
  CutTree.andF (clause C) (clause D) (Zipper.put (pack C) t) (Zipper.put (pack D) u)

def left (C D : Br) (u : CutTree) : Zipper :=
  .left (clause C) (clause D) (Zipper.put (pack D) u) :: pack C

def right (C D : Br) (t : CutTree) : Zipper :=
  .right (clause C) (clause D) (Zipper.put (pack C) t) :: pack D

theorem targets (C D R : Br) (t u : CutTree) :
    Zipper.goal (left C D u) R = C ∧ Zipper.goal (right C D t) R = D :=
  ⟨site ..,site ..⟩

theorem sites (C D : Br) (t u : CutTree) :
    Zipper.atPath (put C D t u) (Zipper.path (left C D u)) = some (left C D u,t) ∧
    Zipper.atPath (put C D t u) (Zipper.path (right C D t)) = some (right C D t,u) :=
  ⟨Zipper.get (left C D u) t,Zipper.get (right C D t) u⟩

theorem count (C D : Br) (t u : CutTree) : cuts (put C D t u) = cuts t + cuts u := by
  rw [put,cuts,Zipper.count,Zipper.count,transparent,transparent,Nat.zero_add,Nat.zero_add]

theorem accepted (e : t.audit k C = true) (h : u.audit k D = true) :
    (put C D t u).audit k (goal C D) = true := by
  rw [CutTree.audit,Bool.and_eq_true] at e h ⊢
  refine ⟨well_iff.mpr ?_,?_⟩
  · intro a v
    cases List.mem_singleton.mp v
    exact .conj (typedClause e.1) (typedClause h.1)
  rw [put,CutTree.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨List.mem_cons_self,checked List.mem_cons_self e.2⟩,checked List.mem_cons_self h.2⟩


#print axioms accepted
end StockSponsor.Live.Gentzen.Bare.Wrapper

namespace StockSponsor.Live.Gentzen.Bare.Dock
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed)
open Printed (cuts)
variable {k : Nat}
def service (g : Nat) : Range g (Mark.top g 0) where
  scale := ⟨Mark.coins g 1,fun _ _ _ _ => Mark.smaller⟩
  above _ _ := Mark.lower (by exact Nat.zero_lt_one)

def mainLog (u : CutTree) (j : Input k) :=
  Event.begin j u (Input.Board.first j).view ::
    (((Plan.start j).moves.map (Event.edit .main)) ++ [.close .main (embed j.result)])

theorem written {m : Mark (k-2)} (q : Script (k-2) (Forge.Event k) Output m) :
    (q.relabel Event.write).Every Event.Billed := by
  induction q with
  | stop => trivial
  | tick _ _ _ ih => exact ⟨trivial,ih ()⟩
  | ask _ _ _ _ _ ih => exact fun x => ⟨trivial,ih x⟩
end StockSponsor.Live.Gentzen.Bare.Dock
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Joint
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Aperture.Descent (Stream)
variable {k n m j x : Nat} {i d : Input k} {t u : CutTree} {C D : Br}
    {w : List Nat} {o : Stream} {v : Window i} {r : Receipt v.job.1}
    {a b : Mark (k-2)} {A : Type} {f : Strategy i}

def publish (j : Input k) (main : Tree) (t : CutTree) :=
  (Forge.execute k main (Forge.sheet j.goal t)).relabel Event.write

def answer (C : Br) (u : CutTree) (main : Tree) (j : Input k) :
    Program k Output (Mark.top _ 0) :=
  let x := Input.Board.first j
  let put := fun t => Wrapper.put j.goal C t u
  .tick (.join j u (put x.view)) (Mark.under _ 0 x.wages (x.debt+1)) (fun _ =>
    (Plan.start j).play (Finish.reserve _) .arithmetic (Wrapper.left j.goal C u) put
      (fun t _ => publish j main t))

def solve (C : Br) (u : CutTree) (main : Tree) : Option (Input k) → Program k Output (Mark.top _ 0)
  | some j => answer C u main j
  | none => .stop (main,none)

def suffix (C : Br) (u : CutTree) (j : Input k) (b : Option (Input k)) :
    Program k Output (Mark.top _ 1) :=
  let x := Input.Board.first j
  .tick (.begin j u x.view) (Mark.under _ 1 x.wages x.debt) (fun _ =>
    (Plan.start j).play (Dock.service _) .main [] id
      (fun t _ => solve C u (press j.goal t) b))

def secondLog (C : Br) (u : CutTree) (j : Input k) :=
  Event.join j u (Wrapper.put j.goal C (Input.Board.first j).view u) ::
    (((Plan.start j).moves.map (fun z => Event.edit .arithmetic (z.under (Wrapper.left j.goal C u)))) ++
      [.close .arithmetic (Wrapper.put j.goal C (embed j.result) u)])

theorem initial (C : Br) (u : CutTree) (j : Input k) (b : Option (Input k)) :
    Script.Front (suffix C u j b) (Dock.mainLog u j) (solve C u j.result b) := by
  have h := (Plan.start j).played (Dock.service _) .main [] id
    (fun t (_ : Unit) => solve C u (press j.goal t) b)
  rw [(Plan.launched j).1,Printed.same] at h
  exact .cons h

theorem next (C : Br) (u : CutTree) (main : Tree) (j : Input k) :
    Script.Front (answer C u main j) (secondLog C u j) (publish j main (embed j.result)) := by
  have h := (Plan.start j).played (Finish.reserve _) .arithmetic (Wrapper.left j.goal C u)
    (fun t => Wrapper.put j.goal C t u) (fun t (_ : Unit) => publish j main t)
  rw [(Plan.launched j).1] at h
  exact .cons h

theorem quiet (C : Br) (u : CutTree) (j : Input k) (b : Option (Input k)) :
    (suffix C u j b).reads = .leaf := by
  rw [(initial ..).reads]
  cases b with
  | none => rfl
  | some b =>
    rw [solve,(next ..).reads,publish]
    exact ((Forge.issued k j.result (Forge.sheet b.goal (embed b.result))).relabeled Event.write).reads

theorem billed (C : Br) (h : cuts u = 0) (j : Input k) (b : Option (Input k)) :
    (suffix C u j b).Every Event.Billed := by
  rw [suffix]
  refine ⟨trivial,Plan.priced _ _ _ _ _ _ (fun _ a => a) ?_⟩
  intro y _
  cases b with
  | none => trivial
  | some d =>
    rw [solve,answer]
    refine ⟨trivial,Plan.priced _ _ _ _ _ _ ?_ (fun _ _ => Dock.written _)⟩
    intro z q
    rw [Wrapper.count,q,h]

#print axioms suffix
#print axioms initial
#print axioms next
#print axioms quiet
#print axioms billed

end StockSponsor.Live.Gentzen.Bare.Joint

namespace StockSponsor.Live.Gentzen.Bare.Joint
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k : Nat}
def code (j : Input k) := Forge.sheet j.goal (embed j.result)

theorem builds (j : Input k) : Forge.Builds (code j) j.result := by
  have h := Forge.readout j.goal (Printed.clear j.result)
  rw [Printed.same] at h
  exact h

def finishLog (C : Br) (u : CutTree) (j d : Input k) :=
  Dock.mainLog u j ++ (secondLog C u d ++ (Forge.trace k (code d)).map Event.write)

theorem front (C : Br) (u : CutTree) (j d : Input k) :
    Script.Front (suffix C u j (some d)) (finishLog C u j d)
      (.stop (m:=Forge.place _ 0) (j.result,some d.result)) :=
  (initial ..).join ((next C u j.result d).join (((builds d).issued k j.result).relabeled Event.write))


#print axioms suffix
#print axioms billed
#print axioms front
end StockSponsor.Live.Gentzen.Bare.Joint
