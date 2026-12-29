import OperationalController.Physical.CellRecovery
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed Z3Source
open WOEditor (entry negated firstBody secondBody thirdBody)
open Aperture.Bridge (PR)

namespace Tight
def forks (p : PR 2) (n x y : Nat) : Path :=
  let u := form names (entry n x)
  let v := form names (entry (n+1) y)
  let b := form names (negated p x y)
  [.right u (.conj v b) (idAt n x),.right v b (idAt (n+1) y)]

end Tight
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open RichGentzen Signed
open WOEditor (entry negated firstBody secondBody thirdBody)
open Aperture.Bridge (PR)
variable {k n x y : Nat} {p : PR 2} {C : Br} {u : Tree}

def inner (p : PR 2) (n : Nat) := form names (specialize (firstBody p) n)
def pairPath (p : PR 2) (n x y : Nat) (C : Br) : Path :=
  let a := trial (secondBody p n) x C
  let b := trial (thirdBody p n x) y (Path.goal a C)
  a ++ b

theorem atPair (g : 1 < k) (e : neg (inner p n) ∈ C) (x y : Nat) :
    Path.Ready k C (pairPath p n x y C) ∧
    neg (form names (.and (entry n x) (.and (entry (n+1) y) (negated p x y)))) ∈
      Path.goal (pairPath p n x y C) C := by
  let D := Path.goal (trial (secondBody p n) x C) C
  have a := trial_ready (a:=secondBody p n) g e x
  have b := trial_ready (C:=D) (a:=thirdBody p n x) g (trial_at (secondBody p n) x C) y
  have f := trial_at (thirdBody p n x) y D
  rw [specialize,WOEditor.instantiate] at f
  exact ⟨a.comp b,by rw [pairPath,Path.goal_append]; exact f⟩

def pairProof (p : PR 2) (n x y : Nat) (C : Br) (q : Tree) :=
  let w := pairPath p n x y C ++ Tight.forks p n x y
  Path.put w (weaken [neg (form names (negated p x y))] (Path.goal w C) q)

end StockSponsor.Live.Gentzen.Cover
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source Aperture
open Aperture.Bridge (PR)
open WOEditor.Dialogue (History Facts)
variable {k : Nat}
def request (i : Input k) (p : PR 2) (H : History) : Z3Source.Seq :=
  ⟨front i ++ Facts H,[result i p]⟩

open RichGentzen Signed
open Use (label)
variable {i : Input k} {p : PR 2} {H : History}
def boundary (i : Input k) (p : PR 2) (H : History) := translate (space i) (request i p H)

theorem formed (i : Input k) (p : PR 2) (H : History) :
    (request i p H).wf (space i) = true := by
  have v := OpenWf.checked (consumed i p)
  have h := (WOEditor.Fibres.Motor.Pilot.Display.facts H).proper i.level
  simp only [Z3Source.Seq.wf,Bool.and_eq_true,List.all_eq_true,request] at v ⊢
  refine ⟨?_,v.2⟩
  intro a m
  rcases List.mem_append.mp m with b|b
  · exact v.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ b))
  · exact WOEditor.Room.formula (Use.space (length i) (Nat.lt_trans (positive i) (free i))) (h _ b)

theorem present {b : Signed} : b ∈ boundary i p H ↔
    b ∈ boundary i p [] ∨ ∃ z ∈ H, label z = b := by
  simp only [boundary,translate,request,Facts,List.map_append,List.mem_append,List.map_nil,
    List.map_map,List.mem_map,List.not_mem_nil]
  change ((_ ∨ (_ ∨ ∃ z ∈ H, label z = b)) ∨ _) ↔ _
  simp only [← or_assoc,or_false]
  exact or_right_comm

end StockSponsor.Live.Gentzen.Cover
namespace StockSponsor.Live.Gentzen.Cover
open RichGentzen Signed
open Aperture.Bridge (PR)
open WOEditor.Dialogue (History)
variable {k : Nat}
theorem givens (i : Input k) (p : PR 2) (H : History) : Givens i H (boundary i p H) := by
  constructor
  · intro m h
    apply List.mem_append_left
    apply List.mem_append_left
    obtain ⟨r,v,d⟩ := List.mem_flatMap.mp h
    obtain ⟨z,c,rfl⟩ := List.mem_map.mp d
    have f : (Package.scope i).allows (Z3Source.SortTy.ofLevel r) = true := by
      simp [Z3Source.Ctx.allows,Z3Source.SortTy.level_ofLevel,List.mem_range.mp v]
    apply free_mem (show (space i).allows _ = true from (Z3Source.Ctx.allows_push _ _ _).trans f)
    rw [space,Z3Source.Diagram.depth f]
    have e := List.mem_range.mp c
    unfold Z3Source.under
    split <;> omega
  · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact fun z e => present.mpr (.inr ⟨z,e,rfl⟩)

end StockSponsor.Live.Gentzen.Cover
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
namespace Join
open Aperture.Bridge (PR)
open Cover (pairPath boundary)
open WOEditor (negated)
variable {n y : Nat} {p : PR 2}

def ground (p : PR 2) (x y : Nat) := [neg (form names (negated p x y))]
def trail (p : PR 2) (n x y : Nat) (C : Br) :=
  pairPath p n x y C ++ Tight.forks p n x y
def witness (p : PR 2) (n x y : Nat) (C : Br) (t : CutTree) :=
  Path.plug (trail p n x y C) (.thin (ground p x y) t)

theorem ready (g : 1 < k) (e : neg (Cover.inner p n) ∈ C)
    (a : Use.label (n,x) ∈ C) (b : Use.label (n+1,y) ∈ C)
    (h : t.check k (ground p x y) = true) : (witness p n x y C t).check k C = true := by
  obtain ⟨v,m⟩ := Cover.atPair g e x y
  have z := Path.keeps (pairPath p n x y C) C
  apply (Path.accepted ..).mpr
  refine ⟨v.comp ⟨⟨m,Tight.id_ok _ _ (z a)⟩,⟨List.mem_cons_self,
    Tight.id_ok _ _ (List.mem_cons_of_mem _ (z b))⟩,trivial⟩,Printed.thin ?_ h⟩
  rw [trail,Path.goal_append]
  intro d r
  cases List.mem_singleton.mp r
  exact List.mem_cons_self

theorem print (p : PR 2) (n x y : Nat) (C : Br) (t : CutTree) :
    press C (witness p n x y C t) = Cover.pairProof p n x y C (press (ground p x y) t) :=
  (Path.clean ..).trans rfl

theorem count (p : PR 2) (n x y : Nat) (C : Br) (t : CutTree) :
    cuts (witness p n x y C t) = cuts t :=
  (Path.transparent ..).trans rfl

def side (i : Input k) (p : PR 2) (H : History) (n : Nat) :=
  neg (Cover.inner p n) :: Path.goal (trial (Cover.required i p) n (boundary i p H)) (boundary i p H)

def put (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (t u : CutTree) :=
  Path.plug (trial (Cover.required i p) n (boundary i p H))
    (.andF (Cover.inner p n) (atom i (n+2))
      (witness p n x y (side i p H n) t)
      (.thin (target i (n+2) H) u))

theorem total (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (t u : CutTree) :
    cuts (put i p H n x y t u) = cuts t + cuts u := by
  rw [put,Path.transparent,cuts,count]; rfl

theorem checked (a : (n,x) ∈ H) (b : (n+1,y) ∈ H)
    (e : t.check k (ground p x y) = true) (h : u.check k (target i (n+2) H) = true) :
    (put i p H n x y t u).audit k (boundary i p H) = true := by
  let C := boundary i p H
  let z := trial (Cover.required i p) n C
  let D := Path.goal z C
  have g := Cover.givens i p H
  have m : arena i H ⊆ C := List.subset_append_left _ _
  have j : neg (E.conj (Cover.inner p n) (atom i (n+2))) ∈ D := trial_at (Cover.required i p) n C
  have d : neg (form names (.ex .nat (Cover.required i p))) ∈ C :=
    List.mem_append_right _ List.mem_cons_self
  refine (Bool.and_eq_true ..).mpr ⟨well_iff.mpr
    (typed_translate i.level (Cover.length i) (Cover.formed i p H)),?_⟩
  apply (Path.accepted ..).mpr
  refine ⟨trial_ready i.level d _,?_⟩
  rw [CutTree.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨j,ready i.level List.mem_cons_self ?_ ?_ e⟩,
    Printed.thin (List.cons_subset_cons _ (m.trans (Path.keeps ..))) h⟩
  · exact List.mem_cons_of_mem _ (Path.keeps z C (g.cells _ a))
  · exact List.mem_cons_of_mem _ (Path.keeps z C (g.cells _ b))

#print axioms ready
#print axioms print
#print axioms total
#print axioms checked
end Join
end Online
end StockSponsor.Live.Gentzen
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
namespace Join
open Aperture.Bridge (PR)
open Cover (pairPath boundary)
open WOEditor (negated)
variable {n y : Nat} {p : PR 2}

def arithmetic (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (u : CutTree) : Zipper :=
  Path.outer (trial (Cover.required i p) n (boundary i p H)) ++
    (.left (Cover.inner p n) (atom i (n+2)) (.thin (target i (n+2) H) u) ::
      (Path.outer (trail p n x y (side i p H n)) ++ [.thin (ground p x y)]))

def progress (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (t : CutTree) : Zipper :=
  Path.outer (trial (Cover.required i p) n (boundary i p H)) ++
    [.right (Cover.inner p n) (atom i (n+2)) (witness p n x y (side i p H n) t),
      .thin (target i (n+2) H)]

theorem restore (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (t u : CutTree) :
    Zipper.put (arithmetic i p H n x y u) t = put i p H n x y t u ∧
    Zipper.put (progress i p H n x y t) u = put i p H n x y t u := by
  constructor
  · rw [arithmetic,Zipper.append]
    change Path.plug _ (.andF _ _ (Zipper.put (_ ++ _) t) _) = _
    rw [Zipper.append]; rfl
  · rw [progress,Zipper.append]; rfl

theorem located (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (t u : CutTree) :
    let z := put i p H n x y t u
    let a := arithmetic i p H n x y u
    let b := progress i p H n x y t
    Zipper.atPath z (Zipper.path a) = some (a,t) ∧
      Zipper.atPath z (Zipper.path b) = some (b,u) := by
  dsimp only
  constructor
  · rw [←(restore ..).1,Zipper.get]
  · rw [←(restore ..).2,Zipper.get]

#print axioms restore
#print axioms located
end Join
end Online
end StockSponsor.Live.Gentzen
