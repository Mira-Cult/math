import OperationalController.Physical.ResponseRecovery
import SourceProofTransport.Indexed.StockIndexedSourceNominalRoof
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source RichGentzen Signed
variable {k j : Nat} {i : Input k} {a b : E} {t u : Tree} {C : Br} {q : Fm}

def applyImp (a b : E) (C : Br) (t u : Tree) :=
  let w := useAt a b C t
  Path.put w (weaken (pos b :: C) (Path.goal w C) u)

theorem applied (e : pos (.arr a b) ∈ C) (h : t.check k (neg a :: C) = true)
    (v : u.check k (pos b :: C) = true) : (applyImp a b C t u).check k C = true :=
  (Path.check ..).mpr ⟨use_ready e h,
    weaken_ok (includeHead (use_here ..) (Path.keeps ..)) v⟩

def applyAll (q : Fm) (j : Nat) (C : Br) (t : Tree) :=
  let w := positiveAt q j C
  Path.put w (weaken (pos (form names (specialize q j)) :: C) (Path.goal w C) t)

theorem appliedAll (g : 1 < k) (e : pos (form names (.all .nat q)) ∈ C)
    (h : t.check k (pos (form names (specialize q j)) :: C) = true) :
    (applyAll q j C t).check k C = true :=
  (Path.check ..).mpr ⟨positive_ready g e j,
    weaken_ok (includeHead (positive_here ..) (Path.keeps ..)) h⟩

def raiseUnder (a : E) (C D : Br) := weaken (neg a::C) (neg a::D)

theorem raised {D : Br} (e : C ⊆ D) (h : t.check k (neg a::C) = true) :
    (raiseUnder a C D t).check k (neg a::D) = true :=
  weaken_ok (List.cons_subset_cons _ e) h

def rung (i : Input k) (j : Nat) (C : Br) (t u : Tree) :=
  let D := neg (atom i (j+1))::C
  let K := pos (.arr (literal i j) (ruleAt i j))::D
  let M := pos (ruleAt i j)::K
  applyAll (clause i) j D (applyImp (literal i j) (ruleAt i j) K
    (raiseUnder (literal i j) C K t)
    (applyImp (atom i j) (atom i (j+1)) M (raiseUnder (atom i j) C M u)
      (.clash (.p 1 (index i)) (value (j+1)))))

theorem rung_ok (e : pos (form names (step i)) ∈ C)
    (h : t.check k (neg (literal i j)::C) = true)
    (v : u.check k (neg (atom i j)::C) = true) :
    (rung i j C t u).check k (neg (atom i (j+1))::C) = true := by
  apply appliedAll (q:=clause i) i.level (List.mem_cons_of_mem _ e)
  rw [clauseAt]
  apply applied (a:=literal i j) (b:=ruleAt i j) List.mem_cons_self
  · exact raised (by intro _ b; simp only [List.mem_cons]; exact .inr (.inr b)) h
  apply applied (a:=atom i j) (b:=atom i (j+1)) List.mem_cons_self
  · exact raised (by intro _ b; simp only [List.mem_cons]; exact .inr (.inr (.inr b))) v
  exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true List.mem_cons_self,decide_eq_true
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

#print axioms applied
#print axioms appliedAll
#print axioms clauseAt
#print axioms rung_ok
end StockSponsor.Live.Gentzen.Cover
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open RichGentzen Signed
open WOEditor.Dialogue (History)
open Aperture.Bridge (PR)
variable {k : Nat} {i : Input k} {j x : Nat} {H : History} {p : PR 2}
  {C : Br} {t : Tree} {l : List Tree} {w : List Nat}

def reply (t : Tree) := ((Package.read (StockLogicalBase.embed t)).getD (0,0)).2

def Copies (i : Input k) : List Tree → List Nat → Prop
  | [], [] => True
  | t::l, x::w => t.audit k (Package.respond i w.length x).goal = true ∧ Copies i l w
  | _, _ => False

theorem Copies.replies (a : Copies i l w) : l.map reply = w := by
  induction l generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons => contradiction
  | cons t l ih =>
    cases w with
    | nil => contradiction
    | cons x w =>
      rw [List.map_cons,ih a.2,reply,Package.audited a.1]
      rfl

theorem Copies.card (a : Copies i l w) : l.length = w.length := by
  rw [←a.replies,List.length_map]

def fold (i : Input k) (C : Br) : List Tree → Tree
  | [] => .clash (.p 1 (index i)) (value 0)
  | t::l => rung i l.length C
      (weaken (Package.respond i l.length (reply t)).goal (neg (literal i l.length)::C) t)
      (fold i C l)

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
namespace Carry
open StockPALeavesSymbolicSix
local notation "ht" => RichGentzen.bound

theorem stable (h : ht C = ht D) (a : Signed) : ht (a::C) = ht (a::D) := by
  cases a <;> simp only [RichGentzen.bound,h]

theorem weaken_eq {C' D' : Br} (h : ht C = ht D) (g : ht C' = ht D') :
    weaken C C' = weaken D D' := by
  unfold weaken Gentzen.clear
  rw [h,g]

open StockIndexedSourceNominalRoof (bracketRoof)

/-- The context of the progress goal has the same parameter bound
as the full guarded answer, for any two finite diagrams. -/
theorem arena_eq (i : Input k) (H : History) :
    ht (arena i H) = ht (freeGuards (Cover.space i)) := by
  have e : ht (Cover.boundary i .zero H) = ht (freeGuards (Cover.space i)) :=
    bracketRoof names _ _ (Cover.formed i .zero H)
  apply Nat.le_antisymm
  · rw [←e]
    exact Support.smaller (List.subset_append_left _ _)
  · exact Support.smaller (List.subset_append_left _ _)

theorem full (i : Input k) (H L : History) (p : Aperture.Bridge.PR 2) :
    ht (arena i H) = ht (Cover.boundary i p L) :=
  (arena_eq i H).trans (bracketRoof names _ _ (Cover.formed i p L)).symm

theorem height {L : History} (i : Input k) (H : History) :
    ht (arena i H) = ht (arena i L) :=
  (arena_eq i H).trans (arena_eq i L).symm

#print axioms full
#print axioms height
end Carry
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
namespace Carry
open StockPALeavesSymbolicSix
local notation "ht" => RichGentzen.bound
open Cover (useAt applyImp positiveAt numeralProof entered applyAll)

theorem program (q : E) (j : Nat) (f : Finish) (a : ∀ C D, f C = f D) (C D : Br) :
    numProgram (value j) (StockPALeavesSymbolicSix.base q) C f = numProgram (value j) (StockPALeavesSymbolicSix.base q) D f := by
  induction j generalizing f with
  | zero => exact a C D
  | succ j ih =>
    change numProgram (.succ (value j)) _ _ _ = numProgram (.succ (value j)) _ _ _
    rw [numProgram]
    apply ih
    intro U V
    simp only [StockPALeavesSymbolicSix.base,stepBase]
    simp only [a _ []]

theorem number_eq (h : ht C = ht D) (j : Nat) :
    number C (value j) = number D (value j) := by
  unfold number
  rw [h]
  simp only
  rw [program _ j _ (fun _ _ => rfl) _ (_ ++ StockPALeavesSymbolicThree.rightF _ _ (_::D))]

theorem use_eq (h : ht C = ht D) (a b : E) (t : Tree) :
    useAt a b C t = useAt a b D t := by
  unfold useAt
  rw [weaken_eq (stable h _) (stable (stable h _) _)]

theorem imp_eq (h : ht C = ht D) (a b : E) (t u : Tree) :
    applyImp a b C t u = applyImp a b D t u := by
  unfold applyImp
  dsimp only
  rw [use_eq h]
  have g : ht (Path.goal (useAt a b D t) C) = ht (Path.goal (useAt a b D t) D) :=
    stable (stable (stable h _) _) _
  rw [weaken_eq (stable h _) g]

theorem positive_eq (h : ht C = ht D) (q : Z3Source.Fm) (j : Nat) :
    positiveAt q j C = positiveAt q j D := by
  have e : ht (entered q j C) = ht (entered q j D) := stable h _
  unfold positiveAt numeralProof
  rw [number_eq (stable e _),use_eq e]

theorem all_eq (h : ht C = ht D) (q : Z3Source.Fm) (j : Nat) (t : Tree) :
    applyAll q j C t = applyAll q j D t := by
  unfold applyAll
  dsimp only
  rw [positive_eq h]
  have g : ht (Path.goal (positiveAt q j D) C) = ht (Path.goal (positiveAt q j D) D) :=
    stable (stable (stable (stable h _) _) _) _
  rw [weaken_eq (stable h _) g]

#print axioms program
#print axioms number_eq
#print axioms imp_eq
#print axioms all_eq
end Carry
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
namespace Carry
open StockPALeavesSymbolicSix
local notation "ht" => RichGentzen.bound
open Cover (literal)

theorem rung_eq (h : ht C = ht D) (i : Input k) (j : Nat) (s r : Tree) :
    Cover.rung i j C s r = Cover.rung i j D s r := by
  have e : ht (endAt i (j+1) C) = ht (endAt i (j+1) D) := stable h _
  have f : ht (stepAt i j C) = ht (stepAt i j D) := stable e _
  have g : ht (modus i j C) = ht (modus i j D) := stable f _
  unfold endAt at e
  unfold stepAt endAt at f
  unfold modus stepAt endAt at g
  unfold Cover.rung
  dsimp only [Cover.raiseUnder]
  rw [all_eq e,imp_eq f,imp_eq g,weaken_eq (stable h _) (stable f _),
    weaken_eq (stable h _) (stable g _)]

theorem fold_eq (h : ht C = ht D) (i : Input k) (l : List Tree) :
    Cover.fold i C l = Cover.fold i D l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [Cover.fold,Cover.fold,rung_eq h,ih,weaken_eq rfl (stable h _)]

theorem fresh (i : Input k) (H L : History) (l : List Tree) :
    Cover.fold i (arena i H) l = Cover.fold i (arena i L) l :=
  fold_eq (height ..) i l

#print axioms rung_eq
#print axioms fold_eq
#print axioms fresh
end Carry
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
open Cover (Givens atom ruleAt clause literal)
open WOEditor.Dialogue (History Facts)
namespace Online
variable {i : Input k} {j x : Nat} {a b : E} {H : History} {w : List Nat}

theorem imp_press (a b : E) (C : Br) (t u : CutTree) :
    press C (imp a b C t u) =
      Cover.applyImp a b C (press (neg a::C) t) (press (pos b::C) u) := rfl

theorem theory_press (q : Z3Source.Fm) (j : Nat) (C : Br) (t : CutTree) :
    press C (theory q j C t) =
      Cover.applyAll q j C (press (pos (form names (specialize q j))::C) t) :=
  (Path.clean ..).trans rfl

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
namespace Carry
open StockPALeavesSymbolicSix
local notation "ht" => RichGentzen.bound

theorem print (r : ht D = ht C) (i : Input k) (j x : Nat) (t u : CutTree) :
    press (endAt i (j+1) C) (link i j x C D t u) =
      Cover.rung i j C (weaken (Package.respond i j x).goal (neg (Cover.literal i j)::C)
        (press (Package.respond i j x).goal t)) (press (endAt i j D) u) := by
  rw [link,theory_press,Cover.clauseAt]
  erw [imp_press,saved,imp_press]
  simp only [press,endAt]
  rw [weaken_eq (stable r _) rfl]
  rfl

#print axioms print
end Carry
end Online
end StockSponsor.Live.Gentzen
