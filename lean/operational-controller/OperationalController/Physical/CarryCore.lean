import OperationalController.Physical.ResponseLink

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source
open WOEditor (packet firstBody)
open WOEditor.Direct (Source)
open Aperture.Bridge (PR)
variable {k : Nat}

def twice := NumTm.succ (.succ (.var 0))
def required (i : Input k) (p : PR 2) := Fm.and (firstBody p) (mark i twice)
def result (i : Input k) (p : PR 2) := Fm.ex .nat (required i p)

def addMark (i : Input k) (p : PR 2) :=
  Schema.join (firstBody p) (invariant i) (mark i twice) (.num twice)

theorem wfs (i : Input k) (p : PR 2) :
    (firstBody p).wf ((space i).push .nat) = true := by
  have h := WOEditor.Room.formula
    (Use.space (length i) (Nat.lt_trans (positive i) (free i))) (WOEditor.scope i.level p).2
  rw [WOEditor.output,Fm.wf,Bool.and_eq_true] at h
  exact h.2

theorem twiceOK (i : Input k) :
    (Tm.num twice).has ((space i).push .nat) .nat = true :=
  Schema.variableOK (nat i)

theorem added (i : Input k) (p : PR 2) :
    infer (space i) (addMark i p) = some ⟨[WOEditor.output p,complete i],[result i p]⟩ :=
  Schema.joined (nat i) (wfs i p) (invariantWF i) (markWF (twiceOK i)) (twiceOK i) rfl

def consume (i : Input k) (p : PR 2) :=
  Splice.mix (complete i) (front i ++ [packet]) [WOEditor.output p] [result i p]
    (advance i) (.unfocusL 1 (addMark i p))

theorem consumed (i : Input k) (p : PR 2) :
    infer (space i) (consume i p) =
      some ⟨WOEditor.output p :: (front i ++ [packet]),[result i p]⟩ :=
  Splice.inferred (advanced i) (Schema.swap (added i p))

#print axioms consumed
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
open Z3Source
open Aperture.Names (numeral)
open Cover (space front)
open Use (label)

def stage (i : Input k) (m : Nat) (H : History) : Z3Source.Seq :=
  ⟨front i ++ Facts H,[Cover.mark i (numeral m)]⟩

def arena (i : Input k) (H : History) :=
  freeGuards (space i) ++ (front i ++ Facts H).map (fun a => pos (form names a))

def target (i : Input k) (m : Nat) (H : History) := endAt i m (arena i H)

theorem parts (i : Input k) (m : Nat) (H : History) :
    translate (space i) (stage i m H) = arena i H ++ [neg (atom i m)] := rfl

theorem available {b : Signed} {m : Nat} :
    b ∈ target i m H ↔ b ∈ translate (space i) (stage i m H) := by
  rw [parts,target,endAt,List.mem_append,List.mem_singleton,List.mem_cons,or_comm]

theorem formed (i : Input k) (m : Nat) (H : History) :
    (stage i m H).wf (space i) = true := by
  have v := OpenWf.checked (Cover.consumed i (.zero))
  have h := (WOEditor.Fibres.Motor.Pilot.Display.facts H).proper i.level
  simp only [stage,Z3Source.Seq.wf,Bool.and_eq_true,List.all_eq_true] at v ⊢
  have t := WOEditor.Room.term
    (Use.space (Cover.length i) (Nat.lt_trans (Cover.positive i) (Cover.free i)))
    (WOEditor.witnessOK i.level m)
  have w : (Cover.mark i (numeral m)).wf (space i) = true := by
    have h := Cover.invariantWF i
    exact Diagram.sub_fm h (Cover.nat i) t (Nat.zero_le _)
  refine ⟨?_, ?_⟩
  · intro a e
    rcases List.mem_append.mp e with b|b
    · exact v.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ b))
    · exact WOEditor.Room.formula (Use.space (Cover.length i) (Nat.lt_trans (Cover.positive i) (Cover.free i))) (h _ b)
  · simpa using w

theorem typed (i : Input k) (m : Nat) (H : History) : well k (target i m H) = true :=
  well_iff.mpr (fun a h => typed_translate i.level (Cover.length i) (formed i m H) a
    (available.mp h))


theorem data (i : Input k) (H : History) : Givens i H (arena i H) := by
  constructor
  · intro m h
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
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro z e
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_append_right _
      (List.mem_map.mpr ⟨z,e,rfl⟩),rfl⟩)

#print axioms typed
#print axioms data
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

def saved (i : Input k) (j : Nat) (C D : Br) (u : CutTree) :=
  imp (atom i j) (atom i (j+1)) (modus i j C) (.thin (endAt i j D) u) (last i j)

def link (i : Input k) (j x : Nat) (C D : Br) (t u : CutTree) :=
  theory (clause i) j (endAt i (j+1) C)
    (imp (Cover.literal i j) (ruleAt i j) (stepAt i j C) (duty i j x C t) (saved i j C D u))

def now (i : Input k) (j x : Nat) (C D : Br) (u : CutTree) : Zipper :=
  outer (clause i) j (endAt i (j+1) C) ++
    (left (Cover.literal i j) (ruleAt i j) (stepAt i j C) (saved i j C D u) ++
      [.thin (neg (Cover.literal i j)::C),.thin (Package.respond i j x).goal])

def old (i : Input k) (j x : Nat) (C D : Br) (t : CutTree) : Zipper :=
  outer (clause i) j (endAt i (j+1) C) ++
    (right (Cover.literal i j) (ruleAt i j) (stepAt i j C) (duty i j x C t) ++
      (left (atom i j) (atom i (j+1)) (modus i j C) (last i j) ++ [.thin (endAt i j D)]))

theorem use_now (i : Input k) (j x : Nat) (C D : Br) (t u : CutTree) :
    Zipper.put (now i j x C D u) t = link i j x C D t u := by
  simp only [now,Zipper.append,enter]
  rfl

theorem use_old (i : Input k) (j x : Nat) (C D : Br) (t u : CutTree) :
    Zipper.put (old i j x C D t) u = link i j x C D t u := by
  simp only [old,Zipper.append,enter]
  rfl

theorem goals (i : Input k) (j x : Nat) (C D E : Br) (t u : CutTree) :
    Zipper.goal (now i j x C D u) E = (Package.respond i j x).goal ∧
    Zipper.goal (old i j x C D t) E = endAt i j D := ⟨rfl,rfl⟩

theorem acceptable (g : Givens i H C) (m : (j,x) ∈ H) (a : D ⊆ C)
    (h : t.check k (Package.respond i j x).goal = true)
    (v : u.check k (endAt i j D) = true) :
    (link i j x C D t u).check k (endAt i (j+1) C) = true := by
  apply theory_ok (q:=clause i) i.level (List.mem_cons_of_mem _ g.next)
  rw [Cover.clauseAt]
  apply imp_ok (a:=Cover.literal i j) (b:=ruleAt i j) List.mem_cons_self
  · exact Printed.thin (List.cons_subset_cons _ (by
      intro _ b; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)))
      (Printed.thin (Cover.includeDuty g m) h)
  apply imp_ok (a:=atom i j) (b:=atom i (j+1)) List.mem_cons_self
  · exact Printed.thin (List.cons_subset_cons _ (by
      intro _ b
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (a b))))) v
  exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true List.mem_cons_self,decide_eq_true
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem count (i : Input k) (j x : Nat) (C D : Br) (t u : CutTree) :
    cuts (link i j x C D t u) = cuts t + cuts u := by
  rw [link,theory_cost,imp_cost,saved,imp_cost]
  rfl


theorem added {L : History} (a : H ⊆ L) : arena i H ⊆ arena i L := by
  intro b h
  simp only [arena,Facts,List.map_append,List.mem_append,List.mem_map] at h ⊢
  rcases h with h|h|⟨_,⟨z,g,rfl⟩,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_,⟨z,a g,rfl⟩,rfl⟩)


def baseAt (i : Input k) (w : List Nat) := arena i (ledger w)
def extend (i : Input k) (w : List Nat) (x : Nat) (t u : CutTree) :=
  link i w.length x (baseAt i (x::w)) (baseAt i w) t u

def start (i : Input k) := CutTree.clash (.p 1 (Cover.index i)) (value 0)

theorem next (e : t.audit k (Package.respond i w.length x).goal = true)
    (v : u.audit k (target i w.length (ledger w)) = true) :
    (extend i w x t u).audit k (target i (x::w).length (ledger (x::w))) = true :=
  (Bool.and_eq_true ..).mpr ⟨typed ..,
    acceptable (data ..) List.mem_cons_self (added (List.subset_cons_of_subset _
      (List.Subset.refl _))) ((Bool.and_eq_true _ _ |>.mp e).2) ((Bool.and_eq_true _ _ |>.mp v).2)⟩

theorem begin_ok (i : Input k) :
    (start i).audit k (target i 0 []) = true :=
  (Bool.and_eq_true ..).mpr ⟨typed .., (Bool.and_eq_true ..).mpr ⟨decide_eq_true (List.mem_cons_of_mem _ (data i []).zero),decide_eq_true List.mem_cons_self⟩⟩


#print axioms use_now
#print axioms acceptable
#print axioms next
#print axioms begin_ok
end Carry
end Online
end StockSponsor.Live.Gentzen
