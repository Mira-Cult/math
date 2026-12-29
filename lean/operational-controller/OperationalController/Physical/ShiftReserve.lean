import OperationalController.Physical.PackageCore
import ArithmeticSemantics.Diagram.Renamed
import ArithmeticSemantics.Diagram.Pick
/-! Original literal source renaming and two fresh natural parameters,
with checked exact inverse and guarded response specialization. -/

section

/-!
**Search terms** · sort-preserving Stock proof renaming, all 29
constructors | two fresh parameters for a literal unmodified call |
commute side lists with exchange and binder lifting. Reuse the
ApertureDiagramRenamed identities for all non-logical leaves.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Shift
open Z3Source
open Z3Source.Diagram.Ren
variable {c d : Ctx} {r : Diagram.Ren.Map} {p q : Pf} {a b : Fm} {s : SortTy}
  {u v w : Z3Source.Seq}

def sequent (r : Diagram.Ren.Map) (u : Z3Source.Seq) :=
  Z3Source.Seq.mk (u.ant.map (fm r)) (u.suc.map (fm r))

def transport (r : Diagram.Ren.Map) : Pf → Pf
  | .id a => .id (fm r a)
  | .botL => .botL
  | .wkL a p => .wkL (fm r a) (transport r p)
  | .wkR a p => .wkR (fm r a) (transport r p)
  | .ctrL p => .ctrL (transport r p)
  | .ctrR p => .ctrR (transport r p)
  | .unfocusL j p => .unfocusL j (transport r p)
  | .unfocusR j p => .unfocusR j (transport r p)
  | .cut a p q => .cut (fm r a) (transport r p) (transport r q)
  | .negL p => .negL (transport r p)
  | .negR p => .negR (transport r p)
  | .impL p q => .impL (transport r p) (transport r q)
  | .impR p => .impR (transport r p)
  | .andL1 a p => .andL1 (fm r a) (transport r p)
  | .andL2 a p => .andL2 (fm r a) (transport r p)
  | .andR p q => .andR (transport r p) (transport r q)
  | .orL p q => .orL (transport r p) (transport r q)
  | .orR1 a p => .orR1 (fm r a) (transport r p)
  | .orR2 a p => .orR2 (fm r a) (transport r p)
  | .allL s a u p => .allL s (fm (up r s) a) (tm r u) (transport r p)
  | .allR s a u p => .allR s (fm (up r s) a) (sequent r u) (transport (up r s) p)
  | .exR s a u p => .exR s (fm (up r s) a) (tm r u) (transport r p)
  | .exL s a u p => .exL s (fm (up r s) a) (sequent r u) (transport (up r s) p)
  | .comp s a => .comp s (fm (up r s) a)
  | .ext s => .ext s
  | .ind a => .ind (fm (up r .nat) a)
  | .eqRefl s x => .eqRefl s (tm r x)
  | .eqSubst s x y a => .eqSubst s (tm r x) (tm r y) (fm (up r s) a)
  | .pa a => .pa a

theorem exchange (r : Diagram.Ren.Map) (a : Fm) (l : List Fm) (j : Nat) :
    insertAt? j (fm r a) (l.map (fm r)) =
      (insertAt? j a l).map (List.map (fm r)) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.map_cons,insertAt?,insertAt?,ih]
      cases insertAt? j a l <;> rfl

theorem lifted (r : Diagram.Ren.Map) (s : SortTy) (l : List Fm) :
    (l.map (Fm.lift s 0)).map (fm (up r s)) = (l.map (fm r)).map (Fm.lift s 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,fm_lift,ih]

theorem allowed (h : Sound c d r) (a : u.wf c = true) : (sequent r u).wf d = true := by
  simp only [sequent,Z3Source.Seq.wf,Bool.and_eq_true,List.all_eq_true] at a ⊢
  constructor
  · intro _ m
    obtain ⟨_,v,rfl⟩ := List.mem_map.mp m
    exact h.fmOK (a.1 _ v)
  · intro _ m
    obtain ⟨_,v,rfl⟩ := List.mem_map.mp m
    exact h.fmOK (a.2 _ v)

#print axioms transport
#print axioms exchange
#print axioms lifted
#print axioms allowed
end StockSponsor.Live.Gentzen.Shift

end

section

/-!
**Search terms** · admissibility of renaming on actual checked proof
trees | equality substitution, arithmetic, induction, comprehension,
both eigenvariable rules | same proof shape, no new inferences.
Adapt the induction of WOEditor.Room.grow to arbitrary sound maps.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Shift
open Z3Source
open Z3Source.Diagram.Ren
variable {c d : Ctx} {r : Diagram.Ren.Map} {p q : Pf} {a b : Fm} {s : SortTy}
  {u v w : Z3Source.Seq}

set_option maxHeartbeats 800000 in
theorem checked (e : Sound c d r) (h : infer c p = some u) :
    infer d (transport r p) = some (sequent r u) := by
  induction p generalizing c d r u with
  | botL => cases h; rfl
  | id a | ext a | pa a =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      cases h
      first | rw [ite_eq_left (e.fmOK w)] | rw [← ok e.1,ite_eq_left w]
      simp only [sequent,List.map_cons,List.map_nil,extEq,paEq]
    · contradiction
  | wkL a p ih | wkR a p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      rw [ite_eq_left (e.fmOK w)]
      cases z : infer c p with
      | none => simp [z] at h
      | some v =>
        rw [z] at h
        rw [ih e z]
        cases v with
        | mk l t =>
          cases l <;> cases t <;> simp only at h <;> cases h <;> rfl
    · contradiction
  | ctrL p ih | ctrR p ih | negL p ih | negR p ih | impR p ih =>
    simp only [infer,transport] at h ⊢
    cases z : infer c p with
    | none => simp [z] at h
    | some v =>
      rw [z] at h
      rw [ih e z]
      simp only at h
      repeat' first | split at h | contradiction
      all_goals
        cases h
        simp_all only [sequent,List.map_cons,fm,ite_true]
  | unfocusL j p ih | unfocusR j p ih =>
    simp only [infer,transport] at h ⊢
    cases z : infer c p with
    | none => simp [z] at h
    | some v =>
      rw [z] at h
      rw [ih e z]
      simp only at h
      split at h
      · rename_i a l w
        obtain ⟨q,x,rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [sequent,w,List.map_cons,exchange,x,Option.map_some]
      · contradiction
  | cut a p q i j | impL p q i j | orL p q i j | andR p q i j =>
    simp only [infer,transport] at h ⊢
    first
    | split at h
      case isFalse => contradiction
      rename_i w
      rw [ite_eq_left (e.fmOK w)]
    | skip
    cases x : infer c p with
    | none => simp [x] at h
    | some v =>
      cases y : infer c q with
      | none => simp [x,y] at h
      | some w =>
        rw [x,y] at h
        rw [i e x,j e y]
        simp only at h
        split at h
        · split at h
          · rename_i b
            simp only [Bool.and_eq_true,decide_eq_true_eq] at b
            cases h
            simp_all only [sequent,List.map_cons,fm,decide_true,ite_true,Bool.and_self]
          · contradiction
        · contradiction
  | allL s a t p ih | exR s a t p ih =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [←ok e.1,w.1.1,(e.upward s).fmOK w.1.2,e.tmOK w.2]
      cases z : infer c p with
      | none => simp [z] at h
      | some v =>
        rw [z] at h
        rw [ih e z]
        simp only at h
        split at h
        · split at h
          · cases h
            simp_all only [sequent,List.map_cons,fm,subst0 r ((Diagram.tm_has t _ _).mp w.2).2,
              Bool.and_self,ite_true]
          · contradiction
        · contradiction
    · contradiction
  | allR s a t p ih | exL s a t p ih =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      rw [←ok e.1,w.1.1,(e.upward s).fmOK w.1.2,allowed e w.2]
      cases z : infer (c.push s) p with
      | none => simp [z] at h
      | some v =>
        rw [z] at h
        rw [ih (e.upward s) z]
        simp only at h
        split at h
        · rename_i g
          subst v
          cases h
          simp only [sequent,Z3Source.Seq.lift,List.map_cons,lifted,fm,Bool.and_self,ite_true]
        · contradiction
    · contradiction
  | comp s a | ind a =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      cases h
      rw [←ok e.1,w.1,(e.upward _).fmOK w.2]
      simp only [sequent,List.map_cons,List.map_nil,compEq,indEq,Bool.and_self,ite_true]
    · contradiction
  | eqRefl s t =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      cases h
      rw [←ok e.1,w.1,e.tmOK w.2]; rfl
    · contradiction
  | eqSubst s t t' a =>
    simp only [infer,transport] at h ⊢
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      cases h
      rw [←ok e.1,w.1.1.1,e.tmOK w.1.1.2,e.tmOK w.1.2,(e.upward _).fmOK w.2]
      simp only [sequent,List.map_cons,List.map_nil,fm,Bool.and_self,ite_true,
        subst0 r ((Diagram.tm_has t _ _).mp w.1.1.2).2,subst0 r ((Diagram.tm_has t' _ _).mp w.1.2).2]
    · contradiction

#print axioms checked
end StockSponsor.Live.Gentzen.Shift

end

section

/-!
**Search terms** · left inverse on literal Stock proofs, including
unused operands and captured equality data | variable extension before
the two online instantiations preserves the complete authored tree.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Shift
open Z3Source
open Z3Source.Diagram.Ren
variable {c d : Ctx} {r : Diagram.Ren.Map} {p q : Pf} {a b : Fm} {s : SortTy}
  {u v w : Z3Source.Seq}

theorem composed (r s : Diagram.Ren.Map) (p : Pf) :
    transport (comp r s) p = transport r (transport s p) := by
  have f (r s : Diagram.Ren.Map) : fm (comp r s) = fm r ∘ fm s := funext (fm_comp r s)
  induction p generalizing r s <;>
    simp_all only [transport,up_comp,tm_comp,sequent,List.map_map,Function.comp_def]

theorem self (p : Pf) : transport idMap p = p := by
  induction p <;>
    simp_all only [transport,id_up,id_fm,id_tm,sequent,
      show fm idMap = id from funext id_fm,List.map_id_fun,id_eq]

def fresh := bump .nat 0
def undo : Diagram.Ren.Map := fun s i => if s = .nat then i-1 else i

theorem inverse : comp undo fresh = idMap := by
  funext s j
  cases s <;> simp [comp,fresh,undo,bump,idMap]

theorem restores (p : Pf) : transport undo (transport fresh p) = p := by
  rw [←composed,inverse,self]

theorem sound (c : Ctx) : Sound c (c.push .nat) fresh := by
  refine ⟨(Ctx.push_length ..).symm,?_⟩
  intro s h i e
  rw [Diagram.depth h]
  cases s <;> simp [fresh,bump,under,e]

#print axioms composed
#print axioms restores
#print axioms sound
end StockSponsor.Live.Gentzen.Shift

end



/-!
**Search terms** · protect all the original open variables from the
two graph coordinates | reindex an arbitrary accepted Stock proof |
substitution at the new positions recovers exactly the original body.
The actual board will be run on the original unshifted input.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Shift
open Z3Source
open Z3Source.Diagram.Ren
variable {c d : Ctx} {r : Diagram.Ren.Map} {p q : Pf} {a b : Fm} {s : SortTy}
  {u v w : Z3Source.Seq}
variable {k : Nat} {i : Input k}

def more (i : Input k) : Input k :=
  ⟨i.level,⟨i.root.context.push .nat,transport fresh i.root.original⟩,
    (Ctx.push_length ..).trans i.len,sequent fresh i.sequent,checked (sound _) i.ok⟩

def reserve (i : Input k) := more (more i)

theorem recover (i : Input k) :
    transport undo (transport undo (reserve i).root.original) = i.root.original := by
  unfold reserve more
  simp only [restores]

theorem opposition (r : Diagram.Ren.Map) (l z : List Fm) :
    Package.oppose (l.map (fm r)) (z.map (fm r)) = (Package.oppose l z).map (fm r) := by
  induction z generalizing l with
  | nil => rfl
  | cons x z ih => exact ih (.neg x::l)

theorem arrows (r : Diagram.Ren.Map) (l : List Fm) (a : Fm) :
    Package.curry (l.map (fm r)) (fm r a) = fm r (Package.curry l a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact ih (.imp x a)

theorem formula (i : Input k) : Package.body (more i) = (Package.body i).lift .nat 0 := by
  have e : Package.spine (more i) = (Package.spine i).map (fm fresh) := opposition ..
  rw [Package.body,e,Package.body,←fm_bump]
  exact arrows fresh (Package.spine i) .bot

theorem atIndex (i : Input k) (j : Nat) :
    Package.atIndex (reserve i) j = (Package.body i).lift .nat 0 := by
  have h : (((Package.body i).lift .nat 0).lift .nat 0) = ((Package.body i).lift .nat 0).lift .nat 1 := by
    have g := fm_lift (bump .nat 0) .nat (Package.body i)
    rw [up_bump,show under .nat .nat 0 = 1 from rfl,fm_bump,fm_bump] at g
    exact g.symm
  have a := Diagram.Assign.cancel (s:=.nat) (u:=Package.num j) rfl
    (.all .nat ((Package.body i).lift .nat 0))
  rw [Package.atIndex,reserve,formula,formula,h]
  exact (Fm.all.inj a).2

theorem openPair (i : Input k) (j x : Nat) :
    Package.atReply (reserve i) j x = Package.body i := by
  rw [Package.atReply,atIndex]
  exact Diagram.Assign.cancel (s:=.nat) (u:=Package.num x) rfl _

#print axioms more
#print axioms recover
#print axioms formula
#print axioms atIndex
#print axioms openPair
end StockSponsor.Live.Gentzen.Shift
