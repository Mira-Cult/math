import OperationalController.Physical.CellSupport
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Tight
open Aperture
theorem num (v : Formula.Val) (i : Nat) :
    Formula.num v (Aperture.Names.numeral i) = i := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

end StockSponsor.Live.Gentzen.Tight
namespace StockSponsor.Live.Gentzen.Observed
open RichGentzen.Internal (CutTree)
open Z3Source RichGentzen Signed
open Use (label readCell decoded)
variable {c : Ctx}
def cells (t : CutTree) := (InternalSupport.needs t).filterMap readCell

theorem guard {b : Signed} (m : b ∈ freeGuards c) : readCell b = none := by
  obtain ⟨l,_,v⟩ := List.mem_flatMap.mp m
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp v
  cases SortTy.ofLevel l <;> rfl

end StockSponsor.Live.Gentzen.Observed
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source Aperture
open Aperture.Bridge (PR test)
open WOEditor.Dialogue (History Facts listed onList)
open Model (holds side bind)
variable {k : Nat} {i : Input k} {H : History} {p : PR 2}

def suppliedTo (H : History) (m : Nat) := ∀ j, j < m → ∃ x, (j,x) ∈ H

def env (H : History) : Model.Env
  | .set .nat, 0 => listed H
  | .set .nat, _+1 => suppliedTo H
  | s, _ => Model.empty s

theorem runMark (i : Input k) (H : History) :
    env H .real (index i) = suppliedTo H := by
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive i))
  rw [e]; rfl

theorem facts (H : History) : side (holds (env H)) (Facts H) := by
  intro f a
  obtain ⟨⟨j,x⟩,h,rfl⟩ := List.mem_map.mp a
  change listed H (Formula.pair (Formula.num ((env H) .nat) (Names.numeral j))
    (Formula.num ((env H) .nat) (Names.numeral x)))
  rw [Tight.num,Tight.num,onList]
  exact h

theorem first (i : Input k) (H : History) : holds (env H) (seed i) := by
  change env H .real (index i) 0
  rw [runMark]
  exact fun j e => False.elim (Nat.not_lt_zero _ e)

theorem induct (i : Input k) (H : History) : holds (env H) (step i) := by
  intro n h y
  change env H .real (index i) n at y
  change env H .real (index i) (n+1)
  rw [runMark] at y ⊢
  obtain ⟨x,z,_⟩ := h
  have a : listed H (Formula.pair n x) := z
  intro j u
  rcases Nat.lt_succ_iff_lt_or_eq.mp u with b|rfl
  · exact y j b
  · exact ⟨x,(onList ..).mp a⟩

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
open Use (label readCell decoded)

theorem present {b : Signed} {m : Nat} : b ∈ target i m H ↔
    b ∈ target i m [] ∨ ∃ z ∈ H, label z = b := by
  simp only [available,parts,arena,Facts,List.map_append,List.mem_append,List.map_nil,
    List.map_map,List.mem_map,List.not_mem_nil]
  change ((_ ∨ (_ ∨ ∃ z ∈ H, label z = b)) ∨ _) ↔ _
  simp only [←or_assoc,or_false]
  exact or_right_comm

theorem silent {b : Signed} {m : Nat} (h : b ∈ target i m []) : readCell b = none := by
  rcases List.mem_cons.mp h with rfl|v
  · rfl
  simp only [arena,Facts,List.map_nil,List.append_nil,front,List.map_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with e|rfl|rfl
  · exact Observed.guard e
  · change readCell (pos (.ap (.p 1 (Cover.index i)) (value 0))) = none
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Cover.positive i))
    rw [e]; rfl
  · rfl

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
open Observed (cells)
open Cover (suppliedTo)
open Use (label decoded)
variable {m : Nat}

theorem forces (v : Aperture.Model.Valid (stage i m H)) : suppliedTo H m := by
  have a : Aperture.Model.holds (Cover.env H) (Cover.mark i (Aperture.Names.numeral m)) := by
    apply Classical.byContradiction
    intro h
    apply v (Cover.env H)
    · exact Aperture.Model.add.mpr ⟨Cover.first i H,Aperture.Model.add.mpr ⟨Cover.induct i H,Cover.facts H⟩⟩
    · exact Aperture.Model.add.mpr ⟨h,by simp [Aperture.Model.side]⟩
  change Cover.env H .real (Cover.index i)
    (Aperture.Formula.num (Cover.env H .nat) (Aperture.Names.numeral m)) at a
  rwa [Cover.runMark,Tight.num] at a

theorem required (h : t.audit k (target i m H) = true) : suppliedTo H m := by
  apply forces (i:=i)
  apply InternalSupport.valid (formed i m H) (t:=.thin (target i m H) t)
  exact (Bool.and_eq_true ..).mpr ⟨well_iff.mpr
    (typed_translate i.level (Cover.length i) (formed i m H)),
    Printed.thin (fun _ b => available.mp b) ((Bool.and_eq_true _ _ |>.mp h).2)⟩

theorem key (h : t.audit k (target i m H) = true) (q : (j,x) ∈ cells t) :
    (j,x) ∈ H ∧ label (j,x) ∈ InternalSupport.needs t := by
  obtain ⟨a,e,f⟩ := List.mem_filterMap.mp q
  have l := InternalSupport.required (t:=t) ((Bool.and_eq_true _ _ |>.mp h).2) e
  rcases present.mp l with g | ⟨z,v,rfl⟩
  · rw [silent g] at f; contradiction
  · cases Option.some.inj ((decoded z).symm.trans f)
    exact ⟨v,e⟩

theorem over (h : t.audit k (target i m H) = true) : cells t ⊆ H :=
  fun _ q => (key h q).1

theorem needs (h : t.audit k (target i m H) = true) : suppliedTo (cells t) m := by
  have s : target i m (cells t) ⊆ target i m H := by
    intro b a
    rcases present.mp a with g|⟨z,v,rfl⟩
    · exact present.mpr (.inl g)
    · exact present.mpr (.inr ⟨_,over h v,rfl⟩)
  apply required (t:=t) (i:=i)
  apply (InternalSupport.audit h s).mpr
  intro b e
  have l := InternalSupport.required (t:=t) ((Bool.and_eq_true _ _ |>.mp h).2) e
  rcases present.mp l with g | ⟨a,_,rfl⟩
  · exact present.mpr (.inl g)
  · exact present.mpr (.inr ⟨a,List.mem_filterMap.mpr ⟨_,e,decoded a⟩,rfl⟩)

#print axioms needs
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
open Observed (cells)
open InternalSupport (shrink)

theorem below (b : (j,x) ∈ ledger w) : j < w.length := by
  induction w with
  | nil => contradiction
  | cons y w ih =>
    rw [ledger,List.mem_cons] at b
    rcases b with e|e
    · cases e; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih e)

theorem only {y : Nat} (b : (j,x) ∈ ledger w) (c : (j,y) ∈ ledger w) : x = y := by
  induction w with
  | nil => contradiction
  | cons z w ih =>
    rw [ledger,List.mem_cons,Prod.mk.injEq] at b c
    rcases b with ⟨rfl,rfl⟩|b <;> rcases c with ⟨e,rfl⟩|c
    · rfl
    · exact (Nat.lt_irrefl _ (below c)).elim
    · exact (Nat.ne_of_lt (below b) e).elim
    · exact ih b c

theorem complete (h : t.audit k (target i w.length (ledger w)) = true) :
    ledger w ⊆ cells (shrink t) ∧ cells (shrink t) ⊆ ledger w := by
  have a := InternalSupport.shrunkAudit h
  refine ⟨?_,over a⟩
  rintro ⟨j,x⟩ b
  obtain ⟨y,z⟩ := needs a _ (below b)
  exact (only (over a z) b) ▸ z

def size : History → Nat
  | [] => 0
  | (j,_)::l => max (j+1) (size l)

theorem bound {n : Nat} : size H ≤ n ↔ ∀ z ∈ H, Prod.fst z < n := by
  induction H with
  | nil => simp [size]
  | cons v l ih =>
    cases v
    simp only [size,List.forall_mem_cons,←ih]
    omega

theorem size_eq (a : H ⊆ ledger w) (b : ledger w ⊆ H) : size H = w.length := by
  apply Nat.le_antisymm (bound.mpr (fun _ z => below (a z)))
  cases w with
  | nil => exact Nat.zero_le _
  | cons _ _ => exact bound.mp (Nat.le_refl (size H)) _ (b List.mem_cons_self)

def restore (H : History) : Nat → List Nat
  | 0 => []
  | j+1 => ((H.find? (fun z => z.1 == j)).getD (0,0)).2 :: restore H j

theorem restores (a : H ⊆ ledger w) (b : ledger w ⊆ H) :
    ∀ u, ledger u ⊆ ledger w → restore H u.length = u := by
  intro u
  induction u with
  | nil => intro; rfl
  | cons x u ih =>
    intro c
    have m := c List.mem_cons_self
    rw [List.length_cons,restore,ih (fun _ h => c (List.mem_cons_of_mem _ h))]
    cases z : H.find? (fun y => y.1 == u.length) with
    | none =>
      have e := List.find?_eq_none.mp z _ (b m)
      simp at e
    | some y =>
      obtain ⟨j,y⟩ := y
      have e := List.find?_some z
      simp only [beq_iff_eq] at e
      subst j
      rw [Option.getD_some]
      exact congrArg (List.cons · u) (only (a (List.mem_of_find?_eq_some z)) m)

def recover (t : CutTree) :=
  let h := cells (shrink t)
  restore h (size h)

theorem recovered (h : t.audit k (target i w.length (ledger w)) = true) :
    recover t = w := by
  obtain ⟨b,a⟩ := complete h
  rw [recover,size_eq a b]
  exact restores a b _ (List.Subset.refl _)

#print axioms complete
#print axioms recovered
end Online
end StockSponsor.Live.Gentzen
