import OperationalController.Physical.StandardSoundness
import GuardedSequent.Normalize.DirectNormalizer
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Support
open RichGentzen Signed

def skip (a : Signed) (x : Br) := x.filter fun b => decide (b ≠ a)

def uses : Line → Br
  | .hyp x y => [pos (.eq x y)]
  | .sym d | .succ d | .inj _ _ d => uses d
  | .trans d e | .add d e | .mul d e => uses d ++ uses e
  | _ => []

def needs : Tree → Br
  | .bot => [pos .bot]
  | .clash x y => [pos (.ap x y),neg (.ap x y)]
  | .clashE d => neg (.eq d.ends.1 d.ends.2) :: uses d
  | .impossible _ d => uses d
  | .notT a p => pos (.neg a) :: skip (neg a) (needs p)
  | .notF a p => neg (.neg a) :: skip (pos a) (needs p)
  | .andT a b p => pos (.conj a b) :: skip (pos b) (skip (pos a) (needs p))
  | .andF a b p q => neg (.conj a b) :: (skip (neg a) (needs p) ++ skip (neg b) (needs q))
  | .allT s a x p => pos (.all s a) :: skip (pos (E.plug x 0 a)) (needs p)
  | .fresh s a n p => neg (.all s a) :: skip (neg (E.plug (.p s n) 0 a)) (needs p)
  | .betaT s a x p => pos (.ap (.abs s a) x) :: skip (pos (E.plug x 0 a)) (needs p)
  | .betaF s a x p => neg (.ap (.abs s a) x) :: skip (neg (E.plug x 0 a)) (needs p)

variable {C D F : Br} {a : Signed} {k : Nat} {t : Tree} {d : Line}

theorem skip_iff : skip a C ⊆ D ↔ C ⊆ a::D := by
  constructor
  · intro h b e
    by_cases q : b = a
    · exact List.mem_cons.mpr (.inl q)
    · exact List.mem_cons_of_mem _ (h (List.mem_filter.mpr ⟨e,decide_eq_true q⟩))
  · intro h b e
    obtain ⟨z,v⟩ := List.mem_filter.mp e
    exact (List.mem_cons.mp (h z)).resolve_left (of_decide_eq_true v)

theorem extend (h : D ⊆ C) (a : Signed) : a::D ⊆ a::C :=
  List.cons_subset.mpr ⟨List.mem_cons_self,fun _ e => List.mem_cons_of_mem _ (h e)⟩

def roof : Signed → Nat | pos x | neg x => x.roof

theorem height (m : a ∈ C) : roof a ≤ bound C := by
  induction C with
  | nil => contradiction
  | cons x l ih =>
    have e : bound (x::l) = max (roof x) (bound l) := by cases x <;> rfl
    rw [e]
    rcases List.mem_cons.mp m with rfl|v
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih v) (Nat.le_max_right ..)

theorem smaller (h : D ⊆ C) : bound D ≤ bound C := by
  induction D with
  | nil => exact Nat.zero_le _
  | cons a D ih =>
    obtain ⟨e,r⟩ := List.cons_subset.mp h
    have w : bound (a::D) = max (roof a) (bound D) := by cases a <;> rfl
    rw [w]
    exact Nat.max_le.mpr ⟨height e,ih r⟩

theorem line (v : d.check k C = true) : d.check k D = true ↔ uses d ⊆ D := by
  induction d <;> simp only [Line.check,uses,Bool.and_eq_true,decide_eq_true_eq,
    List.cons_subset,List.nil_subset,and_true,both] at v ⊢
  case sym ih | succ ih => exact ih v
  case add ih jh | mul ih jh => exact and_congr (ih v.1) (jh v.2)
  case inj ih => rw [and_iff_left v.2,ih v.1]
  case trans ih jh => rw [and_iff_left v.2,ih v.1.1,jh v.1.2]
  all_goals exact iff_true_intro v

theorem restrict (v : t.check k C = true) (h : D ⊆ C) :
    t.check k D = true ↔ needs t ⊆ D := by
  induction t generalizing C D <;> simp only [Tree.check,needs,Bool.and_eq_true,
    decide_eq_true_eq,List.cons_subset,List.nil_subset,and_true,both,skip_iff] at v ⊢
  case clashE => rw [line v.1,and_comm]
  case impossible => rw [and_iff_left v.2,line v.1]
  case notT ih | notF ih | betaT ih | betaF ih =>
    exact and_congr_right (fun _ => ih v.2 (extend h _))
  case andT ih => rw [ih v.2 (extend (extend h _) _)]
  case andF ih jh => rw [ih v.1.2 (extend h _),jh v.2 (extend h _),and_assoc]
  case allT ih => rw [and_iff_left v.1.2,ih v.2 (extend h _)]
  case fresh ih => rw [and_iff_left (Nat.le_trans (smaller h) v.1.2),ih v.2 (extend h _)]

theorem required (v : t.check k C = true) : needs t ⊆ C :=
  (restrict v (List.Subset.refl C)).mp v

theorem audit (v : t.audit k C = true) (h : D ⊆ C) :
    t.audit k D = true ↔ needs t ⊆ D := by
  rw [Tree.audit,Bool.and_eq_true] at v ⊢
  rw [and_iff_right (well_iff.mpr (fun m e => well_iff.mp v.1 m (h e))),restrict v.2 h]

theorem least (v : t.audit k C = true) : t.audit k (needs t) = true :=
  (audit v (required ((Bool.and_eq_true _ _ |>.mp v).2))).mpr (List.Subset.refl _)

#print axioms least
#print axioms audit

#print axioms line
end StockSponsor.Live.Gentzen.Support

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.InternalSupport
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockSponsor.Live.Gentzen.Support (uses skip both skip_iff)

def needs : CutTree → Br
  | .bot => [pos .bot]
  | .clash x y => [pos (.ap x y),neg (.ap x y)]
  | .clashE d => neg (.eq d.ends.1 d.ends.2) :: uses d
  | .impossible _ d => uses d
  | .notT a p => pos (.neg a) :: skip (neg a) (needs p)
  | .notF a p => neg (.neg a) :: skip (pos a) (needs p)
  | .andT a b p => pos (.conj a b) :: skip (pos b) (skip (pos a) (needs p))
  | .andF a b p q => neg (.conj a b) :: (skip (neg a) (needs p) ++ skip (neg b) (needs q))
  | .allT s a x p => pos (.all s a) :: skip (pos (E.plug x 0 a)) (needs p)
  | .fresh s a n p => neg (.all s a) :: skip (neg (E.plug (.p s n) 0 a)) (needs p)
  | .betaT s a x p => pos (.ap (.abs s a) x) :: skip (pos (E.plug x 0 a)) (needs p)
  | .betaF s a x p => neg (.ap (.abs s a) x) :: skip (neg (E.plug x 0 a)) (needs p)
  | .thin R _ => R
  | .cut a p q => skip (neg a) (needs p) ++ skip (pos a) (needs q)

theorem agrees (t : Tree) : needs (StockLogicalBase.embed t) = Support.needs t := by
  induction t <;> simp only [StockLogicalBase.embed,needs,Support.needs, *]

variable {C D : Br} {k : Nat} {t : CutTree}

theorem restrict (v : t.check k C = true) (h : D ⊆ C) :
    t.check k D = true ↔ needs t ⊆ D := by
  induction t generalizing C D <;> simp only [CutTree.check,needs,Bool.and_eq_true,
    decide_eq_true_eq,List.cons_subset,List.nil_subset,and_true,both,skip_iff] at v ⊢
  case clashE => rw [Support.line v.1,and_comm]
  case impossible => rw [and_iff_left v.2,Support.line v.1]
  case notT ih | notF ih | betaT ih | betaF ih =>
    exact and_congr_right (fun _ => ih v.2 (Support.extend h _))
  case andT ih => rw [ih v.2 (Support.extend (Support.extend h _) _)]
  case andF ih jh => rw [ih v.1.2 (Support.extend h _),jh v.2 (Support.extend h _),and_assoc]
  case allT ih => rw [and_iff_left v.1.2,ih v.2 (Support.extend h _)]
  case fresh ih => rw [and_iff_left (Nat.le_trans (Support.smaller h) v.1.2),ih v.2 (Support.extend h _)]

  case thin => simp only [List.all_eq_true,decide_eq_true_eq,and_iff_left v.2]; rfl
  case cut ih jh => rw [and_iff_right v.1.1,ih v.1.2 (Support.extend h _),jh v.2 (Support.extend h _)]

theorem required (v : t.check k C = true) : needs t ⊆ C :=
  (restrict v (List.Subset.refl C)).mp v

theorem audit (v : t.audit k C = true) (h : D ⊆ C) :
    t.audit k D = true ↔ needs t ⊆ D := by
  rw [CutTree.audit,Bool.and_eq_true] at v ⊢
  rw [and_iff_right (well_iff.mpr (fun m e => well_iff.mp v.1 m (h e))),restrict v.2 h]

theorem least (v : t.audit k C = true) : t.audit k (needs t) = true :=
  (audit v (required ((Bool.and_eq_true _ _ |>.mp v).2))).mpr (List.Subset.refl _)

theorem valid {c : Z3Source.Ctx} {q : Z3Source.Seq} (w : q.wf c = true)
    (h : t.audit k (translate c q) = true) : Aperture.Model.Valid q :=
  Standard.valid w (RichGentzen.Direct.accepted h)

#print axioms agrees
#print axioms audit
#print axioms least
#print axioms valid
end StockSponsor.Live.Gentzen.InternalSupport

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.InternalSupport
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
variable {k : Nat} {C : Br} {t : CutTree}

def shrink : CutTree → CutTree
  | .notT a t => .notT a (shrink t)
  | .notF a t => .notF a (shrink t)
  | .andT a b t => .andT a b (shrink t)
  | .andF a b t u => .andF a b (shrink t) (shrink u)
  | .allT s a b t => .allT s a b (shrink t)
  | .fresh s a n t => .fresh s a n (shrink t)
  | .betaT s a b t => .betaT s a b (shrink t)
  | .betaF s a b t => .betaF s a b (shrink t)
  | .cut a t u => .cut a (shrink t) (shrink u)
  | .thin _ t => let q := shrink t; .thin (needs q) q
  | t => t

theorem shrunk (h : t.check k C = true) : (shrink t).check k C = true := by
  induction t generalizing C <;> simp only [shrink,CutTree.check,Bool.and_eq_true] at h ⊢
  case thin R t ih =>
    have a := ih h.2
    exact ⟨List.all_eq_true.mpr (fun z m => List.all_eq_true.mp h.1 z (required a m)),
      (restrict a (required a)).mpr (List.Subset.refl _)⟩
  case cut ih jh | andF ih jh => exact ⟨⟨h.1.1,ih h.1.2⟩,jh h.2⟩
  case notT ih | notF ih | andT ih | allT ih | fresh ih | betaT ih | betaF ih =>
    exact ⟨h.1,ih h.2⟩
  all_goals exact h

theorem shrunkAudit (h : t.audit k C = true) : (shrink t).audit k C = true := by
  rw [CutTree.audit,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,shrunk h.2⟩

#print axioms shrunkAudit
end StockSponsor.Live.Gentzen.InternalSupport

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen
open Aperture.Bridge (PR test)

def readNumber : E → Option Nat
  | .zero => some 0
  | .succ x => (readNumber x).map Nat.succ
  | _ => none

theorem read_value (n : Nat) : readNumber (value n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readNumber (.succ (value n)) = _
    rw [readNumber,ih]
    rfl

end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open WOEditor.Direct (Source)
open WOEditor.Dialogue (History Facts Matches)
open Aperture.Bridge (test)
variable {k : Nat} {s : Source k} {u : Use s} {t : Tree} {H D : History}

namespace Use

def readCell : Signed → Option (Nat × Nat)
  | pos (.ap (.p 1 0) (.add (.mul (.add a b) _) _)) => do
    let i ← readNumber a
    let x ← readNumber b
    some (i,x)
  | _ => none

theorem decoded (z : Nat × Nat) : readCell (label z) = some z := by
  change readCell (pos (.ap (.p 1 0) (Tight.item z.1 z.2))) = _
  simp only [Tight.item,readCell,read_value,bind,Option.bind]

end Use
end StockSponsor.Live.Gentzen
