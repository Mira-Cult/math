import OperationalCommon.WOLocate.StockSponsorLiveWOLocate


/-!
**Search terms** · invert Z3Source.Fm.wf_embedNext at a smaller sort
bound. Formula test uses binder and atomic sorts only. Terms cannot
silently introduce another sort. Stable under lift and substitution.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


variable {s : SortTy} {m k : Nat} {a : Fm} {x : Tm} {C : Ctx}

def low (k : Nat) : Fm → Bool
  | .bot => true
  | .eq s _ _ => decide (s.level < k)
  | .mem s _ _ => decide (s.level+1 < k)
  | .neg a => low k a
  | .imp a b | .and a b | .or a b => low k a && low k b
  | .all s a | .ex s a => decide (s.level < k) && low k a

def Band (k : Nat) (q : Z3Source.Seq) := Model.side (fun a => low k a = true) q.ant ∧
  Model.side (fun a => low k a = true) q.suc

theorem liftLow : low k (a.lift s m) = low k a := by
  induction a generalizing m <;> simp_all only [Fm.lift,low]

theorem subLow : low k (a.subst s m x) = low k a := by
  induction a generalizing x m <;> simp_all only [Fm.subst,low]

theorem liftBand {q : Z3Source.Seq} : Band k (q.lift s m) ↔ Band k q := by
  simp [Band,Model.side,Seq.lift,liftLow]

theorem height (h : a.wf C = true) : low C.length a = true := by
  induction a generalizing C with
  | bot => rfl
  | eq | mem =>
    simp only [Fm.wf,Bool.and_eq_true] at h
    exact h.1.1
  | neg _ ih => exact ih h
  | or _ _ i j | and _ _ i j | imp _ _ i j =>
    simp only [Fm.wf,low,Bool.and_eq_true] at h ⊢
    exact ⟨i h.1,j h.2⟩
  | all _ _ i | ex _ _ i =>
    simp only [Fm.wf,low,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,by simpa only [Ctx.push_length] using i h.2⟩

theorem backNum {t : NumTm} (p : C.allows .nat = true)
    (h : t.wf C.embedNext = true) : t.wf C = true := by
  induction t with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,Ctx.embedNext_depth p] at h ⊢
    exact ⟨p,h.2⟩
  | zero => exact p
  | succ _ i => exact i h
  | add _ _ i j | mul _ _ i j =>
    simp only [NumTm.wf,Bool.and_eq_true] at h ⊢
    exact ⟨i h.1,j h.2⟩

theorem backTerm (p : C.allows s = true) (h : x.has C.embedNext s = true) :
    x.has C s = true := by
  simp only [Tm.has,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨f,rfl⟩ := h
  refine ⟨?_,rfl⟩
  cases x with
  | num a => exact backNum p f
  | setVar e i =>
    change C.allows (.set e) = true at p
    simp only [Tm.wf,Bool.and_eq_true,Ctx.embedNext_depth p] at f ⊢
    exact ⟨p,f.2⟩

theorem allowElem (p : C.allows (.set s) = true) : C.allows s = true := by
  simp only [Ctx.allows,SortTy.level,decide_eq_true_eq] at p ⊢
  exact Nat.lt_trans (Nat.lt_succ_self _) (of_decide_eq_true p)

theorem back (p : low C.length a) (h : a.wf C.embedNext = true) : a.wf C = true := by
  induction a generalizing C with
  | bot => rfl
  | eq s x y =>
    simp only [Fm.wf,Bool.and_eq_true] at h ⊢
    exact ⟨⟨p,backTerm p h.1.2⟩,backTerm p h.2⟩
  | mem s x y =>
    change C.allows (.set s) = true at p
    simp only [Fm.wf,Bool.and_eq_true] at h ⊢
    exact ⟨⟨p,backTerm (allowElem p) h.1.2⟩,backTerm p h.2⟩
  | neg _ i => exact i p h
  | or _ _ i j | and _ _ i j | imp _ _ i j =>
    simp only [Fm.wf,low,Bool.and_eq_true] at p h ⊢
    exact ⟨i p.1 h.1,j p.2 h.2⟩
  | all s _ i | ex s _ i =>
    simp only [Fm.wf,low,Bool.and_eq_true] at p h ⊢
    have d : C.allows s = true := p.1
    exact ⟨d,i (by rw [Ctx.push_length]; exact p.2) (by rw [Ctx.embedNext_push d]; exact h.2)⟩

theorem backSide {q : Z3Source.Seq} (p : Band C.length q) (h : q.wf C.embedNext = true) :
    q.wf C = true := by
  simp only [Seq.wf,Bool.and_eq_true,List.all_eq_true] at h ⊢
  exact ⟨fun a u => back (p.1 a u) (h.1 a u),fun a u => back (p.2 a u) (h.2 a u)⟩

end Pivot

end StockSponsor.Live.WOEditor
