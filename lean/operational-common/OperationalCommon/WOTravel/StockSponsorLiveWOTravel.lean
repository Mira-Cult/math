import OperationalCommon.WOSkeleton.StockSponsorLiveWOSkeleton


/-!
**Search terms** · chronological proof changes, finite segments with exact
visible reply word, private control digits counted and retained.
Settled means the next exposed totality premise or the final answer.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {o : Descent.Stream} {t u : Tree Nat}

def Settled (x : Frame g d) := Waiting x ∨ ∃ v, x.raw = .run v []

structure Private (b : Graded.Raw.Body g d) (x y : Frame g d) : Prop where
  move : ∀ n, tick b x n = some y
  active : ¬ Settled x
  fixed : y.cursor = x.cursor
  digit : ∃ a, y.word = x.word ++ [a]

structure Sample (b : Graded.Raw.Body g d) (x : Frame g d) (j : Nat) (y : Frame g d) : Prop where
  move : tick b x j = some y
  active : Waiting x
  next : y.cursor = x.cursor.read j
  digit : y.word = x.word ++ [j]

theorem Private.noTerminal {x : Frame g d} (h : ∃ v, x.raw = .run v []) : ¬ Waiting x := by
  rintro ⟨a,f,l,e⟩
  obtain ⟨v,q⟩ := h
  cases q.symm.trans e

theorem privateMove {v : Graded.Raw.Value g d} {l} {op : Graded.Raw.Instr g d}
    (p : Graded.Raw.visible op = false) (c : Cursor) (w : Word) :
    Private b ⟨.run v (op::l),c,w⟩ (quiet b v l op c w) := by
  refine ⟨fun _ => by simp only [tick,p,Bool.false_eq_true,↓reduceIte,quiet],?_,rfl,_,rfl⟩
  rintro (⟨_,_,_,e⟩|⟨_,e⟩)
  · cases e; contradiction
  · cases e

theorem sampleMove (v l f c w j) :
    Sample b ⟨.run v (.ask f::l),c,w⟩ j (child b v l f c w j) :=
  ⟨rfl,⟨_,_,_,rfl⟩,rfl,rfl⟩

inductive Travel (b : Graded.Raw.Body g d) : Frame g d → Word → Frame g d → Prop where
  | here (s) : Travel b s [] s
  | silent {s v w r} : Private b s v → Travel b v r w → Travel b s r w
  | read {s v w r j} : Sample b s j v → Travel b v r w → Travel b s (j::r) w

variable {z : Frame g d} {r s : Word}

theorem Travel.append (a : Travel b x r y) (c : Travel b y s z) :
    Travel b x (r++s) z := by
  induction a with
  | here => exact c
  | silent e _ ih => exact .silent e (ih c)
  | read e _ ih => exact .read e (ih c)

theorem Travel.digits (a : Travel b x r y) : ∃ w, y.word = x.word ++ w := by
  induction a with
  | here => exact ⟨[],(List.append_nil _).symm⟩
  | silent e _ ih =>
    obtain ⟨n,z⟩ := e.digit
    obtain ⟨w,d⟩ := ih
    exact ⟨n::w,by rw [d,z,List.append_assoc]; rfl⟩
  | read e _ ih =>
    obtain ⟨w,d⟩ := ih
    exact ⟨_,by rw [d,e.digit,List.append_assoc]⟩

theorem Travel.index (a : Travel b x r y) :
    y.cursor.index = x.cursor.index + r.length := by
  induction a with
  | here => rfl
  | silent e _ ih => rw [ih,e.fixed]
  | read e _ ih => rw [ih,e.next,Cursor.position,List.length_cons]; omega

theorem Driven.progress (a : Driven i b x t u) (e : frame b x o = some y) :
    Private b x y ∨ Sample b x (o x.cursor.index) y := by
  cases a with
  | done => contradiction
  | @privateStep v l op c w _ _ p _ =>
    have h := privateMove (b := b) (v := v) (l := l) p c w
    exact .inl (Option.some.inj ((h.move _).symm.trans e) ▸ h)
  | @ask v l f c w _ _ _ _ =>
    have h := sampleMove (b := b) v l f c w (o c.index)
    exact .inr (Option.some.inj (h.move.symm.trans e) ▸ h)

theorem pathTo {x : StateOf i} {m : Nat} (h : 2 ≤ k) (a : run i o m = some x) :
    Travel (body i) (initial (grade i) (width i)) (record o x) x := by
  induction m generalizing x with
  | zero => cases a; exact .here _
  | succ m ih =>
    unfold run at a
    rw [walk,Option.bind_eq_some_iff] at a
    obtain ⟨y,p,e⟩ := a
    obtain ⟨_,_,a⟩ := (walked h p).tree
    rcases a.progress e with z|z
    · have v : record o x = record o y ++ [] := by
        unfold record
        rw [z.fixed,List.append_nil]
      rw [v]
      exact (ih p).append (.silent z (.here _))
    · have v : record o x = record o y ++ [o y.cursor.index] := by
        unfold record
        rw [z.next,Cursor.position,snoc]
      rw [v]
      exact (ih p).append (.read z (.here _))

end Machine

end StockSponsor.Live.WOEditor
