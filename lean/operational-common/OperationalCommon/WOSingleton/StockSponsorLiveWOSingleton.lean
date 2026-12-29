import OperationalCommon.WOWitness.StockSponsorLiveWOWitness
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope


/-!
**Search terms** · effective Stock proof generator | one-conclusion proof
operations with exact infer equations. All data are ordinary Pf.
The combinations follow LK.cutIn and the primitive logical rules.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Tile

open Names (numeral quoteVec fill slot assign tag)
open Formula (represent terms Terms)
open Bridge (cons)
variable {c : Ctx} {Γ Δ : List Fm} {A B C : Fm} {s : SortTy}
  {n m r i j k : Nat} {x y z : NumTm}

abbrev Well (c : Ctx) (Γ : List Fm) := Γ.all (Fm.wf c) = true

structure D (c : Ctx) (Γ : List Fm) (A : Fm) where
  proof : Pf
  ok : infer c proof = some ⟨Γ,[A]⟩

theorem split (h : Well c (A :: Γ)) : A.wf c = true ∧ Well c Γ :=
  Bool.and_eq_true_iff.mp h

theorem extend (a : A.wf c = true) (u : Well c Γ) : Well c (A :: Γ) :=
  Bool.and_eq_true_iff.mpr ⟨a,u⟩

namespace D

theorem fits (a : D c Γ A) : A.wf c = true := by
  have h := OpenWf.checked a.ok
  simp only [Seq.wf,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h
  exact h.2

theorem room (a : D c Γ A) : Well c Γ := (Bool.and_eq_true_iff.mp (OpenWf.checked a.ok)).1

def wk (a : D c Γ A) (v : B.wf c = true) : D c (B::Γ) A :=
  ⟨.wkL B a.proof,by rw [infer,v,a.ok]; rfl⟩

def widen (a : D c [] A) : {Δ : List Fm} → Well c Δ → D c Δ A
  | [],_ => a
  | _::_,h => (widen a (split h).2).wk (split h).1

def ident (a : A.wf c = true) : D c [A] A := ⟨.id A,by rw [infer,a]; rfl⟩

def head (a : A.wf c = true) : {Γ : List Fm} → Well c Γ → D c (A::Γ) A
  | [],_ => ident a
  | _::_,h =>
    let p := (head a (split h).2).wk (split h).1
    ⟨.unfocusL 1 p.proof,by rw [infer,p.ok]; rfl⟩

def hyp : {Γ : List Fm} → Well c Γ → A ∈ Γ → D c Γ A
  | [],_,h => (List.not_mem_nil h).elim
  | b::_,v,h =>
    if q : A = b then q.symm ▸ head (split v).1 (split v).2
    else (hyp (split v).2 ((List.mem_cons.mp h).resolve_left q)).wk (split v).1

def imp (p : D c (A::Γ) B) : D c Γ (.imp A B) :=
  ⟨.impR p.proof,by rw [infer,p.ok]⟩

def pair (p : D c Γ A) (q : D c Γ B) : D c Γ (.and A B) :=
  ⟨.andR p.proof q.proof,by simp only [infer,p.ok,q.ok,decide_true, Bool.and_self,↓reduceIte]⟩

theorem other (p : D c Γ A) (v : B.wf c = true) :
    infer c (.unfocusR 1 (.wkR B p.proof)) = some ⟨Γ,[A,B]⟩ := by
  simp only [infer,v,p.ok,insertAt?,Option.map_some,↓reduceIte]

def cut (p : D c Γ A) (q : D c (A::Γ) B) : D c Γ B :=
  ⟨.cut A (.unfocusR 1 (.wkR B p.proof)) q.proof,by
    rw [infer,p.fits,p.other q.fits,q.ok]
    simp⟩

def mp (p : D c Γ (.imp A B)) (q : D c Γ A) : D c Γ B :=
  let b := (Bool.and_eq_true_iff.mp (show (A.wf c && B.wf c) = true from p.fits)).2
  let u := head b p.room
  p.cut ⟨.impL (.unfocusR 1 (.wkR B q.proof)) u.proof,by
    rw [infer,q.other b,u.ok]
    simp⟩

def left (p : D c Γ (.and A B)) : D c Γ A :=
  let h := Bool.and_eq_true_iff.mp (show (A.wf c && B.wf c) = true from p.fits)
  let q := head h.1 p.room
  p.cut ⟨.andL1 B q.proof,by rw [infer,h.2,q.ok]; rfl⟩

def right (p : D c Γ (.and A B)) : D c Γ B :=
  let h := Bool.and_eq_true_iff.mp (show (A.wf c && B.wf c) = true from p.fits)
  let q := head h.2 p.room
  p.cut ⟨.andL2 A q.proof,by rw [infer,h.1,q.ok]; rfl⟩

#print axioms hyp
#print axioms mp

end D

end Tile

end StockSponsor.Live.WOEditor
