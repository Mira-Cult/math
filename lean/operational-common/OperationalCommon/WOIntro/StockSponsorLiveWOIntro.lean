import OperationalCommon.WOSingleton.StockSponsorLiveWOSingleton


/-!
**Search terms** · algorithmic eigenvariable and substitution steps for
one-conclusion proofs | active slots and unchanged side sequents.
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

abbrev up (s : SortTy) (Γ : List Fm) := Γ.map (Fm.lift s 0)

theorem upWell (h : Well c Γ) (s : SortTy) : Well (c.push s) (up s Γ) := by
  simp only [Well,up,List.all_map,List.all_eq_true] at h ⊢
  exact fun x e => OpenWf.lift (h x e) s

theorem allowed (h : (Fm.all s A).wf c = true) :
    c.allows s = true ∧ A.wf (c.push s) = true := Bool.and_eq_true_iff.mp h

namespace D

def generalize (e : c.allows s = true) (u : Well c Γ)
    (p : D (c.push s) (up s Γ) A) : D c Γ (.all s A) :=
  ⟨.allR s A ⟨Γ,[]⟩ p.proof,by
    have v : Z3Source.Seq.wf c ⟨Γ,[]⟩ = true := by simp [Seq.wf,show Γ.all (Fm.wf c) = true from u]
    rw [infer,e,p.fits,v,p.ok]
    simp [Seq.lift,up]⟩

def inst {w : Tm} (p : D c Γ (.all s A)) (e : w.has c s = true) :
    D c Γ (A.subst s 0 w) :=
  let a := allowed p.fits
  let h := head (OpenWf.subst a.2 a.1 e) p.room
  p.cut ⟨.allL s A w h.proof,by
    rw [infer,a.1,a.2,e,h.ok]
    simp⟩

def openEx (e : c.allows s = true) (u : Well c Γ) (b : B.wf c = true)
    (p : D (c.push s) (A::up s Γ) (B.lift s 0)) : D c (.ex s A::Γ) B :=
  ⟨.exL s A ⟨Γ,[B]⟩ p.proof,by
    have v : Z3Source.Seq.wf c ⟨Γ,[B]⟩ = true := by
      simp [Seq.wf,b,show Γ.all (Fm.wf c) = true from u]
    rw [infer,e,(split p.room).1,v,p.ok]
    simp [Seq.lift,up]⟩

def contradict (p : D c (A::Γ) B) (q : D c (A::Γ) (.neg B)) :
    D c Γ (.neg A) :=
  ⟨.negR (.cut (.neg B) q.proof (.negL p.proof)),by
    rw [infer,infer,q.fits,q.ok,infer,p.ok]
    simp⟩

def absurd (p : D c Γ B) (q : D c Γ (.neg B)) (a : A.wf c = true) :
    D c Γ A :=
  q.cut ⟨.wkR A (.negL p.proof),by rw [infer,a,infer,p.ok]; rfl⟩

def subst {a b : Tm} (p : D c Γ (.eq s a b)) (P : Fm)
    (h : P.wf (c.push s) = true) (q : D c Γ (P.subst s 0 a)) : D c Γ (P.subst s 0 b) :=
  let ok := p.fits
  let z : D c [] (.imp (.eq s a b) (.imp (P.subst s 0 a) (P.subst s 0 b))) :=
    imp (imp ⟨.unfocusL 1 (.eqSubst s a b P),by
      change (c.allows s && a.has c s && b.has c s) = true at ok
      rw [infer,infer,ok,h]
      rfl⟩)
  ((z.widen p.room).mp p).mp q

#print axioms generalize
#print axioms inst
#print axioms openEx
#print axioms subst

end D

end Tile

end StockSponsor.Live.WOEditor
