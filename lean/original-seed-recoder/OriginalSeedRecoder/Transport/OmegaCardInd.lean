import OriginalSeedRecoder.Transport.OmegaCardRules
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Quantifier-free induction on printed cards. The changing
substitution parameters are packed *inside* the induction instance. -/

def cPack (d z r x y i a : M) :=
  pairN d (pairN z (pairN r (pairN x (pairN y (pairN i a)))))
def cApply {α : Type} (p : M → M → M → M → M → M → M → M → α) (w e : M) : α :=
  p (F e) w (F (G e)) (F (G (G e))) (F (G (G (G e)))) (F (G (G (G (G e)))))
    (F (G (G (G (G (G e)))))) (G (G (G (G (G (G e))))))
def cl (w e : M) :=
  cApply (fun d t z r x y i a =>
    cPack d (eqv (wt t) (lit 3) (S z) z) r (lo x) (lo y) (S i) a) w e
def cr (w e : M) :=
  cApply (fun d _ z r x y i a => cPack d z r (hi x) (hi y) (S i) a) w e

theorem cUnpack (e : M) : ∃ d z r x y i a, e = cPack d z r x y i a := by
  refine ⟨F e,F (G e),F (G (G e)),F (G (G (G e))),F (G (G (G (G e)))),
    F (G (G (G (G (G e))))),G (G (G (G (G (G e))))),?_⟩
  simp only [cPack,pair_decode]

theorem byCard (p : M → M → M → M → M → M → M → M → Prop)
    (q : Test (fun u => cApply p (F u) (G u)))
    (blank : ∀ d b z r x y i a, moving d (gapAt z) (Exec.flip r) x y →
      p d (blankTicket b) z r x y i a)
    (hit : ∀ d b c z r x y i a, ((r = Z ∧ pull d c z x y) ∨ (r ≠ Z ∧ pull d c z y x)) →
      p d (hitTicket b c) z r x y i a)
    (arr : ∀ d b u v z r x y s t i a, b ≠ Z → F u = P b → F v = P b →
      supN (height x) (height y) <ₚ d → supN (height s) (height t) <ₚ d →
      card d u z r x s → card d v z r y t → p d u z r x s (S i) a → p d v z r y t (S i) a →
      p d (arrTicket b u v) z r (arrow x y) (arrow s t) i a)
    (box : ∀ d b u z r x y i a, b ≠ Z → F u = P b → height x <ₚ d → height y <ₚ d →
      card d u (S z) r x y → p d u (S z) r x y (S i) a →
      p d (boxTicket b u) z r (uni x) (uni y) i a)
    {d w z r x y : M} (h : card d w z r x y) (i a : M) : p d w z r x y i a := by
  let H (w e : M) := cApply (fun d t z r x y _ _ => card d t z r x y) w e → cApply p w e
  have all : ∀ w e, H w e := by
    apply byTicket H (Test.imp
      ⟨cApply (fun d w z r x y _ _ => cardN d w z r x y) (F sym) (G sym),
        by intro u;simp only [cApply,card,omega_quote]⟩ q) cl cr
      ⟨cl (F sym) (G sym),by intro u;simp only [cl,cApply,wt,cPack,omega_quote]⟩
      ⟨cr (F sym) (G sym),by intro u;simp only [cr,cApply,cPack,omega_quote]⟩
    intro t e
    obtain ⟨d',z',r',x',y',i',a',rfl⟩ := cUnpack e
    intro l k
    dsimp only [H,cApply] at l k ⊢
    simp only [cPack,fstPair,sndPair] at l k ⊢
    intro m
    rcases cardCases m with ⟨b,rfl,v⟩|⟨b,c,rfl,v⟩|
      ⟨b,u,v,j,f,s,y0,rfl,rfl,rfl,n,ku,kv,s1,s2,la,ra⟩|
      ⟨b,u,j,f,rfl,rfl,rfl,n,ku,s1,s2,la⟩
    · exact blank _ _ _ _ _ _ _ _ v
    · exact hit _ _ _ _ _ _ _ _ _ v
    · have lp := l (by rw [arrTicket,fstPair];exact n)
      have rp := k (by rw [arrTicket,fstPair];exact n)
      rw [wlArr v ku] at lp
      rw [wrArr u kv] at rp
      simp (config := {decide := true}) only [cl,cr,cApply,cPack,arrTicket,wt,Exec.eqvLit,
        fstPair,sndPair,arrow,loTree,hiTree,↓reduceIte] at lp rp
      exact arr _ _ _ _ _ _ _ _ _ _ _ _ n ku kv s1 s2 la ra (lp la) (rp ra)
    · have lp := l (by rw [boxTicket,fstPair];exact n)
      rw [wlBox ku] at lp
      simp only [cl,cApply,cPack,boxTicket,wt,eqvHit _ _ rfl,fstPair,sndPair,uni,loTree] at lp
      exact box _ _ _ _ _ _ _ _ _ n ku s1 s2 la (lp la)
  have r := all w (cPack d z r x y i a)
  simp only [H,cApply,cPack,fstPair,sndPair] at r
  exact r h

variable {d w z r x y : M}

theorem cardFlip (k : card d w z r x y) : card d w z (Exec.flip r) y x := by
  refine byCard (fun D t j b s q _ _ => card D t j (Exec.flip b) q s)
    ⟨cApply (fun D t j b s q _ _ => cardN D t j (Exec.flip b) q s) (F sym) (G sym),
      by intro u;simp only [cApply,card,omega_quote]⟩ ?_ ?_ ?_ ?_ k Z Z
  · intro _ _ _ _ _ _ _ _ v;exact (cardBlank ..).mpr (movingFlip v)
  · intro _ _ _ _ b _ _ _ _ v
    rw [cardHit]
    rcases v with ⟨e,t⟩|⟨e,t⟩
    · rw [e,flipZero];exact .inr ⟨Equations.nz _,t⟩
    · rw [← pos e,flipSucc];exact .inl ⟨rfl,t⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ n u v a b _ _ i j
    exact (cardArrow ..).mpr ⟨n,u,v,b,a,i,j⟩
  · intro _ _ _ _ _ _ _ _ _ n u a b _ i
    exact (cardUni ..).mpr ⟨n,u,b,a,i⟩

theorem cardBound (k : card d w z r x y) :
    valid x ∧ valid y ∧ height x ≤ₚ d ∧ height y ≤ₚ d := by
  refine byCard (fun D _ _ _ s q _ _ => valid s ∧ valid q ∧ height s ≤ₚ D ∧ height q ≤ₚ D)
    ⟨cApply (fun D _ _ _ s q _ _ => both (mobileN O s)
      (both (mobileN O q) (both (le (height s) D) (le (height q) D)))) (F sym) (G sym),
      by intro u;simp only [cApply,valid,mobile,omega_quote,both_iff,le_iff]⟩
      ?_ ?_ ?_ ?_ k Z Z
  · intro _ _ _ _ _ _ _ _ v
    have a := movingBound v
    have b := movingOutput v
    exact ⟨a.1,b.1,a.2.2,b.2⟩
  · intro _ _ _ _ _ _ _ _ _ v
    rcases v with ⟨_,e⟩|⟨_,e⟩
    · exact pullBound e
    · obtain ⟨a,b,q,t⟩ := pullBound e;exact ⟨b,a,t,q⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b _ _ i j
    rw [heightArrow,heightArrow]
    exact ⟨(mobileArrow ..).mpr ⟨i.1,j.1⟩,(mobileArrow ..).mpr ⟨i.2.1,j.2.1⟩,a,b⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ a b _ i
    rw [heightUni,heightUni]
    exact ⟨(mobileUni ..).mpr i.1,(mobileUni ..).mpr i.2.1,a,b⟩

theorem cardPlug (k : card d w z r x y) (i a : M) :
    card d w z r (machine.plug x i a) (machine.plug y i a) := by
  refine byCard (fun D t j b s q n e => card D t j b (machine.plug s n e) (machine.plug q n e))
    ⟨cApply (fun D t j b s q n e =>
      cardN D t j b (machine.plug s n e) (machine.plug q n e)) (F sym) (G sym),
      by intro u;simp only [cApply,card,Printer.plug,Printer.act,omega_quote]⟩
      ?_ ?_ ?_ ?_ k i a
  · intro _ _ _ _ _ _ n l v;exact (cardBlank ..).mpr (movingPlug v n l)
  · intro _ _ _ _ _ _ _ n l v
    rw [cardHit]
    rcases v with ⟨f,e⟩|⟨f,e⟩
    · exact .inl ⟨f,pullPlug e n l⟩
    · exact .inr ⟨f,pullPlug e n l⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ n u v j m l e f g
    have l1 := cardBound l
    have e1 := cardBound e
    rw [plugArrow,plugArrow,cardArrow,heightPlug l1.1,heightPlug e1.1,
      heightPlug l1.2.1,heightPlug e1.2.1]
    exact ⟨n,u,v,j,m,f,g⟩
  · intro _ _ _ _ _ _ _ _ _ n u j m l f
    have t := cardBound l
    rw [plugUni,plugUni,cardUni,heightPlug t.1,heightPlug t.2.1]
    exact ⟨n,u,j,m,f⟩

#print axioms cardFlip
#print axioms cardBound
#print axioms cardPlug

#print axioms byCard
end Aperture.PRA.Finite.Expr
