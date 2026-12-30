import OriginalSeedRecoder.Transport.OmegaPrinted
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Structural inversions of the ticket checker. These do not assume
the ticket was compiled by a standard proof. -/

theorem cardBlank (d b z r x y : M) : card d (blankTicket b) z r x y ↔
    moving d (gapAt z) (Exec.flip r) x y := by
  rw [card,cardEq,cBody]
  simp only [wt,wd,blankTicket,fstPair,sndPair]
  rw [eqvHit _ _ (show (Z:M) = lit 0 from rfl),both_iff,test_iff,and_iff_right rfl];rfl

theorem cardHit (d b c z r x y : M) : card d (hitTicket b c) z r x y ↔
    (r = Z ∧ pull d c z x y) ∨ (r ≠ Z ∧ pull d c z y x) := by
  rw [card,cardEq,cBody]
  simp only [wt,wd,hitTicket,fstPair,sndPair]
  rw [eqvMiss _ _ (show (O:M) ≠ lit 0 from Equations.nz _),
    eqvHit _ _ (show (O:M) = lit 1 from rfl),cHit]
  rcases casesZS r with k|⟨j,k⟩
  · simp only [k,condZ,ne_eq,not_true_eq_false,false_and,true_and,or_false,pull]
  · simp only [k,condS,Equations.nz,ne_eq,not_false_eq_true,false_and,true_and,false_or,pull]

theorem cardArr (d b u v z r x y : M) : card d (arrTicket b u v) z r x y ↔
    b ≠ Z ∧ F u = P b ∧ F v = P b ∧ x = arrow (lo x) (hi x) ∧ y = arrow (lo y) (hi y) ∧
    height x ≤ₚ d ∧ height y ≤ₚ d ∧ card d u z r (lo x) (lo y) ∧ card d v z r (hi x) (hi y) := by
  rw [card,cardEq,cBody]
  simp (config := {decide := true}) only [wt,wd,arrTicket,fstPair,sndPair,Exec.eqvLit,↓reduceIte]
  rw [carr]
  simp only [both_iff,test_iff,no_iff,le_iff,Ne,card]
  have e (s : F u = P b) : wl (pairN b (pairN (lit 2) (pairN u v))) = u := wlArr v s
  have f (s : F v = P b) : wr (pairN b (pairN (lit 2) (pairN u v))) = v := wrArr u s
  constructor <;> rintro ⟨k,i,j,h⟩ <;> refine ⟨k,i,j,?_⟩
  · rw [e i,f j] at h;exact h
  · rw [e i,f j];exact h

theorem cardBox (d b u z r x y : M) : card d (boxTicket b u) z r x y ↔
    b ≠ Z ∧ F u = P b ∧ x = uni (lo x) ∧ y = uni (lo y) ∧
    height x ≤ₚ d ∧ height y ≤ₚ d ∧ card d u (S z) r (lo x) (lo y) := by
  rw [card,cardEq,cBody]
  simp (config := {decide := true}) only [wt,wd,boxTicket,fstPair,sndPair,Exec.eqvLit,↓reduceIte]
  rw [cbox]
  simp only [both_iff,test_iff,no_iff,le_iff,Ne,card]
  have e (s : F u = P b) : wl (pairN b (pairN (lit 3) u)) = u := wlBox s
  constructor <;> rintro ⟨k,i,h⟩ <;> refine ⟨k,i,?_⟩
  · rw [e i] at h;exact h
  · rw [e i];exact h

theorem cardArrow (d b u v z r a f c t : M) :
    card d (arrTicket b u v) z r (arrow a f) (arrow c t) ↔
    b ≠ Z ∧ F u = P b ∧ F v = P b ∧
    supN (height a) (height f) <ₚ d ∧ supN (height c) (height t) <ₚ d ∧
    card d u z r a c ∧ card d v z r f t := by
  rw [cardArr,heightArrow,heightArrow]
  simp only [arrow,loTree,hiTree,true_and,LTh]

theorem cardUni (d b u z r a c : M) : card d (boxTicket b u) z r (uni a) (uni c) ↔
    b ≠ Z ∧ F u = P b ∧ height a <ₚ d ∧ height c <ₚ d ∧ card d u (S z) r a c := by
  rw [cardBox,heightUni,heightUni]
  simp only [uni,loTree,true_and,LTh]

theorem ticketShape {d w z r x y : M} (e : card d w z r x y) :
    w = blankTicket (F w) ∨ w = hitTicket (F w) (wd w) ∨
      w = arrTicket (F w) (F (wd w)) (G (wd w)) ∨ w = boxTicket (F w) (wd w) := by
  have dec : pairN (F w) (pairN (wt w) (wd w)) = w := by
    rw [wt,wd,pair_decode,pair_decode]
  rw [card,cardEq,cBody] at e
  by_cases a : wt w = lit 0
  · rw [eqvHit _ _ a,both_iff,test_iff] at e
    left;rw [blankTicket];rw [a,e.1] at dec;exact dec.symm
  rw [eqvMiss _ _ a] at e
  by_cases b : wt w = lit 1
  · right;left;rw [b] at dec;exact dec.symm
  rw [eqvMiss _ _ b] at e
  by_cases k : wt w = lit 2
  · right;right;left;rw [arrTicket,pair_decode];rw [k] at dec;exact dec.symm
  rw [eqvMiss _ _ k] at e
  by_cases j : wt w = lit 3
  · right;right;right;rw [j] at dec;exact dec.symm
  rw [eqvMiss _ _ j] at e
  exact False.elim (Equations.nz _ e.symm)

theorem cardCases {d w z r x y : M} (h : card d w z r x y) :
    (∃ b, w = blankTicket b ∧ moving d (gapAt z) (Exec.flip r) x y) ∨
    (∃ b c, w = hitTicket b c ∧ ((r = Z ∧ pull d c z x y) ∨ (r ≠ Z ∧ pull d c z y x))) ∨
    (∃ b u v a f t q, w = arrTicket b u v ∧ x = arrow a f ∧ y = arrow t q ∧
        b ≠ Z ∧ F u = P b ∧ F v = P b ∧
        supN (height a) (height f) <ₚ d ∧ supN (height t) (height q) <ₚ d ∧
        card d u z r a t ∧ card d v z r f q) ∨
    (∃ b u a t, w = boxTicket b u ∧ x = uni a ∧ y = uni t ∧
        b ≠ Z ∧ F u = P b ∧ height a <ₚ d ∧ height t <ₚ d ∧ card d u (S z) r a t) := by
  rcases ticketShape h with e|e|e|e
  · rw [e,cardBlank] at h
    exact .inl ⟨_,e,h⟩
  · rw [e,cardHit] at h
    exact .inr (.inl ⟨_,_,e,h⟩)
  · rw [e] at h
    have p := (cardArr ..).mp h
    have u := p.2.2.2.1
    have v := p.2.2.2.2.1
    rw [u,v,cardArrow] at h
    exact .inr (.inr (.inl ⟨_,_,_,_,_,_,_,e,u,v,h⟩))
  · rw [e] at h
    have p := (cardBox ..).mp h
    have u := p.2.2.1
    have v := p.2.2.2.1
    rw [u,v,cardUni] at h
    exact .inr (.inr (.inr ⟨_,_,_,_,e,u,v,h⟩))

theorem byTicket (p : M → M → Prop)
    (w : Test (fun u => p (F u) (G u)))
    (a b : M → M → M)
    (ac : Num (fun u => a (F u) (G u))) (bc : Num (fun u => b (F u) (G u)))
    (step : ∀ t e, (F t ≠ Z → p (wl t) (a t e)) → (F t ≠ Z → p (wr t) (b t e)) → p t e)
    (t e : M) : p t e := by
  let fc := pairN (wl (F sym)) ac.code
  let gc := pairN (wr (F sym)) bc.code
  have T : ∀ u : M, at1 w.code u = O := by
    apply treeInduction (F (F sym)) w.code [fc,gc]
    intro u ih
    have l := ih fc (by simp)
    have r := ih gc (by simp)
    rw [w.eval]
    have eq (k : M) : at1 (F (F sym)) k = F (F k) := by simp only [omega_quote]
    have lf : at1 fc u = pairN (wl (F u)) (a (F u) (G u)) := by
      simp only [fc,wl,wleft,wt,wd,cap,omega_quote,ac.eval]
    have rg : at1 gc u = pairN (wr (F u)) (b (F u) (G u)) := by
      simp only [gc,wr,wright,wd,cap,omega_quote,bc.eval]
    rw [lf,eq,eq,w.eval,fstPair,sndPair,wlHt] at l
    rw [rg,eq,eq,w.eval,fstPair,sndPair,wrHt] at r
    exact step _ _ (fun n => l (by unfold LTh;rw [pos n];exact leR _))
      (fun n => r (by unfold LTh;rw [pos n];exact leR _))
  have j := (w.eval _).mp (T (pairN t e))
  simpa only [fstPair,sndPair] using j

#print axioms cardCases
#print axioms byTicket

#print axioms cardArrow
#print axioms cardUni
#print axioms ticketShape
end Aperture.PRA.Finite.Expr
