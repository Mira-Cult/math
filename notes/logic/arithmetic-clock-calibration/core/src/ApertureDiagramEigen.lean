import ApertureDiagramBook
import ApertureDiagramScope

/-! Henkin steps: copy *all* old truths to a new eigencontext.
Only finite lists are pulled back when refuting a bad extension. -/
namespace Z3Source.Diagram
variable {c : Ctx} {s : SortTy} {x : Fm} {u : Tm} {l : Signed} {P : Fm → Prop}

def image (P : Fm → Prop) (s : SortTy) (x : Fm) :=
  ∃ a, P a ∧ Fm.lift s 0 a = x

theorem imageWf (h : ∀ a, P a → a.wf c = true) :
    ∀ a, image P s a → a.wf (c.push s) = true := by
  rintro _ ⟨a,m,rfl⟩
  exact lift_fm (h a m) _ _

theorem preimage (h : All (image P s) l) : ∃ L, All P L ∧ L.map (Fm.lift s 0) = l := by
  induction l with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons a l ih =>
    obtain ⟨x,e,rfl⟩ := h a (by simp)
    obtain ⟨L,f,rfl⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    exact ⟨x::L,.cons e f,rfl⟩

theorem fitSide {r : Signed} (h : Fits c l) (g : Fits c r) : (Seq.mk l r).wf c = true := by
  simpa only [Seq.wf,Bool.and_eq_true,List.all_eq_true,Fits] using And.intro h g

def Later (p : World c) (q : World (c.push s)) :=
  (∀ a, p.yes a → q.yes (Fm.lift s 0 a)) ∧ (∀ a, p.no a → q.no (Fm.lift s 0 a))

theorem witness (p : World c) (h : p.yes (.ex s x)) :
    ∃ q : World (c.push s), Later p q ∧ q.yes x := by
  have g := p.yw _ h
  simp only [Fm.wf,Bool.and_eq_true] at g
  have Y := imageWf (s := s) p.yw
  have N := imageWf (s := s) p.nw
  have ok : Safe (c.push s) (add x (image p.yes s)) (image p.no s) := by
    intro l r hl hr d
    obtain ⟨hl',u⟩ := extra hl
    obtain ⟨L,hL,e⟩ := preimage hl'
    obtain ⟨R,hR,rfl⟩ := preimage hr
    have t := d.fit (Fits.cons g.2 (hl'.wf Y)) u
    rw [←e] at t
    obtain ⟨q,hq⟩ := t
    have fit := fitSide (hL.wf p.yw) (hR.wf p.nw)
    exact p.ok (.cons h hL) hR
      ⟨.exL s x ⟨L,R⟩ q,by simp [infer,SeqOf,hq,fit,g.1,g.2,Seq.lift]⟩
  have yw : ∀ a, add x (image p.yes s) a → a.wf (c.push s) = true := by
    intro a m; rcases m with rfl|m; exact g.2; exact Y _ m
  obtain ⟨q,b⟩ := extend ⟨_,_,yw,N,ok⟩
  exact ⟨q,⟨fun a u => b.1 _ (.inr ⟨a,u,rfl⟩),fun a u => b.2 _ ⟨a,u,rfl⟩⟩,b.1 _ (.inl rfl)⟩

theorem challenge (p : World c) (h : p.no (.all s x)) :
    ∃ q : World (c.push s), Later p q ∧ q.no x := by
  have g := p.nw _ h
  simp only [Fm.wf,Bool.and_eq_true] at g
  have Y := imageWf (s := s) p.yw
  have N := imageWf (s := s) p.nw
  have ok : Safe (c.push s) (image p.yes s) (add x (image p.no s)) := by
    intro l r hl hr d
    obtain ⟨hr',u⟩ := extra hr
    obtain ⟨R,hR,e⟩ := preimage hr'
    obtain ⟨L,hL,rfl⟩ := preimage hl
    have t := d.dual.fit (Fits.cons g.2 (hr'.wf N)) u
    rw [←e] at t
    obtain ⟨q,hq⟩ := t.dual
    have fit := fitSide (hL.wf p.yw) (hR.wf p.nw)
    exact p.ok hL (.cons h hR)
      ⟨.allR s x ⟨L,R⟩ q,by simp [infer,SeqOf,hq,fit,g.1,g.2,Seq.lift]⟩
  have nw : ∀ a, add x (image p.no s) a → a.wf (c.push s) = true := by
    intro a m; rcases m with rfl|m; exact g.2; exact N _ m
  obtain ⟨q,b⟩ := extend ⟨_,_,Y,nw,ok⟩
  exact ⟨q,⟨fun a u => b.1 _ ⟨a,u,rfl⟩,fun a u => b.2 _ (.inr ⟨a,u,rfl⟩)⟩,b.2 _ (.inl rfl)⟩

end Z3Source.Diagram
