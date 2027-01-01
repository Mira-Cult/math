import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardMenuSelect
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree Checked

theorem ConfigMatch.accPull {op a b} (h : ConfigMatch a b) (hb : Acc (Step op) b) : Acc (Step op) a := by
  induction hb generalizing a with
  | intro b hh ih =>
    constructor
    intro c hc
    have hd : ∃ i,ParameterFreeReaders.next op a i=some c := by
      cases hc <;> try exact ⟨0,rfl⟩
      · rename_i lookup
        exact ⟨0,by simp [ParameterFreeReaders.next,privateNext,lookup]⟩
      · exact ⟨_,rfl⟩
    obtain ⟨i,hi⟩:=hd
    obtain ⟨d,hd,hm⟩:=h.next i hi
    exact ih _ (computes_label hd).1 hm

inductive ValSteps : Value→Value→Prop
 | refl (v) : ValSteps v v
 | next {a b c} : ValSteps a b → ValMatch b c → ValSteps a c

theorem Sim.relate {A B : Type} {R S : A→B→Prop} {p : ReturnTree A} {q : ReturnTree B}
    (h : Sim R p q) (k : ∀ a b,R a b→S a b) : Sim S p q := by
  induction p generalizing q with
  | leaf oa => cases oa with
    | none => trivial
    | some a =>
      obtain ⟨b,hr,he⟩:=h
      exact ⟨b,k a b hr,he⟩
  | node f ih =>
    intro i
    obtain ⟨t,ht,hs⟩:=h i
    exact ⟨t,ht,ih i hs⟩

theorem Sim.refl {A : Type} (p : ReturnTree A) : Sim (fun a b=>a=b) p p := by
  induction p with
  | leaf oa =>
    cases oa with
    | none => trivial
    | some a => exact ⟨a,rfl,.refl _⟩
  | node xs ih => exact Sim.pay id ih

theorem MatchSteps.accPull {op a b} (h : MatchSteps a b) (hb : Acc (Step op) b) : Acc (Step op) a := by
  induction h with
  | refl => exact hb
  | next _ hm ih => exact ih (hm.accPull hb)

theorem MatchSteps.readerSimulation {op a b} (h : MatchSteps a b)
    (hb : Acc (Step op) b) :
    Sim ValSteps (readerTree op a (h.accPull hb)) (readerTree op b hb) := by
  induction h with
  | refl =>
    exact Sim.relate (Sim.refl _) (fun a b e=> e ▸ .refl a)
  | next hs hm ih =>
    exact Sim.relate (Sim.trans (ih (hm.accPull hb))
      (ConfigMatch.readerSimulation hm (hm.accPull hb) hb))
      (fun a c h=> by obtain ⟨b,h₁,h₂⟩:=h; exact .next h₁ h₂)

theorem MatchSteps.one {a b} (h : ConfigMatch a b) : MatchSteps a b := .next (.refl _) h

theorem MatchSteps.trans {a b c} (h : MatchSteps a b) (k : MatchSteps b c) : MatchSteps a c := by
  induction k with
  | refl => exact h
  | next _ hm ih => exact .next ih hm

/-- The actual lazy menu executes one query and afterward reaches the
selected branch (or fallback) by a finite private path. The chosen
branch's actual query tree embeds in that branch of the menu tree. -/
theorem chooseMenuSimulation {Γ : List Ty} {A : Ty} (xs : List (Checked Γ A)) (fallback : Checked Γ A)
    (op : ParameterFreeReaders.Op) (e : List Value)
    (h : Acc (Step op) (.eval (chooseMenu xs fallback).term e .done)) :
    ∃ q : Nat→ReturnTree Value,
      readerTree op (.eval (chooseMenu xs fallback).term e .done) h=.node q ∧
      ∀ n,Sim ValSteps (totalReader op (.eval ((xs[n]?.getD fallback).term) e .done)) (q n) := by
  let ts := (xs.map fun x=>x.weaken .nat)
  let f := fallback.weaken .nat
  have he : (chooseMenu xs fallback).term = .app (.lam (selectList (top trivial) ts f).term) .draw := rfl
  let body := (selectList (top trivial) ts f).term
  have hc : Acc (Step op) (.eval (.app (.lam body) .draw) e .done) := he ▸ h
  have hb (n : Nat) : Acc (Step op) (.eval body (.num n::e) .done) :=
    (((((hc.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta
  have hg : readerTree op (.eval (.app (.lam body) .draw) e .done) hc=
      .node (fun n=>readerTree op (.eval body (.num n::e) .done) (hb n)) := by
    rw [readerLet]
    have hd : Acc (Step op) (.eval .draw e .done) :=
      appendAccPull op (.eval .draw e .done) (.fn (.lam body e) .done) (((hc.inv .app).inv .lam).inv .argument)
    rw [totalReaderAcc hd,readerTreeDraw]
    apply congrArg ReturnTree.node
    funext n
    change (readerTree op (.ret (.num n) .done) _).graft _=_
    rw [readerTreeDone]
    exact totalReaderAcc (hb n)
  refine ⟨fun n=>readerTree op (.eval body (.num n::e) .done) (hb n),?_,?_⟩
  · change readerTree op (.eval (chooseMenu xs fallback).term e .done) h=_
    exact hg
  · intro n
    have hn : QuietPath op (.eval (.var 0) (.num n::e) .done) (.ret (.num n) .done) := .step rfl (.refl _)
    obtain ⟨c,hs,hm⟩:=selectRawSelect hn (ts.map Checked.term) f.term
    have hbody : body=selectRaw (.var 0) (ts.map Checked.term) f.term := selectRawExact _ _ _
    rw [←hbody] at hs
    have eq : ((ts.map Checked.term)[n]?.getD f.term)=((xs[n]?.getD fallback).term).weaken := by
      unfold ts f
      simp only [List.map_map,List.getElem?_map]
      cases xs[n]? <;> rfl
    rw [eq] at hm
    have m := (MatchSteps.one (.eval Nat.succ (EnvMatch.weaken e (.num n)) .done)).trans hm
    have a := m.accPull (hs.acc (hb n))
    change Sim ValSteps _ (readerTree op (.eval body (.num n::e) .done) (hb n))
    rw [totalReaderAcc a,hs.treeEq (hb n)]
    exact m.readerSimulation (hs.acc (hb n))

#print axioms chooseMenuSimulation
end Aperture.Graded.Port.DirectReader
