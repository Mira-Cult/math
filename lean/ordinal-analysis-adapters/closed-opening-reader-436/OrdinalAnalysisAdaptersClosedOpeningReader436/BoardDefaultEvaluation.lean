import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardOpenArgument
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree Checked

theorem defaultQuiet (op : ParameterFreeReaders.Op) (A : Form) (z : Nat) (h : A.fits z)
    (Γ : List Ty) (D : (i : Fin z)→Checked Γ (.var i.val)) (e : List Value)
    (hd : ∀ i,∃ v,QuietPath op (.eval (D i).term e .done) (.ret v .done)) :
    ∃ v,QuietPath op (.eval (defaultVal A z h Γ D).term e .done) (.ret v .done) := by
  cases A with
  | out=>exact ⟨_,.step rfl (.refl _)⟩
  | slot i=>exact hd ⟨i,of_decide_eq_true h⟩
  | arr a b=>exact ⟨_,.step rfl (.refl _)⟩
  | closed b=>exact ⟨_,.step rfl (.refl _)⟩
  | fold b=>exact ⟨_,.step rfl (.refl _)⟩

theorem canonicalDefaultQuiet {m d : Nat} {q : Plan} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (Q : SlotBank) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (i : Fin q.depth) :
    ∃ v,QuietPath op (.eval (canonicalDefaults h i).term e .done) (.ret v .done) := by
  obtain ⟨vs,defs,rfl,hp,hlen⟩:=hp
  have hv : i.val<defs.length := by omega
  refine ⟨defs[i.val],?_⟩
  change QuietPath op (.eval (.var ((poolTypes q.pool).length+i.val)) (vs++defs) .done)
      (.ret defs[i.val] .done)
  apply quietVariable
  rw [←hp.lengths.2,List.getElem?_append_right (by omega)]
  simp [hv]

theorem quietWeaken {op : ParameterFreeReaders.Op} {t : Term} {e : List Value} {v : Value}
    (h : QuietPath op (.eval t e .done) (.ret v .done)) (w : Value) :
    ∃ v',QuietPath op (.eval t.weaken (w::e) .done) (.ret v' .done) := by
  obtain ⟨c,hc,hm⟩:=h.follow (.eval Nat.succ (EnvMatch.weaken _ _) .done)
  cases hm with
  | ret hm hs =>
    cases hs
    exact ⟨_,hc⟩

theorem defaultInEnv {m d : Nat} {q : Plan} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (Q : SlotBank) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (A : Form) (hA : A.fits q.depth) (v : Value) :
    ∃ w,QuietPath op (.eval (defaultVal A q.depth hA _ (canonicalDefaults h)).term.weaken (v::e) .done)
      (.ret w .done) := by
  obtain ⟨w,hw⟩:=defaultQuiet op A q.depth hA _ (canonicalDefaults h) e (canonicalDefaultQuiet h op Q xs e hp)
  exact quietWeaken hw v

#print axioms defaultInEnv
end Aperture.Graded.Port.DirectReader
