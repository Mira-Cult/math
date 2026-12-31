import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRelabel
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.PRA
open ClassicalBuchholz.DecoratedWordNumeric.Host
open FiniteOrderAnalysis.HenkinDecoratedWords
open OrdinalAnalysis FiniteTrace.ClockNative
open scoped Classical

def rawHistory (t : Nat) : List (List Nat) := (unpack t).map unpack
theorem rawHistoryPack (t : Nat) : pack ((rawHistory t).map pack)=t := by
  simp [rawHistory,List.map_map,Function.comp_def,pack_unpack]
theorem historyMapPack (f : Nat→Nat) (w : List (List Nat)) :
    historyMapCode f (pack (w.map pack))=pack ((w.map (List.map f)).map pack) := by
  unfold historyMapCode
  rw [unpack_pack]
  simp only [List.map_map,Function.comp_def,unpack_pack]

abbrev HistorySupport (a t : Nat) := at2 ClassicalBuchholz.DecoratedWordNumeric.supportPR a t=1

theorem historySupportRaw (a : Nat) (w : List (List Nat)) :
    HistorySupport a (pack (w.map pack))↔∃ l∈w,a∈l := ClassicalBuchholz.DecoratedWordNumeric.Host.supportExact a w

theorem historyMapSupport (f : Nat→Nat) (a t : Nat) :
    HistorySupport a (historyMapCode f t)↔∃ b,HistorySupport b t ∧ f b=a := by
  rw [←rawHistoryPack t,historyMapPack,historySupportRaw]
  constructor
  · rintro ⟨l,hl,ha⟩
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hl
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact ⟨b,(historySupportRaw _ _).mpr ⟨w,hw,hb⟩,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨w,hw,ha⟩:=(historySupportRaw _ _).mp hb
    exact ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,List.mem_map.mpr ⟨b,ha,rfl⟩⟩

theorem historyMapInverse (f g : Nat→Nat) (t : Nat)
    (h : ∀ a,HistorySupport a t→g (f a)=a) :
    historyMapCode g (historyMapCode f t)=t := by
  have e:=rawHistoryPack t
  rw [←e,historyMapPack,historyMapPack]
  apply congrArg (fun w:List (List Nat)=>pack (w.map pack))
  rw [List.map_map]
  conv_rhs => rw [←List.map_id (rawHistory t)]
  apply List.map_congr_left
  intro w hw
  rw [Function.comp_apply,List.map_map]
  have eq : w.map (g∘f)=w.map id := List.map_congr_left (fun a ha=>h a (e ▸ (historySupportRaw _ _).mpr ⟨w,hw,ha⟩))
  rw [eq,List.map_id];rfl

theorem historyMapValidForward (g d : Nat) (r s : PR 3) (p q : Nat) (f : Nat→Nat) (t : Nat)
    (trR : ∀ a b c,at3 r p a b=1→at3 r p b c=1→at3 r p a c=1)
    (trS : ∀ a b c,at3 s q a b=1→at3 s q b c=1→at3 s q a c=1)
    (h : ∀ a b,HistorySupport a t→HistorySupport b t→at3 r p a b=1→at3 s q (f a) (f b)=1)
    (hv : at2 (validPR g d r) p t=1) :
    at2 (validPR g d s) q (historyMapCode f t)=1 := by
  let w:=rawHistory t
  have e:pack (w.map pack)=t:=rawHistoryPack t
  have he:at2 (validPR g d r) p (pack (w.map pack))=1:=e.symm ▸ hv
  rw [←e,historyMapPack,historyValidPack g d s q trS]
  obtain ⟨pair,lang⟩:=(historyValidPack g d r p trR w).mp he
  refine ⟨?_,?_⟩
  · intro l hl
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hl
    apply List.pairwise_map.mpr
    apply (pair v hv).imp_of_mem
    intro a b ha hb hab
    exact h a b (e ▸ (historySupportRaw _ _).mpr ⟨v,hv,ha⟩)
      (e ▸ (historySupportRaw _ _).mpr ⟨v,hv,hb⟩) hab
  · simpa only [List.map_map,Function.comp_def,List.length_map] using lang

theorem listLexMapLocal (r s : Nat→Nat→Prop) (f : Nat→Nat) (w v : List Nat)
    (h : ∀ a∈w,∀ b∈v,r a b→s (f a) (f b)) (lt : List.Lex r w v) :
    List.Lex s (w.map f) (v.map f) := by
  induction lt with
  | nil => exact .nil
  | rel hlt => exact .rel (h _ (by simp) _ (by simp) hlt)
  | cons _ ih => exact .cons (ih (fun a ha b hb z=>h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) z))

theorem alphabetMapForward (r s : PR 3) (p q : Nat) (f : Nat→Nat) (w v : List Nat)
    (irrR : ∀ a,at3 r p a a≠1) (irrS : ∀ a,at3 s q a a≠1)
    (h : ∀ a∈w,∀ b∈v,at3 r p a b=1→at3 s q (f a) (f b)=1)
    (lt : at3 (alphaPR r) p (pack w) (pack v)=1) :
    at3 (alphaPR s) q (pack (w.map f)) (pack (v.map f))=1 := by
  rw [alphaPack _ _ irrR] at lt
  rw [alphaPack _ _ irrS,List.length_map,List.length_map]
  rcases lt with a|⟨a,b⟩
  · exact .inl a
  · exact .inr ⟨a,listLexMapLocal _ _ f w v h b⟩

theorem historyLexMapForward (r s : PR 3) (p q : Nat) (f : Nat→Nat) (w v : List (List Nat))
    (irrR : ∀ a,at3 r p a a≠1) (irrS : ∀ a,at3 s q a a≠1)
    (h : ∀ l∈w,∀ a∈l,∀ m∈v,∀ b∈m,at3 r p a b=1→at3 s q (f a) (f b)=1)
    (lt : extLex (fun a b=>at3 (alphaPR r) p a b=1) (w.map pack) (v.map pack)) :
    extLex (fun a b=>at3 (alphaPR s) q a b=1) ((w.map (List.map f)).map pack) ((v.map (List.map f)).map pack) := by
  induction w generalizing v with
  | nil=>exact False.elim lt
  | cons a w ih =>
    cases v with
    | nil=>trivial
    | cons b v=>
      change at3 (alphaPR r) p (pack a) (pack b)=1∨pack a=pack b∧_ at lt
      change at3 (alphaPR s) q (pack (a.map f)) (pack (b.map f))=1∨_∧_
      rcases lt with e|⟨e,lt⟩
      · exact .inl (alphabetMapForward r s p q f a b irrR irrS (fun x hx y hy z=>h a (by simp) x hx b (by simp) y hy z) e)
      · have ab:=packInj e
        exact .inr ⟨congrArg (fun l=>pack (l.map f)) ab,ih v
          (fun l hl x hx m hm y hy z=>h l (List.mem_cons_of_mem _ hl) x hx m (List.mem_cons_of_mem _ hm) y hy z) lt⟩

theorem historyMapBeforeForward (r s : PR 3) (p q : Nat) (f : Nat→Nat) (t u : Nat)
    (irrR : ∀ a,at3 r p a a≠1) (irrS : ∀ a,at3 s q a a≠1)
    (h : ∀ a b,HistorySupport a t→HistorySupport b u→at3 r p a b=1→at3 s q (f a) (f b)=1)
    (lt : at3 (historyPR r) p t u=1) : at3 (historyPR s) q (historyMapCode f t) (historyMapCode f u)=1 := by
  let w:=rawHistory t
  let v:=rawHistory u
  have we:pack (w.map pack)=t:=rawHistoryPack t
  have ve:pack (v.map pack)=u:=rawHistoryPack u
  have lt' : at3 (historyPR r) p (pack (w.map pack)) (pack (v.map pack))=1 := by rw [we,ve];exact lt
  change ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax.lex true (alphaPR r) p (pack (w.map pack)) (pack (v.map pack))=1 at lt'
  rw [lexTop _ _ (alphaIrr _ _ irrR)] at lt'
  rw [←we,←ve,historyMapPack,historyMapPack]
  change ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax.lex true (alphaPR s) q (pack ((w.map (List.map f)).map pack)) (pack ((v.map (List.map f)).map pack))=1
  rw [lexTop _ _ (alphaIrr _ _ irrS)]
  exact historyLexMapForward r s p q f w v irrR irrS
    (fun l hl a ha m hm b hb z=>h a b (we ▸ (historySupportRaw _ _).mpr ⟨l,hl,ha⟩)
      (ve ▸ (historySupportRaw _ _).mpr ⟨m,hm,hb⟩) z) lt'

theorem historyMapBeforeExact (r s : PR 3) (p q : Nat) (f g : Nat→Nat) (t u : Nat)
    (irrR : ∀ a,at3 r p a a≠1) (irrS : ∀ a,at3 s q a a≠1)
    (invT : ∀ a,HistorySupport a t→g (f a)=a) (invU : ∀ a,HistorySupport a u→g (f a)=a)
    (h : ∀ a b,HistorySupport a t→HistorySupport b u→(at3 r p a b=1↔at3 s q (f a) (f b)=1)) :
    at3 (historyPR s) q (historyMapCode f t) (historyMapCode f u)=1↔at3 (historyPR r) p t u=1 := by
  constructor
  · intro lt
    have refl : ∀ a b,HistorySupport a (historyMapCode f t)→HistorySupport b (historyMapCode f u)→
        at3 s q a b=1→at3 r p (g a) (g b)=1 := by
      intro a b ha hb z
      obtain ⟨x,hx,rfl⟩:=(historyMapSupport f a t).mp ha
      obtain ⟨y,hy,rfl⟩:=(historyMapSupport f b u).mp hb
      rw [invT x hx,invU y hy]
      exact (h x y hx hy).mpr z
    have back:=historyMapBeforeForward s r q p g _ _ irrS irrR refl lt
    rw [historyMapInverse f g t invT,historyMapInverse f g u invU] at back
    exact back
  · exact historyMapBeforeForward r s p q f t u irrR irrS (fun a b ha hb z=>(h a b ha hb).mp z)

theorem historyMapValidExact (k d : Nat) (r s : PR 3) (p q : Nat) (f g : Nat→Nat) (t : Nat)
    (trR : ∀ a b c,at3 r p a b=1→at3 r p b c=1→at3 r p a c=1)
    (trS : ∀ a b c,at3 s q a b=1→at3 s q b c=1→at3 s q a c=1)
    (invT : ∀ a,HistorySupport a t→g (f a)=a)
    (h : ∀ a b,HistorySupport a t→HistorySupport b t→(at3 r p a b=1↔at3 s q (f a) (f b)=1)) :
    at2 (validPR k d s) q (historyMapCode f t)=1↔at2 (validPR k d r) p t=1 := by
  constructor
  · intro hv
    have refl : ∀ a b,HistorySupport a (historyMapCode f t)→HistorySupport b (historyMapCode f t)→
        at3 s q a b=1→at3 r p (g a) (g b)=1 := by
      intro a b ha hb z
      obtain ⟨x,hx,rfl⟩:=(historyMapSupport f a t).mp ha
      obtain ⟨y,hy,rfl⟩:=(historyMapSupport f b t).mp hb
      rw [invT x hx,invT y hy]
      exact (h x y hx hy).mpr z
    have back:=historyMapValidForward k d s r q p g _ trS trR refl hv
    rw [historyMapInverse f g t invT] at back
    exact back
  · exact historyMapValidForward k d r s p q f t trR trS (fun a b ha hb z=>(h a b ha hb).mp z)

#print axioms historyMapSupport
#print axioms historyMapInverse
#print axioms historyMapValidExact
#print axioms historyMapBeforeExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

