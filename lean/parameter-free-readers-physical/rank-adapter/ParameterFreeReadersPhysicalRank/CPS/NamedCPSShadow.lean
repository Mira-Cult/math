import ParameterFreeReadersPhysicalRank.CPS.NamedCPSCorrect
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

/-- No active binder name shadows another along a lexical path.
Unlike a global all-distinct roster, separate branches may reuse names. -/
def IR.noShadow (ns : List Nat) : IR→Prop
  | .lam i _ t=>i∉ns ∧ t.noShadow (i::ns)
  | .app f x | .prim _ f x=>f.noShadow ns ∧ x.noShadow ns
  | .recur n z s=>n.noShadow ns ∧ z.noShadow ns ∧ s.noShadow ns
  | .gen _ t | .spec t _ | .port t=>t.noShadow ns
  | _=>True

theorem noShadowAdd {t : IR} {ns ms : List Nat} (h : t.noShadow ns)
    (e : ∀ i∈ms, i∈ns ∨ t.maxName<i) : t.noShadow ms := by
  induction t generalizing ns ms with
  | lam i a t ih=>
    refine ⟨?_,ih h.2 ?_⟩
    · intro hi
      cases e i hi with
      | inl hi=>exact h.1 hi
      | inr hi=>simp [IR.maxName] at hi; omega
    · intro j hj
      cases List.mem_cons.mp hj with
      | inl h=>exact Or.inl (by simp [h])
      | inr hj=>
        cases e j hj with
        | inl hj=>exact Or.inl (by simp [hj])
        | inr hj=>exact Or.inr (by simp [IR.maxName] at hj; omega)
  | app f x ihf ihx | prim _ f x ihf ihx =>
    exact ⟨ihf h.1 (fun i hi=>(e i hi).imp_right (by simp [IR.maxName]; omega)),
      ihx h.2 (fun i hi=>(e i hi).imp_right (by simp [IR.maxName]; omega))⟩
  | recur n z s ihn ihz ihs =>
    exact ⟨ihn h.1 (fun i hi=>(e i hi).imp_right (by simp [IR.maxName]; omega)),
      ihz h.2.1 (fun i hi=>(e i hi).imp_right (by simp [IR.maxName]; omega)),
      ihs h.2.2 (fun i hi=>(e i hi).imp_right (by simp [IR.maxName]; omega))⟩
  | gen s t ih | spec t s ih | port t ih => exact ih h e
  | _=>exact True.intro

theorem noShadowFresh {t : IR} {ns : List Nat} {b : Nat} (h : t.noShadow ns)
    (hb : t.maxName<b) : t.noShadow (b::ns) :=
  noShadowAdd h (fun i hi=>by cases List.mem_cons.mp hi with
    | inl e=>exact Or.inr (e.symm ▸ hb)
    | inr hi=>exact Or.inl hi)

theorem noShadowSwap {t : IR} {ns : List Nat} {a b : Nat}
    (h : t.noShadow (a::b::ns)) : t.noShadow (b::a::ns) :=
  noShadowAdd h (by intro i hi; exact Or.inl (by simpa only [List.mem_cons,Nat.add_comm,or_comm,or_left_comm] using hi))

theorem notSelfName (d : Nat) : d∉namesAt d := fun h=>Nat.lt_irrefl _ (nameBelow h)

theorem numBodyShadow (d k : Nat) (ns : List Nat) : (numIRBody d k).noShadow ns := by
  induction k <;> simp_all [numIRBody,IR.noShadow]

theorem numIRShadow (d k : Nat) : (numIR d k).noShadow (namesAt d) := by
  simp [numIR,IR.noShadow,← namesAtSucc,numBodyShadow,notSelfName]

theorem succIRShadow (d : Nat) : (succIR d).noShadow (namesAt d) := by
  simp [succIR,IR.noShadow,← namesAtSucc,notSelfName]

theorem loopIRShadow (a : Form) (d : Nat) : (loopIR a d).noShadow (namesAt (d+3)) := by
  simp [loopIR,IR.noShadow,← namesAtSucc,notSelfName,succIRShadow,numIRShadow]

theorem prIRShadow {k : Nat} (p : PR k) :
    ∀ base xs, (∀ i d, (xs i d).noShadow (namesAt (base+d))) →
      ∀ d, (prIR p xs base d).noShadow (namesAt (base+d)) := by
  induction p with
  | zero=>intros; exact numIRShadow _ _
  | succ=>intro base xs h d; exact ⟨succIRShadow _,h _ _⟩
  | proj i=>intro base xs h d; exact h _ _
  | comp f as ihf iha=>intro base xs h d; exact ihf base _ (fun i d=>iha i base xs h d) d
  | recN b s ihb ihs=>
    intro base xs h d
    have hb:=ihb base (fun i k=>xs i.succ k) (fun i k=>h i.succ k) (d+1)
    rw [←Nat.add_assoc] at hb
    have hs : ∀ i k, (irStepArgs xs base d i k).noShadow (namesAt (base+d+4+k)) := by
      intro i k
      refine Fin.cases ?_ (fun i=>Fin.cases ?_ ?_ i) i
      · exact True.intro
      · exact True.intro
      · intro i
        simpa only [irStepArgs,Fin.cases_succ,Nat.add_assoc] using h i.succ (d+4+k)
    have hr:=ihs (base+d+4) _ hs 0
    simp [prIR,IR.noShadow,← namesAtSucc,notSelfName,loopIRShadow,h _ _,hb,hr]

theorem dispatchIRShadow (p : PR 3) (d c : Nat) :
    (dispatchIR p d c).noShadow (namesAt (d+2)) := by
  apply prIRShadow p (d+2) (namedCodeArgs d c) _ 0
  intro i k
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>Fin.elim0 j) i) i) i
  · exact numIRShadow _ _
  · exact True.intro
  · exact True.intro

theorem churchDispatchShadow (p : PR 3) (t : IR) (σ : Nat→Nat) (d : Nat) :
    (churchDispatch p σ d t).noShadow (namesAt d) := by
  induction t generalizing σ d with
  | var | draw | endMark=>exact True.intro
  | num=>exact numIRShadow _ _
  | lam i a t ih=>simp [churchDispatch,IR.noShadow,← namesAtSucc,notSelfName,ih]
  | app f x ihf ihx=>exact ⟨ihf _ _,ihx _ _⟩
  | gen s t ih | spec t s ih | port t ih=>exact ih _ _
  | recur n z s ihn ihz ihs=>simp [churchDispatch,IR.noShadow,← namesAtSucc,notSelfName,loopIRShadow,ihn,ihz,ihs]
  | prim c x y ihx ihy=>simp [churchDispatch,IR.noShadow,← namesAtSucc,notSelfName,dispatchIRShadow,ihx,ihy]

theorem churchWithDispatcherShadow (p : PR 3) (t : IR) :
    (churchWithDispatcher p t).noShadow [] := churchDispatchShadow p t id 0

#print axioms churchWithDispatcherShadow
end ParameterFreeReaders.PhysicalPlacement

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

theorem Below.notMem {ns : List Nat} {b : Nat} (h : Below ns b) : b∉ns :=
  fun e=>Nat.lt_irrefl _ (h b e)

theorem convertRawShadow (j b : Nat) (ns : List Nat) (h : Below ns b) :
    (convertRawIR (.var j N) b).noShadow ns := by
  have h0:=h.notMem
  have h1: b+1∉ns := fun h' => by have := h _ h'; omega
  have h2: b+2∉ns := fun h' => by have := h _ h'; omega
  have h3: b+3∉ns := fun h' => by have := h _ h'; omega
  have h4: b+4∉ns := fun h' => by have := h _ h'; omega
  have h5: b+5∉ns := fun h' => by have := h _ h'; omega
  have h6: b+6∉ns := fun h' => by have := h _ h'; omega
  simp (disch := omega) [convertRawIR,IR.noShadow,h0,h1,h2,h3,h4,h5,h6]

theorem convertRawBound (j b : Nat) (h : j<b) :
    (convertRawIR (.var j N) b).maxName<b+7 := by
  simp [convertRawIR,IR.maxName]; omega

/-- The actual named CPS state compiler allocates all administrative
binders fresh. Its source-lambda branch puts the old continuation
outside the original lambda, so sibling source names never capture a
continuation. The output preserves the lexical no-shadow invariant. -/
theorem cpsShadow (t : IR) :
    ∀ ns k b, t.noShadow ns → k.noShadow ns → Below ns b →
      t.maxName<b → k.maxName<b →
      let (v,s):=(cps t k).run b
      b≤s ∧ v.maxName<s ∧ v.noShadow ns := by
  induction t with
  | var i a =>
    intro ns k b ht hk hns hb hkb
    exact ⟨Nat.le_refl _,by simp [IR.maxName] at *; omega,⟨hk,True.intro⟩⟩
  | lam i a t ih =>
    intro ns k b ht hk hns hb hkb
    have hi : i<b:=by simp [IR.maxName] at hb; omega
    have htb : t.maxName<b:=by simp [IR.maxName] at hb; omega
    have hbelow : Below (i::ns) b:=hns.cons hi
    have hfull : Below (b::i::ns) (b+1):=(hbelow.mono (by omega)).cons (by omega)
    have hc:=ih (b::i::ns) (.var b (V t.form⇒.out)) (b+1) (noShadowFresh ht.2 htb)
      True.intro hfull (by simp [IR.maxName] at hb; omega) (by simp [IR.maxName])
    rw [namedCpsLamRun]
    cases e:(cps t (.var b (V t.form⇒.out))).run (b+1) with
    | mk v s =>
      rw [e] at hc
      obtain ⟨hs,hv,hn⟩:=hc
      exact ⟨by omega,by simp [IR.maxName]; omega,⟨hk,ht.1,hbelow.notMem,hn⟩⟩
  | app f x ihf ihx =>
    intro ns k b ht hk hns hb hkb
    have hf : f.maxName<b:=by simp [IR.maxName] at hb; omega
    have hx : x.maxName<b:=by simp [IR.maxName] at hb; omega
    have hbelow : Below (b::ns) (b+1):=(hns.mono (by omega)).cons (by omega)
    let h' := IR.lam (b+1) (V x.form) (.var b (V f.form)@@.var (b+1) (V x.form)@@k)
    have h'n : h'.noShadow (b::ns) :=
      ⟨hbelow.notMem,⟨⟨True.intro,True.intro⟩,noShadowFresh (noShadowFresh hk hkb) (by omega)⟩⟩
    have h'b : h'.maxName<b+2:=by simp [h',IR.maxName]; omega
    have ix := ihx (b::ns) h' (b+2) (noShadowFresh ht.2 hx) h'n (hbelow.mono (by omega)) (by omega) h'b
    rw [namedCpsAppRun]
    change (let (v,s):=(cps x h').run (b+2); let (w,r):=(cps f (.lam b (V f.form) v)).run s;
      b≤r ∧ w.maxName<r ∧ w.noShadow ns)
    cases e:(cps x h').run (b+2) with
    | mk v s =>
      rw [e] at ix
      obtain ⟨hs,hv,hn⟩:=ix
      have hnew : (IR.lam b (V f.form) v).noShadow ns := ⟨hns.notMem,hn⟩
      have hnewB : (IR.lam b (V f.form) v).maxName<s := by simp [IR.maxName]; omega
      have jf:=ihf ns _ s ht.1 hnew (hns.mono (by omega)) (by omega) hnewB
      cases e':(cps f (.lam b (V f.form) v)).run s with
      | mk w r =>
        rw [e'] at jf
        obtain ⟨hr,hw,hwn⟩:=jf
        change b≤((cps f (.lam b (V f.form) v)).run s).2 ∧
          ((cps f (.lam b (V f.form) v)).run s).1.maxName<((cps f (.lam b (V f.form) v)).run s).2 ∧
          ((cps f (.lam b (V f.form) v)).run s).1.noShadow ns
        rw [e']
        exact ⟨by omega,hw,hwn⟩
  | gen storage t ih =>
    
    intro ns k b ht hk hns hb hkb
    have hc:=ih (b::ns) (.var b (V t.form⇒.out)) (b+1) (noShadowFresh ht (by simpa [IR.maxName] using hb))
      True.intro ((hns.mono (by omega)).cons (by omega)) (by simp [IR.maxName] at hb; omega) (by simp [IR.maxName])
    rw [namedCpsGenRun]
    cases e:(cps t (.var b (V t.form⇒.out))).run (b+1) with
    | mk v s =>
      rw [e] at hc
      obtain ⟨hs,hv,hn⟩:=hc
      exact ⟨by omega,by simp [IR.maxName]; omega,⟨hk,hns.notMem,hn⟩⟩
  | spec t a ih =>
    intro ns k b ht hk hns hb hkb
    by_cases ev:∃ i f,t=.var i f
    · obtain ⟨i,f,rfl⟩:=ev
      exact ⟨Nat.le_refl _,by simp [IR.maxName] at *; omega,⟨True.intro,hk⟩⟩
    · let h:=IR.lam b (V t.form) (.spec (.var b (V t.form)) (V a)@@k)
      have hn : h.noShadow ns:=⟨hns.notMem,True.intro,noShadowFresh hk hkb⟩
      have hb' : h.maxName<b+1:=by simp [h,IR.maxName]; omega
      have ht' := ih ns h (b+1) ht hn (hns.mono (by omega)) (by exact Nat.lt_succ_of_lt hb) hb'
      rw [namedCpsSpecRun _ _ _ _ (by intro i f he; exact ev ⟨i,f,he⟩)]
      change (let (v,s):=(cps t h).run (b+1); b≤s ∧ v.maxName<s ∧ v.noShadow ns)
      cases e:(cps t h).run (b+1) with
      | mk v s =>
        rw [e] at ht'
        exact ⟨by have := ht'.1; omega,ht'.2⟩
  | draw =>
    intro ns k b ht hk hns hb hkb
    rw [namedCpsDrawRun,convertRun]
    exact ⟨by omega,by have cv:=convertRawBound b (b+1) (by omega); simp [IR.maxName]; omega,
      hns.notMem,noShadowFresh hk hkb,convertRawShadow _ _ _ ((hns.mono (by omega)).cons (by omega))⟩
  | num | recur | prim | port | endMark =>
    intro ns k b ht hk hns hb hkb
    exact ⟨Nat.le_refl _,hb,ht⟩

theorem cpsSeedShadow {t : IR} (h : t.noShadow []) (b : Nat) (hb : t.maxName<b) :
    (((cpsSeed t).run b).1).noShadow [] := by
  let k:=IR.lam b (V t.form) .endMark
  have hc:=cpsShadow t [] k (b+1) h (by simp [k,IR.noShadow])
    (by simp [Below]) (by omega) (by simp [k,IR.maxName])
  change ((cps t k).run (b+1)).1.noShadow []
  cases e:(cps t k).run (b+1) with
  | mk v s=>rw [e] at hc; exact hc.2.2

#print axioms cpsShadow
#print axioms cpsSeedShadow
end ParameterFreeReaders.PhysicalPlacement
