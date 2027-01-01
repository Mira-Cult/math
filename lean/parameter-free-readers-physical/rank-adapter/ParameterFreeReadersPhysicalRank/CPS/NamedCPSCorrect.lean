import ParameterFreeReadersPhysicalRank.CPS.NamedCPSDraw
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Pure Aperture.Pure.LazyCPS
open ParameterFreeReaders.VeblenWitness.DirectIR (pureErase)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app
local infixl:65 " ⊙ " => T.app

theorem erasedVarShape {ns : List Nat} {t : IR} {j : Nat}
    (h : eraseCBV ns t=some (.var j)) : ∃ i a, t=.var i a := by
  cases t with
  | var i a => exact ⟨i,a,rfl⟩
  | lam i a t =>
    cases e:eraseCBV (i::ns) t <;> simp [eraseCBV,e] at h
  | app f x =>
    cases e:eraseCBV ns f <;> cases e':eraseCBV ns x <;> simp [eraseCBV,e,e'] at h
  | gen s t | spec t s =>
    cases e:eraseCBV ns t <;> simp [eraseCBV,e] at h
  | draw | num | recur | prim | port | endMark => simp [eraseCBV] at h

/-- Exact de Bruijn erasure of the existing named StateM CPS compiler,
not a replacement compiler. The fresh state need only exceed original
source names and current target-context names. -/
theorem cpsNamedCorrect (t : IR) :
    ∀ ns ms ρ u k K b, eraseCBV ns t=some u → pureErase ms k=some K →
      CPSNameRel ns ms ρ → Below ms b → t.maxName<b →
      let (v,s):=(cps t k).run b
      b≤s ∧ pureErase ms v=some (LazyCPS.code u ρ K) := by
  induction t with
  | var i a =>
    intro ns ms ρ u k K b he hk rel hb ht
    cases e:findName i ns with
    | none=>simp [eraseCBV,e] at he
    | some j=>
      simp [eraseCBV,e] at he; subst u
      obtain ⟨l,hl,hr⟩:=rel _ _ e
      change b≤b ∧ pureErase ms (k@@.var i (V a))=_
      simp [pureErase,hk,hl,hr,LazyCPS.code]
  | lam i a t ih =>
    intro ns ms ρ u k K b he hk rel hb ht
    cases et:eraseCBV (i::ns) t with
    | none=>simp [eraseCBV,et] at he
    | some v=>
      simp [eraseCBV,et] at he; subst u
      have hi : i<b:=by simp [IR.maxName] at ht; omega
      have htb : t.maxName<b+1:=by simp [IR.maxName] at ht; omega
      have hms : Below (b::i::ms) (b+1) :=
        ((hb.cons hi).mono (by omega)).cons (by omega)
      have henv:=rel.bind hi hb
      have hvar : pureErase (b::i::ms) (.var b (V t.form⇒.out))=some (.var 0) := by simp [pureErase,findName]
      have hi' := ih _ _ _ _ _ _ _ et hvar henv hms htb
      rw [namedCpsLamRun]
      cases e:(cps t (.var b (V t.form⇒.out))).run (b+1) with
      | mk w s =>
        rw [e] at hi'
        obtain ⟨hs,hw⟩:=hi'
        exact ⟨by omega,by simp [pureErase,hk,hw,LazyCPS.code]⟩
  | app f x ihf ihx =>
    intro ns ms ρ u k K b he hk rel hb ht
    cases ef:eraseCBV ns f <;> cases ex:eraseCBV ns x <;> simp [eraseCBV,ef,ex] at he
    subst u
    rename_i f' x'
    have hf : f.maxName<b:=by simp [IR.maxName] at ht; omega
    have hx : x.maxName<b+2:=by simp [IR.maxName] at ht; omega
    have hm1 : Below (b::ms) (b+1) := (hb.mono (by omega)).cons (by omega)
    have hm2 := pureEraseShift hm1 (pureEraseShift hb hk)
    let h' := IR.lam (b+1) (V x.form) (.var b (V f.form)@@.var (b+1) (V x.form)@@k)
    have h'Er : pureErase (b::ms) h'=some (.lam (.var 1⊙.var 0⊙shift2 K)) := by
      simp [h',pureErase,findName,show b≠b+1 by omega,hm2,shift2]
    have ix:=ihx ns (b::ms) (shift∘ρ) x' h' _ (b+2) ex h'Er (rel.shift hb)
      (hm1.mono (by omega)) hx
    rw [namedCpsAppRun]
    change (let (v,s):=(cps x h').run (b+2); let (w,r):=(cps f (.lam b (V f.form) v)).run s;
      b≤r ∧ pureErase ms w=some (LazyCPS.code (.app f' x') ρ K))
    cases e:(cps x h').run (b+2) with
    | mk v s =>
      rw [e] at ix
      obtain ⟨hs,hv⟩:=ix
      have hEr : pureErase ms (.lam b (V f.form) v)=
          some (.lam (LazyCPS.code x' (shift∘ρ) (.lam (.var 1⊙.var 0⊙shift2 K)))) := by simp [pureErase,hv]
      have jf:=ihf ns ms ρ f' _ _ s ef hEr rel (hb.mono (by omega)) (by omega)
      cases e' : (cps f (.lam b (V f.form) v)).run s with
      | mk w r =>
        rw [e'] at jf
        obtain ⟨hr,hw⟩:=jf
        change b≤((cps f (.lam b (V f.form) v)).run s).2 ∧ pureErase ms ((cps f (.lam b (V f.form) v)).run s).1= _
        rw [e']
        exact ⟨by omega,by simpa [LazyCPS.code] using hw⟩
  | gen stored t ih =>
    intro ns ms ρ u k K b he hk rel hb ht
    cases et:eraseCBV ns t with
    | none=>simp [eraseCBV,et] at he
    | some v=>
      simp [eraseCBV,et] at he; subst u
      have htb : t.maxName<b+1:=by simp [IR.maxName] at ht; omega
      have hm1 : Below (b::ms) (b+1) := (hb.mono (by omega)).cons (by omega)
      have hvar : pureErase (b::ms) (.var b (V t.form⇒.out))=some (.var 0) := by simp [pureErase,findName]
      have it:=ih ns (b::ms) (shift∘ρ) v _ _ (b+1) et hvar (rel.shift hb) hm1 htb
      rw [namedCpsGenRun]
      cases e:(cps t (.var b (V t.form⇒.out))).run (b+1) with
      | mk w s =>
        rw [e] at it
        obtain ⟨hs,hw⟩:=it
        exact ⟨by omega,by simp [pureErase,hk,hw,LazyCPS.code]⟩
  | spec t a ih =>
    intro ns ms ρ u k K b he hk rel hb ht
    cases et:eraseCBV ns t with
    | none=>simp [eraseCBV,et] at he
    | some v=>
      simp [eraseCBV,et] at he; subst u
      by_cases ev : ∃ i f, t=.var i f
      · obtain ⟨i,f,rfl⟩:=ev
        cases ej:findName i ns with
        | none=>simp [eraseCBV,ej] at et
        | some j=>
          simp [eraseCBV,ej] at et; subst v
          obtain ⟨l,hl,hr⟩:=rel _ _ ej
          change b≤b ∧ pureErase ms (.spec (.var i (V f)) (V a)@@k)=_
          simp [pureErase,hk,hl,hr,LazyCPS.code]
      · have hnon : ∀ i f, t≠.var i f := by intro i f h; exact ev ⟨i,f,h⟩
        have ec : LazyCPS.code (.spec v) ρ K=LazyCPS.code v ρ (.lam (.var 0⊙shift K)) := by
          cases v with
          | var j => exact False.elim (ev (erasedVarShape et))
          | _=>rfl
        let h := IR.lam b (V t.form) (.spec (.var b (V t.form)) (V a)@@k)
        have hs : pureErase ms h=some (.lam (.var 0⊙shift K)) := by
          simp [h,pureErase,findName,pureEraseShift hb hk]
        have htb : t.maxName<b+1:=by simp [IR.maxName] at ht; omega
        have it:=ih ns ms ρ v h _ (b+1) et hs rel (hb.mono (by omega)) htb
        rw [namedCpsSpecRun _ _ _ _ hnon,ec]
        change (let (w,s):=(cps t h).run (b+1); b≤s ∧ pureErase ms w=some (LazyCPS.code v ρ (.lam (.var 0⊙shift K))))
        cases e:(cps t h).run (b+1) with
        | mk w s =>
          rw [e] at it
          obtain ⟨hs,hw⟩:=it
          exact ⟨by omega,hw⟩
  | draw =>
    intro ns ms ρ u k K b he hk rel hb ht
    simp [eraseCBV] at he; subst u
    have hm1 : Below (b::ms) (b+1) := (hb.mono (by omega)).cons (by omega)
    have hcv:=convertErase (b::ms) (b+1) b 0 hm1 (by simp [findName])
    rw [namedCpsDrawRun]
    exact ⟨by omega,by simp [pureErase,pureEraseShift hb hk,hcv,LazyCPS.code]⟩
  | num | recur | prim | port | endMark =>
    intro ns ms ρ u k K b he; simp [eraseCBV] at he

theorem cpsSeedErase {t : IR} {s : LazyCPS.S} (he : eraseCBV [] t=some s) (b : Nat)
    (hb : t.maxName<b) :
    pureErase [] ((cpsSeed t).run b).1=some (LazyCPS.code s T.var (.lam .z)) := by
  let k:=IR.lam b (V t.form) .endMark
  have hk : pureErase [] k=some (.lam .z) := rfl
  have h:=cpsNamedCorrect t [] [] T.var s k _ (b+1) he hk
    (by intro i j hj; simp [findName] at hj) (by simp [Below]) (by omega)
  change pureErase [] ((cps t k).run (b+1)).1=_
  cases e:(cps t k).run (b+1) with
  | mk v r => rw [e] at h; exact h.2

#print axioms cpsNamedCorrect
#print axioms cpsSeedErase
end ParameterFreeReaders.PhysicalPlacement
