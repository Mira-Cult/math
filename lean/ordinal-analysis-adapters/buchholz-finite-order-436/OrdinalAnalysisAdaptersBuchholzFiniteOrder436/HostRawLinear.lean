import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawWindow
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

structure RowLinear (K : Codes) (n : Nat) : Prop where
  trans : ∀ a b c,liveAt K n a → liveAt K n b → liveAt K n c →
    lessAt K n a b → lessAt K n b c → lessAt K n a c
  total : ∀ a b,liveAt K n a → liveAt K n b → lessAt K n a b∨a=b∨lessAt K n b a

theorem cutUpward {K : Codes} {n a b : Nat} (P : RowLinear K n)
    (la : liveAt K n a) (lb : liveAt K n b) (lt : lessAt K n a b) (ca : cutAt K n a) :
    cutAt K n b := by
  obtain ⟨c,hc,up,ca'⟩:=(cutAtExact K n a).mp ca
  have lc:=(upperAtExact K n c).mp up |>.1
  refine (cutAtExact K n b).mpr ⟨c,hc,up,.inr ?_⟩
  rcases ca' with e|lt'
  · exact e.symm ▸ lt
  · exact P.trans c a b lc la lb lt' lt

theorem rowLinear (K : Codes) (n : Nat) : RowLinear K n := by
  induction n with
  | zero =>
    exact ⟨fun a _ _ h _ _ _ _=>False.elim (Nat.not_lt_zero a (liveBound K 0 a h)),
      fun a _ h _=>False.elim (Nat.not_lt_zero a (liveBound K 0 a h))⟩
  | succ n P =>
    constructor
    · intro a b c la lb lc ab bc
      have ha:=liveBound K (n+1) a la
      have hb:=liveBound K (n+1) b lb
      have hc:=liveBound K (n+1) c lc
      by_cases ea:a=n
      · subst a
        by_cases eb:b=n
        · subst b;exact False.elim (Window.lessAtIrrefl K (n+1) n ab)
        · have b0:b < n:=by omega
          have lbo:=(liveStepOld K n b b0).mp lb
          have cb:=(lessNewLeft K n b b0 lbo la).mp ab
          by_cases ec:c=n
          · subst c
            exact False.elim (((lessNewRight K n b b0 lbo lc).mp bc) cb)
          · have c0:c < n:=by omega
            have lco:=(liveStepOld K n c c0).mp lc
            have bco:=(lessStepOld K n b c b0 c0 lbo lco).mp bc
            exact (lessNewLeft K n c c0 lco la).mpr (cutUpward P lbo lco bco cb)
      · have a0:a < n:=by omega
        have lao:=(liveStepOld K n a a0).mp la
        by_cases eb:b=n
        · subst b
          have noA := (lessNewRight K n a a0 lao lb).mp ab
          by_cases ec:c=n
          · subst c;exact False.elim (Window.lessAtIrrefl K (n+1) n bc)
          · have c0:c < n:=by omega
            have lco:=(liveStepOld K n c c0).mp lc
            have cc := (lessNewLeft K n c c0 lco lb).mp bc
            have ac : lessAt K n a c := by
              rcases P.total a c lao lco with h|e|h
              · exact h
              · exact False.elim (noA (e.symm ▸ cc))
              · exact False.elim (noA (cutUpward P lco lao h cc))
            exact (lessStepOld K n a c a0 c0 lao lco).mpr ac
        · have b0:b < n:=by omega
          have lbo:=(liveStepOld K n b b0).mp lb
          have abo:=(lessStepOld K n a b a0 b0 lao lbo).mp ab
          by_cases ec:c=n
          · subst c
            have noB := (lessNewRight K n b b0 lbo lc).mp bc
            exact (lessNewRight K n a a0 lao lc).mpr (fun h=>noB (cutUpward P lao lbo abo h))
          · have c0:c < n:=by omega
            have lco:=(liveStepOld K n c c0).mp lc
            have bco:=(lessStepOld K n b c b0 c0 lbo lco).mp bc
            exact (lessStepOld K n a c a0 c0 lao lco).mpr (P.trans a b c lao lbo lco abo bco)
    · intro a b la lb
      have ha:=liveBound K (n+1) a la
      have hb:=liveBound K (n+1) b lb
      by_cases ea:a=n
      · subst a
        by_cases eb:b=n
        · subst b;exact .inr (.inl rfl)
        · have b0:b < n:=by omega
          have lbo:=(liveStepOld K n b b0).mp lb
          by_cases h:cutAt K n b
          · exact .inl ((lessNewLeft K n b b0 lbo la).mpr h)
          · exact .inr (.inr ((lessNewRight K n b b0 lbo la).mpr h))
      · have a0:a < n:=by omega
        have lao:=(liveStepOld K n a a0).mp la
        by_cases eb:b=n
        · subst b
          by_cases h:cutAt K n a
          · exact .inr (.inr ((lessNewLeft K n a a0 lao lb).mpr h))
          · exact .inl ((lessNewRight K n a a0 lao lb).mpr h)
        · have b0:b < n:=by omega
          have lbo:=(liveStepOld K n b b0).mp lb
          rcases P.total a b lao lbo with h|e|h
          · exact .inl ((lessStepOld K n a b a0 b0 lao lbo).mpr h)
          · exact .inr (.inl e)
          · exact .inr (.inr ((lessStepOld K n b a b0 a0 lbo lao).mpr h))

theorem RowParity.oldInj {K L : Codes} (G : Grammar L) {f : Nat→Nat} {n : Nat} (P : RowParity K L f n)
    {a b : Nat} (la : liveAt K n a) (lb : liveAt K n b) (e : f a=f b) : a=b := by
  have aa:=liveBound K n a la
  have bb:=liveBound K n b lb
  rcases (rowLinear K n).total a b la lb with h|eq|h
  · exact False.elim (G.irrefl _ (e ▸ (P.less a b aa bb la lb).mp h))
  · exact eq
  · exact False.elim (G.irrefl _ (e ▸ (P.less b a bb aa lb la).mp h))

#print axioms rowLinear
#print axioms RowParity.oldInj
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

