import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawFinal
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawChecks
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostCutWitness
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.PRA
open FiniteOrderAnalysis.HenkinCollapseNumericRules

/-- Actual row membership and comparison transported to a reference grammar. -/
structure RowParity (K L : Codes) (f : Nat→Nat) (n : Nat) : Prop where
  live : ∀ a,a < n→(liveAt K n a↔admitted L (f a))
  less : ∀ a b,a < n→b < n→liveAt K n a→liveAt K n b→
    (lessAt K n a b↔before L (f a) (f b))

def OldImage (K : Codes) (f : Nat→Nat) (n c : Nat) := ∃ a,a < n ∧ liveAt K n a ∧ f a=c

/-- Local, finite-code recoding hypotheses for proving the literal insertion
course agrees with a reference grammar. All hypotheses at n use only the
previous row invariant; no assertion of the new comparator is assumed. -/
structure Window (K L : Codes) (G : Grammar L) (N : Nat) where
  map : Nat→Nat
  admitStep : ∀ n,n < N→RowParity K L map n→(liveAt K (n+1) n↔admitted L (map n))
  fresh : ∀ n,n < N→RowParity K L map n→liveAt K (n+1) n→¬OldImage K map n (map n)
  oldInjective : ∀ n,n < N→RowParity K L map n→∀ a b,a < n→b < n→liveAt K n a→liveAt K n b→map a=map b→a=b
  oldClosed : ∀ n,n < N→RowParity K L map n→∀ a b,OldImage K map n b→support L a b→OldImage K map n a
  newSupport : ∀ n,n < N→RowParity K L map n→liveAt K (n+1) n→∀ s,
    support L s (map n)↔∃ a,a < n ∧ at2 K.support a n=1 ∧ liveAt K n a ∧ map a=s
  newArg : ∀ n b,n < N→b < n→RowParity K L map n→liveAt K (n+1) n→liveAt K n b→
    (at3 (K.before basePR) (row K n) n b=1↔arg L (map n) (map b))

namespace Window
variable {K L : Codes} {G : Grammar L} {N : Nat} (W : Window K L G N)

theorem oldAdmitted {n : Nat} (h : RowParity K L W.map n) :
    ∀ c,OldImage K W.map n c→admitted L c := by
  rintro c ⟨a,ha,la,rfl⟩
  exact (h.live a ha).mp la

theorem cutParity {n b : Nat} (hn : n<N) (hb : b<n)
    (P : RowParity K L W.map n) (ln : liveAt K (n+1) n) (lb : liveAt K n b) :
    cutAt K n b ↔ before L (W.map n) (W.map b) := by
  have fresh := W.fresh n hn P ln
  have newAdmitted := (W.admitStep n hn P).mp ln
  have oldB : OldImage K W.map n (W.map b) := ⟨b,hb,lb,rfl⟩
  rw [oldCutExact G (OldImage K W.map n) (W.map n) (W.map b) fresh (W.oldAdmitted P)
    (W.oldClosed n hn P) newAdmitted oldB,cutAtExact]
  constructor
  · rintro ⟨c,hc,up,cb⟩
    rcases (upperAtExact K n c).mp up with ⟨lc,argC,sc⟩
    refine ⟨W.map c,⟨c,hc,lc,rfl⟩,?_,(W.newArg n c hn hc P ln lc).mp argC,?_⟩
    · rcases cb with e|lt
      · exact .inl (congrArg W.map e)
      · exact .inr ((P.less c b hc hb lc lb).mp lt)
    · intro s hs
      obtain ⟨a,ha,sa,la,rfl⟩:=(W.newSupport n hn P ln s).mp hs
      exact (P.less a c ha hc la lc).mp (sc a ha sa)
  · rintro ⟨c,⟨a,ha,la,rfl⟩,ab,argA,sc⟩
    refine ⟨a,ha,(upperAtExact K n a).mpr ⟨la,(W.newArg n a hn ha P ln la).mpr argA,?_⟩,?_⟩
    · intro s hs ss
      have ls := (liveStepNewExact K n).mp ln
      have l := ls.2 s hs ss
      have se : support L (W.map s) (W.map n) := (W.newSupport n hn P ln (W.map s)).mpr ⟨s,hs,ss,l,rfl⟩
      exact (P.less s a hs ha l la).mpr (sc _ se)
    · rcases ab with e|lt
      · exact .inl (W.oldInjective n hn P a b ha hb la lb e)
      · exact .inr ((P.less a b ha hb la lb).mpr lt)

theorem lessAtIrrefl (K : Codes) (n a : Nat) : ¬lessAt K n a a := by
  unfold lessAt
  rw [HenkinCollapseNumericRules.Model.beforeEval,ite_eq_left rfl]
  decide

theorem rowParity (n : Nat) (hn : n≤N) : RowParity K L W.map n := by
  induction n with
  | zero =>
    exact ⟨fun a h=>False.elim (by omega),fun a b ha _ _ _=>False.elim (by omega)⟩
  | succ n ih =>
    have hn' : n<N := by omega
    let P := ih (by omega)
    refine ⟨?_,?_⟩
    · intro a ha
      by_cases e:a=n
      · subst a;exact W.admitStep n hn' P
      · have h:a < n := by omega
        exact (liveStepOld K n a h).trans (P.live a h)
    · intro a b ha hb la lb
      by_cases ea:a=n
      · subst a
        by_cases eb:b=n
        · subst b
          exact ⟨fun h=>False.elim (lessAtIrrefl K (n+1) n h),
            fun h=>False.elim (G.irrefl _ h)⟩
        · have h:b < n:=by omega
          have l:=(liveStepOld K n b h).mp lb
          exact (lessNewLeft K n b h l la).trans (W.cutParity hn' h P la l)
      · have h:a < n:=by omega
        have l:=(liveStepOld K n a h).mp la
        by_cases eb:b=n
        · subst b
          have fresh:=W.fresh n hn' P lb
          have e:W.map n≠W.map a:=fun e=>fresh ⟨a,h,l,e.symm⟩
          rw [lessNewRight K n a h l lb, W.cutParity hn' h P lb l]
          constructor
          · intro no
            rcases G.total (W.map a) (W.map n) with lt|eq|gt
            · exact lt
            · exact False.elim (e eq.symm)
            · exact False.elim (no gt)
          · intro lt gt
            exact G.irrefl _ (G.trans _ _ _ lt gt)
        · have j:b < n:=by omega
          have l':=(liveStepOld K n b j).mp lb
          exact (lessStepOld K n a b h j l l').trans (P.less a b h j l l')

#print axioms rowParity
end Window
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

