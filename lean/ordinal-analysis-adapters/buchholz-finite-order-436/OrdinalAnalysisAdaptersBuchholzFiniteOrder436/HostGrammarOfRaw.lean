import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawGlobal
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RawCodeCongruence
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.PRA Aperture.Bridge
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open scoped Classical

structure RawArgumentLinear (K : Codes) : Prop where
  trans : ∀ a b c,valid K a  →  valid K b  →  valid K c  →  arg K a b  →  arg K b c  →  arg K a c
  irrefl : ∀ a,valid K a  →  ¬arg K a a
  total : ∀ a b,valid K a  →  valid K b  →  arg K a b∨a=b∨arg K b a

def Primary (K : Codes) (a b : Nat) := arg K a b ∧ ∀ s,support K s a  →  before K s b
def Secondary (K : Codes) (a b : Nat) := ∃ s,support K s b∧(a=s∨before K a s)
def BHClause (K : Codes) (a b : Nat) := Primary K a b∨Secondary K a b

theorem beforeLiveAt (K : Codes) (n a b : Nat) (la : liveAt K n a) (lb : liveAt K n b) :
    before K a b  ↔  lessAt K n a b := by
  rw [beforeAt K a b n (liveBound K n a la) (liveBound K n b lb)]
  unfold paddedAt
  simp [la,lb]

theorem rowAgreesGlobal {K : Codes} (n t u : Nat)
    (ht : ∀ a,support K a t  →  a < n) (hu : ∀ b,support K b u  →  b < n) :
    RawAgrees K basePR (liftBase (finalPR K.rule)) (row K n) 0 id t u := by
  intro a b ha hb
  change at3 basePR (row K n) a b=1  ↔  at3 (liftBase (finalPR K.rule)) 0 a b=1
  rw [baseAt,liftBaseHostExact,beforeAt K a b n (ht a ha) (hu b hb)]

theorem validAtGlobal {K : Codes} (C : CodeCongruence K)
    (n t : Nat) (ht : ∀ a,support K a t  →  a < n) :
    valid K t  ↔  at2 (K.valid basePR) (row K n) t=1 :=
  C.valid basePR (liftBase (finalPR K.rule)) (row K n) 0 t
    (baseRowLinear K n) (baseGlobalLinear K 0) (rowAgreesGlobal n t t ht ht)

theorem argAtGlobal {K : Codes} (C : CodeCongruence K)
    (n t u : Nat) (ht : ∀ a,support K a t  →  a < n) (hu : ∀ b,support K b u  →  b < n) :
    arg K t u  ↔  at3 (K.before basePR) (row K n) t u=1 :=
  C.before basePR (liftBase (finalPR K.rule)) (row K n) 0 t u
    (baseRowLinear K n) (baseGlobalLinear K 0) (rowAgreesGlobal n t u ht hu)

theorem rawFormation {K : Codes} (C : CodeCongruence K) (bound : ∀ a t,support K a t  →  a < t) (t : Nat) :
    admitted K t  ↔  valid K t∧∀ a,support K a t  →  admitted K a := by
  rw [admittedBirth,liveStepNewExact,←validAtGlobal C t t (fun a ha=>bound a t ha)]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha
    exact (admittedAt K a t (bound a t ha)).mpr (h a (bound a t ha) ha)
  · intro h a ha sup
    exact (admittedAt K a t ha).mp (h a sup)

theorem admittedValid {K : Codes} (C : CodeCongruence K) (bound : ∀ a t,support K a t  →  a < t) {t : Nat} (ht : admitted K t) :
    valid K t := ((rawFormation C bound t).mp ht).1

theorem secondaryImplies {K : Codes} (bound : ∀ a t,support K a t  →  a < t) {a b : Nat}
    (hb : admitted K b) (h : Secondary K a b) : before K a b := by
  obtain ⟨s,hs,e|h⟩:=h
  · exact e.symm ▸ supportBeforeGlobal bound hb hs
  · exact beforeGlobalTrans K a s b h (supportBeforeGlobal bound hb hs)

theorem newCutGlobal {K : Codes} (C : CodeCongruence K) (bound : ∀ a t,support K a t  →  a < t)
    (n b : Nat) (hb : b < n) (hn : admitted K n) (lb : admitted K b) :
    before K n b  ↔  ∃ c,c < n∧admitted K c∧(c=b∨before K c b)∧Primary K n c := by
  have lnew:=(admittedBirth K n).mp hn
  have lbo:=(admittedAt K b n hb).mp lb
  rw [beforeLiveAt K (n+1) n b lnew ((liveStepOld K n b hb).mpr lbo),
      lessNewLeft K n b hb lbo lnew,cutAtExact]
  constructor
  · rintro ⟨c,hc,upper,le⟩
    obtain ⟨lc,ac,sc⟩:=(upperAtExact K n c).mp upper
    refine ⟨c,hc,(admittedAt K c n hc).mpr lc,?_,?_⟩
    · exact le.elim (fun e=>.inl e) (fun h=>.inr ((beforeLiveAt K n c b lc lbo).mpr h))
    · refine ⟨(argAtGlobal C n n c (fun s hs=>bound s n hs) (fun s hs=>Nat.lt_trans (bound s c hs) hc)).mpr ac,?_⟩
      intro s hs
      have ls := (liveStepNewExact K n).mp lnew |>.2 s (bound s n hs) hs
      exact (beforeLiveAt K n s c ls lc).mpr (sc s (bound s n hs) hs)
  · rintro ⟨c,hc,lc,le,ac,sc⟩
    have lco:=(admittedAt K c n hc).mp lc
    refine ⟨c,hc,(upperAtExact K n c).mpr ⟨lco,?_,?_⟩,?_⟩
    · exact (argAtGlobal C n n c (fun s hs=>bound s n hs) (fun s hs=>Nat.lt_trans (bound s c hs) hc)).mp ac
    · intro s hs sup
      have ls := (liveStepNewExact K n).mp lnew |>.2 s hs sup
      exact (beforeLiveAt K n s c ls lco).mp (sc s sup)
    · exact le.elim (fun e=>.inl e) (fun h=>.inr ((beforeLiveAt K n c b lco lbo).mp h))

theorem newPrimary {K : Codes} (C : CodeCongruence K) (bound : ∀ a t,support K a t  →  a < t)
    {n b : Nat} (hb : b < n) (hn : admitted K n) (lb : admitted K b)
    (h : Primary K n b) : before K n b :=
  (newCutGlobal C bound n b hb hn lb).mpr ⟨b,hb,lb,.inl rfl,h⟩

theorem compareNewOld {K : Codes} (C : CodeCongruence K) (R : RawArgumentLinear K)
    (bound : ∀ a t,support K a t  →  a < t) (n b : Nat) (hb : b < n) (hn : admitted K n) (lb : admitted K b)
    (old : ∀ a b,a < n  →  b < n  →  admitted K a  →  admitted K b  →  (before K a b ↔ BHClause K a b)) :
    before K n b ↔ BHClause K n b := by
  constructor
  · intro h
    obtain ⟨c,hc,lc,le,pc⟩:=(newCutGlobal C bound n b hb hn lb).mp h
    rcases le with e|lt
    · exact .inl (e ▸ pc)
    · rcases (old c b hc hb lc lb).mp lt with p|⟨s,hs,le⟩
      · exact .inl ⟨R.trans n c b (admittedValid C bound hn) (admittedValid C bound lc) (admittedValid C bound lb) pc.1 p.1,
          fun s hs=>beforeGlobalTrans K s c b (pc.2 s hs) lt⟩
      · have nc:=newPrimary C bound hc hn lc pc
        refine .inr ⟨s,hs,.inr ?_⟩
        exact le.elim (fun e=>e ▸ nc) (fun cS=>beforeGlobalTrans K n c s nc cS)
  · intro h
    exact h.elim (newPrimary C bound hb hn lb) (secondaryImplies bound lb)

theorem compareOldNew {K : Codes} (C : CodeCongruence K) (R : RawArgumentLinear K)
    (bound : ∀ a t,support K a t  →  a < t) (n b : Nat) (hb : b < n) (hn : admitted K n) (lb : admitted K b)
    (newOld : before K n b ↔ BHClause K n b) :
    before K b n ↔ BHClause K b n := by
  have vn:=admittedValid C bound hn
  have vb:=admittedValid C bound lb
  constructor
  · intro bn
    by_cases sec:Secondary K b n
    · exact .inr sec
    · have snb : ∀ s,support K s n  →  before K s b := by
        intro s hs
        rcases beforeGlobalTotal K s b with lt|eq|lt
        · exact lt
        · exact False.elim (sec ⟨s,hs,.inl eq.symm⟩)
        · exact False.elim (sec ⟨s,hs,.inr lt⟩)
      have notArg : ¬arg K n b := fun ar=>beforeGlobalIrrefl K b
        (beforeGlobalTrans K b n b bn (newPrimary C bound hb hn lb ⟨ar,snb⟩))
      have argB : arg K b n := by
        rcases R.total b n vb vn with h|e|h
        · exact h
        · exact False.elim ((Nat.ne_of_lt hb) e)
        · exact False.elim (notArg h)
      exact .inl ⟨argB,fun s hs=>beforeGlobalTrans K s b n (supportBeforeGlobal bound lb hs) bn⟩
  · intro h
    rcases h with p|s
    · rcases beforeGlobalTotal K b n with lt|e|lt
      · exact lt
      · exact False.elim ((Nat.ne_of_lt hb) e)
      · rcases newOld.mp lt with q|⟨s,hs,le⟩
        · exact False.elim (R.irrefl b vb (R.trans b n b vb vn vb p.1 q.1))
        · have sn:=p.2 s hs
          rcases le with e|lt'
          · subst s;exact False.elim (beforeGlobalIrrefl K n sn)
          · exact False.elim (beforeGlobalIrrefl K n (beforeGlobalTrans K n s n lt' sn))
    · exact secondaryImplies bound hn s

theorem compareBelow {K : Codes} (C : CodeCongruence K) (R : RawArgumentLinear K)
    (bound : ∀ a t,support K a t  →  a < t) (n : Nat) :
    ∀ a b,a < n  →  b < n  →  admitted K a  →  admitted K b  →  (before K a b ↔ BHClause K a b) := by
  induction n with
  | zero => intro a b ha;omega
  | succ n ih =>
    intro a b ha hb la lb
    by_cases ea:a=n
    · subst a
      by_cases eb:b=n
      · subst b
        constructor
        · intro h;exact False.elim (beforeGlobalIrrefl K n h)
        · intro h
          rcases h with p|s
          · exact False.elim (R.irrefl n (admittedValid C bound la) p.1)
          · exact secondaryImplies bound la s
      · have b0:b < n:=by omega
        exact compareNewOld C R bound n b b0 la lb ih
    · have a0:a < n:=by omega
      by_cases eb:b=n
      · subst b
        exact compareOldNew C R bound n a a0 lb la (compareNewOld C R bound n a a0 lb la ih)
      · exact ih a b a0 (by omega) la lb

theorem grammarOfRaw {K : Codes} (C : CodeCongruence K) (R : RawArgumentLinear K)
    (bound : ∀ a t,support K a t  →  a < t) : Grammar K where
  supportBound:=bound
  formation:=rawFormation C bound
  comparison:=fun a b ha hb=>compareBelow C R bound (max a b+1) a b (by omega) (by omega) ha hb
  trans:=beforeGlobalTrans K
  irrefl:=beforeGlobalIrrefl K
  total:=beforeGlobalTotal K
  invalidFirst:=by
    intro a b ha hb
    let n:=max a b+1
    have aa:a < n:=by dsimp [n];omega
    have bb:b < n:=by dsimp [n];omega
    apply (beforeAt K a b n aa bb).mpr
    exact .inr ⟨fun l=>ha ((admittedAt K a n aa).mpr l),.inl ((admittedAt K b n bb).mp hb)⟩
  invalidNumeric:=by
    intro a b ha hb
    let n:=max a b+1
    have aa:a < n:=by dsimp [n];omega
    have bb:b < n:=by dsimp [n];omega
    have na:¬liveAt K n a:=fun l=>ha ((admittedAt K a n aa).mpr l)
    have nb:¬liveAt K n b:=fun l=>hb ((admittedAt K b n bb).mpr l)
    rw [beforeAt K a b n aa bb]
    simp [paddedAt,na,nb]

#print axioms grammarOfRaw
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

