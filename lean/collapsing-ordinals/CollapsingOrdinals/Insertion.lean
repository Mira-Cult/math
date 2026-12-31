set_option autoImplicit false
namespace CollapsingOrdinals.Insertion
universe u
variable {X : Type u}

/-- The finite insertion lemma for the ordinary BH comparison. Existing
members already obey their comparison law, all supports of the new
member are existing members, and the argument comparator is linear on
old plus new. No well-foundedness of the growing term order is used. -/
structure Frame (X : Type u) where
  old : X→Prop
  fresh : X
  freshNew : ¬old fresh
  before : X→X→Prop
  argBefore : X→X→Prop
  support : X→X→Prop
  trans : ∀ a b c,before a b → before b c → before a c
  irrefl : ∀ a,¬ before a a
  total : ∀ a b,old a→old b → before a b∨a=b∨before b a
  argTrans : ∀ a b c,argBefore a b → argBefore b c → argBefore a c
  argIrrefl : ∀ a,¬ argBefore a a
  argTotal : ∀ a b,(old a∨a=fresh)→(old b∨b=fresh) → argBefore a b∨a=b∨argBefore b a
  supportOld : ∀ a b,(old b∨b=fresh)→support a b→old a
  supportBefore : ∀ a b,old b→support a b → before a b
  oldLaw : ∀ a b,old a→old b→
    (before a b↔(argBefore a b∧∀ s,support s a → before s b)∨
      ∃ s,support s b∧(a=s∨before a s))

namespace Frame
variable (F : Frame X)
def live (a : X) := F.old a∨a=F.fresh
def Upper (a : X) := F.old a∧F.argBefore F.fresh a∧∀ s,F.support s F.fresh→F.before s a
def Cut (a : X) := ∃ b,F.Upper b∧(b=a∨F.before b a)
def newBefore (a b : X) :=
  (F.old a∧F.old b∧F.before a b)∨
  (a=F.fresh∧F.old b∧F.Cut b)∨
  (F.old a∧b=F.fresh∧¬F.Cut a)

theorem oldExact {a b : X} (ha : F.old a) (hb : F.old b) :
    F.newBefore a b↔F.before a b := by
  have na : a≠F.fresh := fun e=>F.freshNew (e ▸ ha)
  have nb : b≠F.fresh := fun e=>F.freshNew (e ▸ hb)
  simp [newBefore,ha,hb,na,nb]

theorem freshLeft {a : X} (ha : F.old a) : F.newBefore F.fresh a↔F.Cut a := by
  have na : a≠F.fresh := fun e=>F.freshNew (e ▸ ha)
  simp [newBefore,ha,F.freshNew,na]

theorem freshRight {a : X} (ha : F.old a) : F.newBefore a F.fresh↔¬F.Cut a := by
  have na : a≠F.fresh := fun e=>F.freshNew (e ▸ ha)
  simp [newBefore,ha,F.freshNew,na]

theorem cutUp {a b : X} (h : F.Cut a) (lt : F.before a b) : F.Cut b := by
  obtain ⟨c,hc,e|e⟩:=h
  · exact ⟨c,hc,.inr (e.symm ▸ lt)⟩
  · exact ⟨c,hc,.inr (F.trans _ _ _ e lt)⟩

theorem liveOf {a b : X} (h : F.newBefore a b) : F.live a∧F.live b := by
  rcases h with ⟨ha,hb,_⟩|⟨ha,hb,_⟩|⟨ha,hb,_⟩
  · exact ⟨.inl ha,.inl hb⟩
  · exact ⟨.inr ha,.inl hb⟩
  · exact ⟨.inl ha,.inr hb⟩
theorem newIrrefl (a : X) : ¬F.newBefore a a := by
  rintro (⟨_,_,h⟩|⟨e,h,_⟩|⟨h,e,_⟩)
  · exact F.irrefl _ h
  · exact F.freshNew (e ▸ h)
  · exact F.freshNew (e ▸ h)
theorem newTotal {a b : X} (ha : F.live a) (hb : F.live b) :
    F.newBefore a b∨a=b∨F.newBefore b a := by
  rcases ha with ha|rfl <;> rcases hb with hb|rfl
  · rcases F.total _ _ ha hb with h|h|h
    · exact .inl ((F.oldExact ha hb).mpr h)
    · exact .inr (.inl h)
    · exact .inr (.inr ((F.oldExact hb ha).mpr h))
  · by_cases h:F.Cut a
    · exact .inr (.inr ((F.freshLeft ha).mpr h))
    · exact .inl ((F.freshRight ha).mpr h)
  · by_cases h:F.Cut b
    · exact .inl ((F.freshLeft hb).mpr h)
    · exact .inr (.inr ((F.freshRight hb).mpr h))
  · exact .inr (.inl rfl)
theorem newTrans {a b c : X} (h : F.newBefore a b) (k : F.newBefore b c) :
    F.newBefore a c := by
  rcases h with ⟨ha,hb,h⟩|⟨ea,hb,h⟩|⟨ha,eb,h⟩
  · rcases k with ⟨_,hc,k⟩|⟨e,_,_⟩|⟨_,ec,k⟩
    · exact .inl ⟨ha,hc,F.trans _ _ _ h k⟩
    · exact (F.freshNew (e ▸ hb)).elim
    · exact .inr (.inr ⟨ha,ec,fun s=>k (F.cutUp s h)⟩)
  · rcases k with ⟨_,hc,k⟩|⟨e,_,_⟩|⟨_,ec,k⟩
    · exact .inr (.inl ⟨ea,hc,F.cutUp h k⟩)
    · exact (F.freshNew (e ▸ hb)).elim
    · exact (k h).elim
  · rcases k with ⟨hb,_,_⟩|⟨_,hc,k⟩|⟨hb,_,_⟩
    · exact (F.freshNew (eb ▸ hb)).elim
    · rcases F.total _ _ ha hc with g|g|g
      · exact .inl ⟨ha,hc,g⟩
      · exact (h (g.symm ▸ k)).elim
      · exact (h (F.cutUp k g)).elim
    · exact (F.freshNew (eb ▸ hb)).elim

theorem newSupportBefore {a b : X} (hb : F.live b) (hs : F.support a b) : F.newBefore a b := by
  have ha := F.supportOld _ _ hb hs
  rcases hb with hb|rfl
  · exact (F.oldExact ha hb).mpr (F.supportBefore _ _ hb hs)
  · apply (F.freshRight ha).mpr
    rintro ⟨c,hc,e|e⟩
    · exact F.irrefl _ (e ▸ hc.2.2 a hs)
    · exact F.irrefl a (F.trans _ _ _ (hc.2.2 a hs) e)

def Law (a b : X) :=
  (F.argBefore a b∧∀ s,F.support s a→F.newBefore s b)∨
  ∃ s,F.support s b∧(a=s∨F.newBefore a s)

theorem soundLaw {a b : X} (ha : F.live a) (hb : F.live b) :
    F.Law a b→F.newBefore a b := by
  intro h
  rcases h with ⟨arg,hs⟩|⟨s,hs,e|e⟩
  · rcases ha with ha|rfl <;> rcases hb with hb|rfl
    · apply (F.oldExact ha hb).mpr
      exact (F.oldLaw _ _ ha hb).mpr (.inl ⟨arg,fun s h=>(F.oldExact (F.supportOld _ _ (.inl ha) h) hb).mp (hs s h)⟩)
    · apply (F.freshRight ha).mpr
      rintro ⟨c,hc,e|e⟩
      · exact F.argIrrefl _ (F.argTrans _ _ _ arg (e ▸ hc.2.1))
      · have ac : F.argBefore a c := F.argTrans _ _ _ arg hc.2.1
        rcases (F.oldLaw _ _ hc.1 ha).mp e with ⟨ca,_⟩|⟨s,ss,se|sl⟩
        · exact F.argIrrefl _ (F.argTrans _ _ _ ac ca)
        · have so := F.supportOld _ _ (.inl ha) ss
          exact ((F.freshRight so).mp (hs s ss)) ⟨c,hc,.inl se⟩
        · have so := F.supportOld _ _ (.inl ha) ss
          exact ((F.freshRight so).mp (hs s ss)) ⟨c,hc,.inr sl⟩
    · exact (F.freshLeft hb).mpr ⟨b,⟨hb,arg,fun s h=>(F.oldExact (F.supportOld _ _ (.inr rfl) h) hb).mp (hs s h)⟩,.inl rfl⟩
    · exact (F.argIrrefl _ arg).elim
  · exact e.symm ▸ F.newSupportBefore hb hs
  · exact F.newTrans e (F.newSupportBefore hb hs)

theorem completeLaw {a b : X} (h : F.newBefore a b) : F.Law a b := by
  rcases h with ⟨ha,hb,h⟩|⟨ea,hb,h⟩|⟨ha,eb,h⟩
  · rcases (F.oldLaw _ _ ha hb).mp h with ⟨arg,hs⟩|⟨s,hs,eq|lt⟩
    · exact .inl ⟨arg,fun s ss=>(F.oldExact (F.supportOld _ _ (.inl ha) ss) hb).mpr (hs s ss)⟩
    · exact .inr ⟨s,hs,.inl eq⟩
    · exact .inr ⟨s,hs,.inr ((F.oldExact ha (F.supportOld _ _ (.inl hb) hs)).mpr lt)⟩
  · subst a
    obtain ⟨c,hc,e|e⟩:=h
    · subst c
      exact .inl ⟨hc.2.1,fun s hs=>(F.oldExact (F.supportOld _ _ (.inr rfl) hs) hb).mpr (hc.2.2 s hs)⟩
    · rcases (F.oldLaw _ _ hc.1 hb).mp e with ⟨arg,_⟩|⟨s,hs,eq|lt⟩
      · exact .inl ⟨F.argTrans _ _ _ hc.2.1 arg,fun s hs=>(F.oldExact (F.supportOld _ _ (.inr rfl) hs) hb).mpr
          (F.trans _ _ _ (hc.2.2 s hs) e)⟩
      · exact .inr ⟨s,hs,.inr ((F.freshLeft (F.supportOld _ _ (.inl hb) hs)).mpr ⟨c,hc,.inl eq⟩)⟩
      · exact .inr ⟨s,hs,.inr ((F.freshLeft (F.supportOld _ _ (.inl hb) hs)).mpr ⟨c,hc,.inr lt⟩)⟩
  · subst b
    by_cases all : ∀ s,F.support s F.fresh→F.before s a
    · have no : ¬F.argBefore F.fresh a := fun ar=>h ⟨a,⟨ha,ar,all⟩,.inl rfl⟩
      rcases F.argTotal a F.fresh (.inl ha) (.inr rfl) with ar|eq|ar
      · exact .inl ⟨ar,fun s hs=>F.newTrans ((F.oldExact (F.supportOld _ _ (.inl ha) hs) ha).mpr
          (F.supportBefore _ _ ha hs)) ((F.freshRight ha).mpr h)⟩
      · exact (F.freshNew (eq ▸ ha)).elim
      · exact (no ar).elim
    · obtain ⟨s,hs,no⟩ : ∃ s,F.support s F.fresh∧¬F.before s a := by
        apply Classical.byContradiction
        intro n
        apply all
        intro s hs
        exact Classical.byContradiction fun h=>n ⟨s,hs,h⟩
      have so := F.supportOld _ _ (.inr rfl) hs
      rcases F.total _ _ ha so with lt|eq|lt
      · exact .inr ⟨s,hs,.inr ((F.oldExact ha so).mpr lt)⟩
      · exact .inr ⟨s,hs,.inl eq⟩
      · exact (no lt).elim

theorem newLaw {a b : X} (ha : F.live a) (hb : F.live b) :
    F.newBefore a b↔F.Law a b := ⟨F.completeLaw,F.soundLaw ha hb⟩

#print axioms newLaw
#print axioms newTrans
end Frame
end CollapsingOrdinals.Insertion

