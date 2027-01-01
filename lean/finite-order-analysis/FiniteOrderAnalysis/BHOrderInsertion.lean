/-! One-step strict order extension for the two-clause BH comparator.

The induction is on numerical syntax codes in the source application;
abstracting just the local order argument avoids any external
well-foundedness assumption about a nonstandard model. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.BHOrderInsertion
variable {A : Type}

structure Context (A : Type) where
  old : A→Prop
  t : A
  fresh : ¬old t
  lt : A→A→Prop
  support : A→A→Prop
  trace : A→A→Prop
  supportOld : ∀ {x a},support x a→(old a∨a=t)→old x
  oldIrrefl : ∀ {a},old a→¬lt a a
  oldTrans : ∀ {a b c},old a→old b→old c→lt a b→lt b c→lt a c
  oldTri : ∀ {a b},old a→old b→lt a b∨a=b∨lt b a
  traceIrrefl : ¬trace t t
  traceTri : ∀ {a},old a→(trace t a∨trace a t)∧¬(trace t a∧trace a t)
  traceTrans : ∀ {a b},old a→old b→trace t a→trace a b→trace t b
  compare : ∀ {a b},(old a∨a=t)→(old b∨b=t)→
    (lt a b ↔ (trace a b∧∀ x,support x a→lt x b)∨∃ y,support y b∧¬lt y a)

namespace Context
variable (C : Context A)
def PairGood (u : A) : Prop := (C.lt C.t u∨C.lt u C.t)∧¬(C.lt C.t u∧C.lt u C.t)

theorem supportBefore {x a : A} (h : C.support x a) (ha : C.old a∨a=C.t) :
    C.lt x a := by
  have hx:=C.supportOld h ha
  exact (C.compare (Or.inl hx) ha).mpr (.inr ⟨x,h,C.oldIrrefl hx⟩)

theorem freshIrrefl : ¬C.lt C.t C.t := by
  intro h
  rcases (C.compare (Or.inr rfl) (Or.inr rfl)).mp h with h|⟨y,hy,he⟩
  · exact C.traceIrrefl h.1
  · exact he (C.supportBefore hy (Or.inr rfl))

theorem pairGood {u : A} (hu : C.old u) :
    C.PairGood u := by
  have oldU : C.old u∨u=C.t := Or.inl hu
  have newT : C.old C.t∨C.t=C.t:=Or.inr rfl
  have asym {a b : A} (ha : C.old a) (hb : C.old b) (hab : C.lt a b) : ¬ C.lt b a :=
    fun h=>C.oldIrrefl ha (C.oldTrans ha hb ha hab h)
  by_cases big : ∃ x,C.support x C.t∧¬C.lt x u
  · obtain ⟨x,hx,xu⟩:=big
    have ox:=C.supportOld hx newT
    have ut:= (C.compare oldU newT).mpr (.inr ⟨x,hx,xu⟩)
    have allY : ∀ y,C.support y u→C.lt y C.t := by
      intro y hy
      have oy:=C.supportOld hy oldU
      have yu:=C.supportBefore hy oldU
      rcases C.oldTri ox hu with xu'|eq|ux
      · exact False.elim (xu xu')
      · apply (C.compare (Or.inl oy) newT).mpr
        exact .inr ⟨x,hx,fun h=>asym oy ox (eq.symm ▸ yu) h⟩
      · apply (C.compare (Or.inl oy) newT).mpr
        exact .inr ⟨x,hx,asym oy ox (C.oldTrans oy hu ox yu ux)⟩
    refine ⟨.inr ut,?_⟩
    intro h
    rcases (C.compare newT oldU).mp h.1 with p|⟨y,hy,hn⟩
    · exact xu (p.2 x hx)
    · exact hn (allY y hy)
  · have allX : ∀ x,C.support x C.t→C.lt x u := by
      intro x hx
      apply Classical.byContradiction
      intro hn;exact big ⟨x,hx,hn⟩
    obtain ⟨tri,exclusive⟩:=C.traceTri hu
    rcases tri with tu|ut
    · have htu: C.lt C.t u := (C.compare newT oldU).mpr (.inl ⟨tu,allX⟩)
      refine ⟨.inl htu,?_⟩
      intro h
      rcases (C.compare oldU newT).mp h.2 with h|⟨x,hx,hn⟩
      · exact exclusive ⟨tu,h.1⟩
      · exact hn (allX x hx)
    · by_cases allY : ∀ y,C.support y u→C.lt y C.t
      · refine ⟨.inr ((C.compare oldU newT).mpr (.inl ⟨ut,allY⟩)),?_⟩
        intro h
        rcases (C.compare newT oldU).mp h.1 with h|⟨y,hy,hn⟩
        · exact exclusive ⟨h.1,ut⟩
        · exact hn (allY y hy)
      · have ex : ∃ y,C.support y u∧¬ C.lt y C.t := by
          apply Classical.byContradiction
          intro he
          exact allY (fun y hy=>Classical.byContradiction (fun hn=>he ⟨y,hy,hn⟩))
        obtain ⟨y,hy,hn⟩:=ex
        refine ⟨.inl ((C.compare newT oldU).mpr (.inr ⟨y,hy,hn⟩)),?_⟩
        intro h
        rcases (C.compare oldU newT).mp h.2 with h|⟨x,hx,hn'⟩
        · exact hn (h.2 y hy)
        · exact hn' (allX x hx)

def CutFailure (u v : A) : Prop :=
  C.old u∧C.old v∧C.lt C.t u∧C.lt u v∧¬C.lt C.t v

/-- Every failure can be replaced by a failure obtained by replacing one
coordinate by a proper support point. This is consumed with two internal
least-number selections, not external well-foundedness. -/
theorem reduceCutFailure {u v : A} (pairs : ∀ a,C.old a→C.PairGood a)
    (h : C.CutFailure u v) :
    (∃ x,C.support x u∧C.CutFailure x v)∨(∃ y,C.support y v∧C.CutFailure u y) := by
  obtain ⟨ou,ov,tu,uv,ntv⟩:=h
  have newT : C.old C.t∨C.t=C.t:=Or.inr rfl
  rcases (C.compare newT (Or.inl ou)).mp tu with first|⟨x,hx,hn⟩
  · rcases (C.compare (Or.inl ou) (Or.inl ov)).mp uv with second|⟨y,hy,hny⟩
    · have tr:=C.traceTrans ou ov first.1 second.1
      have all : ∀ z,C.support z C.t→C.lt z v := by
        intro z hz
        exact C.oldTrans (C.supportOld hz newT) ou ov (first.2 z hz) uv
      exact False.elim (ntv ((C.compare newT (Or.inl ov)).mpr (.inl ⟨tr,all⟩)))
    · have oy:=C.supportOld hy (Or.inl ov)
      have nyt : ¬ C.lt C.t y := by
        intro ty
        have yn := (pairs y oy).2 ⟨ty,by
          apply Classical.byContradiction
          intro hn
          exact ntv ((C.compare newT (Or.inl ov)).mpr (.inr ⟨y,hy,hn⟩))⟩
        exact yn.elim
      rcases C.oldTri oy ou with yu|eq|uy
      · exact False.elim (hny yu)
      · exact False.elim (nyt (eq.symm ▸ tu))
      · exact .inr ⟨y,hy,ou,oy,tu,uy,nyt⟩
  · have ox:=C.supportOld hx (Or.inl ou)
    have tx : C.lt C.t x := by
      rcases (pairs x ox).1 with h|h
      · exact h
      · exact False.elim (hn h)
    have xu:=C.supportBefore hx (Or.inl ou)
    exact .inl ⟨x,hx,ox,ov,tx,C.oldTrans ox ou ov xu uv,ntv⟩

def domain (a : A) := C.old a∨a=C.t

theorem domainIrrefl {a : A} (ha : C.domain a) : ¬C.lt a a := by
  rcases ha with old|rfl
  · exact C.oldIrrefl old
  · exact C.freshIrrefl

theorem domainTri {a b : A} (ha : C.domain a) (hb : C.domain b) :
    (C.lt a b∨a=b∨C.lt b a)∧¬(C.lt a b∧C.lt b a) := by
  rcases ha with oa|rfl <;> rcases hb with ob|rfl
  · exact ⟨C.oldTri oa ob,fun ⟨h,k⟩=>C.oldIrrefl oa (C.oldTrans oa ob oa h k)⟩
  · obtain ⟨h,k⟩:=C.pairGood oa
    exact ⟨h.elim (fun h=>Or.inr (Or.inr h)) Or.inl,fun ⟨h,k'⟩=>k ⟨k',h⟩⟩
  · obtain ⟨h,k⟩:=C.pairGood ob
    exact ⟨h.elim Or.inl (fun h=>Or.inr (Or.inr h)),k⟩
  · exact ⟨Or.inr (Or.inl rfl),fun h=>C.freshIrrefl h.1⟩

theorem domainTrans (noCut : ∀ u v,¬C.CutFailure u v)
    {a b c : A} (ha : C.domain a) (hb : C.domain b) (hc : C.domain c)
    (ab : C.lt a b) (bc : C.lt b c) : C.lt a c := by
  rcases ha with oa|rfl <;> rcases hb with ob|rfl <;> rcases hc with oc|rfl
  · exact C.oldTrans oa ob oc ab bc
  · rcases (C.pairGood oa).1 with ta|at'
    · exact False.elim (noCut a b ⟨oa,ob,ta,ab,fun tb=>(C.pairGood ob).2 ⟨tb,bc⟩⟩)
    · exact at'
  · rcases C.oldTri oa oc with ac|eq|ca
    · exact ac
    · exact False.elim ((C.pairGood oa).2 ⟨eq.symm ▸ bc,ab⟩)
    · exact False.elim (noCut c a ⟨oc,oa,bc,ca,fun ta=>(C.pairGood oa).2 ⟨ta,ab⟩⟩)
  · exact False.elim (C.freshIrrefl bc)
  · apply Classical.byContradiction
    intro h
    exact noCut b c ⟨ob,oc,ab,bc,h⟩
  · exact False.elim ((C.pairGood ob).2 ⟨ab,bc⟩)
  · exact False.elim (C.freshIrrefl ab)
  · exact False.elim (C.freshIrrefl ab)

#print axioms pairGood
#print axioms reduceCutFailure
#print axioms domainTrans
end Context
end FiniteOrderAnalysis.BHOrderInsertion
