import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalRetype
/-! Congruence of Dialectica matrices under shape-preserving replacement
of their component matrix predicates. Dependent tuple transports are
handled here once, rather than inside every syntax-substitution proof. -/
set_option autoImplicit false
namespace Ground.Elementary.Functional

abbrev Matrix (a : Shape) := Values a.witness→Values a.counter→Prop

def impMatrix {a b : Shape} (P : Matrix a) (Q : Matrix b) : Matrix (implShape a b) :=
  fun w c=>
    let fg:=Values.split (b.witness.map (arrows a.witness)) w
    let xy:=Values.split a.witness c
    P xy.1 (Values.call (a.witness++b.counter) a.counter fg.2 c) →
      Q (Values.call a.witness b.witness fg.1 xy.1) xy.2

def negMatrix {a : Shape} (P : Matrix a) : Matrix (negShape a) :=
  fun w c=>¬ P c (Values.call a.witness a.counter w c)

def forallMatrix {a : Shape} (A : Ty) (P : Denote A→Matrix a) : Matrix (forallShape A a) :=
  fun w c=>match c with | .cons t rest=>P t (Values.call [A] a.witness w (.cons t .nil)) rest

def Matrix.Equivalent {a b : Shape} (h : a=b) (P : Matrix a) (Q : Matrix b) : Prop :=
  ∀ w c, P w c ↔ Q (w.retype (congrArg Shape.witness h)) (c.retype (congrArg Shape.counter h))

theorem Matrix.Equivalent.imp {a a' b b' : Shape}
    {P : Matrix a} {P' : Matrix a'} {Q : Matrix b} {Q' : Matrix b'}
    (h : a=a') (k : b=b') (hp : Equivalent h P P') (hq : Equivalent k Q Q') :
    Equivalent (show implShape a b=implShape a' b' from by rw [h,k]) (impMatrix P Q) (impMatrix P' Q') := by
  cases h
  cases k
  intro w c
  exact imp_congr (hp _ _) (hq _ _)

theorem Matrix.Equivalent.neg {a b : Shape}
    {P : Matrix a} {Q : Matrix b} (h : a=b) (hp : Equivalent h P Q) :
    Equivalent (congrArg negShape h) (negMatrix P) (negMatrix Q) := by
  cases h
  intro w c
  exact not_congr (hp _ _)

theorem Matrix.Equivalent.all {a b : Shape} (A : Ty)
    {P : Denote A→Matrix a} {Q : Denote A→Matrix b} (h : a=b)
    (hp : ∀ z, Equivalent h (P z) (Q z)) :
    Equivalent (congrArg (forallShape A) h) (forallMatrix A P) (forallMatrix A Q) := by
  cases h
  intro w c
  cases c with
  | cons t rest=>exact hp t _ _

theorem Matrix.Equivalent.refl {a : Shape} {P Q : Matrix a}
    (h : ∀ w c, P w c↔Q w c) : Equivalent rfl P Q := h

#print axioms Matrix.Equivalent.imp
#print axioms Matrix.Equivalent.all
end Ground.Elementary.Functional
