import PACell
/-! The finite fiber lift in Hilbert proof data. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Rule

def rename {G : List F} {p : F} (x y : Nat) (v : Rule G p)
    (hx : x < 64 := by decide)
    (hy : y < 64 := by decide)
    (vf : clear x G := by decide)
    (wf : clear y G := by decide)
    (s : F.room y (V x) p := by decide) : Rule G (.all x (p.plug y (V x))) :=
  bind x ((bind y v hy wf).atTerm _ hy (by simpa [F.low,V,Term.vars] using hx) s) hx vf
end Rule
namespace Climb
open Rule
abbrev a := V 20
abbrev z := V 22
abbrev d := V 23
abbrev t := V 24
abbrev x := V 25
abbrev b := V 26
abbrev v := V 27
abbrev w := V 28
abbrev Γ : List F := [H,AxisTI]
abbrev Ξ : List F := From a::Γ
abbrev Δ : List F := Closed a z::Ξ
abbrev priorD := prior 24 d (Q a z t)
abbrev Digit := priorD::Δ
abbrev Aim := C a z x::Digit
abbrev Point := R a x d::Aim
abbrev G := Good x::Point

def reduced {K : List F} (i : Rule K priorD) (c : Rule K (C a z w))
    (t : Rule K (Lower a d w)) (h : clear 9 (.no (P w)::K)) :
    Rule K (P w) := by
  have less := at0 K (F.yes (.lt (V 9) d) (R a w (V 9)))
  have q : Rule (_::K) (Q a z (V 9)) :=
    ((i.more _).cutAt 9).use less.fst
  have yes : Rule (_::K) (P w) := ((q.cutAt 28).use (c.more _)).use less.snd
  exact t.unpack yes (by decide) h

abbrev D := Bottom x a z d::G
def bottom : Rule D (P x) := by
  have l := noted D 5 (Closed a z)
  have r := noted D 3 (C a z x)
  have useV : Rule D (F.arr (Visitors a z x) (P x)) := (l.cutAt 25).use r
  let K := C a z w::B w x::D
  have m := noted K 0 (C a z w)
  have less : Rule K (Lower a d w) :=
    (((noted K 2 (Bottom x a z d)).cutAt 28).use (noted K 1 (B w x))).use m
  have f := reduced (noted K 6 priorD) m less (by decide)
  exact useV.use (rename 8 28 f.pack.pack)

abbrev J := Child x a z d b::G
abbrev K := Visitors b x v::C b x v::J
abbrev L := C a z w::B w v::K

def nest : Rule K (Nest x a z d b v) :=
  ((noted K 2 (Child x a z d b)).snd.snd.cutAt 27).use (noted K 1 (C b x v))

def onBranch : Rule L (P w) := by
  have r := noted L 1 (B w v)
  have i := noted L 0 (C a z w)
  have dn : Rule L (.either (C b x w) (Lower a d w)) :=
    ((((nest.snd.more _).more _).cutAt 28).use r).use i
  have same : Rule (C b x w::L) (P w) :=
    (((noted (C b x w::L) 3 (Visitors b x v)).cutAt 28).use (r.more _)).use (at0 _ _)
  have low : Rule (Lower a d w::L) (P w) :=
    reduced ((noted L 8 priorD).more _) (i.more _) (at0 _ _) (by decide)
  exact dn.split same low

def inChild : Rule J (Closed b x) := by
  have c := noted K 7 (Closed a z)
  have l : Rule K (Visitors a z v) := rename 8 28 onBranch.pack.pack
  have hit : Rule K (P v) := ((c.cutAt 27).use nest.fst).use l
  exact rename 7 27 hit.pack.pack

def lowerCone : Rule J (P x) := by
  have u := noted J 6 (From a)
  have k := noted J 0 (Child x a z d b)
  have bM : Rule J (M b) := (u.cutAt 26).use k.fst
  have sub : Rule J (AllIn b x) := (bM.cutAt 25).use inChild
  exact (sub.cutAt 25).use k.snd.fst

def inside : Rule G (P x) := by
  have aPol : Rule G (Policy x a) := (noted G 0 (Good x)).snd.cutAt 20
  have q : Rule G (.all 5 (.arr (R a x (V 5)) (Branch x a z (V 5)))) :=
    (aPol.snd.cutAt 22).use (noted G 2 (C a z x))
  have m : Rule G (Branch x a z d) := (q.cutAt 23).use (noted G 1 (R a x d))
  have leg := at0 G (F.some 6 (Child x a z d (V 6)))
  have pr : Rule (F.some 6 (Child x a z d (V 6))::G) (P x) :=
    leg.whereAt 26 (by
      have n : Rule J (P x) := lowerCone
      exact ((n.pack.more _).more _).use (at0 _ _))
  exact m.split bottom pr

def atPoint : Rule Point (P x) :=
  pass ((noted Point 5 H).cutAt 25) inside (by decide)

def advance : Rule Digit (Q a z d) :=
  rename 4 25 atPoint.pack.pack

def allDigits : Rule Δ (.all 23 (Q a z (V 23))) :=
  strongAt 23 24 (Q a z d) (Q a z t) advance

def every : Rule Δ (AllIn a z) := by
  let J0 := C a z x::Δ
  let J1 := Good x::J0
  have policy : Rule J1 (Policy x a) := (noted J1 0 (Good x)).snd.cutAt 20
  let J2 := R a x d::J1
  have q : Rule J2 (Q a z d) := ((allDigits.more _).more _).more _
    |>.cutAt 23
  have p : Rule J2 (P x) := ((q.cutAt 25).use (noted J2 2 (C a z x))).use (at0 _ _)
  have chosen : Rule J1 (P x) := policy.fst.whereAt 23 p
  have reached : Rule J0 (P x) :=
    pass ((noted J0 3 H).cutAt 25) chosen (by decide)
  exact rename 4 25 reached.pack

def advanceAxis : Rule Ξ (M a) := rename 3 22 every.pack

def throughout : Rule Γ (.all 20 (M a)) :=
  (noted Γ 1 AxisTI).use (bind 20 advanceAxis.pack (by decide) (by decide))

abbrev U := Top x a::Good x::Γ
abbrev W := C a x v::U
abbrev W' := Visitors a x v::W
abbrev Pre := Edge w v::W'
def accepts : Rule Pre (P w) := by
  have top := noted Pre 3 (Top x a)
  have inner := noted Pre 2 (C a x v)
  have outer := (noted Pre 0 (Edge w v)).snd
  have p : Rule Pre (.all 8 (.arr (B (V 8) v) (C a x (V 8)))) :=
    (top.snd.cutAt 27).use inner
  have member := (p.cutAt 28).use outer
  exact (((noted Pre 1 (Visitors a x v)).cutAt 28).use outer).use member

def topClosed : Rule U (Closed a x) := by
  have s : Rule W' (Step v) := (noted W' 4 H).cutAt 27
  have l := s.use (rename 0 28 accepts.pack)
  exact rename 7 27 l.pack.pack

def complete : Rule U (P x) := by
  have ta : Rule U (M a) := ((throughout.more _).more _).cutAt 20
  have m : Rule U (AllIn a x) := (ta.cutAt 25).use topClosed
  exact (m.cutAt 25).use (noted U 0 (Top x a)).fst

def finish : Rule Γ (P x) := by
  have ok := noted (Good x::Γ) 0 (Good x)
  have s : Rule Γ (Step x) := (noted Γ 0 H).cutAt 25
  exact pass s (ok.fst.whereAt 20 complete) (by decide)

def rule : Rule [] (.arr AxisTI Demand) := (rename 1 25 finish).pack.pack

def numeral : Rule [] (.arr (.all 20 (.arr (prior 21 a (M (V 21))) (M a))) (.all 20 (M a))) := by
  let step := F.all 20 (.arr (prior 21 a (M (V 21))) (M a))
  have l : Rule (prior 21 a (M (V 21))::[step]) (M a) :=
    ((noted (prior 21 a (M (V 21))::[step]) 1 step).cutAt 20).use (at0 _ _)
  exact (strongAt 20 21 (M a) (M (V 21)) l).pack

end Climb

def F.plain : F → Bool
  | .probe _ => false
  | .arr p q => p.plain && q.plain
  | .all _ p | .no p => p.plain
  | _ => true

theorem F.lifted (A : Ports) (p : F) (h : p.plain) : lift (forget (p.read A)) = p.read A := by
  induction p with
  | pin => simp [F.read]
  | probe => contradiction
  | arr p q i k =>
    simp [F.plain] at h
    simp [F.read,forget,lift,i h.1,k h.2]
  | no p i => exact congrArg Form.neg (i h)
  | all x p i => exact congrArg (Form.all x) (i h)
  | _ => rfl

/-- This is a specific arithmetic formula without P, with all guard
conjuncts retained. y=0 ranges over predecessors; x=1 is the current code. -/
def edge (A : Ports) := forget ((Edge (V 0) (V 1)).read A)

theorem literal (A : Ports) : TI (edge A) = Demand.read A := by
  simp only [TI,edge,F.lifted _ _ (show (Edge (V 0) (V 1)).plain from by decide)]
  rfl

/-- Input: the one old-induction instance M (which may mention the
fresh predicate). Output: an actual finite PA(P) Hilbert proof tree. -/
def climb (A : Ports) (seed : Cert (AxisTI.read A)) : Cert (TI (edge A)) :=
  (literal A).symm ▸ Cert.mp (Climb.rule.run A) seed

/-- On the ordinary axis even this instance is supplied by the constructor. -/
def natural (A : Ports) (h : A.ordinary = true) : Cert (TI (edge A)) := by
  apply climb A
  have a : (Axis (V 21) (V 20)).read A = Form.lt (V 21) (V 20) := by
    simp [F.read,base,h,lift]
  change Cert (.imp (.all 20 (.imp (.all 21 (.imp ((Axis (V 21) (V 20)).read A)
    ((M (V 21)).read A))) ((M (V 20)).read A))) (.all 20 ((M (V 20)).read A)))
  rw [a]
  exact Climb.numeral.run A

theorem naturalDerives (A : Ports) (h : A.ordinary = true) :
    Derives (TI (edge A)) := certificate.mp ⟨natural A h⟩

#print axioms climb
#print axioms natural
#print axioms naturalDerives

end PALogic.Spec.PA.Unary.Fib
