import PACompare
/-! Transport a PA(P) certificate to a guarded numerical pullback.
Here M(a) is reused with B identically true and C(a,z,x) testing f(x)=a.
All graph assumptions used by the proof are local edge conjuncts. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Pull
open Rule

def Echo : F := .all 9 (B (V 9) (V 9))

def Landing (y b : Term) : F := C b y y
def Drop (y a b : Term) : F := .yes (Axis b a) (Landing y b)
def Push (y x : Term) : F := .all 2 (.all 3
  (.arr (C (V 2) (V 3) x) (.some 6 (Drop y (V 2) (V 6)))))
def Link (y x : Term) : F := .yes Echo
  (.yes (.some 6 (Landing y (V 6))) (Push y x))
def Acting (x : Term) : F := .arr (.all 0 (.arr (Link (V 0) x) (P (V 0)))) (P x)
def Output : F := .all 1 (Acting (V 1))
def Needed : F := .arr Output (.all 1 (P (V 1)))

abbrev a := V 20
abbrev z := V 22
abbrev x := V 25
abbrev b := V 26
abbrev u := V 27
abbrev y := V 28
abbrev Γ : List F := [Output,AxisTI]
abbrev H := C a z x :: Closed a z :: From a :: Γ
abbrev J := Link y x :: H
abbrev L := Drop y a b :: J
abbrev D := Link y x :: Γ

/-- Under Echo every C-cone is internally progressive for B: use its
own point as predecessor. This does not assume any external graph facts. -/
def reflexive {G : List F} (h : Rule G Echo)
    (f : clear 7 G) (g : clear 27 G) : Rule G (Closed b y) := by
  let W := Visitors b y u :: C b y u :: G
  have w := noted W 0 (Visitors b y u)
  have t : Rule W (B u u) := ((h.more _).more _).cutAt 27
  have p : Rule W (P u) := ((w.cutAt 27).use t).use (noted W 1 (C b y u))
  exact rename 7 27 p.pack.pack (vf := f) (wf := g)

def rebound {G : List F} (h : Rule G Echo) (m : Rule G (M b))
    (c : Rule G (Landing y b)) (f : clear 7 G) (g : clear 27 G) : Rule G (P y) :=
  have w : Rule G (AllIn b y) := (m.cutAt 28).use (reflexive h f g)
  (w.cutAt 28).use c

def predecessor : Rule L (P y) := by
  have h := noted L 0 (Drop y a b)
  have prev := noted L 4 (From a)
  have m : Rule L (M b) := (prev.cutAt 26).use h.fst
  exact rebound (noted L 1 (Link y x)).fst m h.snd (by decide) (by decide)

def inside : Rule J (P y) := by
  have link := noted J 0 (Link y x)
  have d : Rule J (.some 6 (Drop y a (V 6))) :=
    ((link.snd.snd.cutAt 20).cutAt 22).use (noted J 1 (C a z x))
  exact d.whereAt 26 predecessor

def point : Rule H (P x) := by
  have h : Rule H (Acting x) := (noted H 3 Output).cutAt 25
  exact h.use (rename 0 28 inside.pack)

def axis : Rule Γ (.all 20 (M a)) := by
  have m : Rule (From a :: Γ) (M a) := rename 3 22 (rename 4 25 point.pack).pack
  exact (noted Γ 1 AxisTI).use (bind 20 m.pack (by decide) (by decide))

def edgePoint : Rule D (P y) := by
  have h := noted D 0 (Link y x)
  let W := Landing y b :: D
  have m : Rule W (M b) := ((axis.more _).more _).cutAt 26
  exact h.snd.fst.whereAt 26 (rebound (h.fst.more _) m (at0 _ _) (by decide) (by decide))

def conclusion : Rule Γ (P x) := by
  have h : Rule Γ (Acting x) := (noted Γ 0 Output).cutAt 25
  exact h.use (rename 0 28 edgePoint.pack)

def through : Rule [] (.arr AxisTI Needed) := (rename 1 25 conclusion).pack.pack

def edge (A : Ports) := forget ((Link (V 0) (V 1)).read A)
theorem literal (A : Ports) : TI (edge A) = Needed.read A := by
  simp only [TI,edge,F.lifted _ _ (show (Link (V 0) (V 1)).plain from by decide)]
  rfl

def pull {A : Ports} {k : Nat} {p : PA.Form}
    (v : Remap.Ready A k p) (d : Cert (TI p)) : Cert (TI (edge A)) :=
  (literal A).symm ▸ Cert.mp (through.run A) (Remap.seed v d)

#print axioms pull
end PALogic.Spec.PA.Unary.Fib.Pull
