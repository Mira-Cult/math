import SourceProofTransport.Calculus.GentzenStockCutSymbolic

namespace Aperture.Tier.GentzenTypedECompositional.StockProfiles
open Z3Source
open Aperture.Pure.Oracle (Data)
open Aperture.Pure (extend)

/-- A symbolic environment law with actual source Ready, not merely
matching arities or a nominal type copied into a caller table. -/
def readyFrame (g : Aperture.Descent.Stream) (R : Candidate) (v : Source.Assignment)
    (c : Ctx) : FramePolicy c where
  Profile := Unit
  holds Δ ρ _ := Source.Ready v g R Δ ρ
  push _ _ _ _ _ ok := Source.pushReady ok _ _

def semanticMethods (t : SortTy) (g : Aperture.Descent.Stream) (R : Candidate) :
    SetMethods t g R where
  Desc := Source.Family t.level
  family := id
  st := Source.St g R t.level
  gd := Source.Gd g R t.level
  trueSt _ _ h := h
  trueGd _ _ h := h

def semanticNamed (g : Aperture.Descent.Stream) (R : Candidate) (v : Source.Assignment)
    (c : Ctx) (t : SortTy) (i : Nat) (hi : i < c.depth (.set t)) :
    NamedSet (readyFrame g R v c) (semanticMethods t g R) i where
  descriptor _ := v.sets t.level i
  selectedSt _ _ _ ok := (ok.2 t i hi).1
  selectedGd _ _ _ ok := (ok.2 t i hi).2

/-- A genuine class of per-value quantitative refinements for which
qualitative lift gives both directional port transport. The auxiliary
predicate may concern quantities and actual payload, but must not
silently depend on the replaced world or changed formula spelling. -/
def refined (g : Aperture.Descent.Stream) (R : Candidate) (v : Source.Assignment)
    (Q : Type) (quality : Q → Candidate) : Family where
  Quote _ := Q
  Value a q x := Source.pos g R v a x ∧ quality q x

def readyWorld (g : Aperture.Descent.Stream) (R : Candidate) (v : Source.Assignment)
    (c : Ctx) (t : SortTy) (h : c.allows (.set t) = true) (Q : Type) (quality : Q → Candidate) :
    SetWorld (refined g R v Q quality) R (readyFrame g R v c) t h (semanticMethods t g R) where
  opened X := refined g R (v.set t.level X) Q quality
  openFrame X := readyFrame g R (v.set t.level X) (c.push (.set t))
  frame _ p := p
  shiftPos _ _ p := p
  shiftNeg _ _ q := q
  retainsPos X a _ x hx := by
    change Source.sem g R (Source.next t a) (v.set t.level X) x ∧ _ 
    rw [Source.liftSem g R v t a X]
    exact hx
  retainsNeg X a q x hx := by
    intro u y hy
    have old : (refined g R v Q quality).Value a u y := by
      change Source.sem g R (Source.next t a) (v.set t.level X) y ∧ quality u y at hy
      rw [show Source.sem g R (Source.next t a) (v.set t.level X) y =
        Source.sem g R a v y from congrFun (Source.liftSem g R v t a X) y] at hy
      exact hy
    exact hx u y old
  enter _ _ _ _ _ _ old st gd := Source.enterReady h old st gd

/-- A collection of possible current mathematical worlds with one
static source context. Index is not a list, clock limit, or search. -/
structure Worlds (c : Ctx) where
  Index : Type
  family : Index → Family
  frame : Index → FramePolicy c

structure EigenRules {c : Ctx} (W : Worlds c) (g : Aperture.Descent.Stream) (R : Candidate)
    (t : SortTy) (h : c.allows (.set t) = true) where
  method : W.Index → SetMethods t g R
  world : (w : W.Index) → SetWorld (W.family w) R (W.frame w) t h (method w)
  package : (w : W.Index) → SetPack (world w)

def EigenRules.opened {c : Ctx} {W : Worlds c} {g R t h}
    (r : EigenRules W g R t h) : Worlds (c.push (.set t)) where
  Index := (w : W.Index) × (r.method w).Desc
  family s := (r.world s.1).opened s.2
  frame s := (r.world s.1).openFrame s.2

structure NamedRules {c : Ctx} (W : Worlds c) (g : Aperture.Descent.Stream) (R : Candidate)
    (t : SortTy) (i : Nat) (a : Fm) where
  method : W.Index → SetMethods t g R
  named : (w : W.Index) → NamedSet (W.frame w) (method w) i
  rule : (w : W.Index) → SetSpec (W.family w) (method w) i a

/-- Finite proof recipe over *all* worlds. In the eigen branch there
is exactly one template for the one original child, at a Sigma world.
No input of type 'all descriptors carry a separately annotated whole
child' is needed. Registry entries only occur at marked leaves. -/
inductive Template (g : Aperture.Descent.Stream) (R : Candidate) :
    {c : Ctx} → {L K : List Fm} → {d : Source.Proof c L K} → Shape d → Worlds c → Type 1 where
  | leaf {c L K} {W : Worlds c} {d : Source.Proof c L K}
      (solve : (w : W.Index) → FramedQuote (W.family w) R (W.frame w) d) :
    Template g R (.registered d) W
  | id (c : Ctx) (a : Fm) {W : Worlds c} : Template g R (.id c a) W
  | cut {c L K a} {W : Worlds c} {d : Source.Proof c L (a::K)} {e : Source.Proof c (a::L) K}
      {x : Shape d} {y : Shape e} :
    Template g R x W → Template g R y W → Template g R (.cut x y) W
  | weakLeft {c L K a} {W : Worlds c} {d : Source.Proof c L K} {s : Shape d} :
    Template g R s W → Template g R (.weakLeft (a:=a) s) W
  | weakRight {c L K a} {W : Worlds c} {d : Source.Proof c L K} {s : Shape d} :
    Template g R s W → Template g R (.weakRight (a:=a) s) W
  | contractLeft {c L K a} {W : Worlds c} {d : Source.Proof c (a::a::L) K} {s : Shape d} :
    Template g R s W → Template g R (.contractLeft s) W
  | contractRight {c L K a} {W : Worlds c} {d : Source.Proof c L (a::a::K)} {s : Shape d} :
    Template g R s W → Template g R (.contractRight s) W
  | eigen {c : Ctx} {L K : List Fm} {W : Worlds c} {t a} {h : c.allows (.set t) = true}
      {d : Source.Proof (c.push (.set t)) (a::L.map (Source.next t)) (K.map (Source.next t))}
      {s : Shape d} (kit : EigenRules W g R t h) :
    Template g R s kit.opened → Template g R (.eigen h s) W
  | named {c : Ctx} {L K : List Fm} {W : Worlds c} {t a} {h : c.allows (.set t) = true}
      {i : Nat} {hi : i < c.depth (.set t)} {d : Source.Proof c (atSetFm t i a::L) K}
      {s : Shape d} (kit : NamedRules W g R t i a) :
    Template g R s W → Template g R (.named h i hi s) W

/-- Maps the same authored template across all abstract worlds. This
constructor recursion performs no sampling and never enumerates Desc. -/
def Template.instantiate {g R c L K} {W : Worlds c} {d : Source.Proof c L K} {s : Shape d}
    (plan : Template g R s W) : (w : W.Index) → Evidence g R s (W.family w) (W.frame w) :=
  match plan with
  | .leaf f => fun w => .registered (f w)
  | .id c a => fun _ => .id c a
  | .cut l r => fun w => .cut (l.instantiate w) (r.instantiate w)
  | .weakLeft child => fun w => .weakLeft (child.instantiate w)
  | .weakRight child => fun w => .weakRight (child.instantiate w)
  | .contractLeft child => fun w => .contractLeft (child.instantiate w)
  | .contractRight child => fun w => .contractRight (child.instantiate w)
  | .eigen kit child => fun w => .eigen (kit.world w) (kit.package w)
    (fun j => child.instantiate ⟨w,j⟩)
  | .named kit child => fun w => .named (kit.named w) (kit.rule w) (child.instantiate w)

def Template.compile {g R c L K} {W : Worlds c} {d : Source.Proof c L K} {s : Shape d}
    (plan : Template g R s W) (w : W.Index) : FramedQuote (W.family w) R (W.frame w) d :=
  (plan.instantiate w).infer

#print axioms semanticNamed
#print axioms readyWorld
#print axioms Template.compile
end Aperture.Tier.GentzenTypedECompositional.StockProfiles
