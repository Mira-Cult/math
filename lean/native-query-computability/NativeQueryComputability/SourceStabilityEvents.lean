import NativeQueryComputability.SourceQuantifierEvents
import NativeQueryComputability.SourceTypeRename

/-! Raw event templates for the source formula stability constructors.
The templates retain the same continuations as the original
double-negation eliminators. -/
namespace NativeQuery.SourceStabilityEvents
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents
open NativeQuery.SourceTypeRename
open Aperture.Pure.Oracle (E)
local infixr:67 " +: " => Frame.push

def bottomE : Events :=
  lamE (jt G) G (bindE (fn G G) G (lamE G G (retE G 0)) (callE 1 0))
def joinE (a : Ty) : Events :=
  lamE (jt (jt a)) (jt a) (lamE (fn a G) G
    (bindE (fn (jt a) G) G (lamE (jt a) G (callE 0 1)) (callE 2 0)))

def applyE (u b : Ty) (i : Nat) (child get : Events) : Events :=
  bindE (sty b) b child
    (bindE (jt b) b
      (lamE (fn b G) G (bindE (fn u G) G (lamE u G (bindE b G get (callE 2 0))) (callE (i+3) 0)))
      (callE 1 0))
def stepE (a b : Ty) (child : Events) : Events :=
  lamE (jt (fn a b)) (fn a b) (lamE a b (applyE (fn a b) b 1 child (callE 0 3)))

theorem bottomTypedExact (r : Nat) (Γ : List Ty) : events (Stabilize.bottomTyped (r:=r) Γ).typing=bottomE := rfl
theorem joinTypedExact (r : Nat) (Γ : List Ty) (a : Ty) : events (Stabilize.joinTyped (r:=r) Γ a).typing=joinE a := rfl
theorem applyTypedExact {r : Nat} {Γ : List Ty} {u b : Ty} {i : Nat} {child get : E}
    (hh : Γ[i]?=some (jt u)) (hc : Tame.Check r Γ child (sty b))
    (hg : Tame.Check r (u::fn b G::sty b::Γ) get b) :
    events (Stabilize.applyTyped hh hc hg).typing=applyE u b i (events hc.typing) (events hg.typing) := rfl
theorem stepTypedExact {r : Nat} {Γ : List Ty} {a b : Ty} {child : E}
    (hc : Tame.Check r (a::jt (fn a b)::Γ) child (sty b)) :
    events (Stabilize.stepTyped hc).typing=stepE a b (events hc.typing) := rfl

def freshE (j : Nat) (u : Ty) (body : Events) : Events :=
  specE j (Aperture.Tier.Alias.long j 0) u body

theorem openFreshExact {r j : Nat} {Γ : List Ty} {u : Ty} {m : E}
    (hj : j≤r) (w : Aperture.Pure.Oracle.IsValue m)
    (d : Tame.Check r Γ m (Aperture.Tier.rename (Aperture.Tier.bump j) (.all j u))) :
    events (Stabilize.openFresh hj w d).typing=freshE j u (events d.typing) := by
  simp only [Stabilize.openFresh]
  rw [eventsTameMpOf _ _ ((Aperture.Tier.Alias.cancels j).mapped u)]
  rw [eventsTameMpOf _ _ (Aperture.Tier.Alias.resolved j 0 0 (Aperture.Tier.rename (Aperture.Tier.lift (Aperture.Tier.bump j) j) u))]
  simp only [Tame.Check.named,Tame.Check.spec,events,freshE,specE]
  rw [Aperture.Tier.Alias.resolved,(Aperture.Tier.Alias.cancels j).mapped]
  rw [eventsTameMpOf _ _ (by rfl : Aperture.Tier.rename (Aperture.Tier.bump j) (.all j u) = .all j (Aperture.Tier.rename (Aperture.Tier.lift (Aperture.Tier.bump j) j) u))]

def everyE (j : Nat) (b : Ty) (child : Events) : Events :=
  let u := Aperture.Tier.rename (Aperture.Tier.bump j) (allT j b)
  let z := methods j 0 b
  let get := bindE z b (freshE j z (retE u 0))
    (bindE (fn (gdT j 0) b) b (callE 0 5) (callE 0 5))
  lamE (jt (allT j b)) (allT j b)
    (genE j z (lamE (stT j 0) (fn (gdT j 0) b) (lamE (gdT j 0) b (applyE u b 2 child get))))

theorem everyTypedExact {r j : Nat} {Γ : List Ty} {b : Ty} {child : E}
    (hj : j≤r)
    (hc : Tame.Check r (gdT j 0 :: stT j 0 :: Aperture.Tier.rename (Aperture.Tier.bump j) (jt (allT j b)) ::
      Γ.map (Aperture.Tier.rename (Aperture.Tier.bump j))) child (sty b)) :
    events (Stabilize.everyTyped hj hc).typing=everyE j b (events hc.typing) := by
  simp only [Stabilize.everyTyped,Tame.Check.lam,Tame.Check.gen,events,everyE,genE,lamE]
  erw [applyTypedExact]
  simp only [Tame.Check.bind,events,Tame.Check.call,bindE,callE]
  erw [openFreshExact]
  rfl

open NativeQuery.FrameAddressMachine (History Represents lookup lookupExact)

def memNumberE (h : History) (t : NumTm) (i : Nat) : Events :=
  bindE G (sty (.var i)) (numberEvents h t) (callE (lookup 1 0 h i+1) 0)

def memSetE (h : History) (t : SortTy) (i f : Nat) : Events :=
  useE t.level i (sty (point t.level f 0)) (sty (point t.level f i))
    (lookup 1 (t.level+1) h f) (lookup 1 t.level h i) (lookup 2 t.level h i)

def eqSetE (t : SortTy) (i l : Nat) : Events :=
  match t with
  | .nat=>stepE G (biT (.var i) (.var l))
      (stepE (fn (.var i) (.var l) |> fun a=>fn a (fn (fn (.var l) (.var i)) G)) G bottomE)
  | .set u=>let a:=point u.level i 0; let b:=point u.level l 0
    everyE u.level (biT a b) (stepE (fn (fn a b) (fn (fn b a) G)) G bottomE)

def stableEvents : History→Fm→Events
  | _,.bot=>bottomE
  | _,.eq .nat _ _=>joinE G
  | _,.eq (.set t) (.setVar _ i) (.setVar _ l)=>eqSetE t i l
  | h,.mem .nat (.num x) (.setVar _ i)=>memNumberE h x i
  | h,.mem (.set t) (.setVar _ i) (.setVar _ f)=>memSetE h t i f
  | _,.neg a=>stepE (ty a) G bottomE
  | h,.imp a b=>stepE (ty a) (ty b) (stableEvents ((0,0)::(0,0)::h) b)
  | _,.and a b=>stepE (fn (ty a) (dual b)) G bottomE
  | _,.or a b=>stepE (dual a) (fn (dual b) G) (stepE (dual b) G bottomE)
  | _,.ex t a=>stepE (universalT t (dual a)) G bottomE
  | h,.all .nat a=>stepE G (ty a) (stableEvents ((1,0)::(0,0)::h) a)
  | h,.all (.set t) a=>everyE t.level (ty a) (stableEvents ((2,t.level)::(0,0)::h) a)
  | _,_=>[]

theorem memNumberExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : NumTm) (i : Nat) (ht : t.wf c=true) (hi : i<c.depth .real) :
    emitStable (numeric.mem c t i ht hi) Δ=memNumberE h t i := by
  simp only [emitStable,numeric,events,Tame.Check.bind,Tame.Check.call,memNumberE,bindE,callE]
  rw [numberEventsFrame R t ht,lookupExact]
  erw [R.st .nat i]
  rfl

theorem memSetExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (i f : Nat) (allow : c.allows (.set (.set t))=true)
    (hi : i<c.depth (.set t)) (hf : f<c.depth (.set (.set t))) :
    emitStable (Stabilize.atMember c t i f allow hi hf) Δ=memSetE h t i f := by
  simp only [emitStable,Stabilize.atMember,memSetE]
  erw [eventsTameMprOf _ _ (congrArg sty (memberTy t i f))]
  erw [eventsTameMprOf _ _ (pointAt t.level i f).symm]
  erw [useExact]
  rw [pointAt]
  rw [lookupExact,lookupExact,lookupExact]
  erw [R.st (.set t) f,R.st t i,R.gd t i]

theorem eqSetExact {c : Ctx} (Δ : Frame c) (t : SortTy) (i l : Nat) (allow : c.allows (.set t)=true) :
    emitStable (Stabilize.atEqSet c t i l allow) Δ=eqSetE t i l := by
  cases t with
  | nat=>rfl
  | set u=>
    simp only [emitStable,Stabilize.atEqSet,eqSetE]
    erw [eventsTameMprOf _ _ (congrArg sty (equationTy (.set u) i l))]
    erw [eventsTameMprOf _ _ (by rfl : sty (eqT (SortTy.level (.set u)) i l)=sty (eqT (u.level+1) i l))]
    erw [eventsTameMprOf _ _ (congrArg sty (eqNext u.level i l))]
    erw [everyTypedExact]
    rfl

theorem stableExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (a : Fm) (ok : a.wf c=true) :
    emitStable (stable numeric c a ok) Δ=stableEvents h a := by
  induction a generalizing c h with
  | bot=>rfl
  | eq s x y =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp hx
    cases s with
    | nat=>
      obtain ⟨x,rfl,_⟩ := numericCell c x hx
      obtain ⟨y,rfl,_⟩ := numericCell c y hy
      rfl
    | set t=>
      obtain ⟨i,rfl,_⟩ := namedCell c t x hx
      obtain ⟨l,rfl,_⟩ := namedCell c t y hy
      exact eqSetExact Δ t i l allow
  | mem s x y=>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp hx
    obtain ⟨f,rfl,hf⟩ := namedCell c s y hy
    cases s with
    | nat=>
      obtain ⟨t,rfl,ht⟩ := numericCell c x hx
      exact memNumberExact R t f ht hf
    | set t=>
      obtain ⟨i,rfl,hi⟩ := namedCell c t x hx
      exact memSetExact R t i f allow hi hf
  | neg a=>rfl
  | imp a b ia ib=>
    simp only [stable,emitStable,stableEvents]
    erw [← ib (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (jt (ty (.imp a b)))) (ty a)) (Bool.and_eq_true_iff.mp ok).2]
    rfl
  | and a b=>rfl
  | or a b=>rfl
  | ex s a=>rfl
  | all s a ih=>
    obtain ⟨allow,ha⟩ := Bool.and_eq_true_iff.mp ok
    cases s with
    | nat=>
      simp only [stable,emitStable,numeric,stableEvents]
      erw [stepTypedExact]
      have rr := NativeQuery.FrameAddressMachine.pushNum (NativeQuery.FrameAddressMachine.push R (jt (fn G (ty a)))) allow
      rw [← ih rr ha]
      congr 1
      apply eventsTameGradeHEq
      · exact (gradePush _ _).symm
      · rfl
      · rfl
      · rfl
      · exact cast_heq _ _
    | set t=>
      simp only [stable,emitStable,Stabilize.atAll,stableEvents]
      erw [everyTypedExact]
      have rr := NativeQuery.FrameAddressMachine.enter (NativeQuery.FrameAddressMachine.push R (jt (allT t.level (ty a)))) t allow
      rw [← ih rr ha]
      congr 1
      apply eventsTameGradeHEq
      · exact (gradePush _ _).symm
      · rfl
      · rfl
      · rfl
      · exact cast_heq _ _

#print axioms bottomTypedExact
#print axioms stepTypedExact
end NativeQuery.SourceStabilityEvents
