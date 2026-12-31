import GradedClocks.Internal.ApertureTierLK
import Mathlib.Computability.Primrec.List
import ArithmeticCalculusComputability.Operations
import GradedClocks.Internal.ApertureTierEnter
import GradedClocks.Internal.ApertureTierNumber


/-! Numerical defunctionalization of the three higher-order address
fields in the source compiler's frames. Newest-first instruction
histories reconstruct *all* indices exactly, not merely admissible
ones, and their lookup is primitive recursive. -/
namespace NativeQuery.FrameAddressMachine
open Z3Source Aperture.Tier.Source
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

abbrev Op := Nat×Nat
abbrev History := List Op
abbrev Move := Bool×Nat×Nat -- finished, next index, added address offset
abbrev State := Bool×Nat×Nat -- finished, remaining index, accumulated offset

def advance (mode sort : Nat) (op : Op) (i : Nat) : Move :=
  if op.1=0 then (false,i,1) else
  if op.1=1 then
    if mode=0 then if i=0 then (true,0,0) else (false,i-1,1)
    else (false,i,1)
  else
    if mode≠0 ∧ sort=op.2 then
      if i=0 then (true,0,if mode=1 then 1 else 0) else (false,i-1,2)
    else (false,i,2)

def lookupRec (mode sort : Nat) : History→Nat→Nat
  | [],i=>i
  | op::h,i=>let m := advance mode sort op i
    if m.1 then m.2.2 else m.2.2+lookupRec mode sort h m.2.1

def stateStep (mode sort : Nat) (q : State) (op : Op) : State :=
  if q.1 then q else
    let m := advance mode sort op q.2.1
    (m.1,m.2.1,q.2.2+m.2.2)
def finishState (q : State) := if q.1 then q.2.2 else q.2.2+q.2.1

def lookup (mode sort : Nat) (h : History) (i : Nat) : Nat :=
  finishState (h.foldl (stateStep mode sort) (false,i,0))

theorem foldInvariant (mode sort : Nat) (h : History) (q : State) :
    finishState (h.foldl (stateStep mode sort) q) = if q.1 then q.2.2 else q.2.2+lookupRec mode sort h q.2.1 := by
  induction h generalizing q with
  | nil=>rfl
  | cons op h ih=>
    rw [List.foldl_cons,ih]
    cases e : q.1
    · cases m : (advance mode sort op q.2.1).1 <;> simp [stateStep,e,m,lookupRec,Nat.add_assoc]
    · simp [stateStep,e]

theorem lookupExact (mode sort : Nat) (h : History) (i : Nat) : lookup mode sort h i=lookupRec mode sort h i := by
  rw [lookup,foldInvariant]
  simp

theorem advancePrim : Primrec (fun p : Nat×Nat×Op×Nat=>advance p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let X := Nat×Nat×Op×Nat
  have hmode : Primrec (fun p : X=>p.1) := Primrec.fst
  have hsort : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have htag : Primrec (fun p : X=>p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hkind : Primrec (fun p : X=>p.2.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hi : Primrec (fun p : X=>p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let move (b : Bool) {i d : X→Nat} (hi : Primrec i) (hd : Primrec d) : Primrec (fun p=>(b,i p,d p)) :=
    (Primrec.const b).pair (hi.pair hd)
  unfold advance
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (move false hi (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp hmode (Primrec.const 0))
        (Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const (true,0,0))
          (move false (Primrec.pred.comp hi) (Primrec.const 1))) (move false hi (Primrec.const 1)))
      (Primrec.ite ((Primrec.eq.comp hmode (Primrec.const 0)).not.and (Primrec.eq.comp hsort hkind))
        (Primrec.ite (Primrec.eq.comp hi (Primrec.const 0))
          (move true (Primrec.const 0) (Primrec.ite (Primrec.eq.comp hmode (Primrec.const 1)) (Primrec.const 1) (Primrec.const 0)))
          (move false (Primrec.pred.comp hi) (Primrec.const 2))) (move false hi (Primrec.const 2))))

theorem stateStepPrim : Primrec (fun p : Nat×Nat×State×Op=>stateStep p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let X := Nat×Nat×State×Op
  have hm : Primrec (fun p : X=>p.1) := Primrec.fst
  have hs : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun p : X=>p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ho : Primrec (fun p : X=>p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h := advancePrim.comp (hm.pair (hs.pair (ho.pair (Primrec.fst.comp (Primrec.snd.comp hq)))))
  exact ((Primrec.cond (Primrec.fst.comp hq) hq
    ((Primrec.fst.comp h).pair ((Primrec.fst.comp (Primrec.snd.comp h)).pair
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp hq)) (Primrec.snd.comp (Primrec.snd.comp h))))))).of_eq fun p=>by
        unfold stateStep
        cases p.2.2.1.1 <;> rfl

theorem finishPrim : Primrec finishState :=
  ((Primrec.cond Primrec.fst (Primrec.snd.comp Primrec.snd)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))).of_eq fun q=>by cases e : q.1 <;> simp [finishState,e]

theorem lookupPrim : Primrec (fun p : Nat×Nat×History×Nat=>lookup p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let X := Nat×Nat×History×Nat
  have hm : Primrec (fun p : X=>p.1) := Primrec.fst
  have hs : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have hh : Primrec (fun p : X=>p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hi : Primrec (fun p : X=>p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact finishPrim.comp (Primrec.list_foldl hh ((Primrec.const false).pair (hi.pair (Primrec.const 0)))
    ((stateStepPrim.comp ((hm.comp Primrec.fst).pair ((hs.comp Primrec.fst).pair Primrec.snd))).to₂))

structure Represents {c : Ctx} (h : History) (Δ : Frame c) : Prop where
  nums : ∀ i, lookupRec 0 0 h i=Δ.nums i
  st : ∀ t i, lookupRec 1 t.level h i=Δ.st t i
  gd : ∀ t i, lookupRec 2 t.level h i=Δ.gd t i

theorem start (n : Nat) : Represents [] (Frame.start n) := ⟨fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem push {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ) (a : Aperture.Tier.Ty) :
    Represents ((0,0)::h) (Δ.push a) := by
  constructor
  · intro i; simp [lookupRec,advance,Frame.push,R.nums,Nat.add_comm]
  · intro t i; simp [lookupRec,advance,Frame.push,R.st,Nat.add_comm]
  · intro t i; simp [lookupRec,advance,Frame.push,R.gd,Nat.add_comm]

theorem pushNum {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ) (ok : c.allows .nat=true) :
    Represents ((1,0)::h) (Δ.pushNum ok) := by
  constructor
  · intro i; cases i <;> simp [lookupRec,advance,Frame.pushNum,R.nums,Aperture.Pure.extend,Nat.add_comm]
  · intro t i; simp [lookupRec,advance,Frame.pushNum,R.st,Nat.add_comm]
  · intro t i; simp [lookupRec,advance,Frame.pushNum,R.gd,Nat.add_comm]

theorem enter {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ) (t : SortTy) (ok : c.allows (.set t)=true) :
    Represents ((2,t.level)::h) (Δ.enter t ok) := by
  constructor
  · intro i; simp [lookupRec,advance,Frame.enter,R.nums,Nat.add_comm]
  · intro u i; by_cases e : t=u
    · subst u; cases i <;> simp [lookupRec,advance,Frame.enter,address,R.st,Nat.add_comm]
    · have ne : u.level≠t.level := fun h=>e (SortTy.level_injective h.symm)
      simp [lookupRec,advance,Frame.enter,address,R.st,e,ne,Nat.add_comm]
  · intro u i; by_cases e : t=u
    · subst u; cases i <;> simp [lookupRec,advance,Frame.enter,address,R.gd,Nat.add_comm]
    · have ne : u.level≠t.level := fun h=>e (SortTy.level_injective h.symm)
      simp [lookupRec,advance,Frame.enter,address,R.gd,e,ne,Nat.add_comm]

#print axioms lookupPrim
#print axioms lookupExact
#print axioms pushNum
#print axioms enter
end NativeQuery.FrameAddressMachine



/-! Finite address lists are the complete computational content of
source proof ports. The dependent typing and occurrence proofs are
preserved separately; moving a requested occurrence to the front is
an exact numerical list operation. -/
namespace NativeQuery.SourcePortMachine
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)

variable {Γ : List Ty} {T : Fm→Ty}
def addresses : {L : List Fm}→Ports Γ T L→List Nat
  | _,.nil=>[]
  | _,.add i _ rest=>i::addresses rest

theorem lengthExact {L : List Fm} (p : Ports Γ T L) : (addresses p).length=L.length := by induction p <;> simp_all [addresses]
theorem topExact {a : Fm} {L : List Fm} (p : Ports Γ T (a::L)) : addresses p=p.top::addresses p.tail := by cases p; rfl
theorem upExact {L : List Fm} (p : Ports Γ T L) (u : Ty) : addresses (p.up u)=(addresses p).map Nat.succ := by
  induction p <;> simp_all [addresses,Ports.up]

def moveFront (i : Nat) (l : List Nat) : List Nat :=
  match l[i]? with |none=>l |some a=>a::l.take i++l.drop (i+1)

theorem moveFrontPrim : Primrec₂ moveFront := by
  let X := Nat×List Nat
  have h : Primrec (fun p : X=>p.2[p.1]?) := Primrec.list_getElem?.comp Primrec.snd Primrec.fst
  have hl : Primrec (fun p : X=>p.2.take p.1++p.2.drop (p.1+1)) :=
    Primrec.list_append.comp (Primrec.list_take.comp Primrec.fst Primrec.snd)
      (Primrec.list_drop.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk ((Primrec.option_casesOn h Primrec.snd
    ((Primrec.list_cons.comp Primrec.snd (hl.comp Primrec.fst)).to₂)).of_eq fun p=>by
      unfold moveFront; cases p.2[p.1]? <;> rfl)

theorem moveFrontZero (l : List Nat) : moveFront 0 l=l := by cases l <;> rfl

theorem moveFrontSucc (x : Nat) (l : List Nat) (i : Nat) (h : i<l.length) :
    moveFront (i+1) (x::l)= (moveFront i l).head! :: x :: (moveFront i l).tail := by
  simp [moveFront,List.getElem?_eq_getElem h,List.take_succ_cons,List.drop_succ_cons]

private theorem insertSize (i : Nat) (a : Fm) (xs ys : List Fm) (h : insertAt? i a xs=some ys) :
    ys.length=xs.length+1 ∧ i≤xs.length := by
  induction i generalizing xs ys with
  | zero=>simp only [insertAt?,Option.some.injEq] at h; subst ys; simp
  | succ i ih=>
    cases xs with
    | nil=>simp [insertAt?] at h
    | cons b xs=>
      cases e : insertAt? i a xs with
      | none=>simp [insertAt?,e] at h
      | some zs=>
        simp only [insertAt?,e,Option.map_some,Option.some.injEq] at h
        subst ys
        obtain ⟨h1,h2⟩ := ih xs zs e
        simp [h1,h2]

private theorem recSomeKnown {A : Type} {B : Sort u} {x : Option A} {a : A} (h : x=some a)
    (none : x=none→B) (someBranch : ∀ b, x=some b→B) :
    (Option.rec (motive:=fun t=>x=t→B) none someBranch x) rfl = someBranch a h := by
  cases h
  rfl

private theorem eqRecArrowApply {A : Sort u} {B : Sort v} {x y z : A} (h : y=z)
    (f : x=y→B) (p : x=z) :
    (Eq.rec (motive:=fun t _=>x=t→B) f h) p = f (p.trans h.symm) := by
  cases h
  rfl

-- The original occurrence transport selects the same list position.
theorem selectExact (i : Nat) (a : Fm) (xs ys : List Fm)
    (h : insertAt? i a xs=some ys) (p : Ports Γ T ys) :
    addresses ((Ports.select i a xs h).val p)=moveFront i (addresses p) := by
  induction i generalizing xs ys with
  | zero=>
    simp only [insertAt?,Option.some.injEq] at h
    subst ys
    rw [moveFrontZero]
    rfl
  | succ i ih=>
    cases xs with
    | nil=>simp [insertAt?] at h
    | cons b xs=>
      cases e : insertAt? i a xs with
      | none=>simp [insertAt?,e] at h
      | some zs=>
        have eq : b::zs=ys := by simpa only [insertAt?,e,Option.map,Option.some.injEq] using h
        subst ys
        simp only [Ports.select]
        rw [recSomeKnown e]
        rw [eqRecArrowApply]
        have H := ih xs zs e p.tail
        rw [topExact p,moveFrontSucc _ _ _ (by
          rw [lengthExact]
          obtain ⟨n,b⟩ := insertSize i a xs zs e
          omega)]
        rw [←H,topExact ((Ports.select i a xs e).val p.tail)]
        rfl

#print axioms moveFrontPrim
#print axioms upExact
#print axioms selectExact
end NativeQuery.SourcePortMachine
