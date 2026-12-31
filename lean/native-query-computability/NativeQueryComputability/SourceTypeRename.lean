import NativeQueryComputability.AddressedTypeFold
import NativeQueryComputability.SourceTypeCompiler

/-! Exact computable source type renamings: arbitrary cutoff
insertion and named substitution. All binders use the same
finite-state type fold, not an enumeration of proofs. -/
namespace NativeQuery.SourceTypeRename
open Aperture.Tier
open NativeQuery.AddressedTypeFold NativeQuery.AddressedTypeCoding
open scoped NativeQuery.AddressedTypeCoding
abbrev REnv := Nat×Nat×Option Nat

def insertAt (j c : Nat) : Rename := fun k i=>if j=k ∧ c≤i then i+1 else i

theorem liftInsert (j c k : Nat) : lift (insertAt j c) k = insertAt j (raised j c k) := by
  funext d i
  by_cases h:k=d
  · subst d
    by_cases hj:j=k
    · subst k
      cases i with
      | zero=>simp [lift,insertAt,raised,up]
      | succ i=>simp only [lift,ite_true,up,insertAt,raised,true_and,Nat.add_le_add_iff_right]; split <;> rfl
    · cases i <;> simp [lift,insertAt,raised,up,hj]
  · by_cases hj:j=d
    · have h':d≠k:=by omega
      simp [lift,insertAt,raised,h,hj,h']
    · simp [lift,insertAt,raised,h,hj]

def semEnv (e : REnv) : Rename := match e.2.2 with
  | none=>insertAt e.1 e.2.1
  | some i=>Alias.replace e.1 e.2.1 i

def shiftIndex (e : REnv) (k i : Nat) : Nat :=
  if e.1=k then
    match e.2.2 with
    | none=>if e.2.1≤i then i+1 else i
    | some b=>if e.2.1=i then b else lower e.2.1 i
  else i

def enter (e : REnv) (k : Nat) : REnv :=
  if e.1=k then (e.1,e.2.1+1,e.2.2.map Nat.succ) else e

def underEnv (e : REnv) (k : Nat) : REnv := if k=0 then e else enter e (k-1)

theorem shiftExact (e : REnv) (k i : Nat) : shiftIndex e k i=semEnv e k i := by
  rcases e with ⟨j,c,b⟩
  cases b <;> by_cases h:j=k <;> simp [shiftIndex,semEnv,insertAt,Alias.replace,h]

theorem enterExact (e : REnv) (k : Nat) : semEnv (enter e k) = lift (semEnv e) k := by
  rcases e with ⟨j,c,b⟩
  cases b with
  | none=>
    change semEnv (enter (j,c,none) k)=lift (insertAt j c) k
    rw [liftInsert]
    by_cases h:j=k <;> simp [enter,semEnv,raised,h]
  | some i=>
    change semEnv (enter (j,c,some i) k)=lift (Alias.replace j c i) k
    rw [Alias.pushed]
    by_cases h:j=k <;> simp [enter,semEnv,raised,h]

theorem underExact (e : REnv) (k : Nat) : semEnv (underEnv e k)=under (semEnv e) k := by
  cases k with
  | zero=>rfl
  | succ k=>exact enterExact e k

def renSpec : Spec REnv Ty where
  ground _ := .ground
  var e i := .var (shiftIndex e 0 i)
  arr _ a b := .arr a b
  allEnv := enter
  all _ j a := .all j a
  appEnv := underEnv
  app e j f a := .app j (shiftIndex e (j+1) f) a

theorem renExact (e : REnv) (a : Ty) : fold renSpec e a=rename (semEnv e) a := by
  induction a generalizing e with
  | ground=>rfl
  | var i=>simp [fold,renSpec,rename,shiftExact]
  | arr a b ia ib=>
    change Ty.arr (fold renSpec e a) (fold renSpec e b)=_
    rw [ia,ib]; rfl
  | all j a ih=>
    change Ty.all j (fold renSpec (enter e j) a)=_
    rw [ih,enterExact]; rfl
  | app j f a ih=>
    change Ty.app j (shiftIndex e (j+1) f) (fold renSpec (underEnv e j) a)=_
    rw [ih,shiftExact,underExact]; rfl

theorem shiftPrim : Primrec (fun p : REnv×Nat×Nat=>shiftIndex p.1 p.2.1 p.2.2) := by
  let X := REnv×Nat×Nat
  let e : Primrec (fun p : X=>p.1) := Primrec.fst
  let j := Primrec.fst.comp e
  let c := Primrec.fst.comp (Primrec.snd.comp e)
  let b := Primrec.snd.comp (Primrec.snd.comp e)
  let k : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  let i : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  have hnone : Primrec (fun p : X=>if p.1.2.1≤p.2.2 then p.2.2+1 else p.2.2) :=
    Primrec.ite (Primrec.nat_le.comp c i) (Primrec.succ.comp i) i
  have hsome : Primrec (fun p : X×Nat=>if p.1.1.2.1=p.1.2.2 then p.2 else lower p.1.1.2.1 p.1.2.2) :=
    Primrec.ite (Primrec.eq.comp (c.comp Primrec.fst) (i.comp Primrec.fst)) Primrec.snd
      (Primrec.ite (Primrec.nat_lt.comp (c.comp Primrec.fst) (i.comp Primrec.fst)) (Primrec.pred.comp (i.comp Primrec.fst)) (i.comp Primrec.fst))
  exact (Primrec.ite (Primrec.eq.comp j k) (Primrec.option_casesOn b hnone hsome.to₂) i).of_eq fun p=>by
    unfold shiftIndex
    split <;> try rfl
    cases p.1.2.2 <;> rfl

theorem enterPrim : Primrec₂ enter := by
  let X := REnv×Nat
  let e : Primrec (fun p : X=>p.1) := Primrec.fst
  let j := Primrec.fst.comp e
  let c := Primrec.fst.comp (Primrec.snd.comp e)
  let b := Primrec.snd.comp (Primrec.snd.comp e)
  let k : Primrec (fun p : X=>p.2) := Primrec.snd
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp j k) (j.pair ((Primrec.succ.comp c).pair (Primrec.option_map b (Primrec.succ.comp Primrec.snd).to₂))) e)

theorem underEnvPrim : Primrec₂ underEnv :=
  Primrec₂.mk (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst
    (enterPrim.comp Primrec.fst (Primrec.pred.comp Primrec.snd)))

theorem renEffective : Effective renSpec := by
  constructor
  · exact Computable.const _
  · exact (Primrec₂.mk (varPrim.comp (shiftPrim.comp (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))))).to_comp
  · exact (arrPrim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp
  · exact enterPrim.to_comp
  · exact (allPrim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp
  · exact underEnvPrim.to_comp
  · exact (appPrim.comp ((Primrec.fst.comp Primrec.snd).pair
      ((shiftPrim.comp (Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to_comp

theorem renameComputable : Computable₂ (fun e a=>rename (semEnv e) a) :=
  Computable₂.mk ((foldComputable renSpec renEffective).of_eq fun p=>renExact p.1 p.2)

theorem bumpComputable : Computable₂ (fun j a=>rename (bump j) a) := by
  refine Computable₂.mk <| ((renameComputable.comp
    (Computable.fst.pair (Computable.const (0,none))) Computable.snd)).of_eq ?_
  intro p
  congr 1
  funext k i
  simp [semEnv,insertAt,bump]

theorem namedInstComputable : Computable (fun p : Nat×Nat×Nat×Ty=>inst p.1 p.2.1 (Alias.long p.1 p.2.2.1) p.2.2.2) := by
  refine (renameComputable.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.option_some.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
    (Computable.snd.comp (Computable.snd.comp Computable.snd))).of_eq ?_
  intro p
  rw [Alias.resolved]
  rfl

#print axioms renameComputable
#print axioms bumpComputable
#print axioms namedInstComputable
end NativeQuery.SourceTypeRename
