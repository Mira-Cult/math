import NativeQueryComputability.SourceEventComputable
import GradedClocks.Internal.ApertureTierFamilyGuard

/-! Finite defunctionalization of the two source renamings traversed
by Exchange.change. These tags exactly represent the original
forSet and two links, and closure under every finite-order binder. -/
namespace NativeQuery.SourceExchangeEnvironment
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Rename lift lower)
open NativeQuery.SourceTypeRename
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped NativeQuery.AddressedTypeCoding
open Aperture.ComputabilityBridge.CanonicalStockCoding

-- target set sort, cutoff, optional replacement name. A gap
-- inserts a variable at the cutoff; a replacement removes it.
abbrev Env := SortTy×Nat×Option Nat

def interpret (p : Env) : Rename := match p.2.2 with
  | none=>Aperture.Tier.Alias.gap p.1.level p.2.1
  | some i=>Aperture.Tier.Alias.replace p.1.level p.2.1 i

def applyFormula (p : Env) (a : Fm) : Fm := match p.2.2 with
  | none=>a.lift (.set p.1) p.2.1
  | some i=>a.subst (.set p.1) p.2.1 (.setVar p.1 i)

def below (p : Env) (s : SortTy) : Env :=
  if s=.set p.1 then (p.1,p.2.1+1,p.2.2.map Nat.succ) else p

theorem interpretFormula (p : Env) (a : Fm) : applyFormula p a=act (interpret p) a := by
  rcases p with ⟨t,k,i⟩
  cases i
  · exact lifted t a k
  · exact plugged t a k _

theorem belowExact (p : Env) (s : SortTy) : interpret (below p s)=Over (interpret p) s := by
  rcases p with ⟨t,k,i⟩
  cases s with
  | nat=>rfl
  | set u=>
    cases i with
    | none=>
      change interpret (below (t,k,none) (.set u))=lift (Aperture.Tier.Alias.gap t.level k) u.level
      rw [Aperture.Tier.Alias.gapLift]
      by_cases e:u=t
      · subst u; simp [below,interpret,Aperture.Tier.raised]
      · have ne : t.level≠u.level:=fun h=>e (SortTy.level_injective h.symm)
        simp [below,interpret,Aperture.Tier.raised,e,ne]
    | some i=>
      change interpret (below (t,k,some i) (.set u))=lift (Aperture.Tier.Alias.replace t.level k i) u.level
      rw [Aperture.Tier.Alias.pushed]
      by_cases e:u=t
      · subst u; simp [below,interpret,Aperture.Tier.raised]
      · have ne : t.level≠u.level:=fun h=>e (SortTy.level_injective h.symm)
        simp [below,interpret,Aperture.Tier.raised,e,ne]

-- Represent the initial and extended links with literal renaming data.
abbrev PairEnv := Env×Env
def forSetEnv (t : SortTy) (i j : Nat) : PairEnv := ((t,0,some i),(t,0,some j))
def twoEnv (t : SortTy) : PairEnv := ((t,0,none),(t,1,none))
def belowPair (p : PairEnv) (s : SortTy) : PairEnv := (below p.1 s,below p.2 s)

theorem forSetExact {c : Ctx} (t : SortTy) (h : c.allows (.set t)=true) (i j : Nat)
    (hi : i<c.depth (.set t)) (hj : j<c.depth (.set t)) :
    Exchange.Link (c.push (.set t)) c (equation t i j) (interpret (forSetEnv t i j).1) (interpret (forSetEnv t i j).2) :=
  Exchange.forSet t h hi hj

theorem twoExact (c : Ctx) (t : SortTy) (h : c.allows (.set t)=true) :
    Exchange.Link (c.push (.set t)) ((c.push (.set t)).push (.set t)) (equation t 1 0)
      (interpret (twoEnv t).1) (interpret (twoEnv t).2) := Exchange.two c t h

theorem belowPairExact {d c : Ctx} {e : Fm} {p : PairEnv}
    (h : Exchange.Link d c e (interpret p.1) (interpret p.2)) (s : SortTy) (ok : d.allows s=true) :
    Exchange.Link (d.push s) (c.push s) (e.lift s 0)
      (interpret (belowPair p s).1) (interpret (belowPair p s).2) := by
  rw [belowPair,belowExact,belowExact]
  exact h.under s ok

theorem setPrim : Primrec (fun t:SortTy=>SortTy.set t) := Primrec.encode_iff.mp (Primrec.succ.comp Primrec.encode)
theorem setVarPrim : Primrec₂ Tm.setVar := by
  apply Primrec₂.encode_iff.mp
  exact Aperture.ComputabilityBridge.pairPrim.comp (Primrec.succ.comp (Primrec.encode.comp Primrec.fst)) Primrec.snd

theorem applyFormulaPrim : Primrec₂ applyFormula := by
  let X := Env×Fm
  let ht : Primrec (fun p:X=>p.1.1) := Primrec.fst.comp Primrec.fst
  let hc : Primrec (fun p:X=>p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let hi : Primrec (fun p:X=>p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  let ha : Primrec (fun p:X=>p.2) := Primrec.snd
  have h1 := liftPrim.comp ((setPrim.comp ht).pair (hc.pair ha))
  have h2 := substPrim.comp ((setPrim.comp (ht.comp Primrec.fst)).pair
    ((hc.comp Primrec.fst).pair ((setVarPrim.comp (ht.comp Primrec.fst) Primrec.snd).pair (ha.comp Primrec.fst))))
  exact Primrec₂.mk ((Primrec.option_casesOn hi h1 h2.to₂).of_eq fun p=>by rcases p with ⟨⟨t,k,i⟩,a⟩; cases i <;> rfl)

theorem belowPrim : Primrec₂ below := by
  let X := Env×SortTy
  let he : Primrec (fun p:X=>p.1) := Primrec.fst
  let ht := Primrec.fst.comp he
  let hc := Primrec.fst.comp (Primrec.snd.comp he)
  let hi := Primrec.snd.comp (Primrec.snd.comp he)
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp Primrec.snd (setPrim.comp ht))
    (ht.pair ((Primrec.succ.comp hc).pair (Primrec.option_map hi (Primrec.succ.comp Primrec.snd).to₂))) he)

#print axioms applyFormulaPrim
#print axioms belowPrim
#print axioms interpretFormula
#print axioms belowPairExact
end NativeQuery.SourceExchangeEnvironment
