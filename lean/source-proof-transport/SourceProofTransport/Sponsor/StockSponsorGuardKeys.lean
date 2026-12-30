import SourceProofTransport.Sponsor.StockSponsorInstalled
/-!
**Search terms** · primitive recursive guard selector | physical sorted key |
source variable tariff | finite Number witness | original guard index |
per-sort de Bruijn guard ownership
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockLogicalInput23 (GuardKey GuardRequest GuardBasis variableKey keyIndex guardKeys provideGuard)
open StockLazyUnifiedFront (Guard)
open StockSourceGuardTotal (K)
open StockLazyUnifiedGuardPublish (GuardBody variableFormula)
open StockIndexedUnifiedGuardSelector (chooseGuardBody variableCandidate)
open StockTheoryLeafEnvelope (nominal Binder)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (prepareNumber)
open RichGentzen.Internal (CutTree)


instance : Pack GuardKey := ⟨fun q => code (q.sort,q.index)⟩

def Rep.GuardKey_mk {s : X → SortTy} (z : Rep u s) (i : Rep u v) :
    Rep u (fun x => GuardKey.mk (s x) (v x)) := ⟨(z.pair i).out⟩

def Rep.isSome [Pack A] {a : X → Option A} (p : Rep u a) :
    Rep u (fun x => (a x).isSome) :=
  ⟨(p.out.pick (Static.K 0) (Static.K 0) (Static.K 1)).change (by
    intro x; cases a x with
    | none => rfl
    | some b =>
      rw [show code (Option.some b) = code b + 1 from rfl,ite_eq_right (Nat.succ_ne_zero _)]; rfl)⟩

def Rep.StockLogicalInput23_guardKeys {c : X → Ctx} (p : Rep u c) :
    Rep u (fun x => guardKeys (c x)) :=
  ⟨p.Scope_keys.out.change (by
    intro x
    simp only [list_code,guardKeys,Scope.keys,List.map_flatMap,List.map_map,Function.comp_def]
    rfl)⟩

namespace Port

def coord (q : GuardKey) (xs : List GuardKey) :=
  xs.foldr (fun p n => if q = p then 0 else n+1) 0

theorem located {q : GuardKey} {xs : List GuardKey} {i : Nat} (h : keyIndex q xs = some i) :
    coord q xs = i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons p xs ih =>
    by_cases e : q = p
    · simp only [keyIndex,ite_eq_left e,Option.some.injEq] at h
      simp [coord,e,← h]
    · simp only [keyIndex,ite_eq_right e,Option.map_eq_some_iff] at h
      obtain ⟨i,h,rfl⟩ := h
      simpa [coord,e] using congrArg Nat.succ (ih h)

theorem key_inj : Function.Injective (code : GuardKey → Nat) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have e := congrArg decode (show encode s.level i = encode t.level j from h)
  simp only [decoded,Prod.mk.injEq] at e
  rw [SortTy.level_injective e.1,e.2]

def varDigit (t : NumTm) := variableKey (.num t)

def fromNumeral {t : X → NumTm} (p : Rep u t) :
    Rep u (fun x => varDigit (t x)) := by
  let h := Rep.item (A:=Nat) u
  have q := NumFold.read (fun _ i => some (GuardKey.mk .nat i)) none
    (fun _ => none) (fun _ _ => none) (fun _ _ => none)
    (Rep.sortNat.GuardKey_mk h).some Rep.none Rep.none Rep.none p
  exact q.change (by intro x; cases t x <;> rfl)

def variableRules : TmRec.Rules (fun t (_ : Nat) => variableKey t) where
  numCase _ p := (fromNumeral p).finish
  setVarCase _ s i := (s.sortSet.GuardKey_mk i).some.finish

def digit : Tm → NumTm
  | .num t => t
  | .setVar .. => .zero

def digitRules : TmRec.Rules (fun t (_ : Nat) => digit t) where
  numCase _ p := p.finish
  setVarCase _ _ _ := (Rep.fixed NumTm.zero).finish

end Port

def Rep.Port_coord {q : X → GuardKey} {l : X → List GuardKey} (h : Rep u q) (p : Rep u l) :
    Rep u (fun x => Port.coord (q x) (l x)) := by
  let w := Rep.ofInput (id : (GuardKey × GuardKey) × Nat → (GuardKey × GuardKey) × Nat)
  let data := Rep.tabulate (fun x t => (q x,t)) p ((h.param GuardKey).pair (Rep.item u))
  have f := Rep.foldRight (fun t j => if t.1 = t.2 then 0 else j+1)
    (w.first.first.pick Port.key_inj w.first.second (Rep.K 0) (w.second.sum (Rep.K 1)))
    data (Rep.K 0)
  exact f.change (fun _ => by simp only [Port.coord,List.foldr_map])

def Rep.StockLogicalInput23_variableKey {t : X → Tm} (h : Rep u t) :
    Rep u (fun x => variableKey (t x)) :=
  TmRec.applyAt Port.variableRules h (Rep.K 0)
def Rep.Port_digit {t : X → Tm} (h : Rep u t) : Rep u (fun x => Port.digit (t x)) :=
  TmRec.applyAt Port.digitRules h (Rep.K 0)

def Rep.StockTheoryNatCovKits_selfLayout {ν : X → Names} {c : X → Ctx}
    (nm : Rep (fun z : Nat × X => encode z.1 (u z.2)) (fun z => ν z.2 .nat z.1))
    (p : Rep u c) (n : Rep u v) :
    Rep u (fun x => selfLayout (ν x) (c x) (v x)) :=
  Rep.tabulate _ (p.Ctx_depth Rep.sortNat).List_range
    (nm.Basis_mk ((n.param Nat).sum (Rep.item u)) nm.Line_refl)

#print axioms Rep.StockLogicalInput23_variableKey
#print axioms Rep.Port_coord
end StockSponsor.Static
