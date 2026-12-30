import SourceProofTransport.Source.StockTermMoveQuote

/-! Exact current set-refute outer material and fanout; term preparation
does not execute its lower requests. Constructor/slot growth excludes
target proof bytes and still needs separately priced signed-roof scans. -/
namespace StockTermRefuteQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermFillCost StockTermMoveQuote
open StockLegacyNumericQuote (trees lines)

def descNodes : Desc → Nat
  | .sym p => 1+descNodes p
  | .trans p q => 1+descNodes p+descNodes q
  | _ => 1

theorem raiseNodes (d : Desc) (j : Nat) : descNodes (d.raise j) = descNodes d := by
  induction d <;> simp_all only [Desc.raise,descNodes]

theorem thereNodes (d : Desc) :
    descNodes (.trans (.sym d) d) = 2+2*descNodes d := by
  simp only [descNodes]
  omega

theorem profileBounds (d : Desc) :
    (profile d).shells ≤ 19*descNodes d ∧ (profile d).holes ≤ 2*descNodes d ∧
      (profile d).lines = 0 := by
  induction d <;> simp [profile,descNodes,Meter.add] at * <;> omega

theorem readyClash (x y : E) :
    Constant (fun _ => some (.ready (.clash x y))) ⟨1,0,0⟩ := by
  intro C p h
  cases h
  rfl

def outer (d : Desc) : Meter := Meter.add ⟨14,0,0⟩ ((profile d).add (profile d))

theorem exact (t : SortTy) (r : Request) (x y : E) {p : Sketch}
    (prepared : setRefute t r x y = some p) : meter p = outer r.d := by
  unfold setRefute at prepared
  simp only [bind,Option.bind] at prepared
  split at prepared
  · contradiction
  · rename_i a first
    simp only [] at prepared
    split at prepared
    · contradiction
    · rename_i b second
      have l := moveMeter t r.d _ _ _ _ false (readyClash _ _) _ _ first
      have r' := moveMeter t r.d _ _ _ _ true (readyClash _ _) _ _ second
      have e := Option.some.inj prepared
      subst p
      have tl := congrArg Meter.shells l
      have tr := congrArg Meter.shells r'
      have hl := congrArg Meter.holes l
      have hr := congrArg Meter.holes r'
      have ll := congrArg Meter.lines l
      have lr := congrArg Meter.lines r'
      simp only [meter,Meter.add] at tl tr hl hr ll lr
      simp [meter,outer,Meter.add,impF',skTrees,skLines,holes,tl,tr,hl,hr,ll,lr] <;> omega

theorem bounded (d : Desc) :
    (outer d).shells ≤ 14+38*descNodes d ∧
    (outer d).holes ≤ 4*descNodes d ∧ (outer d).lines = 0 := by
  have b := profileBounds d
  simp only [outer,Meter.add]
  omega

#print axioms exact
#print axioms bounded
end StockTermRefuteQuote
