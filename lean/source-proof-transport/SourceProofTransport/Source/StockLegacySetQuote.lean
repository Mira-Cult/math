import SourceProofTransport.Source.StockLegacyNumericQuote

/-! Fixed shell census of the actual historical positive rank read.
Proof constructors in holes are never consulted by the quote. -/
namespace StockLegacySetQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelation StockLegacySetRefute StockLegacyNumericQuote

def skTrees : Sketch → Nat
  | .ready t => trees t
  | .hole _ => 0
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => 1+skTrees p
  | .andF _ _ p q => 1+skTrees p+skTrees q

def skLines : Sketch → Nat
  | .ready t => lines t
  | .hole _ => 0
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => skLines p
  | .andF _ _ p q => skLines p+skLines q

theorem moveConstant {t : SortTy} {x y a b : E} {i off : Nat} {rev : Bool}
    {q : Desc} {C : Br} {p : Tree} {s : Sketch}
    (hit : C[off+i]? = some (pos (.equality (.set t) x y)))
    (ready : move t (.read x y i) off a b q rev C (fun _ => some (.ready p)) = some s) :
    skTrees s = 10+trees p ∧ skLines s = lines p := by
  have found : atPort C (off+i) (pos (.equality (.set t) x y)) = true := decide_eq_true hit
  rw [move.eq_1,found] at ready
  cases rev <;> simp [opening,openIff,useMethod,bind,Option.bind,pure] at ready
  all_goals
    subst s
    simp [skTrees,skLines,impT',trees,lines]
    <;> omega

theorem reads {k : Nat} {r : Request} {t : SortTy} {s : Sketch}
    (h : StockLegacyReadClosure.Read k r) (sort : r.sort = .set t)
    (exact : prepare k r = some s) :
    skTrees s = 34 ∧ skLines s = 0 := by
  obtain ⟨x,y,i,d,mode,_,_,pos',neg'⟩ := h.witness
  rw [sort] at pos' neg'
  have dst : atPort r.roof r.negativePort (neg (.equality (.set t) x y)) = true :=
    decide_eq_true neg'
  simp only [prepare,sort,d,Desc.ends,mode,goal,bind,Option.bind,dst,Bool.not_true] at exact
  change setRefute t r x y = some s at exact
  let J : CodeRoof := ⟨t,x,y,r.roof⟩
  let eL := move t (.read x y i) (J.L.length-J.C.length) J.a J.b J.readPair false J.L
    (fun _ => some (.ready (.clash y J.b)))
  let eR := move t (.read x y i) (J.R.length-J.C.length) J.a J.b J.readPair true J.R
    (fun _ => some (.ready (.clash x J.a)))
  unfold setRefute at exact
  rw [d] at exact
  let combined (l rr : Sketch) : Sketch :=
    .fresh t.level (.all t.level J.m) (bound J.C) (.fresh t.level J.openA (bound J.D)
      (impF' J.z J.I (.andF J.f J.g (impF' J.fa J.gb l) (impF' J.gb J.fa rr))))
  change (eL.bind (fun l => eR.bind (fun rr => some (combined l rr)))) = _ at exact
  cases pass : eL with
  | none => simp [pass] at exact
  | some l =>
    rw [pass] at exact
    change eR.bind _ = _ at exact
    cases pass' : eR with
    | none => simp [pass'] at exact
    | some rr =>
      rw [pass'] at exact
      have eq := Option.some.inj exact
      subst s
      have hitL : J.L[J.L.length-J.C.length+i]? = some (pos (.equality (.set t) x y)) := by
        obtain ⟨P,g⟩ := J.leftPrefix
        rw [g,show (P++J.C).length-J.C.length = P.length by simp,StockPreparedNatPair.hereOrOld]
        exact pos'
      have hitR : J.R[J.R.length-J.C.length+i]? = some (pos (.equality (.set t) x y)) := by
        obtain ⟨P,g⟩ := J.rightPrefix
        rw [g,show (P++J.C).length-J.C.length = P.length by simp,StockPreparedNatPair.hereOrOld]
        exact pos'
      have L := moveConstant hitL pass
      have R := moveConstant hitR pass'
      have Lt : skTrees l = 11 := L.1
      have Rt : skTrees rr = 11 := R.1
      have Ll : skLines l = 0 := L.2
      have Rl : skLines rr = 0 := R.2
      simp [combined,impF',skTrees,skLines,Lt,Rt,Ll,Rl]

end StockLegacySetQuote
