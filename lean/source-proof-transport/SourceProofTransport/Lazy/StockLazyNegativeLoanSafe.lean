import SourceProofTransport.Lazy.StockLazyNegativeLoanFlow
import SourceProofTransport.Lazy.StockLazyLexSafe

set_option warningAsError true

namespace StockLazyNegativeLoanSafe
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockReadyMath (rootBeta Zig)
open StockReadyAll (Value PCore PHead)
open StockArithmeticTerminal (badRoof badPositive)
open StockLazyLexSafe (denial)
open StockLazyNegativeLoan (flow atHead)

def headsDenial {k : Nat} {C : Frame} {m : Signed} :
    StockReadyAll.ViewOf k C m → Bool :=
  match m with
  | .pos _ => fun d => denial d.head.value
  | .neg _ => fun _ => false

theorem signedHeadDenial_gen {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) :
    headsDenial (StockReadyAll.signedView v) = denial v := by
  cases v <;> try rfl
  case neutral => cases m <;> rfl
  case castP z w => exact signedHeadDenial_gen w
termination_by structural v

theorem signedHeadDenial {k : Nat} {C : Frame} {a : E} (v : Value k C (pos a)) :
    denial (StockReadyAll.signedView v).head.value = denial v :=
  signedHeadDenial_gen v

theorem denialCoreTransport {k : Nat} {C : Frame} {x y : E}
    (e : x = y) (p : PCore k C x) :
    denial ((e ▸ p : PCore k C y).value) = denial p.value := by cases e; rfl

theorem noCore {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (p : PCore k C a) (z : Zig rootBeta a (.neg b) n) (safe : denial p.value = false) : False := by
  have e := StockReadyAll.rigidEq z p.rigid rfl
  have t := denialCoreTransport e p
  let p' := (e ▸ p : PCore k C (E.neg b))
  have q : denial p'.value = true := by cases p'; rfl
  have f : true = false := q.symm.trans (t.trans safe)
  contradiction

/-- Conditional exact exhaustion of old positive receiver heads after
a genuine NegOut. The non-deny hypothesis is the actual original
lexical-read invariant, not a hypothesis that the result is some. -/
theorem atHead_total {R : Root} {k : Nat} {C F : Frame} {site : Site} {b a : E} {n m : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (path : Zig rootBeta a (.neg b) m) (h : PHead k C a)
    (old : badRoof (bracket C) = true) (safe : denial h.value = false) :
    (atHead x z path h).isSome = true := by
  cases h with
  | neutral q => exact False.elim (badPositive old _ q.mem)
  | suspend K env => rfl
  | posOut q => rfl
  | specOut t ht q => rfl
  | core p => exact False.elim (noCore p path safe)

theorem flow_total_ofLexical {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (w : Value k C (pos (.neg b))) (old : badRoof (bracket C) = true)
    (safe : denial w = false) : (flow x z w).isSome = true := by
  let d := StockReadyAll.signedView w
  unfold flow
  rw [Option.isSome_map]
  exact atHead_total x z d.path d.head old ((signedHeadDenial w).trans safe)

theorem originalNotT_safe {k : Nat} {C F : Frame} {a : E} {r : Role}
    (g : StockReadyAll.Env k C F) (safe : StockLazyLexSafe.Safe g)
    (read : Read F r (pos (.neg a))) :
    denial (g.read read) = false := StockLazyLexSafe.readSafe g read safe


theorem flow_total_fromLexicalRead {R : Root} {k : Nat} {C F D : Frame} {site : Site} {b : E}
    {n : Nat} {l : Role} (x : StockLazyReadyAllR.Captured R k C F site)
    (z : Zig rootBeta b (.all x.s x.a) n) (g : StockReadyAll.Env k C D)
    (q : Read D l (pos (.neg b))) (safe : StockLazyLexSafe.Safe g)
    (old : badRoof (bracket C) = true) : (flow x z (g.read q)).isSome = true :=
  flow_total_ofLexical x z (g.read q) old (originalNotT_safe g safe q)

#print axioms flow_total_ofLexical
end StockLazyNegativeLoanSafe
