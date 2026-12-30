import SourceProofTransport.Source.StockNumberProfilePrepared
import SourceProofTransport.Source.StockTermFillCost

/-! Exact scalar of the two Number support paths actually admitted by
the new term-relation dispatcher: oriented old anchor or authored term.
This count uses the incoming line's code, never its checked proof value. -/
namespace StockNumSupportQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf
open StockNumberProfileCore (cost)
open StockLegacyNumericQuote (trees lines lineNodes identityNumber identityTester)
open StockPALeavesSymbolicThree (numberFrom moveClose impF impT)

def quote (dest : E) : NumSupport → Nat
  | .old src _ d => if src = dest then 54 else 66+lineNodes d
  | .term t => StockNumberProfilePrepared.quote t.decode t.basis t.authored

theorem moved (C : Br) (a b : E) (d : Line) :
    cost (numberFrom C a b d) = 66+lineNodes d := by
  simp [cost,numberFrom,moveClose,impF,impT,trees,lines,
    (identityTester _ _).1,(identityTester _ _).2] <;> omega

theorem exact {k} {v : NumSupport} {dest : E} {C : Br} {p : Tree}
    (accepted : v.solve k dest C = some p) : cost p = quote dest v := by
  cases v with
  | old src i d =>
    simp only [NumSupport.solve] at accepted
    split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · split at accepted
        · rename_i same
          have h := Option.some.inj accepted
          subst p
          simp [quote,same,cost,(identityNumber _ _).1,(identityNumber _ _).2]
        · rename_i differ
          have h := Option.some.inj accepted
          subst p
          simpa [quote,differ] using moved C src dest d
  | term t =>
    simp only [NumSupport.solve] at accepted
    split at accepted
    · exact StockNumberProfilePrepared.exactCost accepted
    · contradiction

theorem invariant {dest : E} (v : NumSupport) (n : Nat) :
    quote dest (v.raise n) = quote dest v := by
  cases v with
  | old => rfl
  | term t =>
    have a (ν : Names) (L : StockScopedLinkedNumber.Layout) (T : NumTm) :
        ∀ q (j : Nat),
          StockNumberProfileAuthored.authored ν (L.map (fun b => {b with port := j+b.port})) T q =
          StockNumberProfileAuthored.authored ν L T q := by
      induction T with
      | var i =>
        intro q j
        simp only [StockNumberProfileAuthored.authored,List.getElem?_map]
        cases L[i]? <;> rfl
      | zero => intros; rfl
      | succ u ih =>
        intro q j
        simp only [StockNumberProfileAuthored.authored,ih]
      | add u v iu iv =>
        intro q j
        simp only [StockNumberProfileAuthored.authored,iu,iv]
      | mul u v iu iv =>
        intro q j
        simp only [StockNumberProfileAuthored.authored,iv,StockNumberProfileCore.scaleProfile,iu]
    change 7+StockNumberProfileAuthored.authored t.decode
      (t.basis.map (fun b => {b with port := n+b.port})) t.authored ⟨false,0,5,11⟩ = _
    exact congrArg (7+·) (a t.decode t.basis t.authored ⟨false,0,5,11⟩ n)


#print axioms exact
#print axioms invariant
end StockNumSupportQuote
