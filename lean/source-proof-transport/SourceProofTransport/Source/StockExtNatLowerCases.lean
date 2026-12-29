import SourceProofTransport.Source.StockLowerNatDiagonal

/-! Convert exact guarded Nat descriptor ports to the actual scheduler's
typed and solved leaf certificates, still before solving enclosing Ext. -/
namespace StockExtNatLowerCases
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill StockBucketTinyProof

theorem read (k : Nat) (x y : E) (C : Br) (i j : Nat) (hk : 1 < k)
    (wellC : well k C = true)
    (xOK : OK k [] x (.obj 0)) (yOK : OK k [] y (.obj 0))
    (fromP : C[i]? = some (pos (.equality .nat x y)))
    (toP : C[j]? = some (neg (.equality .nat x y))) :
    let q : Request := ⟨.nat,.relation,.read x y i,C,j⟩
    TypedRequest k q ∧ ∃ p, NatPremises k q p := by
  let q : Request := ⟨.nat,.relation,.read x y i,C,j⟩
  let goal := E.equality .nat x y
  obtain ⟨p,returned,audit⟩ := StockLowerNatRead.readMaterial x y C i j hk wellC xOK yOK fromP toP
  exact ⟨⟨wellC,⟨x,y,goal,rfl,rfl,xOK,yOK,toP⟩⟩,
    p,⟨(by omega),rfl,⟨x,y,goal,rfl,rfl,decide_eq_true toP⟩,returned,audit⟩⟩

theorem there (k : Nat) (x y : E) (C : Br) (i j : Nat) (hk : 1 < k)
    (wellC : well k C = true) (yOK : OK k [] y (.obj 0))
    (fromP : C[i]? = some (pos (.equality .nat x y)))
    (toP : C[j]? = some (neg (.number y))) :
    let q : Request := ⟨.nat,.good,StockLowerNatDiagonal.there x y i,C,j⟩
    TypedRequest k q ∧ ∃ p, NatPremises k q p := by
  let q : Request := ⟨.nat,.good,StockLowerNatDiagonal.there x y i,C,j⟩
  let goal := E.number y
  have endpoints : q.d.ends = some (y,y) := by simp [q,StockLowerNatDiagonal.there,Desc.ends]
  obtain ⟨p,returned,audit⟩ := StockLowerNatDiagonal.thereMaterial x y C i j hk wellC yOK fromP toP
  exact ⟨⟨wellC,⟨y,y,goal,endpoints,rfl,yOK,yOK,toP⟩⟩,
    p,⟨(by omega),rfl,⟨y,y,goal,endpoints,rfl,decide_eq_true toP⟩,returned,audit⟩⟩

end StockExtNatLowerCases
