import FiniteOrderCollapsing.Lazy.CostPositions
import FiniteOrderCollapsing.Lazy.LazyFlat
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open LazyMajorant StructuralMajorant OrdinalAnalysis
open StructuralTrace (Tag)
universe u

structure SupportAssignment (A : RelationalOrder.{u}) (n : Nat) where
  value : Nat→A.Carrier
  strict : ∀ i j,i<n→j<n→i<j→A.lt (value i) (value j)

def SupportAssignment.decode {A : RelationalOrder.{u}} {n : Nat} (S : SupportAssignment A n)
    (l : List Nat) (h : StructuralTrace.listOK n l=true) : DecoratedHistory.Alphabet A :=
  ⟨l.map S.value,by
    obtain ⟨hb,hp⟩:=(StructuralTrace.listOKIff _ _).mp h
    exact List.pairwise_map.mpr (hp.imp_of_mem (fun hi hj hij=>S.strict _ _ (hb _ hi) (hb _ hj) hij))⟩

inductive TagDecode {A : RelationalOrder.{u}} {n : Nat} (S : SupportAssignment A n) :
    Tag→(costAlphabet A).Carrier→Prop where
  | fixed (i) : TagDecode S (.fixed i) (fixedTag A i)
  | indices (l) (h : StructuralTrace.listOK n l=true) :
      TagDecode S (.indices l) (listTag A (S.decode l h))

inductive PathDecode {A : RelationalOrder.{u}} {n : Nat} (S : SupportAssignment A n) :
    List Tag→List (costAlphabet A).Carrier→Prop where
  | nil : PathDecode S [] []
  | cons {a b p q} : TagDecode S a b→PathDecode S p q→PathDecode S (a::p) (b::q)

theorem positionFamilyParity (d : CostD) : positionFamily d=isFamily d := by cases d <;> rfl

/-- Decode the exact current raw LazyFlat checker into the already
proved host leaf grammar. Every receipt and list guard is used. -/
theorem checkedDecode {A : RelationalOrder.{u}} {n : Nat} (S : SupportAssignment A n)
    {c : CostD} {p : Path} {r : Receipt} (h : check n c p r=true) :
    ∃ w,PathDecode S (p.map Mark.tag) w ∧ LeafPosition A c w := by
  induction p generalizing c with
  | nil=>exact ⟨[],.nil,.stop h⟩
  | cons a p ih =>
    rcases a with ⟨tag,r'⟩
    simp only [check] at h
    cases ec : child n c ⟨tag,r'⟩ with
    | none=>simp [ec] at h
    | some d=>
      simp only [ec] at h
      rw [lazyChildEq] at ec
      split at ec
      rename_i ok
      · obtain ⟨w,hw,hd⟩:=ih h
        cases tag with
        | fixed i=>
          have hf : positionFamily c=false := by
            rw [positionFamilyParity]
            simpa [tagAllowed] using ok
          exact ⟨fixedTag A i::w,.cons (.fixed i) hw,.fixed hf ec hd⟩
        | indices l =>
          have hpair : isFamily c=true ∧ StructuralTrace.listOK n l=true := by simpa [tagAllowed] using ok
          let l' := S.decode l hpair.2
          have hs : l'.val.length=l.length:=List.length_map _
          have hf : positionFamily c=true:=by rw [positionFamilyParity];exact hpair.1
          have en : next c l'.val.length r'=some d:=by rw [hs];exact ec
          exact ⟨listTag A l'::w,.cons (.indices l hpair.2) hw,.family hf en hd⟩
      · contradiction

#print axioms checkedDecode
end FiniteTrace.LazyFlat
