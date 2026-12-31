import FiniteOrderCollapsing.Lazy.CostRawDecode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open LazyMajorant StructuralMajorant OrdinalAnalysis
open StructuralTrace (Tag)
universe u

structure CrossCorrect {A : RelationalOrder.{u}} {n m : Nat}
    (S : SupportAssignment A n) (T : SupportAssignment A m) (cross : Nat→Nat→Ordering) : Prop where
  lt : ∀ i j,i<n→j<m→cross i j=.lt→A.lt (S.value i) (T.value j)
  eq : ∀ i j,i<n→j<m→cross i j=.eq→S.value i=T.value j

theorem listCmpEqDecode {A : RelationalOrder.{u}} {n m : Nat}
    {S : SupportAssignment A n} {T : SupportAssignment A m} {cross}
    (h : CrossCorrect S T cross) (l k : List Nat)
    (hl : ∀ i∈l,i<n) (hk : ∀ j∈k,j<m) (he : StructuralTrace.listCmp cross l k=.eq) :
    l.map S.value=k.map T.value := by
  induction l generalizing k with
  | nil=>cases k <;> simp_all [StructuralTrace.listCmp]
  | cons i l ih =>
    cases k with
    | nil=>simp [StructuralTrace.listCmp] at he
    | cons j k =>
      simp only [StructuralTrace.listCmp] at he
      cases e : cross i j <;> simp [e] at he
      have heq:=h.eq i j (hl _ List.mem_cons_self) (hk _ List.mem_cons_self) e
      simp only [List.map_cons,heq,ih k (fun a ha=>hl a (List.mem_cons_of_mem _ ha))
        (fun a ha=>hk a (List.mem_cons_of_mem _ ha)) he]

theorem listCmpLtDecode {A : RelationalOrder.{u}} {n m : Nat}
    {S : SupportAssignment A n} {T : SupportAssignment A m} {cross}
    (h : CrossCorrect S T cross) (l k : List Nat)
    (hl : ∀ i∈l,i<n) (hk : ∀ j∈k,j<m) (he : StructuralTrace.listCmp cross l k=.lt) :
    List.Lex A.lt (l.map S.value) (k.map T.value) := by
  induction l generalizing k with
  | nil=>
    cases k with
    | nil=>simp [StructuralTrace.listCmp] at he
    | cons j k=>exact .nil
  | cons i l ih =>
    cases k with
    | nil=>simp [StructuralTrace.listCmp] at he
    | cons j k =>
      simp only [StructuralTrace.listCmp] at he
      cases e : cross i j <;> simp [e] at he
      · exact .rel (h.lt i j (hl _ List.mem_cons_self) (hk _ List.mem_cons_self) e)
      · have heq:=h.eq i j (hl _ List.mem_cons_self) (hk _ List.mem_cons_self) e
        change List.Lex A.lt (S.value i::l.map S.value) (T.value j::k.map T.value)
        rw [heq]
        exact .cons (ih k (fun a ha=>hl a (List.mem_cons_of_mem _ ha)) (fun a ha=>hk a (List.mem_cons_of_mem _ ha)) he)

theorem tagCmpEqDecode {A : RelationalOrder.{u}} {n m : Nat}
    {S : SupportAssignment A n} {T : SupportAssignment A m} {cross}
    (h : CrossCorrect S T cross) {a b : Tag} {x y : (costAlphabet A).Carrier}
    (ha : TagDecode S a x) (hb : TagDecode T b y) (he : StructuralTrace.tagCmp cross a b=.eq) : x=y := by
  cases ha with
  | fixed i =>
    cases hb with
    | fixed j =>
      have he':i=j:=Nat.compare_eq_eq.mp he
      subst j; rfl
    | indices=>contradiction
  | indices l hl =>
    cases hb with
    | fixed=>contradiction
    | indices k hk =>
      simp only [StructuralTrace.tagCmp] at he
      cases e : Ord.compare l.length k.length <;> simp [e] at he
      have heq:=listCmpEqDecode h l k ((StructuralTrace.listOKIff _ _).mp hl).1
        ((StructuralTrace.listOKIff _ _).mp hk).1 he
      exact congrArg (listTag A) (Subtype.ext heq)

theorem tagCmpLtDecode {A : RelationalOrder.{u}} {n m : Nat}
    {S : SupportAssignment A n} {T : SupportAssignment A m} {cross}
    (h : CrossCorrect S T cross) {a b : Tag} {x y : (costAlphabet A).Carrier}
    (ha : TagDecode S a x) (hb : TagDecode T b y) (he : StructuralTrace.tagCmp cross a b=.lt) :
    (costAlphabet A).lt x y := by
  cases ha with
  | fixed i =>
    cases hb with
    | fixed j =>
      exact .right _ (Nat.compare_eq_lt.mp he)
    | indices=>exact .left _ _ ⟨rfl,rfl⟩
  | indices l hl =>
    cases hb with
    | fixed=>contradiction
    | indices k hk =>
      simp only [StructuralTrace.tagCmp] at he
      cases e : Ord.compare l.length k.length <;> simp [e] at he
      · exact .right _ (Or.inl (by simpa [SupportAssignment.decode] using (Nat.compare_eq_lt.mp e)))
      · apply PSigma.Lex.right
        exact Or.inr ⟨by simpa [SupportAssignment.decode] using (Nat.compare_eq_eq.mp e),
          listCmpLtDecode h l k ((StructuralTrace.listOKIff _ _).mp hl).1
            ((StructuralTrace.listOKIff _ _).mp hk).1 he⟩

def tagsCmp (cross : Nat→Nat→Ordering) : List Tag→List Tag→Ordering
  | [],[]=>.eq
  | [],_::_=>.lt
  | _::_,[]=>.gt
  | a::p,b::q=>match StructuralTrace.tagCmp cross a b with
    | .lt=>.lt
    | .gt=>.gt
    | .eq=>tagsCmp cross p q

theorem rawPathCmpTags (cross : Nat→Nat→Ordering) (p q : Path) :
    StructuralTrace.pathCmp cross (erase p) (erase q)=tagsCmp cross (p.map Mark.tag) (q.map Mark.tag) := by
  induction p generalizing q with
  | nil=>cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil=>rfl
    | cons b q=>
      simp only [erase,List.map_cons,StructuralTrace.pathCmp,tagsCmp]
      have h := ih q
      simp only [erase] at h
      rw [h]
      rfl

theorem tagsCmpLtDecode {A : RelationalOrder.{u}} {n m : Nat}
    {S : SupportAssignment A n} {T : SupportAssignment A m} {cross}
    (h : CrossCorrect S T cross) {p q : List Tag} {w v : List (costAlphabet A).Carrier}
    (hp : PathDecode S p w) (hq : PathDecode T q v) (he : tagsCmp cross p q=.lt) :
    List.Lex (costAlphabet A).lt w v := by
  induction hp generalizing q v with
  | nil =>
    cases hq with
    | nil=>contradiction
    | cons=>exact .nil
  | cons ha hp ih =>
    cases hq with
    | nil=>contradiction
    | cons hb hq=>
      simp only [tagsCmp] at he
      split at he
      · rename_i e
        exact .rel (tagCmpLtDecode h ha hb e)
      · contradiction
      · rename_i e
        have heq:=tagCmpEqDecode h ha hb e
        rw [heq]
        exact .cons (ih hq he)

theorem ordinaryLexDichotomy (A : RelationalOrder.{u}) {w v : List A.Carrier}
    (h : List.Lex A.lt w v) : A.extensionLex w v ∨ ∃ s,s≠[] ∧ v=w++s := by
  induction h with
  | nil =>exact Or.inr ⟨_,by simp,rfl⟩
  | rel h=>exact Or.inl (Or.inl h)
  | cons h ih =>
    rcases ih with h|⟨s,hs,he⟩
    · exact Or.inl (Or.inr ⟨rfl,h⟩)
    · exact Or.inr ⟨s,hs,by simp [he]⟩

/-- The current raw literal path comparison strictly decreases in the
checked decoded host order, for every exact support interpretation. -/
theorem actualRawStrict {A : RelationalOrder.{u}} {n m : Nat} {c : CostD}
    {S : SupportAssignment A n} {T : SupportAssignment A m} {cross}
    (h : CrossCorrect S T cross) {p q : Path} {w v : List (costAlphabet A).Carrier}
    (hp : PathDecode S (p.map Mark.tag) w) (hq : PathDecode T (q.map Mark.tag) v)
    (hw : LeafPosition A c w) (hv : LeafPosition A c v)
    (he : StructuralTrace.pathCmp cross (erase p) (erase q)=.lt) :
    (costPositionOrder A c).lt ⟨w,hw⟩ ⟨v,hv⟩ := by
  rw [rawPathCmpTags] at he
  have hlex:=tagsCmpLtDecode h hp hq he
  rcases ordinaryLexDichotomy _ hlex with h|⟨s,hs,he⟩
  · exact h
  · subst v
    exact False.elim (hs (hw.noExtension hv))

#print axioms actualRawStrict
end FiniteTrace.LazyFlat
