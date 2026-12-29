import SourceProofTransport.Source.StockIndOriginalGuardTable

/-! Preparatory bounded old Nat roster. The checked allocation follows
the actual List.find? branch and records its exact selected key and row. -/
namespace StockIndInitialNumbers
open Z3Source RichGentzen RichGentzen.Signed StockTheoryLeafEnvelope StockNatMatrixCov
open StockIndOriginalGuardTable StockNatCovNumFrame StockLocalNumberCheck

def select (r : Request) (i : Nat) :=
  (old r).find? (fun g => decide (g.sort = SortTy.nat ∧ g.index = i))

def recipe (r : Request) (i : Nat) : Option Cell := do
  let g ← select r i
  return selfCell g.tag g.fromTail

structure CellSpec (r : Request) (i : Nat) (c : Cell) : Prop where
  l : BasisOK r.context.length r.target c.l
  r' : BasisOK r.context.length r.target c.r
  left : c.l.value = nominal r.scope .nat i
  right : c.r.value = nominal r.scope .nat i
  across : c.across.check r.context.length r.target = true
  oriented : c.across.ends = (c.l.value,c.r.value)

theorem picked {r : Request} (T : Table r) (allow : r.context.allows .nat = true) {i : Nat}
    (bound : i < r.context.depth .nat) : ∃ c, recipe r i = some c ∧ CellSpec r i c := by
  obtain ⟨w,W,T0,I0⟩ := oldFound T .nat i allow bound
  have live : (select r i).isSome := List.find?_isSome.mpr ⟨w,W,decide_eq_true ⟨T0,I0⟩⟩
  let g := (select r i).get live
  have chosen : select r i = some g := Option.eq_some_of_isSome live
  have used : g ∈ old r := List.mem_of_find?_eq_some chosen
  have yes : (fun (q : GuardCell) => decide (q.sort = SortTy.nat ∧ q.index = i)) g = true :=
    List.find?_some (p := fun q : GuardCell => decide (q.sort = SortTy.nat ∧ q.index = i)) chosen
  have key : g.sort = .nat ∧ g.index = i := of_decide_eq_true yes
  have O := allOld T used
  have named : g.tag = nominal r.scope .nat i := by rw [O.tag,key.1,key.2]
  obtain ⟨j,tag⟩ := StockKnownNumberTotal.nominalGround r.scope .nat i
  have fit : 0 < r.context.length := of_decide_eq_true allow
  have a : OK r.context.length [] g.tag (.obj 0) := by rw [named,tag]; exact .p fit
  let n := selfCell g.tag g.fromTail
  have basis : BasisOK r.context.length r.target n.l :=
    ⟨⟨O.lower,O.upper⟩,by
      have e := O.face
      rw [key.1] at e
      exact e,
      decide_eq_true a.check,rfl,a,a⟩
  exact ⟨n,by simp [recipe,chosen,n],basis,basis,named,named,decide_eq_true a.check,rfl⟩

theorem allIndexed {α β : Type} (f : α → Option β) (A : α → β → Prop) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = some y ∧ A x y) :
    ∃ ys, xs.mapM f = some ys ∧
      ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ A x y := by
  induction xs with
  | nil => exact ⟨[],rfl,by intro i x e; simp at e⟩
  | cons x xs ih =>
    obtain ⟨y,e,ha⟩ := h x (List.Mem.head _)
    obtain ⟨ys,rest,report⟩ := ih (fun a z => h a (List.Mem.tail _ z))
    refine ⟨y::ys,by simp [e,rest],?_⟩
    intro i a p
    cases i with
    | zero =>
      have e : x = a := Option.some.inj p
      subst a
      exact ⟨y,rfl,ha⟩
    | succ i => exact report i a p

theorem allNat {r : Request} (T : Table r) (allow : r.context.allows .nat = true) :
    ∃ cells, (List.range (r.context.depth .nat)).mapM (recipe r) = some cells ∧
      ∀ i, i < r.context.depth .nat → ∃ c, cells[i]? = some c ∧ CellSpec r i c := by
  obtain ⟨l,rs,A⟩ := allIndexed (recipe r) (CellSpec r) (List.range (r.context.depth .nat))
    (fun i h => picked T allow (List.mem_range.mp h))
  exact ⟨l,rs,fun i bound => A i i (List.getElem?_range bound)⟩

end StockIndInitialNumbers
