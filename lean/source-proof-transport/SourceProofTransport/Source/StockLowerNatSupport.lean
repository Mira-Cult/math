import SourceProofTransport.Source.StockPreparedNatPair
import SourceProofTransport.Source.StockBucketOrderedFill

/-! Exact lower Nat support solvability (the base subsequently used
by Ext's diagonal descriptor). No proof semantic or final root premise. -/
namespace StockLowerNatSupport
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf
open StockLinkedNumberTotal StockLocalNumberCheck StockTesterGoodGuards
open StockPreparedNatPair

inductive Supported (k : Nat) (C : Br) (x : E) : NumSupport → Prop where
  | old (a : E) (i : Nat) (d : Line) :
    C[i]? = some (pos (.number a)) → d.ends = (a,x) →
    d.check k C = true → OK k [] a (.obj 0) → OK k [] x (.obj 0) →
    Supported k C x (.old a i d)
  | term (q : NatTerm) : q.value = x →
    Base k ⟨q.authored,q.values,q.basis⟩ C →
    Supported k C x (.term q)

theorem added {k : Nat} {C : Br} {x : E} {n : NumSupport} (S : Br)
    (p : Supported k C x n) : Supported k (S++C) x (n.raise S.length) := by
  cases p with
  | old a i d row ends check ty dst =>
    exact .old a (S.length+i) d ((hereOrOld S C i).trans row) ends
      (lineMono d (fun w hw => List.mem_append_right S hw) check) ty dst
  | term q eq base =>
    have good : Base k ⟨q.authored,q.values,(q.raise S.length).basis⟩ (S++C) := by
      intro i hi
      obtain ⟨b,look,hrow,hline,hends,ht,hd⟩ := base i hi
      let c : StockScopedLinkedNumber.Basis := {b with port := S.length+b.port}
      have map := layoutShift ⟨q.authored,q.values,q.basis⟩ S.length i
      change ((q.raise S.length).basis)[i]? =
        (q.basis[i]?).map (fun b : StockScopedLinkedNumber.Basis => {b with port := S.length+b.port}) at map
      have hit : ((q.raise S.length).basis)[i]? = some c := by simp [map,show q.basis[i]? = some b from look,c]
      exact ⟨c,hit,(hereOrOld S C b.port).trans hrow,
        lineMono b.toTarget (fun w hw => List.mem_append_right S hw) hline,hends,ht,hd⟩
    exact .term (q.raise S.length) eq good

theorem solveSome {k : Nat} {C : Br} {x : E} {n : NumSupport}
    (p : Supported k C x n) (hk : 1 < k) (wf : well k C = true)
    (slot : neg (.number x) ∈ C) :
    ∃ t, n.solve k x C = some t ∧ t.audit k C = true := by
  cases p with
  | old a i d hit ends line aOK xOK =>
    have old := memAt hit
    have port : atPort C i (pos (.number a)) = true := decide_eq_true hit
    by_cases same : a = x
    · subst a
      have ty : OK k [] (.number x) .fm := atFormula wf slot
      have p1 : pos (.number x) ∈ C := old
      have ck := StockCanonicalSpec.identity_check ty p1 slot
      refine ⟨StockCanonicalSpec.identity (.number x) C,?_,Bool.and_eq_true_iff.mpr ⟨wf,ck⟩⟩
      simp [NumSupport.solve,port,ends,line]
    · have ck := numberFromChecked old slot aOK xOK hk line ends
      refine ⟨StockPALeavesSymbolicThree.numberFrom C a x d,?_,Bool.and_eq_true_iff.mpr ⟨wf,ck⟩⟩
      simp [NumSupport.solve,port,ends,line,same]
  | term q eq h =>
    let p : StockNatMatrixCov.NumPlan := ⟨q.authored,q.values,q.basis⟩
    have spec := shifted k p [] C h
    have eta (xs : StockScopedLinkedNumber.Layout) :
        xs.map (fun b => {b with port := b.port}) = xs := by
      induction xs with
      | nil => rfl
      | cons b _ ih => cases b; simp [ih]
    have same : p.layoutAt 0 = q.basis := by
      change List.map (fun b : StockScopedLinkedNumber.Basis => {b with port := 0+b.port}) q.basis = q.basis
      simpa only [Nat.zero_add] using eta q.basis
    have sg : StockScopedLinkedNumber.guarded k q.decode q.basis C q.authored = true := by
      have hgate := spec.1
      change StockScopedLinkedNumber.guarded k q.decode (p.layoutAt 0) C q.authored = true at hgate
      exact same ▸ hgate
    have st (i : Nat) (hi : i ∈ StockScopedNumber.uses q.authored) (b : StockScopedLinkedNumber.Basis)
        (pick : q.basis[i]? = some b) :
          OK k [] b.atSource (.obj 0) ∧ OK k [] (q.decode .nat i) (.obj 0) := by
      obtain ⟨b',h',_,_,_,ty,ty'⟩ := h i hi
      change q.basis[i]? = some b' at h'
      have e : b = b' := Option.some.inj (pick.symm.trans h')
      subst b'
      exact ⟨ty,ty'⟩
    have main : neg (.number (num q.decode q.authored)) ∈ C := by
      change neg (.number q.value) ∈ C
      rw [eq]
      exact slot
    obtain ⟨u,hu,au⟩ := prepareNumberSome hk wf sg main st
    exact ⟨u,by simp [NumSupport.solve,eq,hu],au⟩

end StockLowerNatSupport
