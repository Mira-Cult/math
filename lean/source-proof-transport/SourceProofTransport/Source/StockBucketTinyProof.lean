import SourceProofTransport.Source.StockBucketRosterProof

/-! Private unrun exact one-rank bucket flow and one higher exterior.
The lower proof is supplied by an independent symbolic material lemma;
the target comparison is not discharged by concrete decision. -/
namespace StockBucketTinyProof
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets

theorem lineSelf (d : Line) : lineSame d d = true := by
  induction d <;> simp_all [lineSame]

theorem listSelf {α : Type} (test : α → α → Bool)
    (h : ∀ x, test x x = true) (xs : List α) : listSame test xs xs = true := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [listSame,h,ih]

theorem termSelf (d : NatTerm) : termSame d d = true := by
  have h (b : StockScopedLinkedNumber.Basis) : basisSame b b = true := by
    simp [basisSame,lineSelf]
  simp [termSame,listSelf basisSame h]

theorem descSelf (d : Desc) : descSame d d = true := by
  induction d <;> simp_all [descSame,termSelf]

theorem requestSelf (r : Request) : sameRequest r r = true := by
  simp [sameRequest,descSelf]

/-- A symbolic certificate exposing precisely the data consumed in the
base bucket. It does not assume an execution state, query, or schedule. -/
structure NatPremises (k : Nat) (r : Request) (proof : Tree) : Prop where
  positiveOrder : 0 < k
  rankZero : r.sort = .nat
  header : ∃ (x y g : E), r.d.ends = some (x,y) ∧
    goal .nat r.mode x y = some g ∧ atPort r.roof r.negativePort (neg g) = true
  material : prepare k r = some (.ready proof)
  checked : proof.audit k r.roof = true

/-- Preparation of rank zero freezes its real header and does not touch
the Number material certificate; that certificate is used only later. -/
theorem prepareZero {k : Nat} {r : Request} {x y g : E} {A : Agenda} {Q : List (List Cell)}
    (hk : 0 < k) (hr : r.sort = .nat)
    (hd : r.d.ends = some (x,y)) (hg : goal .nat r.mode x y = some g)
    (hp : atPort r.roof r.negativePort (neg g) = true)
    (hQ : push 0 (Cell.mk ⟨A.next,r⟩ .nat []) A.sealed = some Q) :
    prepareOne k 0 A ⟨A.next,r⟩ = some {A with sealed := Q} := by
  have hN : ¬ k ≤ 0 := by omega
  simp [prepareOne,hr,SortTy.level,hN,hd,hg,hp,hQ]

theorem solveZeroCell {k : Nat} {r : Request} {t : Tree}
    {i : Nat} {D : List Done} (h : NatPremises k r t)
    (hu : lookup i D = none) :
    solveOne k 0 D ⟨⟨i,r⟩,.nat,[]⟩ = some (⟨⟨i,r⟩,t⟩::D) := by
  simp [solveOne,h.rankZero,SortTy.level,hu,h.material,h.checked]

/-- The end-to-end isolated one-job bucket runs on variable source roof
and variable literal Tree, not by evaluating any concrete proof object. -/
theorem dispatchZero {k : Nat} {r : Request} {t : Tree} (h : NatPremises k r t) :
    dispatch k 1 [r] = some ([⟨⟨0,r⟩,t⟩],[⟨0,r⟩]) := by
  obtain ⟨x,y,g,hd,hg,hp⟩ := h.header
  have hK : ¬ k < 1 := by have q := h.positiveOrder; omega
  have hK' : ¬ k ≤ 0 := by have q := h.positiveOrder; omega
  simp [dispatch,hK,allocAll,allocate,push,put,descending,prepareRank,
    prepareOne,h.rankZero,SortTy.level,hK',hd,hg,hp,rising,solveOne,
    lookup,h.material,h.checked]

theorem solveZero {k : Nat} {r : Request} {t : Tree} (h : NatPremises k r t) :
    solveOneRoot k r = some t := by
  have hr : r.sort.level+1 = 1 := by simp [h.rankZero,SortTy.level]
  simp [solveOneRoot,hr,dispatchZero h,lookup]

/-- A genuine rank-1 signed exterior opens a marked positive negation;
its one Nat request is filled only after the actual lower bucket. -/
theorem rankOneExterior {k : Nat} {r : Request} {t : Tree} {a : E} {C : Br}
    (h : NatPremises k r t) (hr : r.roof = neg a::C)
    (ha : pos (.neg a) ∈ C) (hw : well k C = true) :
    solveRootSketch k 1 C (.notT a (.hole r)) = some (.notT a t) := by
  have hscan : collect 1 C (.notT a (.hole r)) = some [r] := by
    apply StockBucketRosterProof.collectOfRoster
    apply StockBucketRosterProof.Roster.notT
    rw [← hr]
    apply StockBucketRosterProof.Roster.hole
    simp [h.rankZero,SortTy.level]
  have hc : t.check k (neg a::C) = true := by
    have q := h.checked
    rw [hr] at q
    exact (Bool.and_eq_true_iff.mp q).2
  have hf : (Tree.notT a t).audit k C = true := by
    simp [Tree.audit,Tree.check,ha,hw,hc]
  simp [solveRootSketch,hscan,dispatchZero h,fillPinned,lookup,hr,h.rankZero,
    SortTy.level,requestSelf,hf]

end StockBucketTinyProof
