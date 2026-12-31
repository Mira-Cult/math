import NativePathOrderIso
import NativeGraphSource
import GradedClocks.GraphMarker

/-! Exact order isomorphism between actual admitted numerical addresses and
the fair-path class order. The invalid-code numerical padding is intentionally
not part of this isomorphism. -/
namespace NativeMarkerClassIso
open NativeOrderAssembly Aperture Aperture.MarkerAddress
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def ValidCodes (M : Interface) (q : Nat) := {n : Nat // validCode M q n = true}
def codeLt (M : Interface) (q : Nat) (a b : ValidCodes M q) :=
  beforeCode M q a.val b.val = true

def IndexDom (M : Interface) (q : Nat) := {w : List Nat //
    ∃ p : Path, valid M q p = true ∧ indexWord p = w}
def indexLt (M : Interface) (q : Nat) (a b : IndexDom M q) := kbLt a.val b.val

theorem kbBeforeEq (u v : List Nat) : kbLt u v ↔ KB.before u v = true := by
  induction u generalizing v with
  | nil => cases v <;> simp [kbLt,KB.before]
  | cons a u ih =>
    cases v with
    | nil => simp [kbLt,KB.before]
    | cons b v => simp [kbLt,KB.before,ih]

def seedZero (M : Interface) (q : Nat) : ValidCodes M q :=
  ⟨0,validCode_seed M q 0 (by decide)⟩
def seedOne (M : Interface) (q : Nat) : ValidCodes M q :=
  ⟨1,validCode_seed M q 1 (by decide)⟩
def witnessPath {M : Interface} {q : Nat} (w : IndexDom M q) : Path :=
  Classical.choose w.property
theorem witnessValid {M : Interface} {q : Nat} (w : IndexDom M q) :
    valid M q (witnessPath w) = true := (Classical.choose_spec w.property).1
theorem witnessIndices {M : Interface} {q : Nat} (w : IndexDom M q) :
    indexWord (witnessPath w) = w.val := (Classical.choose_spec w.property).2

def fromIndex (M : Interface) (q : Nat) (w : IndexDom M q) : ValidCodes M q :=
  ⟨encodePath (witnessPath w),by
    simp [validCode,pathRoundtrip,witnessValid w]⟩

theorem fromIndexLarge {M : Interface} {q : Nat} (w : IndexDom M q) :
    2 ≤ (fromIndex M q w).val := by simp [fromIndex,encodePath]

theorem fromIndexInj {M : Interface} {q : Nat} :
    Function.Injective (fromIndex M q) := by
  intro a b e
  have h := congrArg Subtype.val e
  change encodePath (witnessPath a) = encodePath (witnessPath b) at h
  have p := congrArg decodePath h
  rw [pathRoundtrip,pathRoundtrip] at p
  apply Subtype.ext
  rw [←witnessIndices a,←witnessIndices b,p]

theorem largeIsIndex {M : Interface} {q : Nat} (a : ValidCodes M q) (h : 2 ≤ a.val) :
    ∃ w : IndexDom M q, fromIndex M q w = a := by
  have hv : valid M q (decodePath a.val) = true := by
    simpa [validCode,show ¬a.val < 2 by omega] using a.property
  let w : IndexDom M q := ⟨indexWord (decodePath a.val),decodePath a.val,hv,rfl⟩
  have e : witnessPath w = decodePath a.val :=
    canonicalPath M q _ _ (witnessValid w) hv (witnessIndices w)
  refine ⟨w,Subtype.ext ?_⟩
  change encodePath (witnessPath w)=a.val
  rw [e,numberRoundtrip _ h]

theorem beforeIndex {M : Interface} {q : Nat} (a b : IndexDom M q) :
    codeLt M q (fromIndex M q a) (fromIndex M q b) ↔ indexLt M q a b := by
  unfold codeLt beforeCode
  rw [show validCode M q (fromIndex M q a).val = true from (fromIndex M q a).property,
      show validCode M q (fromIndex M q b).val = true from (fromIndex M q b).property]
  simp only [ite_true,fromIndex,pathRoundtrip,witnessIndices,indexLt]
  exact (kbBeforeEq a.val b.val).symm

def indexMap (M : Interface) (q : Nat) :
    Sum (Sum Unit Unit) (IndexDom M q) → ValidCodes M q
  | .inl (.inl _) => seedZero M q
  | .inl (.inr _) => seedOne M q
  | .inr w=>fromIndex M q w

/-- The two seed codes plus canonical receipt paths are exactly the
valid numerical block, regardless of padding and without assuming WF. -/
def indexCodeIso (M : Interface) (q : Nat) :
    Iso (sumLt (sumLt unitLt unitLt) (indexLt M q)) (codeLt M q) where
  f := indexMap M q
  inj := by
    intro a b e
    rcases a with (a|a)|a <;> rcases b with (b|b)|b
    · cases a;cases b;rfl
    · have h:=congrArg Subtype.val e
      change (0:Nat)=1 at h
      contradiction
    · have h:=congrArg Subtype.val e
      change 0=(fromIndex M q b).val at h
      have k:=fromIndexLarge b
      omega
    · have h:=congrArg Subtype.val e
      change (1:Nat)=0 at h
      contradiction
    · cases a;cases b;rfl
    · have h:=congrArg Subtype.val e
      change 1=(fromIndex M q b).val at h
      have k:=fromIndexLarge b
      omega
    · have h:=congrArg Subtype.val e
      change (fromIndex M q a).val=0 at h
      have k:=fromIndexLarge a
      omega
    · have h:=congrArg Subtype.val e
      change (fromIndex M q a).val=1 at h
      have k:=fromIndexLarge a
      omega
    · exact congrArg Sum.inr (fromIndexInj e)
  surj := by
    intro a
    by_cases h:2≤a.val
    · obtain ⟨w,rfl⟩ := largeIsIndex a h
      exact ⟨.inr w,rfl⟩
    · have h' : a.val=0∨a.val=1 := by omega
      rcases h' with z|o
      · exact ⟨.inl (.inl ()),Subtype.ext z.symm⟩
      · exact ⟨.inl (.inr ()),Subtype.ext o.symm⟩
  order := by
    intro a b
    rcases a with (a|a)|a <;> rcases b with (b|b)|b
    · simp [indexMap,codeLt,beforeCode,validCode,seedZero,sumLt,unitLt]
    · simp [indexMap,codeLt,beforeCode,validCode,seedZero,seedOne,sumLt]
    · change codeLt M q (seedZero M q) (fromIndex M q b) ↔ True
      have h:=fromIndexLarge b
      unfold codeLt beforeCode
      rw [(seedZero M q).property,(fromIndex M q b).property]
      simp [seedZero,show 0<(fromIndex M q b).val by omega]
    · simp [indexMap,codeLt,beforeCode,validCode,seedZero,seedOne,sumLt]
    · simp [indexMap,codeLt,beforeCode,validCode,seedOne,sumLt,unitLt]
    · change codeLt M q (seedOne M q) (fromIndex M q b) ↔ True
      have h:=fromIndexLarge b
      unfold codeLt beforeCode
      rw [(seedOne M q).property,(fromIndex M q b).property]
      simp [seedOne,show 1<(fromIndex M q b).val by omega]
    · change codeLt M q (fromIndex M q a) (seedZero M q) ↔ False
      have h:=fromIndexLarge a
      unfold codeLt beforeCode
      rw [(fromIndex M q a).property,(seedZero M q).property]
      simp [seedZero,show ¬(fromIndex M q a).val<2 by omega]
    · change codeLt M q (fromIndex M q a) (seedOne M q) ↔ False
      have h:=fromIndexLarge a
      unfold codeLt beforeCode
      rw [(fromIndex M q a).property,(seedOne M q).property]
      simp [seedOne,show ¬(fromIndex M q a).val<2 by omega]
    · exact beforeIndex a b

/-- If the numerical receipt domain is identified with the actual source,
the generic compiler isomorphism yields the numerical class presentation. -/
def domainCast {S : Type} (M : Interface) (n : Nat) (G : SourceGraph S) (q : S)
    (exactDomain : ∀ w, validPath G q w ↔ ∃ p : Path, valid M n p=true ∧ indexWord p=w) :
    Iso (pathLt G q) (indexLt M n) where
  f := fun w=>⟨w.val,(exactDomain w.val).1 w.property⟩
  inj := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : IndexDom M n => z.val) h
  surj := fun w=>⟨⟨w.val,(exactDomain w.val).2 w.property⟩,Subtype.ext rfl⟩
  order := fun _ _=>Iff.rfl

theorem numericalClassIso {S : Type} (M : Interface) (n : Nat) (G : SourceGraph S) (q : S)
    (exactDomain : ∀ w, validPath G q w ↔ ∃ p : Path, valid M n p=true ∧ indexWord p=w) :
    Nonempty (Iso (codeLt M n)
      (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q))) := by
  obtain ⟨K⟩:=compileSeedPathIso G q
  exact ⟨((indexCodeIso M n).symm.trans
    (sumIsoRight (sumLt unitLt unitLt) (domainCast M n G q exactDomain).symm)).trans K⟩


/-- A local exact receipt bridge for a genuine source graph. The code is
only a numerical encoding of the source states, and soundness determines
the actual successor. Completeness supplies a least accepted receipt for
each fair index at a live query. -/
structure ExactSourceReceipts {S : Type} (M : Interface) (G : SourceGraph S)
    (code : S→Nat) : Prop where
  sound : ∀ q i c, accepts M (code q) (i,c)=true →
    G.active q=true ∧ status M (code q) i c=code (G.next q i)+1
  complete : ∀ q i, G.active q=true → ∃ c, accepts M (code q) (i,c)=true

theorem exactSourceDomain {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) (w : List Nat) :
    validPath G q w ↔ ∃ p : Path, valid M (code q) p=true ∧ indexWord p=w := by
  induction w generalizing q with
  | nil =>
    exact ⟨fun _=>⟨[],rfl,rfl⟩,fun _=>True.intro⟩
  | cons i w ih =>
    constructor
    · intro h
      obtain ⟨c,hc⟩:=E.complete q i h.1
      obtain ⟨p,hp,hi⟩:=(ih (G.next q i)).1 h.2
      have statusEq := (E.sound q i c hc).2
      refine ⟨(i,c)::p,?_,by change i :: indexWord p = i :: w; rw [hi]⟩
      simpa [valid,check,hc,statusEq] using hp
    · rintro ⟨p,hp,hi⟩
      cases p with
      | nil=>simp [indexWord] at hi
      | cons r p=>
        rcases r with ⟨j,c⟩
        simp [indexWord] at hi
        obtain ⟨rfl,hi⟩:=hi
        have hc : accepts M (code q) (j,c)=true := by
          cases e : accepts M (code q) (j,c) <;> simp_all [valid,check]
        obtain ⟨ha,statusEq⟩:=E.sound q j c hc
        refine ⟨ha,(ih (G.next q j)).2 ⟨p,?_,hi⟩⟩
        simpa [valid,check,hc,statusEq] using hp

theorem exactSourceNumericalClassIso {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) :
    Nonempty (Iso (codeLt M (code q))
      (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q))) :=
  numericalClassIso M (code q) G q (exactSourceDomain E q)

#print axioms exactSourceDomain
#print axioms exactSourceNumericalClassIso

/-- The fair schedule in the chart compiler has the actual same diagonal
orientation, not an arbitrary isomorphic enumeration. -/
theorem decodeEq (i : Nat) : NativeGraphSource.batchDecode i = Batch.decode i := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [NativeGraphSource.batchDecode,Batch.decode,ih];rfl

theorem graphPathEq (T : Tree Nat) (w : List Nat) :
    validPath NativeGraphSource.source T w ↔
      KB.valid T (w.map fun i=>(Batch.decode i).2)=true := by
  induction w generalizing T with
  | nil=>simp [validPath,KB.valid]
  | cons i w ih=>
    cases T with
    | leaf=>simp [validPath,NativeGraphSource.source,NativeGraphSource.active,KB.valid]
    | node f=>
      simp only [validPath,NativeGraphSource.source,NativeGraphSource.active,true_and,
        NativeGraphSource.next,decodeEq,List.map_cons,KB.valid]
      exact ih _

theorem graphExactDomain (w : List Nat) :
    validPath NativeGraphSource.source (Graded.capOmega true) w ↔
      ∃ p : Path, valid Graph.interface 0 p=true ∧ indexWord p=w := by
  rw [graphPathEq]
  constructor
  · intro h
    let p : Path := w.map fun i=>(i,0)
    have hw : Graph.graphWord p = w.map (fun i=>(Batch.decode i).2) := by
      simp [p,Graph.graphWord,List.map_map,Function.comp_def]
    have hz : Graph.zeroReceipts p = true := by
      simp [p,Graph.zeroReceipts,List.all_eq_true]
    have hi : indexWord p=w := by simp [p,indexWord,List.map_map,Function.comp_def]
    refine ⟨p,?_,hi⟩
    rw [valid,Graph.checkExactGraph,hz,hw,h]
    rfl
  · rintro ⟨p,hp,rfl⟩
    rw [valid,Graph.checkExactGraph] at hp
    have h : KB.valid (Graded.capOmega true) (Graph.graphWord p)=true := by
      cases e:KB.valid (Graded.capOmega true) (Graph.graphWord p) <;> simp_all
    simpa [Graph.graphWord,indexWord,List.map_map,Function.comp_def] using h

/-- Unconditional exact comparison between the actual physical chart's
intrinsic quotient and the literal admitted numerical marker addresses. -/
theorem actualGraphNumericalClassIso :
    Nonempty (Iso (codeLt Graph.interface 0)
      (classLt (NativeGraphSource.chart (Graded.capOmega true)).board.good
        (NativeGraphSource.chartStair (Graded.capOmega true)))) :=
  numericalClassIso Graph.interface 0 NativeGraphSource.source (Graded.capOmega true) graphExactDomain

#print axioms indexCodeIso
#print axioms numericalClassIso
#print axioms graphExactDomain
#print axioms actualGraphNumericalClassIso
end
end NativeMarkerClassIso
