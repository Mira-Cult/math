import OrdinalAnalysisAdaptersOrbitPositions436.IterativeStrict
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

structure GreatestTag (I:Index) where
 valid : I.valid I.top=true
 max : ∀ i,I.valid i=true→i=I.top∨I.before i I.top=true

def tower (I:Index):Nat→RawTerm
 | 0=>.zero
 | n+1=>principal I.top (tower I n)

theorem towerLabels {I:Index}(G:GreatestTag I)(n:Nat):rawLabels I (tower I n):=by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ⟨G.valid,ih,trivial⟩

theorem towerStrict (I:Index)(n:Nat):rawBefore I (tower I n) (tower I (n+1))=true:=by
  induction n with
  | zero=>simp [tower,principal,rawBefore]
  | succ n ih=>exact rawPrincipal I I.top ih

theorem rawTrans {I:Index}(e:Encoding I){a b c:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(hc:rawLabels I c)
    (h:rawBefore I a b=true)(q:rawBefore I b c=true):rawBefore I a c=true:=
  (rawCompareExact e _ _ ha hc).mp (((rawCompareExact e _ _ ha hb).mpr h).trans
    ((rawCompareExact e _ _ hb hc).mpr q))

theorem generatorLabels {I:Index}(i:Nat)(t:RawTerm)(ht:rawLabels I t)
    {a:RawTerm}(ha:a∈generators I i t):rawLabels I a:=by
  induction t with
  | zero=>simp [generators] at ha
  | cons j b t ib it=>
    rw [generators] at ha
    rcases List.mem_append.mp ha with h|h
    · split at h
      · simp at h
      · rcases List.mem_cons.mp h with rfl|h
        · exact ht.2.1
        · exact ib ht.2.1 h
    · exact it ht.2.2 h

theorem generatorTowerBound {I:Index}(e:Encoding I)(G:GreatestTag I)
    (i n:Nat){a:RawTerm}(ha:a∈generators I i (tower I n)):
    rawBefore I a (tower I n)=true:=by
  induction n with
  | zero=>simp [tower,generators] at ha
  | succ n ih=>
    have hs:(a=tower I n)∨a∈generators I i (tower I n):=by
      simp only [tower,principal,generators,List.append_nil] at ha
      split at ha
      · simp at ha
      · exact List.mem_cons.mp ha
    rcases hs with rfl|h
    · exact towerStrict I n
    · exact rawTrans e (generatorLabels _ _ (towerLabels G n) h)
        (towerLabels G n) (towerLabels G (n+1)) (ih h) (towerStrict I n)

theorem towerLegal {I:Index}(e:Encoding I)(G:GreatestTag I)(n:Nat):rawLegal I (tower I n)=true:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change rawLegal I (.cons I.top (tower I n) .zero)=true
    simp only [rawLegal,G.valid,ih,headOK,Bool.true_and,Bool.and_true,List.all_eq_true]
    intro a ha
    exact generatorTowerBound e G I.top n ha

/-- The largest-index tower is cofinal in the entire label-valid raw
syntax (no generator legality assumption is used for the dominated term). -/
theorem towerCofinal {I:Index}(G:GreatestTag I)(t:RawTerm)(ht:rawLabels I t):
    ∃ n,rawBefore I t (tower I n)=true:=by
  induction t with
  | zero=>exact ⟨1,by simp [tower,principal,rawBefore]⟩
  | cons j a t ia it=>
    obtain ⟨n,hn⟩:=ia ht.2.1
    refine ⟨n+1,?_⟩
    rcases G.max j ht.1 with rfl|h
    · simp [tower,principal,rawBefore,hn]
    · simp [tower,principal,rawBefore,h]

def topChild (I:Index)(n:Nat):RawTerm:=principal I.bottom (tower I n)

theorem topChildLegal {I:Index}(C:CoherentTags I)(e:Encoding I)(G:GreatestTag I)(n:Nat):
    rawLegal I (topChild I n)=true:=by
  simp only [topChild,principal,rawLegal,C.bottomValid,towerLegal e G n,headOK,
    Bool.true_and,Bool.and_true,List.all_eq_true]
  intro a ha
  exact generatorTowerBound e G I.bottom n ha

theorem topChildCountable (I:Index)(n:Nat):countable I (topChild I n)=true:=by
  simp [topChild,principal,countable]

theorem topChildStrict (I:Index)(n:Nat):
    rawBefore I (topChild I n) (topChild I (n+1))=true:=
  rawPrincipal I I.bottom (towerStrict I n)

/-- Explicit strict cover of every proper countable position by the
canonical tower sequence, not a search through proofs or ordinal codes. -/
theorem topChildCofinal {I:Index}(G:GreatestTag I)(t:RawTerm)
    (ht:rawLegal I t=true)(hc:countable I t=true):
    ∃ n,rawBefore I t (topChild I n)=true:=by
  cases t with
  | zero=>exact ⟨0,by simp [topChild,principal,rawBefore]⟩
  | cons i a t=>
    have hi:i=I.bottom:=by simpa [countable] using hc
    subst i
    obtain ⟨n,hn⟩:=towerCofinal G a (rawLegalLabels _ ht).2.1
    exact ⟨n,by simp [topChild,principal,rawBefore,hn]⟩

/-- The canonical numerical top sequence, using the exact collapse-index
position code rather than ordinal-valued labels. -/
def topSequence (I:Index)(n:Nat):Nat:=
  ParameterFreeReaders.Buchholz.code (topChild I n)+1

theorem topSequenceValid {I:Index}(C:CoherentTags I)(e:Encoding I)(G:GreatestTag I)(n:Nat):
    (collapseIndex I).valid (topSequence I n)=true:=by
  simp [collapseIndex,topSequence,ParameterFreeReaders.Buchholz.uncode_code,
    topChildLegal C e G,topChildCountable]

theorem topSequenceBefore (I:Index)(n:Nat):
    (collapseIndex I).before (topSequence I n) (topSequence I (n+1))=true:=by
  simp [collapseIndex,topSequence,ParameterFreeReaders.Buchholz.uncode_code,topChildStrict]

theorem topSequenceCover {I:Index}(G:GreatestTag I)(b:Nat)
    (hb:(collapseIndex I).valid b=true)(hn:b≠0):
    ∃ n,(collapseIndex I).before b (topSequence I n)=true:=by
  cases b with
  | zero=>contradiction
  | succ b=>
    simp [collapseIndex] at hb
    obtain ⟨n,hn⟩:=topChildCofinal G _ hb.1 hb.2
    exact ⟨n,by simp [collapseIndex,topSequence,ParameterFreeReaders.Buchholz.uncode_code,hn]⟩

#print axioms towerLegal
#print axioms topChildCofinal
end NativeLongAsk.OrderSemantic.OrbitPosition
