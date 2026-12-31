import ParameterFreeReadersCoding.WordTI

namespace ParameterFreeReaders.ObjectID

/-- The exact pair graph for principal code p = encode(i,t).
This is the numerical graph installed in the row arithmetic ABI. -/
def principalPairAtom (i : Nat) (t p : Argument) : Formula :=
  .atom 0 [.lit 12,.lit i,t,p]

def sliceBody (i : Nat) (D : Formula) (k p : Nat) : Formula :=
  (principalPairAtom i (.var 0) (.var (p+1))).conj (unaryAt D (k+1) 0)
def sliceAt (i : Nat) (D : Formula) (k p : Nat) : Formula :=
  existsF (sliceBody i D k p)
def sliceFormula (i : Nat) (D : Formula) : Formula := sliceAt i D 1 0

def pullbackBody (i : Nat) (Q : Formula) (k t : Nat) : Formula :=
  .imp (principalPairAtom i (.var (t+1)) (.var 0)) (unaryAt Q (k+1) 0)
def pullbackAt (i : Nat) (Q : Formula) (k t : Nat) : Formula :=
  .all (pullbackBody i Q k t)
def pullbackFormula (i : Nat) (Q : Formula) : Formula := pullbackAt i Q 1 0

theorem sliceFormulaAt (i : Nat) (D : Formula) (k p : Nat) :
    unaryAt (sliceFormula i D) k p=sliceAt i D k p := by
  have hp : (unaryAt D 2 0).rename (liftRen (unaryMap k p))=unaryAt D (k+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro j; change (j+k)+1=j+(k+1); omega
  unfold unaryAt sliceFormula sliceAt existsF sliceBody Formula.conj Formula.neg
  simp only [Formula.rename,hp]
  rfl

theorem pullbackFormulaAt (i : Nat) (Q : Formula) (k t : Nat) :
    unaryAt (pullbackFormula i Q) k t=pullbackAt i Q k t := by
  have hp : (unaryAt Q 2 0).rename (liftRen (unaryMap k t))=unaryAt Q (k+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro j; change (j+k)+1=j+(k+1); omega
  unfold unaryAt pullbackFormula pullbackAt pullbackBody
  simp only [Formula.rename,hp]
  rfl

theorem sliceBodyInst (i : Nat) (D : Formula) (k p t : Nat) :
    (sliceBody i D k p).inst t =
      (principalPairAtom i (.var t) (.var p)).conj (unaryAt D k t) := by
  unfold Formula.inst sliceBody Formula.conj Formula.neg
  simp only [Formula.rename,principalPairAtom,Argument.rename,List.map_cons,List.map_nil,instRen]
  rw [← Formula.inst,unaryAtInst]
  rfl

theorem pullbackBodyInst (i : Nat) (Q : Formula) (k t p : Nat) :
    (pullbackBody i Q k t).inst p =
      .imp (principalPairAtom i (.var t) (.var p)) (unaryAt Q k p) := by
  unfold Formula.inst pullbackBody
  simp only [Formula.rename,principalPairAtom,Argument.rename,List.map_cons,List.map_nil,instRen]
  rw [← Formula.inst,unaryAtInst]
  rfl

def principalGoodAt (M P : Formula) (k v : Nat) : Formula :=
  .all (.imp (.atom 0 [.lit 2,.var 0,.var (v+1)])
    (.imp (unaryAt M (k+1) 0) (unaryAt P (k+1) 0)))

def principalProgress (M P : Formula) : Formula :=
  .all (.imp M (.imp (principalGoodAt M P 1 0) P))

theorem principalProgressExact' (M P : Formula) :
    principalProgress M P=progress M principalLtAtom P := by
  unfold principalProgress progress principalGoodAt predecessors principalLtAtom
  rw [underYUnaryAt,underYUnaryAt]

theorem principalGoodRename (M P : Formula) (r : Nat → Nat) (k v l w : Nat)
    (h : r v=w) (hp : ∀ i,r (i+k)=i+l) :
    (principalGoodAt M P k v).rename r=principalGoodAt M P l w := by
  unfold principalGoodAt
  simp only [Formula.rename]
  have hm : (unaryAt M (k+1) 0).rename (liftRen r)=unaryAt M (l+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro i
      change r (i+k)+1=i+(l+1)
      rw [hp]; omega
  have hq : (unaryAt P (k+1) 0).rename (liftRen r)=unaryAt P (l+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro i
      change r (i+k)+1=i+(l+1)
      rw [hp]; omega
  rw [hm,hq]
  simp only [Argument.rename,List.map_cons,List.map_nil,liftRen,h]

theorem principalGoodShift (M P : Formula) (k v : Nat) :
    (principalGoodAt M P k v).shift=principalGoodAt M P (k+1) (v+1) :=
  principalGoodRename M P Nat.succ k v (k+1) (v+1) rfl (fun i => by omega)

theorem principalProgressAtInst (M P : Formula) (k v : Nat) :
    (Formula.imp M (.imp (principalGoodAt M P 1 0) P)).rename (shiftedSpecializeMap k [v]) =
      .imp (unaryAt M k v) (.imp (principalGoodAt M P k v) (unaryAt P k v)) := by
  have he : shiftedSpecializeMap k [v]=unaryMap k v := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact shiftedSpecializeAbove k [v] i
  rw [he]
  change Formula.imp (unaryAt M k v)
    (.imp ((principalGoodAt M P 1 0).rename (unaryMap k v)) (unaryAt P k v))=_
  rw [principalGoodRename M P (unaryMap k v) 1 0 k v rfl (fun i => rfl)]

namespace ScopedProof

def existsI {Γ p n} (v : Nat) (hv : v<n) (d : ScopedProof Γ (p.inst v) n) :
    ScopedProof Γ (existsF p) n :=
  ⟨ProofData.existsIntroVar v d.proof,by rw [existsIntroVarNeed]; exact Nat.max_le.mpr ⟨hv,d.need⟩⟩

def sliceIntro {Γ i D k p : _} (t : Nat) (ht : t<k)
    (hp : ScopedProof Γ (principalPairAtom i (.var t) (.var p)) k)
    (hd : ScopedProof Γ (unaryAt D k t) k) :
    ScopedProof Γ (sliceAt i D k p) k := by
  apply existsI t ht
  rw [sliceBodyInst]
  exact conjI hp hd

def pullbackUse {Γ i Q k t : _} (p : Nat) (hp : p<k)
    (h : ScopedProof Γ (pullbackAt i Q k t) k) :
    ScopedProof Γ (.imp (principalPairAtom i (.var t) (.var p)) (unaryAt Q k p)) k := by
  have h' := allE p hp (show ScopedProof Γ (.all (pullbackBody i Q k t)) k from h)
  rw [pullbackBodyInst] at h'
  exact h'

def principalProgressAt {Γ M P k : _} (v : Nat) (hv : v<k)
    (h : ScopedProof Γ (shiftedFormula k (principalProgress M P)) k) :
    ScopedProof Γ (.imp (unaryAt M k v) (.imp (principalGoodAt M P k v) (unaryAt P k v))) k := by
  have h' := specializeShifted [v] (by simpa) h
  rw [principalProgressAtInst] at h'
  exact h'

def wordGoodUse {Γ M P k v : _} (u : Nat) (hu : u<k)
    (h : ScopedProof Γ (goodAt M P k v) k) :
    ScopedProof Γ (.imp (ltAtom (.var u) (.var v))
      (.imp (unaryAt M k u) (unaryAt P k u))) k := by
  have h' := allE u hu (show ScopedProof Γ (.all (.imp (ltAtom (.var 0) (.var (v+1)))
    (.imp (unaryAt M (k+1) 0) (unaryAt P (k+1) 0)))) k from h)
  have he : (.imp (ltAtom (.var 0) (.var (v+1)))
    (.imp (unaryAt M (k+1) 0) (unaryAt P (k+1) 0)) : Formula).inst u =
      .imp (ltAtom (.var u) (.var v)) (.imp (unaryAt M k u) (unaryAt P k u)) := by
    unfold Formula.inst
    simp only [Formula.rename,ltAtom,Argument.rename,List.map_cons,List.map_nil,instRen]
    rw [← Formula.inst,unaryAtInst,← Formula.inst,unaryAtInst]
    rfl
  rw [he] at h'
  exact h'

end ScopedProof

#print axioms ScopedProof.sliceIntro
#print axioms ScopedProof.pullbackUse
#print axioms ScopedProof.principalProgressAt
#print axioms ScopedProof.wordGoodUse

end ParameterFreeReaders.ObjectID
