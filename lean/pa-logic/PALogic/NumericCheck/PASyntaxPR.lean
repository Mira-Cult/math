import PALogic.NumericSyntax
import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.Numeric
import ArithmeticCoding.PairingOrder

/-! Literal PR validation of the existing canonical PALogic term/formula
codes. Zero is failure; otherwise return the exact positive syntax height.
No alternate wire format or proof-checking oracle is introduced. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

private def bigger {k : Nat} (a b : PR k) := ltIf a b b a
private theorem biggerExact {k : Nat} (a b : PR k) (xs : Fin k → Nat) :
    (bigger a b).eval xs = max (a.eval xs) (b.eval xs) := by
  rw [bigger,runLt]; split <;> omega
private def unaryHeight {k : Nat} (a : PR k) := chooseZero a .zero (inc a)
private def binaryHeight {k : Nat} (a b : PR k) :=
  chooseZero a .zero (chooseZero b .zero (inc (bigger a b)))
private theorem unaryHeightExact {k : Nat} (a : PR k) (xs : Fin k→Nat) :
    (unaryHeight a).eval xs = if a.eval xs=0 then 0 else a.eval xs+1 := by rw [unaryHeight,runChoose,runInc];rfl
private theorem binaryHeightExact {k : Nat} (a b : PR k) (xs : Fin k→Nat) :
    (binaryHeight a b).eval xs = if a.eval xs=0 then 0 else if b.eval xs=0 then 0 else max (a.eval xs) (b.eval xs)+1 := by
  rw [binaryHeight,runChoose,runChoose,runInc,biggerExact];rfl

private theorem parentStrict (k x : Nat) (h : 0<k) : x < pair k x :=
  Nat.lt_of_le_of_lt (show x≤encode 0 x from encode_leRight 0 x) (encode_lt_left h (Nat.le_refl x))

def termHeightStep : PR 2 :=
  let i := PR.proj (0:Fin 2)
  let s := PR.proj (1:Fin 2)
  let k := one first i
  let a := one second i
  let l := lookupPrev s i (one first a)
  let r := lookupPrev s i (one second a)
  chooseZero k (constant 1)
    (eqIf k (constant 1) (chooseZero a (constant 1) .zero)
      (eqIf k (constant 2) (unaryHeight (lookupPrev s i a))
        (eqIf k (constant 3) (binaryHeight l r)
          (eqIf k (constant 4) (binaryHeight l r) .zero))))

def termHeightPR : PR 1 := coursePR termHeightStep

def uH (h : Nat) := if h=0 then 0 else h+1
def bH (h k : Nat) := if h=0 then 0 else if k=0 then 0 else max h k+1

private theorem termStepExact (n s : Nat) :
    test termHeightStep n s =
      let k := (decode n).1
      let a := (decode n).2
      let v j := ((unpack s)[n-1-j]?).getD 0
      if k=0 then 1 else if k=1 then (if a=0 then 1 else 0)
      else if k=2 then uH (v a) else if k=3 ∨ k=4 then bH (v (decode a).1) (v (decode a).2) else 0 := by
  unfold test termHeightStep
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,unaryHeightExact,binaryHeightExact,lookupPrevExact]
  change (if (decode n).1=0 then 1 else if (decode n).1=1 then (if (decode n).2=0 then 1 else 0) else
    if (decode n).1=2 then _ else if (decode n).1=3 then _ else if (decode n).1=4 then _ else 0) = _
  simp only [uH,bH]
  by_cases h₁ : (decode n).1=3 <;> by_cases h₂ : (decode n).1=4 <;> simp [h₁,h₂] <;> rfl

private theorem priorHeight (i j : Nat) (h : j<i) :
    ((unpack (pack (valueTable termHeightStep i)))[i-1-j]?).getD 0 = unary termHeightPR j := by
  rw [unpack_pack,valueTableLookup _ _ _ h,termHeightPR,coursePRExact]
  rfl

theorem termHeadVar (x : Nat) : unary termHeightPR (pair 0 x)=1 := by rw [termHeightPR,coursePRExact,termStepExact,decoded];rfl

theorem termHeadZero (x : Nat) : unary termHeightPR (pair 1 x)=if x=0 then 1 else 0 := by rw [termHeightPR,coursePRExact,termStepExact,decoded];rfl

theorem termHeadSucc (a : Nat) : unary termHeightPR (pair 2 a)=uH (unary termHeightPR a) := by
  rw [termHeightPR,coursePRExact,termStepExact,decoded]
  change uH ((((unpack (pack (valueTable termHeightStep (pair 2 a)))))[pair 2 a-1-a]?).getD 0) = _
  -- Do not unfold the earlier computed child table.
  rw [priorHeight _ _ (parentStrict 2 a (by decide))]
  rfl

theorem termHeadBinary (k a b : Nat) (hk : k=3 ∨ k=4) :
    unary termHeightPR (pair k (pair a b))=bH (unary termHeightPR a) (unary termHeightPR b) := by
  rw [termHeightPR,coursePRExact,termStepExact,decoded]
  rcases hk with rfl|rfl <;> simp only [Nat.reduceEqDiff,↓reduceIte,decoded,true_or,or_true] <;>
    rw [priorHeight _ _ (Nat.lt_of_le_of_lt (encode_leLeft a b) (parentStrict _ _ (by decide))),
        priorHeight _ _ (Nat.lt_of_le_of_lt (encode_leRight a b) (parentStrict _ _ (by decide)))] <;> rfl

theorem termHeadBad (k a : Nat) (hk : 4<k) : unary termHeightPR (pair k a)=0 := by
  rw [termHeightPR,coursePRExact,termStepExact,decoded]
  have h₀ : k≠0 := by omega
  have h₁ : k≠1 := by omega
  have h₂ : k≠2 := by omega
  have h₃ : k≠3 := by omega
  have h₄ : k≠4 := by omega
  simp [h₀,h₁,h₂,h₃,h₄]

private theorem termPositive (t : Term) : 0<termHeight t := by cases t <;> simp [termHeight]

theorem termHeightExact (t : Term) : unary termHeightPR (termCode t)=termHeight t := by
  induction t with
  | var => exact termHeadVar _
  | zero => rw [termCode,termHeadZero];rfl
  | succ t ih => rw [termCode,termHeadSucc,ih];simp [uH,termHeight,Nat.ne_of_gt (termPositive t)]
  | add t u ih jh => rw [termCode,termHeadBinary _ _ _ (.inl rfl),ih,jh];simp [bH,termHeight,Nat.ne_of_gt (termPositive t),Nat.ne_of_gt (termPositive u)]
  | mul t u ih jh => rw [termCode,termHeadBinary _ _ _ (.inr rfl),ih,jh];simp [bH,termHeight,Nat.ne_of_gt (termPositive t),Nat.ne_of_gt (termPositive u)]

theorem termHeightSound (n : Nat) (h : unary termHeightPR n ≠ 0) :
    ∃ t : Term, termCode t=n ∧ termHeight t=unary termHeightPR n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let k := (decode n).1
    let a := (decode n).2
    have hn : n=pair k a := (encoded n).symm
    rw [hn] at h
    have finish (t : Term) (hcode : termCode t=pair k a) :
        ∃ t : Term, termCode t=n ∧ termHeight t=unary termHeightPR n := by
      refine ⟨t, hcode.trans hn.symm, ?_⟩
      rw [hn,← hcode,termHeightExact]
    by_cases h₀ : k=0
    · exact finish (.var a) (by simp [termCode,h₀])
    by_cases h₁ : k=1
    · rw [h₁,termHeadZero] at h
      by_cases ha : a=0
      · exact finish .zero (by simp [termCode,h₁,ha])
      · simp [ha] at h
    by_cases h₂ : k=2
    · rw [h₂,termHeadSucc] at h
      have ha : unary termHeightPR a≠0 := by intro e; simp [uH,e] at h
      have hlt : a<n := by rw [hn,h₂]; exact parentStrict 2 a (by decide)
      obtain ⟨t,ht,_⟩ := ih a hlt ha
      exact finish (.succ t) (by simp [termCode,h₂,ht])
    by_cases h₃₄ : k=3 ∨ k=4
    · let u := (decode a).1
      let v := (decode a).2
      have ea : a=pair u v := (encoded a).symm
      have ht : u<n := by rw [hn,ea]; exact Nat.lt_of_le_of_lt (encode_leLeft u v) (parentStrict _ _ (by omega))
      have hv : v<n := by rw [hn,ea]; exact Nat.lt_of_le_of_lt (encode_leRight u v) (parentStrict _ _ (by omega))
      rw [ea,termHeadBinary _ _ _ h₃₄] at h
      have hu' : unary termHeightPR u≠0 := by intro e; simp [bH,e] at h
      have hv' : unary termHeightPR v≠0 := by intro e; simp [bH,e] at h
      obtain ⟨t,et,_⟩ := ih u ht hu'
      obtain ⟨s,es,_⟩ := ih v hv hv'
      rcases h₃₄ with h₃|h₄
      · exact finish (.add t s) (by simp [termCode,h₃,ea,et,es])
      · exact finish (.mul t s) (by simp [termCode,h₄,ea,et,es])
    have hk : 4<k := by omega
    rw [termHeadBad _ _ hk] at h
    exact False.elim (h rfl)

def termValidPR : PR 1 :=
  let i := PR.proj (0:Fin 1)
  let n := one termHeightPR (one second i)
  chooseZero n .zero (eqIf (one first i) n (constant 1) .zero)

theorem termValidExact (n : Nat) : unary termValidPR n=1 ↔ ∃ t : Term, encodeTerm t=n := by
  unfold unary termValidPR
  simp only [runChoose,runEq,runOne,runSecond,runFirst,runConstant]
  change (if unary termHeightPR (decode n).2=0 then 0 else
    if (decode n).1=unary termHeightPR (decode n).2 then 1 else 0)=1 ↔ _
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i hn
      split at h
      · rename_i he
        obtain ⟨t,ht,hh⟩ := termHeightSound _ hn
        refine ⟨t,?_⟩
        rw [encodeTerm,ht,hh,← he]
        exact encoded n
      · contradiction
  · rintro ⟨t,rfl⟩
    rw [encodeTerm,decoded,termHeightExact]
    simp [Nat.ne_of_gt (termPositive t)]

def formHeightStep : PR 2 :=
  let i := PR.proj (0:Fin 2)
  let s := PR.proj (1:Fin 2)
  let k := one first i
  let a := one second i
  let l := one first a
  let r := one second a
  let atoms := binaryHeight (one termHeightPR l) (one termHeightPR r)
  chooseZero k atoms
    (eqIf k (constant 1) atoms
      (eqIf k (constant 3) (binaryHeight (lookupPrev s i l) (lookupPrev s i r))
        (eqIf k (constant 4) (unaryHeight (lookupPrev s i a))
          (eqIf k (constant 5) (unaryHeight (lookupPrev s i r)) .zero))))

def formHeightPR : PR 1 := coursePR formHeightStep

private theorem formStepExact (n s : Nat) :
    test formHeightStep n s =
      let k := (decode n).1
      let a := (decode n).2
      let l := (decode a).1
      let r := (decode a).2
      let v j := ((unpack s)[n-1-j]?).getD 0
      if k=0 ∨ k=1 then bH (unary termHeightPR l) (unary termHeightPR r)
      else if k=3 then bH (v l) (v r) else if k=4 then uH (v a)
      else if k=5 then uH (v r) else 0 := by
  unfold test formHeightStep
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,unaryHeightExact,binaryHeightExact,lookupPrevExact]
  change (if (decode n).1=0 then _ else if (decode n).1=1 then _ else if (decode n).1=3 then _ else if (decode n).1=4 then _ else if (decode n).1=5 then _ else 0) = _
  simp only [uH,bH]
  by_cases h₀ : (decode n).1=0 <;> by_cases h₁ : (decode n).1=1 <;> simp [h₀,h₁] <;> rfl

private theorem priorForm (i j : Nat) (h : j<i) :
    ((unpack (pack (valueTable formHeightStep i)))[i-1-j]?).getD 0 = unary formHeightPR j := by
  rw [unpack_pack,valueTableLookup _ _ _ h,formHeightPR,coursePRExact]
  rfl

theorem formHeadAtom (k a b : Nat) (hk : k=0 ∨ k=1) :
    unary formHeightPR (pair k (pair a b))=bH (unary termHeightPR a) (unary termHeightPR b) := by
  rw [formHeightPR,coursePRExact,formStepExact,decoded]
  rcases hk with rfl|rfl <;> simp only [Nat.reduceEqDiff,↓reduceIte,true_or,or_true,decoded]

theorem formHeadImp (a b : Nat) : unary formHeightPR (pair 3 (pair a b))=bH (unary formHeightPR a) (unary formHeightPR b) := by
  rw [formHeightPR,coursePRExact,formStepExact,decoded]
  simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
  rw [priorForm _ _ (Nat.lt_of_le_of_lt (encode_leLeft a b) (parentStrict _ _ (by decide))),
    priorForm _ _ (Nat.lt_of_le_of_lt (encode_leRight a b) (parentStrict _ _ (by decide)))]
  rfl

theorem formHeadNeg (a : Nat) : unary formHeightPR (pair 4 a)=uH (unary formHeightPR a) := by
  rw [formHeightPR,coursePRExact,formStepExact,decoded]
  change uH ((((unpack (pack (valueTable formHeightStep (pair 4 a)))))[pair 4 a-1-a]?).getD 0) = _
  rw [priorForm _ _ (parentStrict 4 a (by decide))]
  rfl

theorem formHeadAll (x a : Nat) : unary formHeightPR (pair 5 (pair x a))=uH (unary formHeightPR a) := by
  rw [formHeightPR,coursePRExact,formStepExact,decoded]
  simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
  rw [priorForm _ _ (Nat.lt_of_le_of_lt (encode_leRight x a) (parentStrict _ _ (by decide)))]
  rfl

theorem formHeadBad (k a : Nat) (hk : k=2 ∨ 5<k) : unary formHeightPR (pair k a)=0 := by
  rw [formHeightPR,coursePRExact,formStepExact,decoded]
  have h₀ : k≠0 := by omega
  have h₁ : k≠1 := by omega
  have h₃ : k≠3 := by omega
  have h₄ : k≠4 := by omega
  have h₅ : k≠5 := by omega
  simp [h₀,h₁,h₃,h₄,h₅]

private theorem formPositive (p : Form) : 0<formHeight p := by cases p <;> simp [formHeight]

theorem formHeightExact (p : Form) : unary formHeightPR (formCode p)=formHeight p := by
  induction p with
  | eq t u => rw [formCode,formHeadAtom _ _ _ (.inl rfl),termHeightExact,termHeightExact];simp [bH,formHeight,Nat.ne_of_gt (termPositive t),Nat.ne_of_gt (termPositive u)]
  | lt t u => rw [formCode,formHeadAtom _ _ _ (.inr rfl),termHeightExact,termHeightExact];simp [bH,formHeight,Nat.ne_of_gt (termPositive t),Nat.ne_of_gt (termPositive u)]
  | imp p q ih jh => rw [formCode,formHeadImp,ih,jh];simp [bH,formHeight,Nat.ne_of_gt (formPositive p),Nat.ne_of_gt (formPositive q)]
  | neg p ih => rw [formCode,formHeadNeg,ih];simp [uH,formHeight,Nat.ne_of_gt (formPositive p)]
  | all x p ih => rw [formCode,formHeadAll,ih];simp [uH,formHeight,Nat.ne_of_gt (formPositive p)]

theorem formHeightSound (n : Nat) (h : unary formHeightPR n ≠ 0) :
    ∃ p : Form, formCode p=n ∧ formHeight p=unary formHeightPR n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let k := (decode n).1
    let a := (decode n).2
    let l := (decode a).1
    let r := (decode a).2
    have hn : n=pair k a := (encoded n).symm
    have ea : a=pair l r := (encoded a).symm
    rw [hn] at h
    have finish (p : Form) (hc : formCode p=pair k a) : ∃ p : Form, formCode p=n ∧ formHeight p=unary formHeightPR n := by
      refine ⟨p,hc.trans hn.symm,?_⟩
      rw [hn,← hc,formHeightExact]
    by_cases ha : k=0 ∨ k=1
    · rw [ea,formHeadAtom _ _ _ ha] at h
      have hl : unary termHeightPR l≠0 := by intro e; simp [bH,e] at h
      have hr : unary termHeightPR r≠0 := by intro e; simp [bH,e] at h
      obtain ⟨t,ht,_⟩ := termHeightSound l hl
      obtain ⟨u,hu,_⟩ := termHeightSound r hr
      rcases ha with h₀|h₁
      · exact finish (.eq t u) (by simp [formCode,h₀,ea,ht,hu])
      · exact finish (.lt t u) (by simp [formCode,h₁,ea,ht,hu])
    by_cases h₃ : k=3
    · rw [h₃,ea,formHeadImp] at h
      have hl : unary formHeightPR l≠0 := by intro e; simp [bH,e] at h
      have hr : unary formHeightPR r≠0 := by intro e; simp [bH,e] at h
      have hlt : l<n := by rw [hn,ea,h₃];exact Nat.lt_of_le_of_lt (encode_leLeft l r) (parentStrict _ _ (by decide))
      have hrt : r<n := by rw [hn,ea,h₃];exact Nat.lt_of_le_of_lt (encode_leRight l r) (parentStrict _ _ (by decide))
      obtain ⟨p,hp,_⟩ := ih l hlt hl
      obtain ⟨q,hq,_⟩ := ih r hrt hr
      exact finish (.imp p q) (by simp [formCode,h₃,ea,hp,hq])
    by_cases h₄ : k=4
    · rw [h₄,formHeadNeg] at h
      have hq : unary formHeightPR a≠0 := by intro e; simp [uH,e] at h
      have hlt : a<n := by rw [hn,h₄];exact parentStrict _ _ (by decide)
      obtain ⟨p,hp,_⟩ := ih a hlt hq
      exact finish (.neg p) (by simp [formCode,h₄,hp])
    by_cases h₅ : k=5
    · rw [h₅,ea,formHeadAll] at h
      have hq : unary formHeightPR r≠0 := by intro e; simp [uH,e] at h
      have hlt : r<n := by rw [hn,ea,h₅];exact Nat.lt_of_le_of_lt (encode_leRight l r) (parentStrict _ _ (by decide))
      obtain ⟨p,hp,_⟩ := ih r hlt hq
      exact finish (.all l p) (by simp [formCode,h₅,ea,hp])
    have hk : k=2 ∨ 5<k := by omega
    rw [formHeadBad _ _ hk] at h
    exact False.elim (h rfl)

def formValidPR : PR 1 :=
  let i := PR.proj (0:Fin 1)
  let n := one formHeightPR (one second i)
  chooseZero n .zero (eqIf (one first i) n (constant 1) .zero)

theorem formValidExact (n : Nat) : unary formValidPR n=1 ↔ ∃ p : Form, encodeFormula p=n := by
  unfold unary formValidPR
  simp only [runChoose,runEq,runOne,runSecond,runFirst,runConstant]
  change (if unary formHeightPR (decode n).2=0 then 0 else
    if (decode n).1=unary formHeightPR (decode n).2 then 1 else 0)=1 ↔ _
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i hn
      split at h
      · rename_i he
        obtain ⟨t,ht,hh⟩ := formHeightSound _ hn
        refine ⟨t,?_⟩
        rw [encodeFormula,ht,hh,← he]
        exact encoded n
      · contradiction
  · rintro ⟨t,rfl⟩
    rw [encodeFormula,decoded,formHeightExact]
    simp [Nat.ne_of_gt (formPositive t)]

#print axioms formValidExact
#print axioms termValidExact
end PALogic.Spec.PA.NumericSyntax
