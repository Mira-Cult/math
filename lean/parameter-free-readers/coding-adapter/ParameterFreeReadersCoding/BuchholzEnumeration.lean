
import ParameterFreeReadersCoding.BuchholzLegality

namespace ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

def cutCode (m k : Nat) : Nat := code (D 0 (B m k))

def cutValidPR (m k : Nat) : PR 1 :=
  eqIf (one legalPR (.proj 0)) (inc .zero)
    (two comparePR (.proj 0) (constant (cutCode m k))) .zero

theorem cutValidPRExact (m k n : Nat) :
    unary (cutValidPR m k) n=1 ↔ Legal (uncode n) ∧ LT (uncode n) (D 0 (B m k)) := by
  unfold unary cutValidPR
  simp only [runEq,runOne,runInc,runTwo,runConstant]
  change (if unary legalPR n=1 then test comparePR n (cutCode m k) else 0)=1 ↔ _
  rw [comparePRExact]
  simp only [cutCode,beforeCode,uncode_code]
  by_cases h : unary legalPR n=1
  · simp [h,(legalPRExact n).mp h,before_iff]
  · have h' : ¬Legal (uncode n) := fun h' => h ((legalPRExact n).mpr h')
    simp [h,h']

theorem cutValidBit (m k n : Nat) : unary (cutValidPR m k) n=0 ∨ unary (cutValidPR m k) n=1 := by
  unfold unary cutValidPR
  simp only [runEq,runOne,runInc,runTwo,runConstant]
  change (if unary legalPR n=1 then test comparePR n (cutCode m k) else 0)=0 ∨
    (if unary legalPR n=1 then test comparePR n (cutCode m k) else 0)=1
  rw [comparePRExact]
  by_cases h : unary legalPR n=1 <;> cases beforeCode n (cutCode m k) <;> simp [h]

/-- Count valid codes strictly below a bound. The underlying PR
predicate accepts precisely on a nonzero result. -/
def count (f : PR 1) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + if unary f n=0 then 0 else 1

def countPR (f : PR 1) : PR 1 :=
  .recN .zero (chooseZero (one f (.proj 1)) (.proj 0) (inc (.proj 0)))

theorem countPRExact (f : PR 1) (n : Nat) : unary (countPR f) n=count f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (chooseZero (one f (.proj 1) : PR 2) (.proj 0) (inc (.proj 0))).eval
       (cons (unary (countPR f) n) (cons n Fin.elim0))=_
    simp only [runChoose,runOne,runInc]
    change (if unary f n=0 then unary (countPR f) n else unary (countPR f) n+1)=_
    rw [ih,count]
    split <;> simp

theorem countMono (f : PR 1) {a b : Nat} (h : a≤b) : count f a≤count f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [count]; omega

def Selected (f : PR 1) (n c : Nat) : Prop := unary f c≠0 ∧ count f c=n

theorem selectedUnique (f : PR 1) {n a b : Nat} (ha : Selected f n a) (hb : Selected f n b) :
    a=b := by
  have ltCount {a b : Nat} (ha : unary f a≠0) (h : a<b) : count f a<count f b := by
    have hm := countMono f (show a+1≤b by omega)
    rw [count,ite_eq_right ha] at hm
    omega
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := ltCount ha.1 h
    have ea := ha.2
    have eb := hb.2
    omega
  · exact h
  · have := ltCount hb.1 h
    have ea := ha.2
    have eb := hb.2
    omega

theorem existsSelected (f : PR 1) (n bound : Nat) (h : n<count f bound) :
    ∃ c<bound, Selected f n c := by
  induction bound with
  | zero => simp [count] at h
  | succ bound ih =>
    by_cases hl : n<count f bound
    · obtain ⟨c,hc,hs⟩ := ih hl
      exact ⟨c,by omega,hs⟩
    · have hn : unary f bound≠0 := by
        intro he
        rw [count,ite_eq_left he,Nat.add_zero] at h
        exact hl h
      rw [count,ite_eq_right hn] at h
      exact ⟨bound,by omega,hn,by omega⟩

def selectStep (f : PR 1) : PR 3 :=
  chooseZero (.proj 0)
    (chooseZero (one f (.proj 1)) .zero
      (eqIf (one (countPR f) (.proj 1)) (.proj 2) (inc (.proj 1)) .zero))
    (.proj 0)

def selectPR (f : PR 1) : PR 2 := .recN .zero (selectStep f)

theorem selectEval (f : PR 1) (b n : Nat) :
    test (selectPR f) (b+1) n =
      if test (selectPR f) b n=0 then
        if unary f b=0 then 0 else if count f b=n then b+1 else 0
      else test (selectPR f) b n := by
  change (selectStep f).eval (cons (test (selectPR f) b n) (cons b (cons n Fin.elim0)))=_
  simp only [selectStep,runChoose,runOne,runEq,runInc]
  change (if test (selectPR f) b n=0 then
    (if unary f b=0 then 0 else if unary (countPR f) b=n then b+1 else 0)
    else test (selectPR f) b n) = _
  rw [countPRExact]

theorem selectBefore (f : PR 1) (n b : Nat) (h : ∀ c<b, ¬Selected f n c) :
    test (selectPR f) b n=0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [selectEval,ih (fun c hc => h c (by omega))]
    have hn := h b (by omega)
    unfold Selected at hn
    by_cases hf : unary f b=0
    · simp [hf]
    · have hc : count f b≠n := fun he => hn ⟨hf,he⟩
      simp [hf,hc]

theorem selectHit (f : PR 1) {n c b : Nat} (hc : Selected f n c) (h : c<b) :
    test (selectPR f) b n=c+1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hl : c<b
    · rw [selectEval,ih hl]; simp
    · have e : c=b := by omega
      subst b
      rw [selectEval,selectBefore f n c (fun d hd hs => by
        have := selectedUnique f hs hc
        omega)]
      simp [hc.1,hc.2]

def repeatOne : Nat → Term
  | 0 => .zero
  | n+1 => .cons 0 .zero (repeatOne n)

theorem repeatLegal (n : Nat) : Legal (repeatOne n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨True.intro,ih,?_,?_⟩
    · intro u h; simp [G] at h
    · cases n with
      | zero => trivial
      | succ n => exact Or.inr ⟨rfl,Or.inr rfl⟩

theorem repeatBelow (m k n : Nat) (hk : 0<k) :
    LT (repeatOne n) (D 0 (B m k)) := by
  cases n with
  | zero => exact .zero
  | succ n =>
    apply LT.arg
    cases k with
    | zero => omega
    | succ k => exact .zero

theorem repeatCodeLt (n : Nat) : code (repeatOne n)<code (repeatOne (n+1)) :=
  code_tail_lt 0 .zero (repeatOne n)

def repeatCodePR : PR 1 :=
  .recN .zero (inc (pair .zero (pair .zero (.proj 0))))

theorem repeatCodeExact (n : Nat) : unary repeatCodePR n=code (repeatOne n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inc (pair .zero (pair .zero (.proj 0))) : PR 2).eval
       (cons (unary repeatCodePR n) (cons n Fin.elim0))=_
    simp only [runInc,runPair]
    change encode 0 (encode 0 (unary repeatCodePR n))+1=_
    rw [ih]
    rfl

theorem repeatCount (m k n : Nat) (hk : 0<k) :
    n<count (cutValidPR m k) (code (repeatOne n)+1) := by
  have hv : ∀ n, unary (cutValidPR m k) (code (repeatOne n))≠0 := by
    intro n
    have h := (cutValidPRExact m k (code (repeatOne n))).mpr
      (by rw [uncode_code]; exact ⟨repeatLegal n,repeatBelow m k n hk⟩)
    omega
  induction n with
  | zero =>
    have h0 : unary (cutValidPR m k) 0≠0 := hv 0
    simp [repeatOne,code,count,h0]
  | succ n ih =>
    have hmono := countMono (cutValidPR m k)
      (show code (repeatOne n)+1≤code (repeatOne (n+1)) from repeatCodeLt n)
    rw [count,ite_eq_right (hv (n+1))]
    omega

/-- Bounded enumeration by increasing raw syntax code. The explicit
bound is the code of n copies of D_0 0, not an unbounded search. -/
def enumPR (m k : Nat) : PR 1 :=
  one pred (two (selectPR (cutValidPR m k)) (inc (one repeatCodePR (.proj 0))) (.proj 0))

theorem enumSelected (m k n : Nat) (hk : 0<k) :
    Selected (cutValidPR m k) n (unary (enumPR m k) n) := by
  obtain ⟨c,hc,hs⟩ := existsSelected (cutValidPR m k) n (code (repeatOne n)+1) (repeatCount m k n hk)
  unfold unary enumPR
  simp only [runOne,runPred,runTwo,runInc]
  change Selected (cutValidPR m k) n (test (selectPR (cutValidPR m k))
     (unary repeatCodePR n+1) n-1)
  rw [repeatCodeExact,selectHit _ hs hc,Nat.add_sub_cancel]
  exact hs

theorem enumLegal (m k n : Nat) (hk : 0<k) :
    Legal (uncode (unary (enumPR m k) n)) ∧
      LT (uncode (unary (enumPR m k) n)) (D 0 (B m k)) := by
  have h := enumSelected m k n hk
  rcases cutValidBit m k (unary (enumPR m k) n) with hb|hb
  · exact False.elim (h.1 hb)
  · exact (cutValidPRExact _ _ _).mp hb

theorem enumSurj (m k c : Nat) (hk : 0<k)
    (hc : Legal (uncode c) ∧ LT (uncode c) (D 0 (B m k))) :
    unary (enumPR m k) (count (cutValidPR m k) c)=c := by
  apply selectedUnique (cutValidPR m k)
  · exact enumSelected m k _ hk
  · have h := (cutValidPRExact m k c).mpr hc
    exact ⟨by omega,rfl⟩

theorem enumInj (m k : Nat) (hk : 0<k) {n q : Nat}
    (h : unary (enumPR m k) n=unary (enumPR m k) q) : n=q := by
  have hn := (enumSelected m k n hk).2
  have hq := (enumSelected m k q hk).2
  rw [h,hq] at hn
  exact hn.symm

def presentationPR (m k : Nat) : PR 2 :=
  two comparePR (one (enumPR m k) (.proj 0)) (one (enumPR m k) (.proj 1))

theorem presentationExact (m k n q : Nat) :
    test (presentationPR m k) n q=1 ↔
      LT (uncode (unary (enumPR m k) n)) (uncode (unary (enumPR m k) q)) := by
  unfold test presentationPR
  simp only [runTwo,runOne,comparePRExact,beforeCode]
  change (if before (uncode (unary (enumPR m k) n)) (uncode (unary (enumPR m k) q)) then 1 else 0)=1 ↔ _
  rw [← before_iff]
  cases before (uncode (unary (enumPR m k) n)) (uncode (unary (enumPR m k) q)) <;> simp

theorem presentationWF (m k : Nat) (hm : 0<m) (hk : 0<k) :
    WellFounded (fun x y => test (presentationPR m k) x y=1) := by
  let into := fun n => (⟨uncode (unary (enumPR m k) n),enumLegal m k n hk⟩ :
    {t : Term // Legal t ∧ LT t (D 0 (B m k))})
  apply Subrelation.wf _ (InvImage.wf into (finiteCutWF m k hm))
  intro x y h
  exact (presentationExact m k x y).mp h

#print axioms enumSelected
#print axioms enumSurj
#print axioms enumInj
#print axioms presentationExact
#print axioms presentationWF

end ParameterFreeReaders.Buchholz



namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code

def presentationElement (m k : Nat) (hk : 0<k) (n : Nat) :
    {t : Term // Legal t ∧ LT t (D 0 (B m k))} :=
  ⟨uncode (unary (enumPR m k) n),enumLegal m k n hk⟩

theorem presentationInj (m k : Nat) (hk : 0<k) {n q : Nat} :
    presentationElement m k hk n=presentationElement m k hk q → n=q := by
  intro h
  have h' := congrArg (fun x => code x.val) h
  simp only [presentationElement,code_uncode] at h'
  exact enumInj m k hk h'

theorem presentationSurj (m k : Nat) (hk : 0<k) :
    ∀ t, ∃ n, presentationElement m k hk n=t := by
  intro t
  refine ⟨count (cutValidPR m k) (code t.val),Subtype.ext ?_⟩
  have h := enumSurj m k (code t.val) hk (by simpa [uncode_code] using t.property)
  change uncode (unary (enumPR m k) (count (cutValidPR m k) (code t.val)))=t.val
  rw [h,uncode_code]

theorem presentationOrder (m k : Nat) (hk : 0<k) (n q : Nat) :
    test (presentationPR m k) n q=1 ↔
      LT (presentationElement m k hk n).val (presentationElement m k hk q).val :=
  presentationExact m k n q

theorem presentationLinear (m k : Nat) (hk : 0<k) (n q : Nat) :
    test (presentationPR m k) n q=1 ∨ n=q ∨ test (presentationPR m k) q n=1 := by
  rcases trichotomy (presentationElement m k hk n).val (presentationElement m k hk q).val with h|h|h
  · exact Or.inl ((presentationOrder m k hk n q).mpr h)
  · exact Or.inr (Or.inl (presentationInj m k hk (Subtype.ext h)))
  · exact Or.inr (Or.inr ((presentationOrder m k hk q n).mpr h))

theorem presentationIrrefl (m k n : Nat) :
    test (presentationPR m k) n n≠1 :=
  fun h => irrefl _ ((presentationExact m k n n).mp h)

theorem presentationTrans (m k : Nat) {x y z : Nat}
    (h : test (presentationPR m k) x y=1) (h' : test (presentationPR m k) y z=1) :
    test (presentationPR m k) x z=1 :=
  (presentationExact m k x z).mpr (trans ((presentationExact m k x y).mp h)
    ((presentationExact m k y z).mp h'))

#print axioms presentationInj
#print axioms presentationSurj
#print axioms presentationLinear
#print axioms presentationTrans

end ParameterFreeReaders.Buchholz

