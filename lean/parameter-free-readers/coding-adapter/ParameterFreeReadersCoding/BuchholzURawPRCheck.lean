import ParameterFreeReadersCoding.BuchholzURawPRRoot

set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
attribute [local instance] Classical.propDecidable

def supportScanStep : PR 5 :=
  let acc : PR 5 := .proj 0
  let u : PR 5 := .proj 1
  let a : PR 5 := .proj 2
  let n : PR 5 := .proj 3
  let w : PR 5 := .proj 4
  chooseZero acc .zero
    (chooseZero (three firstGeneratorPR a .zero u) (inc .zero)
      (eqIf (tableLookup n u w) (inc .zero) (inc .zero) .zero))

def supportScanPR : PR 4 := .recN (inc .zero) supportScanStep

theorem supportScanExact (k a n w : Nat) :
    eval4 supportScanPR k a n w =
      if ∀ u<k,uncode u∈F 0 (uncode a)→((unpack w)[n-1-u]?).getD 0=1 then 1 else 0 := by
  induction k with
  | zero=>change 1=_; simp
  | succ k ih=>
    change supportScanStep.eval (cons (eval4 supportScanPR k a n w) (cons k (cons a (cons n (cons w Fin.elim0)))))=_
    simp only [supportScanStep,runChoose,runThree,runEq,runInc,lookupEval]
    change (if eval4 supportScanPR k a n w=0 then 0 else
      if eval3 firstGeneratorPR a 0 k=0 then 1 else
      if ((unpack w)[n-1-k]?).getD 0=1 then 1 else 0)=_
    rw [ih,firstGeneratorPRExact]
    let P:=∀ u<k,uncode u∈F 0 (uncode a)→((unpack w)[n-1-u]?).getD 0=1
    let Q:=uncode k∈F 0 (uncode a)→((unpack w)[n-1-k]?).getD 0=1
    have he : (∀ u<k+1,uncode u∈F 0 (uncode a)→((unpack w)[n-1-u]?).getD 0=1) ↔ P∧Q := by
      constructor
      · intro h
        exact ⟨fun u hu=>h u (by omega),h k (by omega)⟩
      · intro h u hu hu'
        by_cases e:u=k
        · subst u; exact h.2 hu'
        · exact h.1 u (by omega) hu'
    simp only [he]
    by_cases hp:P <;> by_cases hk:uncode k∈F 0 (uncode a) <;>
      by_cases hq:((unpack w)[n-1-k]?).getD 0=1 <;>
      simp [←show P=(∀ u<k,uncode u∈F 0 (uncode a)→((unpack w)[n-1-u]?).getD 0=1) from rfl,hp,Q,hk,hq]

def generatedBody : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let N : PR 4 := .proj 2
  let l:=one lastPR n
  let i:=one first l
  let a:=one second l
  chooseZero n .zero
    (chooseZero (four encodedRootPR N i a n) .zero (four supportScanPR n a n w))

def rawGeneratedPR : PR 2 :=
  four generatedBody (.proj 1) (three (table2PR generatedBody) (.proj 1) (.proj 0) .zero) (.proj 0) .zero

theorem generatedBodyExact (N n w z : Nat) :
    eval4 generatedBody n w N z =
      if n=0 then 0 else
      let (i,a):=Aperture.Batch.decode (lastCode (uncode n))
      if rootBit N i (uncode a) (uncode n) then
        if ∀ u<n,uncode u∈F 0 (uncode a)→((unpack w)[n-1-u]?).getD 0=1 then 1 else 0
      else 0 := by
  unfold eval4 generatedBody
  simp only [runChoose,runFour,runOne,runFirst,runSecond,lastPRExact,encodedRootExact,supportScanExact]
  let i:=(Aperture.Batch.decode (lastCode (uncode n))).1
  let a:=(Aperture.Batch.decode (lastCode (uncode n))).2
  let k:=∀ u<n,uncode u∈F 0 (uncode a)→((unpack w)[n-1-u]?).getD 0=1
  change (if n=0 then 0 else if (if rootBit N i (uncode a) (uncode n) then 1 else 0)=0 then 0 else if k then 1 else 0)=_
  change _=(if n=0 then 0 else if rootBit N i (uncode a) (uncode n) then if k then 1 else 0 else 0)
  by_cases h:rootBit N i (uncode a) (uncode n)=true <;> simp [h]

theorem lastCodeSize (t : Term) (i : Nat) (a : Term)
    (h : lastPrincipal t=some (i,a)) : code a<code t := by
  induction t with
  | zero=>cases h
  | cons j b t ib it=>
    cases t with
    | zero=>
      have e:(j,b)=(i,a):=Option.some.inj h
      cases e
      exact code_arg_lt _ _ _
    | cons k c u=>
      have e:=it (show lastPrincipal (.cons k c u)=some (i,a) from h)
      exact Nat.lt_trans e (code_tail_lt j b (.cons k c u))

theorem rawRootChildren (N : Nat) (t : Term) (i : Nat) (a : Term)
    (h : lastPrincipal t=some (i,a)) :
    RawGenerated N t ↔ rootBit N i a t=true ∧ ∀ u∈F 0 a,RawGenerated N u := by
  constructor
  · intro hg
    cases hg with
    | node n sep b hp hb hv children=>
      have e:lastPrincipal (rawPad (rawTag n sep) b)=some (rawTag n sep,b):=lastAppend _ _ _
      rw [e] at h
      have eq:(rawTag n sep,b)=(i,a):=Option.some.inj h
      cases eq
      refine ⟨(rootBitExact _ _ _ _).mpr ⟨n,sep,hp,hb,rfl,hv,rfl⟩,?_⟩
      rw [←opaqueSupport]
      exact children
  · rintro ⟨hr,hc⟩
    obtain ⟨n,sep,hp,hN,hi,hv,eq⟩:=(rootBitExact _ _ _ _).mp hr
    rw [eq,hi]
    apply RawGenerated.node _ _ _ hp hN hv
    rw [opaqueSupport]
    exact hc

theorem rawGeneratedNonzero {N : Nat} {t : Term} (h : RawGenerated N t) : t≠.zero := by
  cases h with
  | node n sep a hp hn hv children =>
    intro h
    have e:lastPrincipal (rawPad (rawTag n sep) a)=some (rawTag n sep,a):=lastAppend _ _ _
    rw [h] at e
    cases e

theorem lastPrincipalExists (t : Term) (h : t≠.zero) : ∃ j b,lastPrincipal t=some (j,b) := by
  induction t with
  | zero=>exact False.elim (h rfl)
  | cons i a t ia it=>
    cases t with
    | zero=>exact ⟨i,a,rfl⟩
    | cons j b v=>exact it (by intro h; cases h)

theorem generatedTableExact (N n : Nat) :
    eval4 generatedBody n (pack (table2 generatedBody N 0 n)) N 0 =
      if RawGenerated N (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht:uncode n=t
    have hn:n=code t:=by rw [←ht,code_uncode]
    have hr:∀ a : Term,code a<n→((table2 generatedBody N 0 n)[n-1-code a]?).getD 0=
        if RawGenerated N a then 1 else 0 := by
      intro a ha
      rw [table2LookupExact _ _ _ _ _ ha,ih _ ha,uncode_code]
    rw [generatedBodyExact,unpack_pack,hn]
    cases t with
    | zero=>
      have h : ¬RawGenerated N .zero:=fun e=>rawGeneratedNonzero e rfl
      simp [code,h]
    | cons i a t=>
      let T:=Term.cons i a t
      have nz:code T≠0:=by simp [T,code]
      have hex:∃ j b,lastPrincipal T=some (j,b) := lastPrincipalExists T (by intro h; exact nz (congrArg code h))
      obtain ⟨j,b,he⟩:=hex
      have hlast:lastCode T=encode j (code b):=by unfold lastCode; rw [he]
      change (if code T=0 then 0 else _) = if RawGenerated N T then 1 else 0
      rw [ite_eq_right nz,uncode_code,hlast,decoded]
      simp only [uncode_code]
      have hroot:=rawRootChildren N T j b he
      have hchildren :
          (∀ u<code T,uncode u∈F 0 b →
            ((table2 generatedBody N 0 (code T))[code T-1-u]?).getD 0=1) ↔
          ∀ u∈F 0 b,RawGenerated N u := by
        constructor
        · intro h u hu
          have hs:code u<code T:=Nat.lt_trans (code_G_lt 0 b (F_subset_G 0 b hu)) (lastCodeSize T j b he)
          have hval:=h (code u) hs (by simpa only [uncode_code] using hu)
          have hrr:=hr u (by rw [hn]; exact hs)
          rw [hn] at hrr
          rw [hrr] at hval
          by_cases e:RawGenerated N u
          · exact e
          · simp [e] at hval
        · intro h u hu hu'
          have hrr:=hr (uncode u) (by rw [code_uncode,hn]; exact hu)
          rw [code_uncode,hn] at hrr
          rw [hrr]
          simp [h _ hu']
      change (if rootBit N j b T=true then
        if ∀ u<code T,uncode u∈F 0 b→((table2 generatedBody N 0 (code T))[code T-1-u]?).getD 0=1 then 1 else 0 else 0)=_
      simp only [hchildren,hroot]
      by_cases he' : rootBit N j b T=true <;> simp [he']

theorem rawGeneratedPRExact (N n : Nat) :
    test rawGeneratedPR N n=1 ↔ RawGenerated N (uncode n) := by
  unfold test rawGeneratedPR
  simp only [runFour,runThree]
  change eval4 generatedBody n (eval3 (table2PR generatedBody) n N 0) N 0=1 ↔ _
  rw [table2Eval,generatedTableExact]
  split <;> simp_all

#print axioms rawGeneratedPRExact
end ParameterFreeReaders.Buchholz.Relative
