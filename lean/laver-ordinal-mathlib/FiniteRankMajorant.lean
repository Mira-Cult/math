import ContinuationOrdinal
set_option autoImplicit false
namespace OrdinalAnalysis.Continuation.ReturnTree
open Ordinal Nat.Partrec.Code
open Nat.Partrec (Code)

theorem haltSeenMono {c : Code} {m n : Nat} (h:m≤n) (e:haltSeen c m=true) :
    haltSeen c n=true := by
  obtain ⟨x,hx⟩:=Option.isSome_iff_exists.mp e
  exact Option.isSome_iff_exists.mpr ⟨x,evaln_mono h hx⟩

def firstSeen (c : Code) : Nat→Nat
  | 0=>0
  | n+1=>let s:=firstSeen c n; if s=0 then (if haltSeen c (n+1) then n+1 else 0) else s
theorem firstSeenPrim : Primrec₂ firstSeen := by
  let step (c : Code) (p : Nat×Nat) := if p.2=0 then (if haltSeen c (p.1+1) then p.1+1 else 0) else p.2
  have h : Primrec (fun q : Code×(Nat×Nat)=>step q.1 q.2) := by
    have hz : Primrec (fun q : Code×(Nat×Nat)=> q.2.2==0) :=
      Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hn : Primrec (fun q : Code×(Nat×Nat)=>q.2.1+1) :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hh : Primrec (fun q : Code×(Nat×Nat)=>haltSeen q.1 (q.2.1+1)) :=
      haltSeenPrim.comp Primrec.fst hn
    apply (Primrec.cond hz (Primrec.cond hh hn (Primrec.const 0)) (Primrec.snd.comp Primrec.snd)).of_eq
    intro q
    simp [step]
  apply (Primrec.nat_rec (Primrec.const 0) h.to₂).of_eq
  intro c n
  change Nat.rec 0 (fun n a=>step c (n,a)) n=firstSeen c n
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [firstSeen,ih,step]

theorem firstSeenNoHalt (c : Code) (h : ¬(c.eval 0).Dom) (n : Nat) :
    firstSeen c n=0 := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    have e:haltSeen c (n+1)=false:=by
      cases e:haltSeen c (n+1)
      · rfl
      · exact False.elim (h ((haltSeenExact c).mp ⟨_,e⟩))
    simp [firstSeen,ih,e]

theorem firstSeenLeast (c : Code) {s : Nat} (hs : haltSeen c s=true)
    (hm : ∀ i,i<s→haltSeen c i=false) (n : Nat) :
    firstSeen c n=if s≤n then s else 0 := by
  have hpos : 0<s:=by cases s; simp [haltSeen,evaln] at hs; omega
  induction n with
  | zero=>simp [firstSeen,Nat.ne_of_gt hpos]
  | succ n ih =>
    rw [firstSeen,ih]
    by_cases h:s≤n
    · simp [h,show s≠0 by omega,show s≤n+1 by omega]
    · simp only [h,ite_false,ite_true]
      by_cases e:s=n+1
      · subst s
        simp [hs]
      · have hlt:n+1<s:=by omega
        simp [hm _ hlt,show ¬s≤n+1 by omega]

def haltRankTree (c : Code) : ReturnTree Nat :=
  .query fun n=>repeats (firstSeen c n) 0

theorem haltRankNone (c : Code) (h:¬(c.eval 0).Dom) :
    profile (haltRankTree c) (fun _=>0)=1 := by
  simp [haltRankTree,profile,repeatsRank,firstSeenNoHalt c h]

theorem haltRankSome (c : Code) {s : Nat} (hs : haltSeen c s=true)
    (hm : ∀ i,i<s→haltSeen c i=false) :
    profile (haltRankTree c) (fun _=>0)=(s:Ordinal.{0})+1 := by
  simp only [haltRankTree,profile,repeatsRank,firstSeenLeast c hs hm]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    split <;> simp
  · exact le_trans (by simp) (Ordinal.le_iSup (fun n : Nat=>((if s≤n then s else 0 : Nat):Ordinal.{0})+1) s)

theorem firstSeenBound (c : Code) {k : Nat}
    (hh : (c.eval 0).Dom) (h : profile (haltRankTree c) (fun _=>0)≤(k:Ordinal.{0})) :
    haltSeen c k=true := by
  obtain ⟨n,hn⟩:=(haltSeenExact c).mpr hh
  have hex : ∃ n,haltSeen c n=true:=⟨n,hn⟩
  let s:=Nat.find hex
  have hs : haltSeen c s=true:=Nat.find_spec hex
  have hm (i : Nat) (hi:i<s) : haltSeen c i=false := by
    cases e:haltSeen c i with
    | false=>rfl
    | true=>exact False.elim (Nat.not_le_of_lt hi (Nat.find_min' hex e))
  have hsk : (s:Ordinal.{0})+1≤k := (haltRankSome c hs hm).symm ▸ h
  have hle : (s:Ordinal.{0})≤k := le_trans (le_of_lt (lt_add_one _)) hsk
  exact haltSeenMono (Nat.cast_le.mp hle) hs

/-- A finite-value test is a contract supplied by an actual decorated
index's constructor traversal. The obstruction itself does not
assume an arbitrary computable order has such a test. -/
theorem finiteMajorantObstruction (m : Code→Nat) (value : Nat→Ordinal.{0})
    (finiteTest : Code→Option Nat) (ht : Computable finiteTest)
    (hexact : ∀ c k,finiteTest c=some k ↔ value (m c)=(k:Ordinal.{0}))
    (hmajor : ∀ c,profile (haltRankTree c) (fun _=>0)≤value (m c)) :
    ∃ c,profile (haltRankTree c) (fun _=>0)=1 ∧ Ordinal.omega0≤value (m c) := by
  by_contra! h
  have hf : ∀ c, ¬(c.eval 0).Dom → ∃ k,finiteTest c=some k := by
    intro c hc
    have hb := h c (haltRankNone c hc)
    obtain ⟨k,hk⟩:=Ordinal.lt_omega0.mp hb
    exact ⟨k,(hexact c k).mpr hk⟩
  let test : Code→Bool:=fun c=>
    match finiteTest c with
    | none=>true
    | some k=>haltSeen c k
  have ht' : Computable test := by
    apply (Computable.option_casesOn ht (Computable.const true) (haltSeenPrim.to_comp)).of_eq
    intro c
    unfold test
    cases finiteTest c <;> rfl
  apply ComputablePred.halting_problem 0
  apply ComputablePred.of_eq (p:=fun c=>test c=true)
  · exact ComputablePred.computable_iff.mpr ⟨test,ht',rfl⟩
  · intro c
    constructor
    · intro e
      by_contra hc
      obtain ⟨k,hk⟩:=hf c hc
      have h' : haltSeen c k=true:=by simpa [test,hk] using e
      exact hc ((haltSeenExact c).mp ⟨k,h'⟩)
    · intro hc
      cases e:finiteTest c with
      | none=>simp [test,e]
      | some k =>
        simp [test,e]
        exact firstSeenBound c hc ((hexact c k).mp e ▸ hmajor c)

#print axioms haltRankSome
#print axioms finiteMajorantObstruction
end OrdinalAnalysis.Continuation.ReturnTree
