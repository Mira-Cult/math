import StockSponsorOriginalRawProof

/-! A numerical, decidable seed-indexed subdomain. The bare mark
comparison is not well-founded on arbitrary numbers. Different original
proof seeds remain incomparable; this is not the calibrated global
literal order. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSeedDomain
open Aperture.Bridge (PR test)
open Aperture.Code (unary one two pair first second eqIf chooseZero constant)
open Aperture.Batch (encode decode decoded)
open StockSponsorSourceWordCheck (parsePR)
open StockSponsorSourceWordTyped (acceptProof)
open StockSponsorOriginalRawProof (admitPR admit_exact provesPR proves_fields raw_descent)
open StockSponsor.Static (code)
open StockSponsor (uniformCheck Below Before)
open StockSponsor.Number (FomegaPR Good Declines initial checkPR check_exact predecessor accessible)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof)

def seed (p : Nat) := test FomegaPR p 0

def seedPR : PR 1 := two FomegaPR (.proj 0) .zero

theorem seed_run (p : Nat) : unary seedPR p = seed p := by
  unfold unary seedPR
  rw [Aperture.Code.runTwo]
  rfl

def Domain (p w : Nat) : Prop :=
  unary (parsePR .proof) p = 1 ∧ unary admitPR p ≠ 0 ∧
    (w = seed p ∨ Declines w (seed p))

def domainPR : PR 2 :=
  let p := PR.proj 0
  let w := PR.proj 1
  let base := one seedPR p
  let yes := Aperture.Code.inc (PR.zero : PR 2)
  eqIf (one (parsePR .proof) p) yes
    (chooseZero (one admitPR p) .zero (eqIf w base yes (two checkPR w base))) .zero

theorem domain_exact (p w : Nat) : test domainPR p w = 1 ↔ Domain p w := by
  unfold test domainPR
  simp only [Aperture.Code.runEq,Aperture.Code.runChoose,Aperture.Code.runInc,
    Aperture.Code.runOne,Aperture.Code.runTwo,Aperture.Bridge.PR.eval]
  change (if unary (parsePR .proof) p = 1 then
    (if unary admitPR p = 0 then 0 else
     (if w = unary seedPR p then 1 else test checkPR w (unary seedPR p))) else 0) = 1 ↔ _
  rw [seed_run]
  by_cases a : unary (parsePR .proof) p = 1 <;>
    by_cases b : unary admitPR p = 0 <;>
    by_cases c : w = seed p <;> simp [Domain,Declines,a,b,c]

theorem domain_good {p w : Nat} (h : Domain p w) : Good w := by
  obtain ⟨s,rfl⟩ := (acceptProof p).mp h.1
  have issued : Good (seed (proof s)) := by
    have ready := h.2.1
    rw [admit_exact] at ready
    cases e : uniformCheck s with
    | none => exact False.elim (ready (by rw [e]; rfl))
    | some q => exact initial s q e
  rcases h.2.2 with e|e
  · exact e ▸ issued
  · obtain ⟨v,pin⟩ := issued
    rw [← pin] at e
    obtain ⟨v',e',_⟩ := predecessor e
    exact ⟨v',e'⟩

def lessPR : PR 2 :=
  let v := PR.proj 0
  let w := PR.proj 1
  let p := one first v
  let q := one first w
  let a := one second v
  let b := one second w
  let yes := Aperture.Code.inc (PR.zero : PR 2)
  eqIf p q
    (eqIf (two domainPR p a) yes (eqIf (two domainPR q b) yes (two checkPR a b) .zero) .zero)
    .zero

def Less (v w : Nat) := test lessPR v w = 1

theorem less_exact (v w : Nat) : Less v w ↔
    (decode v).1 = (decode w).1 ∧
      Domain (decode v).1 (decode v).2 ∧ Domain (decode w).1 (decode w).2 ∧
      Declines (decode v).2 (decode w).2 := by
  unfold Less test lessPR
  simp only [Aperture.Code.runEq,Aperture.Code.runInc,Aperture.Code.runOne,Aperture.Code.runFirst,
    Aperture.Code.runSecond,Aperture.Code.runTwo,Aperture.Bridge.PR.eval]
  change (if (decode v).1 = (decode w).1 then
    (if test domainPR (decode v).1 (decode v).2 = 1 then
      (if test domainPR (decode w).1 (decode w).2 = 1 then test checkPR (decode v).2 (decode w).2 else 0)
      else 0) else 0) = 1 ↔ _
  rw [← domain_exact,← domain_exact]
  constructor
  · intro h
    by_cases e : (decode v).1 = (decode w).1
    · rw [ite_eq_left e] at h
      by_cases a : test domainPR (decode v).1 (decode v).2 = 1
      · rw [ite_eq_left a] at h
        by_cases b : test domainPR (decode w).1 (decode w).2 = 1
        · rw [ite_eq_left b] at h
          exact ⟨e,a,b,h⟩
        · rw [ite_eq_right b] at h
          contradiction
      · rw [ite_eq_right a] at h
        contradiction
    · rw [ite_eq_right e] at h
      contradiction
  · rintro ⟨e,a,b,h⟩
    rw [ite_eq_left e,ite_eq_left a,ite_eq_left b]
    exact h

theorem liftAcc {m : Nat} (a : Acc Declines m) :
    ∀ w, (decode w).2 = m → Acc Less w := by
  induction a with
  | intro m _ ih =>
    intro w e
    constructor
    intro v h
    have ed := (less_exact v w).mp h |>.2.2.2
    rw [e] at ed
    exact ih (decode v).2 ed v rfl

theorem well_founded : WellFounded Less := by
  constructor
  intro w
  by_cases g : Domain (decode w).1 (decode w).2
  · exact liftAcc (accessible (domain_good g)) w rfl
  · exact ⟨w,fun v h => False.elim (g ((less_exact v w).mp h).2.2.1)⟩

theorem transFrom {a b c : Nat} (g : Good c) (ab : Declines a b) (bc : Declines b c) :
    Declines a c := by
  obtain ⟨C,rfl⟩ := g
  obtain ⟨B,rfl,BC⟩ := predecessor bc
  obtain ⟨A,rfl,AB⟩ := predecessor ab
  exact (check_exact A.val C.val).mpr (Below.trans AB BC)

def certifiedPR : PR 2 := pair (.proj 0) FomegaPR

theorem certified_run (p n : Nat) :
    test certifiedPR p n = encode p (test FomegaPR p n) := by
  unfold test certifiedPR
  rw [Aperture.Code.runPair]
  rfl

theorem some_positive (q : Z3Source.Seq) : code (some q) ≠ 0 := by
  change code q + 1 ≠ 0
  exact Nat.succ_ne_zero (code q)

theorem stage_domain (p : Nat) (ok : unary provesPR p = 1) (n : Nat) :
    Domain p (test FomegaPR p n) := by
  have h := (proves_fields p).mp ok
  have nn : unary admitPR p ≠ 0 := by
    rw [h.2]
    exact some_positive StockIndexedUnifiedBadTotal.contradiction
  refine ⟨h.1,nn,?_⟩
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    apply Or.inr
    have sh := (raw_descent p n ok).2
    rcases ih with same|prior
    · exact same ▸ sh
    · exact transFrom (raw_descent p 0 ok).1 sh prior

theorem descent (p n : Nat) (ok : unary provesPR p = 1) :
    Less (test certifiedPR p (n+1)) (test certifiedPR p n) := by
  rw [certified_run,certified_run,less_exact,decoded,decoded]
  exact ⟨rfl,stage_domain p ok (n+1),stage_domain p ok n,(raw_descent p n ok).2⟩

theorem rejects_loop (p n : Nat) : ¬ Domain p (StockSponsor.Number.loopWord n) :=
  fun h => StockSponsor.Number.rejected n (domain_good h)

#print axioms rejects_loop
#print axioms domain_exact
#print axioms well_founded
#print axioms descent
end StockSponsorSeedDomain
