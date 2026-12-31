import TreeOrdinalInterpretation
import GradedClocks.Internal.ApertureOracle
import Mathlib.Computability.Halting
import Mathlib.SetTheory.Cardinal.Ordinal
set_option autoImplicit false
namespace OrdinalAnalysis.Continuation
open Ordinal
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- The result-labelled version of the existing countably branching
rank tree. Grafting is ordinary structural substitution. -/
inductive ReturnTree (A : Type) where
  | return' (a : A)
  | query (f : Nat→ReturnTree A)
namespace ReturnTree
variable {A B C : Type}
def bind (t : ReturnTree A) (k : A→ReturnTree B) : ReturnTree B :=
  match t with
  | .return' a=>k a
  | .query f=>.query fun n=>bind (f n) k

def erase : ReturnTree A→Aperture.Tree Nat
  | .return' _=>.leaf
  | .query f=>.node fun n=>erase (f n)

theorem bindAssoc (t : ReturnTree A) (k : A→ReturnTree B) (l : B→ReturnTree C) :
    bind (bind t k) l=bind t (fun a=>bind (k a) l) := by
  induction t with
  | return' a=>rfl
  | query f ih=>simp only [bind,ih]

theorem bindReturn (t : ReturnTree A) : bind t ReturnTree.return'=t := by
  induction t with
  | return' =>rfl
  | query f ih=>simp [bind,ih]

noncomputable def profile (t : ReturnTree A) (w : A→Ordinal.{0}) : Ordinal.{0} :=
  match t with
  | .return' a=>w a
  | .query f=>⨆ n,profile (f n) w+1

theorem profileSubstitute (t : ReturnTree A) (k : A→ReturnTree B) (w : B→Ordinal.{0}) :
    profile (bind t k) w=profile t (fun a=>profile (k a) w) := by
  induction t with
  | return' =>rfl
  | query f ih=>simp only [bind,profile,ih]

theorem profileMono (t : ReturnTree A) {w v : A→Ordinal.{0}} (h : ∀ a,w a≤v a) :
    profile t w≤profile t v := by
  induction t with
  | return' a=>exact h a
  | query f ih =>
    apply Ordinal.iSup_le
    intro n
    exact le_trans (add_le_add (ih n) (le_refl _)) (Ordinal.le_iSup (fun n=>profile (f n) v+1) n)

theorem profileCountable (t : ReturnTree A) (w : A→Ordinal.{0})
    (hw : ∀ a,(w a).card≤Cardinal.aleph0) : (profile t w).card≤Cardinal.aleph0 := by
  induction t with
  | return' a =>exact hw a
  | query f ih =>
    apply Ordinal.card_iSup_le_lift (by simp)
    intro n
    rw [Ordinal.card_add_one]
    calc
      _ ≤ Cardinal.aleph0+1 := add_le_add (ih n) le_rfl
      _ = _ := Cardinal.add_one_of_aleph0_le le_rfl

#print axioms profileCountable
theorem profileRank (t : ReturnTree A) :
    profile t (fun _=>0)=NativeQuery.TreeOrdinalInterpretation.rank (erase t) := by
  induction t with
  | return' =>rfl
  | query f ih=>simp only [profile,erase,NativeQuery.TreeOrdinalInterpretation.rank,ih]

def firstReply : ReturnTree Nat := .query fun n=>.query fun _=>.return' n
def secondReply : ReturnTree Nat := .query fun _=>.query fun n=>.return' n

theorem supConst (a : Ordinal.{0}) : (⨆ _ : Nat,a)=a :=
  le_antisymm (Ordinal.iSup_le fun _=>le_rfl) (Ordinal.le_iSup (fun _ : Nat=>a) 0)

theorem oneAddOne : (1:Ordinal.{0})+1=2 := by
  simpa using (Nat.cast_add (R:=Ordinal.{0}) 1 1).symm

theorem scalarRanksSame :
    profile firstReply (fun _=>0)=2 ∧ profile secondReply (fun _=>0)=2 := by
  simp [firstReply,secondReply,profile,oneAddOne]

theorem supNatOffset (k : Nat) : (⨆ n : Nat,(n:Ordinal.{0})+k)=Ordinal.omega0 := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    rw [←Nat.cast_add]
    exact (Ordinal.natCast_lt_omega0 _).le
  · rw [←Ordinal.iSup_natCast]
    apply Ordinal.iSup_le
    intro n
    exact le_trans (le_self_add) (Ordinal.le_iSup (fun n : Nat=>(n:Ordinal.{0})+k) n)

theorem firstWeighted : profile firstReply (fun n=>(n:Ordinal.{0}))=Ordinal.omega0 := by
  simp only [firstReply,profile,supConst,add_assoc,oneAddOne]
  exact supNatOffset 2
theorem secondWeighted : profile secondReply (fun n=>(n:Ordinal.{0}))=Ordinal.omega0+1 := by
  simp only [secondReply,profile,supConst]
  have h:=supNatOffset 1
  simp only [Nat.cast_one] at h
  rw [h]

def repeats (n a : Nat) : ReturnTree Nat :=
  match n with
  | 0=>.return' a
  | n+1=>.query fun _=>repeats n a
theorem repeatsRank (n a : Nat) : profile (repeats n a) (fun _=>0)=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [repeats,profile,ih,Nat.cast_succ]

theorem scalarSubstitutionFails :
    profile firstReply (fun _=>0)=profile secondReply (fun _=>0) ∧
    profile (bind firstReply (fun n=>repeats n n)) (fun _=>0) ≠
      profile (bind secondReply (fun n=>repeats n n)) (fun _=>0) := by
  refine ⟨scalarRanksSame.1.trans scalarRanksSame.2.symm,?_⟩
  rw [profileSubstitute,profileSubstitute]
  simp only [repeatsRank,firstWeighted,secondWeighted]
  exact ne_of_lt (lt_add_one _)

def depthOne (f : Nat→Nat) : ReturnTree Nat := .query fun n=>.return' (f n)
theorem depthOneRange {f g : Nat→Nat} :
    (∀ w,profile (depthOne f) w≤profile (depthOne g) w) ↔
      Set.range f ⊆ Set.range g := by
  constructor
  · intro h a ha
    by_contra hn
    let w : Nat→Ordinal.{0}:=fun i=>if i=a then 1 else 0
    have lo : (2:Ordinal.{0})≤profile (depthOne f) w := by
      obtain ⟨n,rfl⟩:=ha
      exact le_trans (by simp [w,oneAddOne]) (Ordinal.le_iSup (fun n=>w (f n)+1) n)
    have hi : profile (depthOne g) w≤1 := by
      apply Ordinal.iSup_le
      intro n
      have e : g n≠a:=fun e=>hn ⟨n,e⟩
      simp [profile,w,e]
    have e : (2:Ordinal.{0})≤1:=lo.trans ((h w).trans hi)
    exact (not_le_of_gt (show (1:Ordinal.{0})<2 from by rw [←oneAddOne]; exact lt_add_one _)) e
  · intro h w
    apply Ordinal.iSup_le
    intro n
    obtain ⟨j,hj⟩:=h (Set.mem_range_self n)
    change w (f n)+1≤_
    rw [←hj]
    exact Ordinal.le_iSup (fun j=>w (g j)+1) j

theorem depthOneEquality {f g : Nat→Nat} :
    (∀ w,profile (depthOne f) w=profile (depthOne g) w) ↔
      Set.range f=Set.range g := by
  constructor
  · intro h
    exact Set.Subset.antisymm (depthOneRange.mp (fun w=>(h w).le)) (depthOneRange.mp (fun w=>(h w).ge))
  · intro h w
    exact le_antisymm (depthOneRange.mpr h.le w) (depthOneRange.mpr h.ge w)

def haltSeen (c : Code) (n : Nat) : Bool := (evaln n c 0).isSome
def haltMap (c : Code) (n : Nat) : Nat := if haltSeen c n then 1 else 0
theorem haltSeenPrim : Primrec₂ haltSeen :=
  (Primrec.option_isSome.comp (primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).to₂
theorem haltMapPrim (c : Code) : Primrec (haltMap c) := by
  apply (Primrec.cond (haltSeenPrim.comp (Primrec.const c) Primrec.id) (Primrec.const 1) (Primrec.const 0)).of_eq
  intro n
  unfold haltMap
  simp only [id_eq]
  cases haltSeen c n <;> rfl

theorem haltSeenExact (c : Code) : (∃ n,haltSeen c n=true) ↔ (c.eval 0).Dom := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨x,hx⟩:=Option.isSome_iff_exists.mp h
    exact (Part.dom_iff_mem).mpr ⟨x,evaln_sound hx⟩
  · intro h
    obtain ⟨x,hx⟩:=Part.dom_iff_mem.mp h
    obtain ⟨n,hn⟩:=evaln_complete.mp hx
    exact ⟨n,Option.isSome_iff_exists.mpr ⟨x,hn⟩⟩

theorem haltProfileExact (c : Code) :
    (∀ w,profile (depthOne (haltMap c)) w=profile (depthOne (fun _=>0)) w) ↔ ¬(c.eval 0).Dom := by
  rw [depthOneEquality]
  constructor
  · intro h hc
    obtain ⟨n,hn⟩:= (haltSeenExact c).mpr hc
    have e : (1:Nat) ∈ Set.range (haltMap c):=⟨n,by simp [haltMap,hn]⟩
    rw [h] at e
    simp at e
  · intro hc
    have h : haltMap c=(fun _=>0) := by
      funext n
      have h' : haltSeen c n=false := by
        cases e:haltSeen c n <;> simp_all
        exact hc ((haltSeenExact c).mp ⟨n,e⟩)
      simp [haltMap,h']
    rw [h]

theorem noComputableDepthOneEquality :
    ¬ComputablePred (fun c=>∀ w,profile (depthOne (haltMap c)) w=profile (depthOne (fun _=>0)) w) := by
  intro h
  exact ComputablePred.halting_problem 0
    ((h.of_eq haltProfileExact).not.of_eq fun _=>not_not)

/-- Existing oracle dialogue syntax forgets only the address of the
query, not the branch or its returned value. -/
def fromDialogue : Aperture.Pure.Oracle.Dialogue→ReturnTree Aperture.Pure.Oracle.Data
  | .leaf x=>.return' x
  | .read _ f=>.query fun n=>fromDialogue (f n)

theorem fromDialogueJoin (t : Aperture.Pure.Oracle.Dialogue)
    (k : Aperture.Pure.Oracle.Data→Aperture.Pure.Oracle.Dialogue) :
    fromDialogue (Aperture.Pure.Oracle.join t k)=bind (fromDialogue t) (fun a=>fromDialogue (k a)) := by
  induction t with
  | leaf=>rfl
  | read i f ih=>simp only [Aperture.Pure.Oracle.join,fromDialogue,bind,ih]

theorem actualDialogueSubstitute (t : Aperture.Pure.Oracle.Dialogue)
    (k : Aperture.Pure.Oracle.Data→Aperture.Pure.Oracle.Dialogue)
    (w : Aperture.Pure.Oracle.Data→Ordinal.{0}) :
    profile (fromDialogue (Aperture.Pure.Oracle.join t k)) w =
      profile (fromDialogue t) (fun a=>profile (fromDialogue (k a)) w) := by
  rw [fromDialogueJoin,profileSubstitute]

#print axioms actualDialogueSubstitute
#print axioms profileSubstitute
#print axioms scalarSubstitutionFails
#print axioms depthOneEquality
#print axioms noComputableDepthOneEquality
end ReturnTree
end OrdinalAnalysis.Continuation
