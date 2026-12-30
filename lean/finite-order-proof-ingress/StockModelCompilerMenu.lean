import StockModelCompilerAtlas

/-! The grammar and actual selected request slots agree on every rule.
Model proof codes are not decoded to Lean source Pf values. The only host
case split enumerates the fixed finite clause vocabulary. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerMenu
open Bridge Code
open StockSponsor.Static (Branch)
open StockModelOriginalCutSelect (cutTable)
open StockModelCompilerChild (fetched)
open StockModelCompilerAtlas (askAt)
open StockModelCompilerZero (terminalTag)
open StockModelCompilerOne (unaryTag rawEntry)
open StockModelCompilerTwo (binaryTag)
open StockModelCompilerArm (unarySlot leftSlot rightSlot arg same)
open StockModelSourceGrammar (Parsed Slots SlotType proof_node pick_list pickModel cannot_zero)
open StockSponsorSourceWordCheck (Rule Kind clauses)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

def proofSlot (xs : List StockSponsorSourceWordCheck.Slot) (i : Nat) : Prop := xs[i-1]? = some (.child .proof)
def fits (k : Rule) : Prop := terminalTag k.1 ∨
  (unaryTag k.1 ∧ proofSlot k.2 (unarySlot k.1)) ∨
  (binaryTag k.1 ∧ proofSlot k.2 (leftSlot k.1) ∧ proofSlot k.2 (rightSlot k.1))

instance (k : Rule) : Decidable (fits k) := by
  unfold fits terminalTag unaryTag binaryTag proofSlot
  infer_instance

theorem catalogue : (clauses .proof).all (fun x => decide (fits x)) = true := by decide

theorem catalogue_case (r : Rule) (hr : r ∈ clauses .proof) : fits r :=
  of_decide_eq_true ((List.all_eq_true).mp catalogue r hr)

omit [Model M] in
theorem slot_owned (w : M) (a : Nat) (slots : List StockSponsorSourceWordCheck.Slot)
    (holds : Slots w a slots) (n : Nat) (h : slots[n]? = some (.child .proof)) :
    Parsed .proof (nth w (a+n)) := by
  induction slots generalizing a n with
  | nil => simp at h
  | cons s ss ih =>
    cases n with
    | zero =>
      have e : s = .child .proof := by simpa only [List.getElem?_cons_zero,Option.some.injEq] using h
      subst s
      exact holds.1
    | succ n =>
      have hn : ss[n]? = some (.child .proof) := h
      have he : a+(n+1)=(a+1)+n := by omega
      rw [he]
      exact ih (a+1) holds.2 n hn

theorem positiveUnary (j : Nat) : 0 < unarySlot j := by
  unfold unarySlot; split <;> first | omega | (split <;> omega)
theorem positiveLeft (j : Nat) : 0 < leftSlot j := by unfold leftSlot; split <;> omega
theorem positiveRight (j : Nat) : 0 < rightSlot j := by unfold rightSlot; split <;> omega

theorem field_owned (p : M) (ok : Parsed .proof p) (i : Nat) (posi : 0 < i)
    (v : List StockSponsorSourceWordCheck.Slot) (track : pickModel (head p) (clauses .proof) = some v)
    (h : proofSlot v i) : Parsed .proof (nth p i) := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ ok)
  have fresh : Parsed .proof (consN (head p) (tail p)) := (StockPairRaw.cons_eta p nz).symm ▸ ok
  have g := (proof_node (head p) (tail p)).mp fresh
  rw [track] at g
  have s := slot_owned (tail p) 0 v g.2 (i-1) h
  cases i with
  | zero => omega
  | succ j =>
    have q (n : Nat) : StockWordFields.tailN n (tail p) = tail (StockWordFields.tailN n p) := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [StockWordFields.tailN,ih]
    change Parsed .proof (head (tail (StockWordFields.tailN j p)))
    rw [show 0 + (j+1-1) = j from by omega] at s
    change Parsed .proof (head (StockWordFields.tailN j (tail p))) at s
    rwa [q] at s

theorem tag_parsed (p : M) (h : Parsed .proof p) :
    ∃ j v, head p = lit j ∧ pickModel (head p) (clauses .proof) = some v ∧ fits (j,v) := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ h)
  have a : Parsed .proof (consN (head p) (tail p)) := (StockPairRaw.cons_eta p nz).symm ▸ h
  have f := (proof_node (head p) (tail p)).mp a
  cases v : pickModel (head p) (clauses .proof) with
  | none => rw [v] at f; exact False.elim f
  | some l =>
    obtain ⟨j,m,e⟩ := pick_list _ _ _ v
    exact ⟨j,l,e,rfl,catalogue_case _ m⟩

/-- On a parsed current source key, accepted child addresses come from
the real static compiler turn. It suffices to know terminal flags at
precisely these two optional request addresses. -/
structure Packet (w : M) : Prop where
  advance : ∀ a x : M, (a = Z ∨ a = O) → at2 askAt w a = S x →
    S (F x) ≤ₚ F w ∧ Parsed .proof (F x)
  finish : (∀ a x : M, (a = Z ∨ a = O) → at2 askAt w a = S x → F (fetched x) = Z) →
    F (fetched w) = Z

theorem no_hit (x : M) : (Z : M) ≠ S x := fun e => Equations.nz _ e.symm

theorem unary_packet (p c t : M) (j : Nat) (b : Branch) (keyC keyS finish : PR 1)
    (ok : Parsed .proof p) (own : Parsed .proof (nth p (unarySlot j)))
    (tag : head p = lit j) (selected : cutTable[j]? = some b)
    (newEntry : b.entry = rawEntry (arg (unarySlot j) keyC keyS))
    (newTurn : b.turn = StockModelCompilerOne.rawTurn (arg (unarySlot j) keyC keyS) finish) :
    Packet (pairN p (pairN c t)) := by
  let w := pairN p (pairN c t)
  let k := arg (unarySlot j) keyC keyS
  let x := at1 k w
  have tv : at1 StockSponsor.Static.Rules.opcode w = lit j :=
    (StockModelCompilerZero.opcode p c t).trans tag
  have a := StockModelCompilerAtlas.arityOne w j b tv selected k finish newEntry newTurn
  have low : S (F x) ≤ₚ F w :=
    StockModelCompilerArm.earlier _ (positiveUnary j) _ _ _ _ _ ok
  have parse : Parsed .proof (F x) := by
    unfold x k w
    rw [StockModelCompilerArm.arg_value,fstPair]
    exact own
  refine ⟨?_,?_⟩
  · intro arm ch h eh
    rcases h with h|h
    · rw [h,a.1] at eh
      have same' := Equations.inj _ _ eh
      cases same'
      exact ⟨low,parse⟩
    · rw [h,a.2] at eh
      exact False.elim (no_hit ch eh)
  · intro ih
    have v := StockModelCompilerOne.result_from w j tv b selected k finish newEntry newTurn low
      (ih Z x (.inl rfl) a.1)
    rw [v,fstPair]

theorem binary_packet (p c t : M) (j : Nat) (b : Branch) (f : PR 1)
    (ok : Parsed .proof p) (ol : Parsed .proof (nth p (leftSlot j))) (orr : Parsed .proof (nth p (rightSlot j)))
    (tag : head p = lit j) (selected : cutTable[j]? = some b)
    (newEntry : b.entry = rawEntry (same (leftSlot j)))
    (newTurn : b.turn = StockModelCompilerTwo.rawTurn (same (leftSlot j)) (same (rightSlot j)) f) :
    Packet (pairN p (pairN c t)) := by
  let w := pairN p (pairN c t)
  let l := same (leftSlot j)
  let r := same (rightSlot j)
  let x := at1 l w
  let y := at1 r w
  have tv : at1 StockSponsor.Static.Rules.opcode w = lit j :=
    (StockModelCompilerZero.opcode p c t).trans tag
  have a := StockModelCompilerAtlas.arityTwo w j b tv selected l r f newEntry newTurn
  have lowL : S (F x) ≤ₚ F w :=
    StockModelCompilerArm.earlier _ (positiveLeft j) _ _ _ _ _ ok
  have lowR : S (F y) ≤ₚ F w :=
    StockModelCompilerArm.earlier _ (positiveRight j) _ _ _ _ _ ok
  have parseL : Parsed .proof (F x) := by unfold x l w; rw [StockModelCompilerArm.same_value,fstPair]; exact ol
  have parseR : Parsed .proof (F y) := by unfold y r w; rw [StockModelCompilerArm.same_value,fstPair]; exact orr
  refine ⟨?_,?_⟩
  · intro arm ch h eh
    rcases h with h|h
    · rw [h,a.1] at eh
      have q := Equations.inj _ _ eh
      cases q
      exact ⟨lowL,parseL⟩
    · rw [h,a.2] at eh
      have q := Equations.inj _ _ eh
      cases q
      exact ⟨lowR,parseR⟩
  · intro ih
    have e := StockModelCompilerTwo.result_from w j tv b selected l r f newEntry newTurn lowL lowR
      (ih Z x (.inl rfl) a.1) (ih O y (.inr rfl) a.2)
    rw [e,fstPair]

theorem packet (p c t : M) (h : Parsed .proof p) : Packet (pairN p (pairN c t)) := by
  obtain ⟨j,v,tag,picked,r⟩ := tag_parsed p h
  rcases r with zero|⟨unary,slot⟩|⟨binary,ls,rs⟩
  · have tv : at1 StockSponsor.Static.Rules.opcode (pairN p (pairN c t)) = lit j :=
      (StockModelCompilerZero.opcode p c t).trans tag
    have e := StockModelCompilerAtlas.arityZero _ j zero tv
    refine ⟨?_,fun _ => StockModelCompilerZero.done p c t j zero tag⟩
    intro arm x applies ans
    rcases applies with s|s
    · rw [s,e.1] at ans
      exact False.elim (no_hit _ ans)
    · rw [s,e.2] at ans
      exact False.elim (no_hit _ ans)
  · have f := field_owned p h _ (positiveUnary j) v picked slot
    by_cases eigen : j = 20 ∨ j = 22
    · have e : unarySlot j = 4 := by
        rcases eigen with a|a <;> subst j <;> decide
      obtain ⟨b,newCtx,newScope,z,select,l,r⟩ := StockModelCompilerArm.unary_eigen j eigen
      exact unary_packet p c t j b newCtx newScope z h f tag select (by rw [e]; exact l) (by rw [e]; exact r)
    · obtain ⟨b,z,select,l,r⟩ := StockModelCompilerArm.unary_same j unary
        (fun e => eigen (.inl e)) (fun e => eigen (.inr e))
      exact unary_packet p c t j b _ _ z h f tag select l r
  · have f := field_owned p h _ (positiveLeft j) v picked ls
    have g := field_owned p h _ (positiveRight j) v picked rs
    obtain ⟨b,end',choose,l,r⟩ := StockModelCompilerArm.binary_same j binary
    exact binary_packet p c t j b end' h f g tag choose l r

#print axioms catalogue
#print axioms packet
end Aperture.PRA.StockModelCompilerMenu
