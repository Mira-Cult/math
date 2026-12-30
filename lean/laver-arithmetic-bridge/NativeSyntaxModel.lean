import NativeSyntaxPRCore
import NativeReceiptTasks
import OriginalSeedRecoder.Arithmetic.PRASkip
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress.Model
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem parityHalves (x : X) :
    (parity x = Z ∧ x = dbl (half x)) ∨ (parity x = O ∧ x = S (dbl (half x))) := by
  refine Model.induction (fun x => (parity x = Z ∧ x = dbl (half x)) ∨
      (parity x = O ∧ x = S (dbl (half x))))
    (by unfold parity half dbl; pra_matrix) ?_ ?_ x
  · left; rw [parityZero,halfZero,dbl,addZ]; exact ⟨rfl,rfl⟩
  · intro x ih
    rcases ih with ⟨hp,he⟩|⟨hp,he⟩
    · right
      rw [parityNext,hp,condZ,halfNext,hp,addZ]
      exact ⟨rfl,congrArg S he⟩
    · left
      rw [parityNext,hp,show (O:X)=S Z from rfl,condS,halfNext,hp,show (O:X)=S Z from rfl,addS,addZ,doubleNext]
      exact ⟨rfl,congrArg S he⟩

theorem oddFork (x : X) (hp : parity x ≠ Z) :
    x = forkN (l x) (r x) := by
  rcases parityHalves x with ⟨e,_⟩|⟨_,he⟩
  · exact False.elim (hp e)
  · rw [forkN_eq]
    have hq : pairN (r x) (l x) = half x := by
      unfold r l at1 leftPR rightPR half
      rw [oneE,oneE]
      exact Specialize.decode _
    rw [hq]
    exact he

theorem oddChildrenLess (x : X) (hp : parity x ≠ Z) :
    l x <ₚ x ∧ r x <ₚ x := by
  rcases parityHalves x with ⟨e,_⟩|⟨_,he⟩
  · exact False.elim (hp e)
  · have hq : pairN (r x) (l x) = half x := by
      unfold r l at1 leftPR rightPR half
      rw [oneE,oneE]
      exact Specialize.decode _
    have hl : l x ≤ₚ half x := by rw [← hq]; exact sndSmall _ _
    have triLower (n : X) : n ≤ₚ tri n := by
      refine Model.induction (fun n => n ≤ₚ tri n) (by unfold LEq tri; pra_matrix) ?_ ?_ n
      · rw [triZ]; exact leR _
      · intro n ih
        rw [triS]
        exact leSucc (leTrans ih (leParts _ _))
    have hr : r x ≤ₚ half x := by
      rw [← hq]
      unfold pairN
      exact leTrans (leParts _ _) (leTrans (triLower _) (leParts _ _))
    have hh : half x <ₚ x := by
      have e : S (half x) ≤ₚ S (dbl (half x)) := leSucc (leParts _ _)
      rw [← he] at e
      exact e
    exact ⟨leTrans (leSucc hl) hh,leTrans (leSucc hr) hh⟩

def syntaxTab (i : X) := at1 syntaxTable i
def syntaxRow (i : X) := head (syntaxTab (S i))
def flagN (s : SynSort) (i : X) := at1 (syntaxFlagPR s) i
def syntaxRowExpr (i : X) := packN (synSorts.map (fun s => at2 (flagAt (.proj 0) (.proj 1) s) (syntaxTab i) i))

theorem syntaxTabZ : syntaxTab (Z:X) = Z := by
  unfold syntaxTab at1 syntaxTable
  rw [Equations.recZ,Equations.zero]

theorem syntaxTabS (i : X) : syntaxTab (S i) = consN (syntaxRowExpr i) (syntaxTab i) := by
  unfold syntaxTab at1 syntaxTable syntaxStep
  rw [Equations.recS,incE,pairE,packModel]
  simp only [List.map_map,Equations.proj]
  rfl

theorem syntaxRowE (i : X) : syntaxRow i = syntaxRowExpr i := by
  unfold syntaxRow; rw [syntaxTabS,headCons]
theorem syntaxFlagE (s : SynSort) (i : X) : flagN s i = slot (lit s.idx) (syntaxRow i) := by
  unfold flagN syntaxFlagPR at1 wordAt syntaxRow syntaxTab
  simp only [oneE,twoE,iterE,headE,incE,numeralModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem syntaxFlagStep (s : SynSort) (i : X) :
    flagN s i = at2 (flagAt (.proj 0) (.proj 1) s) (syntaxTab i) i := by
  rw [syntaxFlagE,syntaxRowE]
  unfold syntaxRowExpr
  cases s
  all_goals unfold synSorts
  · exact packSlot _ 0 (by change 0 < 8; decide)
  · exact packSlot _ 1 (by change 1 < 8; decide)
  · exact packSlot _ 2 (by change 2 < 8; decide)
  · exact packSlot _ 3 (by change 3 < 8; decide)
  · exact packSlot _ 4 (by change 4 < 8; decide)
  · exact packSlot _ 5 (by change 5 < 8; decide)
  · exact packSlot _ 6 (by change 6 < 8; decide)
  · exact packSlot _ 7 (by change 7 < 8; decide)

theorem subNextLeft (a b : X) (h : b ≤ₚ a) : S a ⊖ₚ b = S (a ⊖ₚ b) := by
  rw [show S a = b ⊕ₚ S (a ⊖ₚ b) from by rw [addS,invSub _ _ h],cancelLeft]

theorem syntaxLookup (i j : X) (h : j <ₚ i) :
    slot (i ⊖ₚ S j) (syntaxTab i) = syntaxRow j := by
  refine Model.induction (fun i => j <ₚ i → slot (i ⊖ₚ S j) (syntaxTab i) = syntaxRow j)
    (by unfold LTh LEq syntaxTab syntaxRow slot Exec.getAt; pra_matrix) ?_ ?_ i h
  · intro h; exact False.elim (noSuccZ _ h)
  · intro i ih hj
    have e := lePred hj
    rcases ltOrEq e with lt|eq
    · rw [syntaxTabS,subNextLeft _ _ lt,slotS,ih lt]
    · rw [← eq,subSelf,syntaxTabS,slotZ,syntaxRowE]

theorem evalLookup {k : Nat} (tab i x : PR k) (v : Fin k → X) :
    Aperture.PRA.eval (lookupPR tab i x) v =
      slot (Aperture.PRA.eval i v ⊖ₚ S (Aperture.PRA.eval x v)) (Aperture.PRA.eval tab v) := by
  unfold lookupPR slot Exec.getAt
  rw [headE,twoE,iterE,subE,incE]

theorem atomFlag (i : X) (k : Nat) :
    (at1 (eqBit (.proj 0) (numeralPR (2*k))) i = O) ↔ i = dbl (lit k) := by
  unfold at1
  rw [eqBitModel,Equations.proj,numeralModel]
  have h : (lit (2*k) : X) = dbl (lit k) := by
    induction k with
    | zero => change (Z:X) = dbl Z; rw [dbl,addZ]
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 from by omega]
      change S (S (lit (2*k))) = dbl (S (lit k))
      rw [doubleNext,ih]
  change i = lit (2*k) ↔ i = dbl (lit k)
  rw [h]

def PatternN : SynPat → X → Prop
  | .atom n, t => t = dbl (lit n)
  | .anyAtom,t => parity t = Z
  | .fork p q,t => parity t ≠ Z ∧ PatternN p (l t) ∧ PatternN q (r t)
  | .ref s,t => flagN s t = O

theorem anyPositive {k : Nat} (ps : List (PR k)) (v : Fin k → X) :
    Aperture.PRA.eval (anyPR ps) v = O ↔ ∃ p ∈ ps, Aperture.PRA.eval p v ≠ Z := by
  classical
  induction ps with
  | nil =>
    simp [anyPR,Equations.zero]
    exact (Equations.nz _).symm
  | cons p ps ih =>
    rw [anyPR,chooseE,numeralModel]
    by_cases h : Aperture.PRA.eval p v = Z
    · rw [h,condZ,ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨u,hu,he⟩; exact ⟨u,.inr hu,he⟩
      · rintro ⟨u,rfl|hu,he⟩
        · exact False.elim (he h)
        · exact ⟨u,hu,he⟩
    · rw [condNZ h]
      exact ⟨fun _ => ⟨p,List.mem_cons_self,h⟩,fun _ => rfl⟩

theorem eqBitBoolean {k : Nat} (a b : PR k) (v : Fin k → X) :
    Aperture.PRA.eval (eqBit a b) v = Z ∨ Aperture.PRA.eval (eqBit a b) v = O := by
  classical
  unfold eqBit
  rw [eqIfModel,numeralModel,Equations.zero]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem anyBoolean {k : Nat} (ps : List (PR k)) (v : Fin k → X) :
    Aperture.PRA.eval (anyPR ps) v = Z ∨ Aperture.PRA.eval (anyPR ps) v = O := by
  induction ps with
  | nil => exact .inl (Equations.zero _)
  | cons p ps ih =>
    rw [anyPR,chooseE,numeralModel]
    by_cases e : Aperture.PRA.eval p v = Z
    · rw [e,condZ]; exact ih
    · rw [condNZ e]; exact .inr rfl

/-- The actual parser's recursive lookup always accesses a prior
arithmetic table column, including nonstandard bitstrings. -/
theorem patternModel {k : Nat} (p : SynPat) (tab i x : PR k) (v : Fin k → X)
    (htab : Aperture.PRA.eval tab v = syntaxTab (Aperture.PRA.eval i v))
    (hx : Aperture.PRA.eval x v ≤ₚ Aperture.PRA.eval i v)
    (hr : p.rootRef = true → Aperture.PRA.eval x v <ₚ Aperture.PRA.eval i v) :
    let out := Aperture.PRA.eval (p.compile tab i x) v
    (out = O ↔ PatternN p (Aperture.PRA.eval x v)) ∧ (out = Z ∨ out = O) := by
  induction p generalizing x with
  | atom k =>
    dsimp [SynPat.compile,PatternN]
    refine ⟨?_,eqBitBoolean _ _ _⟩
    rw [eqBitModel,numeralModel]
    have e := (atomFlag (Aperture.PRA.eval x v) k)
    unfold at1 at e
    rw [eqBitModel,numeralModel,Equations.proj] at e
    exact e
  | anyAtom =>
    dsimp [SynPat.compile,PatternN]
    refine ⟨?_,eqBitBoolean _ _ _⟩
    rw [eqBitModel,oneE,Equations.zero]
    rfl
  | ref s =>
    dsimp [SynPat.compile,PatternN]
    unfold wordAt
    rw [headE,twoE,iterE,numeralModel,evalLookup,htab,syntaxLookup _ _ (hr rfl)]
    change ((slot (lit s.idx) (syntaxRow (Aperture.PRA.eval x v)) = O ↔ flagN s (Aperture.PRA.eval x v) = O) ∧
      (slot (lit s.idx) (syntaxRow (Aperture.PRA.eval x v)) = Z ∨ slot (lit s.idx) (syntaxRow (Aperture.PRA.eval x v)) = O))
    rw [← syntaxFlagE]
    exact ⟨Iff.rfl,by rw [syntaxFlagStep]; exact anyBoolean _ _⟩
  | fork p q ip iq =>
    dsimp [SynPat.compile,PatternN]
    rw [chooseE,oneE,Equations.zero]
    change ((cond (parity (Aperture.PRA.eval x v)) Z _ = O ↔ _) ∧ (cond (parity (Aperture.PRA.eval x v)) Z _ = Z ∨ cond (parity (Aperture.PRA.eval x v)) Z _ = O))
    by_cases e : parity (Aperture.PRA.eval x v) = Z
    · rw [e,condZ]
      exact ⟨⟨fun h => False.elim (Equations.nz _ h.symm),fun h => False.elim (h.1 rfl)⟩,.inl rfl⟩
    · rw [condNZ e]
      obtain ⟨hl,hh⟩ := oddChildrenLess _ e
      have hp := ip (one leftPR x)
        (by rw [oneE]; exact leTrans (leTrans (leStep _) hl) hx)
        (fun _ => by rw [oneE]; exact leTrans hl hx)
      have hq := iq (one rightPR x)
        (by rw [oneE]; exact leTrans (leTrans (leStep _) hh) hx)
        (fun _ => by rw [oneE]; exact leTrans hh hx)
      simp only [oneE] at hp hq
      unfold andPR
      rw [eqIfModel,numeralModel,Equations.zero]
      rw [show (lit 1:X)=O from rfl]
      by_cases eh : Aperture.PRA.eval (p.compile tab i (one leftPR x)) v = O
      · rw [ite_eq_left eh]
        refine ⟨?_,hq.2⟩
        exact ⟨fun h => ⟨e,hp.1.mp eh,hq.1.mp h⟩,fun h => hq.1.mpr h.2.2⟩
      · rw [ite_eq_right eh]
        exact ⟨⟨fun h => False.elim (Equations.nz _ h.symm),fun h => False.elim (eh (hp.1.mpr h.2.1))⟩,.inl rfl⟩

#print axioms syntaxLookup
#print axioms patternModel
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.PRA.Rows
open Aperture.MarkerAddress.Model
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem flagPattern (s : SynSort) (x : X) :
    flagN s x = O ↔ ∃ p ∈ synPatterns s, PatternN p x := by
  rw [syntaxFlagStep]
  unfold flagAt at2
  rw [anyPositive]
  constructor
  · rintro ⟨q,hq,hout⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have h := patternModel p (.proj 0) (.proj 1) (.proj 1) (push (syntaxTab x) (push x Fin.elim0))
      (by rw [Equations.proj,Equations.proj]; rfl)
      (leR _)
      (fun e => by rw [patternRootSafe s p hp] at e; contradiction)
    simp only [Equations.proj,Aperture.PRA.push] at h
    rcases h.2 with hz|ho
    · exact False.elim (hout hz)
    · exact ⟨p,hp,h.1.mp ho⟩
  · rintro ⟨p,hp,hp'⟩
    have h := patternModel p (.proj 0) (.proj 1) (.proj 1) (push (syntaxTab x) (push x Fin.elim0))
      (by rw [Equations.proj,Equations.proj]; rfl)
      (leR _)
      (fun e => by rw [patternRootSafe s p hp] at e; contradiction)
    simp only [Equations.proj,Aperture.PRA.push] at h
    exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,fun e => Equations.nz _ ((h.1.mpr hp').symm.trans e)⟩

def Canon (s : SynSort) (x : X) : Prop := flagN s x = O

theorem canonMacroFields (z : X) (h : Canon .macro z) :
    Canon .source (l z) ∧ Canon .sources (l (r z)) := by
  obtain ⟨p,hp,hp'⟩ := (flagPattern .macro z).mp h
  simp [synPatterns] at hp
  subst p
  exact ⟨hp'.2.1,hp'.2.2.2.1⟩

theorem canonSourceFields (z : X) (h : Canon .source z) :
    Canon .term (l z) ∧ Canon .term (l (r z)) := by
  obtain ⟨p,hp,hp'⟩ := (flagPattern .source z).mp h
  simp [synPatterns] at hp
  subst p
  exact ⟨hp'.2.1,hp'.2.2.2.1⟩

theorem canonSourcesFields (z : X) (h : Canon .sources z) (hz : z ≠ Z) :
    Canon .source (l z) ∧ Canon .sources (l (r z)) := by
  obtain ⟨p,hp,hp'⟩ := (flagPattern .sources z).mp h
  simp [synPatterns] at hp
  rcases hp with rfl|rfl
  · have he : z = Z := by
      change z = dbl (lit 0) at hp'
      change z = dbl Z at hp'
      unfold dbl at hp'; rwa [addZ] at hp'
    exact False.elim (hz he)
  · exact ⟨hp'.2.1,hp'.2.2.2.1⟩

/-- Exact shape inversion. A canonical term is recovered from its
constructor projections; mere tag equality does not suffice. -/
theorem canonTermShape (z : X) (h : Canon .term z) :
    (∃ i, z = forkN (dbl i) (dbl Z)) ∨
    (∃ a b, Canon .ty a ∧ Canon .term b ∧ z = forkN a (forkN b (dbl (lit 1)))) ∨
    (∃ a b, Canon .term a ∧ Canon .term b ∧ z = forkN a (forkN b (dbl (lit 2)))) ∨
    (∃ a b, Canon .kind a ∧ Canon .term b ∧ z = forkN a (forkN b (dbl (lit 3)))) ∨
    (∃ a b, Canon .term a ∧ Canon .ty b ∧ z = forkN a (forkN b (dbl (lit 4)))) ∨
    (∃ f, Canon .term f ∧ z = forkN f (dbl (lit 5))) := by
  obtain ⟨p,hp,hp'⟩ := (flagPattern .term z).mp h
  simp [synPatterns] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · left
    change parity z ≠ Z ∧ parity (l z) = Z ∧ r z = dbl (lit 0) at hp'
    refine ⟨half (l z),?_⟩
    have he := (parityHalves (l z))
    rcases he with ⟨_,he⟩|⟨hodd,_⟩
    · have e := oddFork z hp'.1
      rw [he,hp'.2.2] at e
      exact e
    · exact False.elim (Equations.nz _ (hodd.symm.trans hp'.2.1))
  · right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    have e := oddFork z hp'.1
    have er := oddFork (r z) hp'.2.2.1
    -- Avoid rewriting z inside its own projected fields.
    calc
      z = forkN (l z) (r z) := e
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) er
      _ = _ := by rw [show r (r z) = dbl (lit 1) from hp'.2.2.2.2]
  · right; right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 2) from hp'.2.2.2.2]
  · right; right; right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 3) from hp'.2.2.2.2]
  · right; right; right; right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 4) from hp'.2.2.2.2]
  · right; right; right; right; right
    refine ⟨l z,hp'.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = _ := by rw [show r z = dbl (lit 5) from hp'.2.2]

#print axioms flagPattern
#print axioms canonMacroFields
#print axioms canonSourceFields
#print axioms canonTermShape
end NativeLongAsk.FinitePlan.Numeric
