import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceAlgebra
import OriginalSeedRecoder.Transport.ReviewContext
import OriginalSeedRecoder.Transport.ReviewTerm
import OriginalSeedRecoder.Transport.SourcePacketCode
import OriginalSeedRecoder.Transport.SourceEndpoint
import OriginalSeedRecoder.Transport.OmegaDepth
import OriginalSeedRecoder.Transport.OmegaTermM

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]

/-! Numeric variables have *absolute* source ports; the typed machine sees the
corresponding de Bruijn ages.  Both operations below are internal to every
model. No recursion over an externally finite context is used. -/

theorem numericWeak {D i : M} (x : Numeric D i) (b : M) :
    Numeric (consN b D) (wk i) := by
  let prop := fun (x e : M) => Numeric (G e) x →
      Numeric (consN (F e) (G e)) (machine.shift x Z O)
  have q : prop i (pairN b D) := by
    refine byNodes prop ?_ (fun _ e => e) (fun _ e => e)
      (by cert_matrix) (by cert_matrix) ?_ ?_ _ _
    · unfold prop Numeric Printer.shift Printer.act;cert_matrix
    · intro e k;exact False.elim (notNumZ _ k)
    · intro u l r e il ir n
      rcases (numTree _ _ _ _).mp n with f|⟨f,h⟩|⟨m,_,y,z⟩
      · rw [f,Printer.shiftNum];exact numLit _ _
      · rw [f,Printer.shiftVar,cutoff,large (leZ _),O,addS,addZ]
        exact numVar (by rw [slotS];exact h)
      · rw [Printer.shiftNode _ (mathNZ m),mathAdvance m]
        exact numSmart m (il y) (ir z)
  rw [show prop i (pairN b D) = (Numeric D i → Numeric (consN b D) (wk i)) by
    simp only [prop,fstPair,sndPair,wk,Printer.weaken]] at q
  exact q x

theorem ageArr {z a b : M} (x : mobile z a) (y : mobile z b) :
    ageShift z (View.arr a b) = View.arr (ageShift z a) (ageShift z b) := by
  rw [View.arr,ageArrow,View.arr,wk,Printer.weaken,wk,Printer.weaken,
    wk,Printer.weaken,wk,Printer.weaken,ageDeBruijn x,ageDeBruijn y]

theorem ageAtNum (z i a : M) :
    ageShift (S z) (atNum i a) = atNum i a := by
  rw [atNum,ageTagged,laterNow]

theorem ageNumeral (z i : M) : ageShift z (numeral i) = numeral i := by
  rw [numeral,ageUni]
  rw [ageArr ((mobileSucc ..).mpr (View.vArrow (View.vAtNum ..) (View.vAtNum ..)))
    ((mobileSucc ..).mpr (View.vArr (View.vAtNum ..) (View.vAtNum ..)))]
  rw [ageArrow,ageArr ((mobileSucc ..).mpr (View.vAtNum ..))
    ((mobileSucc ..).mpr (View.vAtNum ..))]
  simp only [ageAtNum]

theorem goodNumber {i : M} (x : machine.normal i) : Good (numeral i) :=
  ⟨nNumeral x,(mobileUni ..).mpr
    (View.vArr (View.vArrow (View.vAtNum ..) (View.vAtNum ..))
      (View.vArr (View.vAtNum ..) (View.vAtNum ..)))⟩

theorem wkVar (i : M) : wk (variableN i) = variableN (S i) := by
  rw [wk,Printer.weaken,Printer.shiftVar,cutoff,large (leZ _),O,addS,addZ]

theorem wkLit (i : M) : wk (number i) = number i := machine.shiftNum ..

def numRow (e D g n i : M) :=
  let x := num e (pairN Z i)
  both (numericN D x) (knowsN g (slot i n) (numeral x))

def numCheck : PR 2 :=
  let z := G sym
  View.pack2 (numRow (F z) (F (G z)) (F (G (G z))) (G (G (G z))) (F sym))

def numsN (c e D g n : M) :=
  both (BoolCode.test (width n) (Checker.depth c Z))
    (at2 (Rows.every numCheck) (width n) (pairN e (pairN D (pairN g n))))

def Nums (c e D g n : M) :=
  width n = Checker.depth c Z ∧
    ∀ i, i <ₚ Checker.depth c Z →
      Numeric D (num e (pairN Z i)) ∧
      Var g (slot i n) (numeral (num e (pairN Z i)))

variable {c e D g n i x : M}

theorem numCheckE (e D g n i : M) :
    at2 numCheck i (pairN e (pairN D (pairN g n))) = numRow e D g n i := by
  simp only [numCheck,View.pack2E,numRow,knowsN,atSlot,ago,numericN,omega_quote,fstPair,sndPair]

theorem numsIff : numsN c e D g n = O ↔ Nums c e D g n := by
  simp only [numsN,BoolCode.both_iff,BoolCode.test_iff,Rows.everyIff,numCheckE,
    numRow,numericN_iff,varIff,Nums]
  exact and_congr_right fun h => by rw [h]

declare_model_quote qNumsN for numsN [c, e, D, g, n] unfolding [numsN, Checker.depth]

theorem Nums.empty (k e D g : M) : Nums (Checker.initEnv k) e D g Z := by
  rw [Nums,widthNil,Checker.initDepth]
  exact ⟨rfl, fun i h => False.elim (noSuccZ i h)⟩

theorem Nums.step (w : Nums c e D g n) (x : M) :
    Nums c (wkScope e) (consN O D) (consN x (weak g)) n := by
  refine ⟨w.1,?_⟩
  intro i h
  obtain ⟨a,b⟩ := w.2 i h
  rw [← View.wkNum,← wkNumeral]
  exact ⟨numericWeak a O,b.next x⟩

theorem Nums.name (w : Nums c e D g n) :
    Nums c (wkScope e) (consN Z D) (lift (weak g)) n := by
  refine ⟨w.1,?_⟩
  intro i h
  obtain ⟨a,b⟩ := w.2 i h
  have v := b.poly
  rw [wkNumeral,ageNumeral] at v
  rw [← View.wkNum]
  exact ⟨numericWeak a Z,v⟩

theorem Nums.addNumber (w : Nums c e D g n) (h : Checker.ContextOK c) (p : Z <ₚ F c) :
    Nums (Checker.pushM c Z) (enter e Z) (consN O D)
      (consN (numeral (variableN Z)) (weak g)) (consN (width g) n) := by
  rw [Nums,widthCons,Checker.depthHit h p,View.enter,View.pushZ]
  refine ⟨congrArg S w.1,?_⟩
  intro i hi
  rcases casesZS i with rfl | ⟨j,rfl⟩
  · rw [View.numVar,fstPair,View.nthHere,slotZ,← weakLength g]
    exact ⟨numVar (slotZ ..),Var.here ..⟩
  · rw [View.numVar,fstPair,View.nthThere,slotS,← View.numVar]
    exact (w.step _).2 _ (lePred hi)

theorem Nums.addName (w : Nums c e D g n) (h : Checker.ContextOK c) (s : M) :
    Nums (Checker.pushM c (S s)) (enter e (S s)) (consN Z D) (lift (weak g)) n := by
  rw [Nums,Checker.depthMiss h (Equations.nz s),View.enter,View.pushS]
  simp only [View.numVar,fstPair]
  have p := w.name
  simp only [Nums,View.numVar] at p
  exact p

private def nGoal (x p : M) :=
  let c := F p
  let e := F (G p)
  let D := F (G (G p))
  let g := F (G (G (G p)))
  let n := G (G (G (G p)))
  either (BoolCode.no (numsN c e D g n)) (either (BoolCode.test (Checker.nWf c x) Z)
    (numericN D (num e x)))

private theorem conditionalIff {a b c : Prop} :
    (¬a ∨ b ∨ c) ↔ (a → ¬b → c) := by
  constructor
  · rintro (h|h|h) p q
    · exact False.elim (h p)
    · exact False.elim (q h)
    · exact h
  · intro h
    by_cases u : a
    · by_cases z : b
      · exact .inr (.inl z)
      · exact .inr (.inr (h u z))
    · exact .inl u

theorem Nums.numeric (w : Nums c e D g n) (h : Checker.nWf c x ≠ Z) :
    Numeric D (num e x) := by
  let prop := fun (x p : M) =>
    Nums (F p) (F (G p)) (F (G (G p))) (F (G (G (G p)))) (G (G (G (G p)))) →
    Checker.nWf (F p) x ≠ Z → Numeric (F (G (G p))) (num (F (G p)) x)
  have test : Test (fun u => prop (F u) (G u)) := by
    refine ⟨nGoal (F sym) (G sym),?_⟩
    intro u
    simp only [nGoal,omega_quote,Checker.nWf,Checker.numM,result,numericN,
      prop,BoolCode.either_iff,BoolCode.no_iff,BoolCode.test_iff]
    simp only [ne_eq,numsIff,Numeric]
    exact conditionalIff
  suffices t : prop x (pairN c (pairN e (pairN D (pairN g n)))) by
    simp only [prop,fstPair,sndPair] at t
    exact t w h
  apply View.byNum prop test
  · intro i a r y
    exact (r.2 i ((Checker.wfVar ..).mp y).2).1
  · intro i a r y
    rw [View.numZero]
    exact numLit ..
  · intro i a ih r y
    rw [Checker.wfSucc] at y
    rw [View.numSucc]
    exact (ih r y).snOf
  · intro t b a u l r z y
    have k := (Checker.wfOp u (F a) (F b) (G b)).mp (by rw [pair_decode];exact y)
    rw [View.numPair u,View.mix]
    by_cases e : t = lit 3
    · rw [eqvHit _ _ e];exact (l z k.1).sumOf (r z k.2)
    · rw [eqvMiss _ _ e];exact (l z k.1).timesOf (r z k.2)

#print axioms Nums.numeric
#print axioms Nums.addNumber
#print axioms Nums.addName
end Aperture.PRA.Finite.Expr.Plain
