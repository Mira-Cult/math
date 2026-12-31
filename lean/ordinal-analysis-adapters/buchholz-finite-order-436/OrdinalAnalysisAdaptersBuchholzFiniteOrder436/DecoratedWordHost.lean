import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedHostGrammar
import FiniteOrderCollapsing.ClockNativeOperators
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedNumericValid
set_option autoImplicit false
set_option linter.unusedSimpArgs false -- common model/Nat simplification
open scoped Classical
namespace ClassicalBuchholz.DecoratedWordNumeric.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax
open FiniteOrderAnalysis.HenkinWordOrder (lengthCode lengthHostExact)
open scoped Aperture.PRA.Packed

@[simp] theorem zNat : (Z:Nat)=0 := rfl
@[simp] theorem oNat : (O:Nat)=1 := rfl
theorem pairNat (a b : Nat) : pairN a b=encode a b := by
  have e : at2 (pair (.proj 0) (.proj 1)) a b=pairN a b := by
    unfold at2
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  rw [←e]
  change test (pair (.proj 0) (.proj 1)) a b=_
  rw [test,runPair]
  rfl

theorem consPack (a : Nat) (w : List Nat) : consN a (pack w)=pack (a::w) := by
  unfold consN
  rw [pairNat]
  rfl
theorem packInj {w v : List Nat} (h : pack w=pack v) : w=v := by
  simpa only [unpack_pack] using congrArg unpack h

theorem memberExact (a : Nat) (w : List Nat) : member a (pack w)=1↔a∈w := by
  induction w with
  | nil => change member a Z=1↔_;rw [memberZero];simp
  | cons h t ih =>
    rw [←consPack,memberCons]
    by_cases e:a=h
    · simp [e]
    · simp [e,ih,List.mem_cons]

theorem supportExact (a : Nat) (w : List (List Nat)) : support a (pack (w.map pack))=1↔∃ h∈w,a∈h := by
  induction w with
  | nil => change support a Z=1↔_;rw [supportZero];simp
  | cons h t ih =>
    rw [List.map_cons,←consPack,supportCons]
    rw [oNat]
    by_cases e:member a (pack h)=1
    · have hm:a∈h:=(memberExact _ _).mp e
      simp [e,hm]
    · have hm:a∉h:=fun h=>e ((memberExact _ _).mpr h)
      simp [e,hm,ih,List.mem_cons]

theorem digitExact (w : List (List Nat)) :
    digit (pack (w.map pack))=pack (w.map List.length) := by
  induction w with
  | nil=>exact digitZero
  | cons h t ih=>
    rw [List.map_cons,←consPack,digitCons,ih,List.map_cons,←consPack]
    change consN (unary lengthCode (pack h)) (pack (t.map List.length))=_
    rw [lengthHostExact]

theorem increasingExact (r : PR 3) (p : Nat)
    (tr : ∀ a b c,at3 r p a b=1→at3 r p b c=1→at3 r p a c=1) (w : List Nat) :
    increasing r p (pack w)=1↔w.Pairwise (fun a b=>at3 r p a b=1) := by
  induction w with
  | nil=>change increasing r p Z=1↔_;rw [increasingZero];simp
  | cons a t ih=>
    rw [←consPack,increasingCons]
    cases t with
    | nil => simp [pack]
    | cons b u =>
      rw [←consPack,headCons]
      have nz : consN b (pack u)≠Z:=Equations.nz _
      rw [ite_eq_right nz]
      rw [consPack] at *
      by_cases h:at3 r p a b=1
      · have hO:at3 r p a b=O:=h
        rw [ite_eq_left hO,ih]
        exact ⟨fun hp=>List.pairwise_cons.mpr ⟨fun x hx=>by
          simp only [List.mem_cons] at hx
          rcases hx with rfl|hh
          · exact h
          · exact tr a b x h ((List.pairwise_cons.mp hp).1 x hh),hp⟩,fun h=>(List.pairwise_cons.mp h).2⟩
      · have hO:at3 r p a b≠O:=h
        rw [ite_eq_right hO,zNat]
        exact ⟨fun z=>False.elim (Nat.zero_ne_one z),fun e=>False.elim (h ((List.pairwise_cons.mp e).1 b (by simp)))⟩

theorem allIncreasingExact (r : PR 3) (p : Nat)
    (tr : ∀ a b c,at3 r p a b=1→at3 r p b c=1→at3 r p a c=1) (w : List (List Nat)) :
    allIncreasing r p (pack (w.map pack))=1↔∀ h∈w,h.Pairwise (fun a b=>at3 r p a b=1) := by
  induction w with
  | nil=>change allIncreasing r p Z=1↔_;rw [allIncreasingZero];simp
  | cons h t ih=>
    rw [List.map_cons,←consPack,allIncreasingCons]
    by_cases e:increasing r p (pack h)=O
    · have eh: h.Pairwise (fun a b=>at3 r p a b=1):=(increasingExact r p tr _).mp e
      rw [ite_eq_left e,ih]
      simp [eh]
    · have eh: ¬h.Pairwise (fun a b=>at3 r p a b=1):=fun v=>e ((increasingExact r p tr _).mpr v)
      rw [ite_eq_right e]
      simp [eh]

/-- Packed words faithfully compare by ordinary lexicographic order. -/
theorem lexBottom (r : PR 3) (p : Nat) (irr : ∀ a,at3 r p a a≠1) (w v : List Nat) :
    lex false r p (pack w) (pack v)=1↔List.Lex (fun a b=>at3 r p a b=1) w v := by
  induction w generalizing v with
  | nil=>
    cases v with
    | nil=>change lex false r p Z Z=1↔_;rw [lexZeroLeft];simp
    | cons b v=>
      rw [←consPack]
      change lex false r p Z (consN b (pack v))=1↔_
      rw [lexZeroLeft]
      have nz:consN b (pack v)≠0:=Equations.nz _
      simp [nz,List.Lex.nil]
  | cons a w ih=>
    cases v with
    | nil=>
      rw [←consPack]
      change lex false r p (consN a (pack w)) Z=1↔_
      rw [lexZeroRight]
      simp [List.not_lex_nil]
    | cons b v=>
      rw [←consPack,←consPack,lexCons]
      by_cases e:a=b
      · subst b
        rw [ite_eq_left rfl,ih]
        exact ⟨List.Lex.cons,fun h=>by cases h with
          | rel h=>exact (irr _ h).elim
          | cons h=>exact h⟩
      · rw [ite_eq_right e]
        exact ⟨fun h=>List.Lex.rel h,fun h=>by cases h with
          | rel h=>exact h
          | cons h=>exact (e rfl).elim⟩

def extLex (r : Nat→Nat→Prop) : List Nat→List Nat→Prop
  | [],_ => False
  | _::_,[] => True
  | a::as,b::bs => r a b∨a=b∧extLex r as bs

theorem lexTop (r : PR 3) (p : Nat) (irr : ∀ a,at3 r p a a≠1) (w v : List Nat) :
    lex true r p (pack w) (pack v)=1↔extLex (fun a b=>at3 r p a b=1) w v := by
  induction w generalizing v with
  | nil=>change lex true r p Z (pack v)=1↔False;rw [lexZeroLeft];simp
  | cons a w ih=>
    cases v with
    | nil=>
      rw [←consPack]
      change lex true r p (consN a (pack w)) Z=1↔True
      rw [lexZeroRight]
      have nz:consN a (pack w)≠0:=Equations.nz _
      simp [nz]
    | cons b v=>
      rw [←consPack,←consPack,lexCons]
      by_cases e:a=b
      · subst b
        rw [ite_eq_left rfl,ih]
        simp [extLex,irr]
      · rw [ite_eq_right e]
        simp [extLex,e]

#print axioms allIncreasingExact
#print axioms lexTop
open FiniteOrderAnalysis.HenkinDecoratedWords

theorem alphaPack (r : PR 3) (p : Nat) (irr : ∀ a,at3 r p a a≠1) (w v : List Nat) :
    at3 (alphaPR r) p (pack w) (pack v)=1↔
    w.length<v.length∨w.length=v.length∧List.Lex (fun a b=>at3 r p a b=1) w v := by
  unfold alphaPR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    Aperture.PRA.incE,Aperture.PRA.Equations.zero]
  have ltNat (x y : Nat) : x<ₚy↔x<y := by
    have subNat (a b : Nat) : a ⊖ₚ b = a-b := by
      induction b with
      | zero => exact subZ _
      | succ b ih =>
        rw [show b+1=S b by rfl,subS,ih]
        have pe : ∀ n : Nat, P n = n-1 := by
          intro n
          cases n with
          | zero => exact predZ
          | succ n => exact predS n
        rw [pe]
        change a-b-1=a-(b+1)
        omega
    unfold LTh LEq
    rw [subNat]
    change x+1-y=0↔x<y
    omega
  simp only [ltNat]
  change (if unary lengthCode (pack w)<unary lengthCode (pack v) then 1 else _) = 1↔_
  rw [lengthHostExact,lengthHostExact]
  by_cases h:w.length<v.length
  · simp [h]
  · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl]
    change (if unary lengthCode (pack w)=unary lengthCode (pack v) then lex false r p (pack w) (pack v) else 0)=1↔_
    rw [lengthHostExact,lengthHostExact]
    by_cases e:w.length=v.length
    · simp [e,h,lexBottom r p irr];rfl
    · simp [e,h]

theorem alphaIrr (r : PR 3) (p : Nat) (irr : ∀ a,at3 r p a a≠1) (a : Nat) :
    at3 (alphaPR r) p a a≠1 := by
  rw [←pack_unpack a]
  intro h
  rcases (alphaPack r p irr _ _).mp h with t|⟨_,t⟩
  · exact (Nat.lt_irrefl _ t)
  · exact List.lex_irrefl irr _ t

theorem historyValidPack (g d : Nat) (r : PR 3) (p : Nat)
    (tr : ∀ a b c,at3 r p a b=1→at3 r p b c=1→at3 r p a c=1) (w : List (List Nat)) :
    at2 (validPR g d r) p (pack (w.map pack))=1↔
      (∀ h∈w,h.Pairwise (fun a b=>at3 r p a b=1)) ∧
      FiniteTrace.ClockNative.clockLanguage g d (w.map List.length) := by
  unfold validPR at2
  rw [Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.incE,Aperture.PRA.Equations.zero,yes,Aperture.PRA.oneE,Aperture.PRA.twoE,
    Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  change (if allIncreasing r p (pack (w.map pack))=1 then unary (Aperture.Graded.Code.legalCode g d) (digit (pack (w.map pack))) else 0)=1↔_
  rw [digitExact,Aperture.Graded.Code.legalCodeExact,unpack_pack]
  simp only [allIncreasingExact r p tr]
  have e (w : List Nat) : Aperture.Graded.Code.legal g d Aperture.Graded.start w = Aperture.KB.valid (Aperture.Graded.cap g d true) w :=
    Aperture.Graded.Code.legalExact g d Aperture.Graded.start (Aperture.Graded.accessible (Aperture.Graded.clockStops g d)) w
  rw [FiniteTrace.ClockNative.clockLanguage_exact,e]
  by_cases h:∀ h∈w,h.Pairwise (fun a b=>at3 r p a b=1)
  · rw [ite_eq_left h]
    constructor
    · intro e;exact ⟨h,by simpa using e⟩
    · rintro ⟨_,e⟩;simp [e]
  · rw [ite_eq_right h]
    exact ⟨fun e=>False.elim (Nat.zero_ne_one e),fun e=>False.elim (h e.1)⟩

end ClassicalBuchholz.DecoratedWordNumeric.Host

