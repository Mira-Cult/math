import NativeQueryComputability.TypeTranslation
import NativeQueryComputability.ChronologicalAssembly
import ArithmeticCodingMathlib.ComputableListFold


/-! Exact finite annotation-to-native recipe translation. The input is
a list of original addressed type operands, not native syntax or a
proof search predicate. The only remaining frontend stage is the
Stock proof's typed addressed-Check construction. -/
namespace NativeQuery.SourceInstructionTranslation
open NativeLongAsk (Ty CN levelKind)
open NativeQuery.AddressedTypeTranslation NativeQuery.AddressedTypeCoding
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.AddressedContextComputable
open NativeQuery.AddressedTypeTranslationMachine NativeQuery.NativeRecipeAssembly NativeQuery.NativeCPSRecipe
open NativeQuery.NativeLaunchAssemblyMachine
open Aperture.Pure.Oracle (E)
open Aperture.Tier.Native.Ask (Check)
open Encodable Nat.Partrec.Code
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

abbrev Operand := Option (Nat×List Nat×ATy×Option Nat)
abbrev SrcInstruction := Nat×Operand×Operand×Nat×Nat×Nat

def src (g : Nat) (κ : List Nat) (a : ATy) : Operand := some (g,κ,a,none)
def arg (g : Nat) (κ : List Nat) (j : Nat) (a : ATy) : Operand :=
  match j with |0=>src g κ a |k+1=>some (g,k::κ,a,some k)

def operand (o : Operand) : Ty :=
  match o with
  | none=>CN
  | some (g,κ,a,none)=>translate g κ a
  | some (g,κ,a,some k)=>.lam (levelKind k) (translate g κ a)

theorem operandComputable : Computable operand := by
  let P := Nat×List Nat×ATy×Option Nat
  have hty : Computable (fun p : P=>translate p.1 p.2.1 p.2.2.1) :=
    translateComputable.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))))
  have h : Computable (fun p : P=>match p.2.2.2 with
    | none=>translate p.1 p.2.1 p.2.2.1
    | some k=>Ty.lam (levelKind k) (translate p.1 p.2.1 p.2.2.1)) :=
    (Computable.option_casesOn (Computable.snd.comp (Computable.snd.comp Computable.snd)) hty
      ((tyLamPrim.to_comp.comp (levelKindPR.to_comp.comp Computable.snd) (hty.comp Computable.fst)).to₂)).of_eq fun p=>by cases p.2.2.2 <;> rfl
  exact (Computable.option_casesOn Computable.id (Computable.const CN) ((h.comp Computable.snd).to₂)).of_eq fun p=>by
    cases p with
    | none=>rfl
    | some p=>rcases p with ⟨g,κ,a,k⟩; cases k <;> rfl

theorem argExact (g : Nat) (κ : List Nat) (j : Nat) (a : ATy) : operand (arg g κ j a)=argument g κ j a := by cases j <;> rfl

def convert (p : SrcInstruction) : Instruction :=
  (p.1,operand p.2.1,operand p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)

theorem convertComputable : Computable convert := by
  have h1 : Computable (fun p : SrcInstruction=>p.1) := Computable.fst
  have h2 : Computable (fun p : SrcInstruction=>operand p.2.1) := operandComputable.comp (Computable.fst.comp Computable.snd)
  have h3 : Computable (fun p : SrcInstruction=>operand p.2.2.1) := operandComputable.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have h4 : Computable (fun p : SrcInstruction=>p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact h1.pair (h2.pair (h3.pair h4))

theorem convertListComputable : Computable (fun l : List SrcInstruction=>l.map convert) := by
  have h : Computable (fun l : List SrcInstruction=>l.foldl (fun acc x=>acc++[convert x]) []) :=
    Computable.listFoldl id (fun _=>[]) (fun _ acc x=>acc++[convert x]) Computable.id (Computable.const [])
      (Computable.list_concat.comp (Computable.fst.comp Computable.snd) (convertComputable.comp (Computable.snd.comp Computable.snd)))
  refine h.of_eq fun l=>?_ 
  have e : ∀ (l : List SrcInstruction) (acc : List Instruction), l.foldl (fun acc x=>acc++[convert x]) acc=acc++l.map convert := by
    intro l a; induction l generalizing a <;> simp_all [List.append_assoc]
  simpa using e l []

def instr (tag : Nat) (a b : Operand := none) (i j k : Nat := 0) : SrcInstruction := (tag,a,b,i,j,k)

def sourceInstructions {g : Nat} {Γ : List ATy} {t : E} {a : ATy}
    (d : Check g Γ t a) (κ : List Nat) : List SrcInstruction :=
  match d with
  | .ret (i:=i) _=>[instr 0 (src g κ a) none i]
  | .lam (a:=a) (b:=b) d=>sourceInstructions d κ++[instr 1 (src g κ a) (src g κ b)]
  | .zero=>[instr 2]
  | .succ (i:=i) _=>[instr 3 none none i]
  | .call (i:=i) (j:=j) _ _=>[instr 4 none none i j]
  | .bind (a:=a) (c:=c) d e=>sourceInstructions d κ++sourceInstructions e κ++[instr 5 (src g κ a) (src g κ c)]
  | .recN (a:=a) (i:=i) (j:=j) (l:=l) _ _ _=>[instr 6 (src g κ a) none i j l]
  | .gen (j:=j) (a:=a) _ d=>sourceInstructions d (if j≤g then j::κ else κ)++
      [instr 7 (src g κ (.all j a)) none (if j≤g then 1 else 0) j]
  | .spec (j:=j) (a:=a) x _ _ d=>sourceInstructions d κ++
      [instr 8 (src g κ (Aperture.Tier.inst j 0 x a)) (arg g κ j x)]
termination_by structural d

theorem sourceInstructionsExact {g : Nat} {Γ : List ATy} {t : E} {a : ATy}
    (d : Check g Γ t a) (κ : List Nat) :
    (sourceInstructions d κ).map convert=instructions (reify d κ) := by
  induction d generalizing κ with
  | ret _=>rfl
  | lam d ih=>simp [sourceInstructions,reify,instructions,ih,convert,instr,inst,operand,src]
  | zero=>rfl
  | succ _=>rfl
  | call _ _=>rfl
  | bind d e hd he=>simp [sourceInstructions,reify,instructions,hd,he,convert,instr,inst,operand,src]
  | recN _ _ _=>rfl
  | gen hv d ih=>simp [sourceInstructions,reify,instructions,ih,convert,instr,inst,operand,src]
  | spec x hj hv d ih=>
    simp [sourceInstructions,reify,instructions,ih,convert,instr,inst,operand,src]
    exact argExact _ _ _ _

def sourceReaderInstructions {n : Nat} (i : Aperture.Tier.Source.Target.Input n) : List SrcInstruction :=
  sourceInstructions (NativeQuery.AddressedGradePrune.gradeRestricted i).typed []

theorem readerInstructionsExact {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    (sourceReaderInstructions i).map convert=readerInstructions i := sourceInstructionsExact _ _

/-- A genuine recursive machine now takes the original addressed finite
annotation list and comparator code, not yet a raw Stock proof index. -/
theorem fromSourceInstructionsMachine : ∃ c : Nat.Partrec.Code, ∀ {n : Nat} (i : Aperture.Tier.Source.Target.Input n),
    eval c (encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,sourceReaderInstructions i))=
      Part.some (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode (NativeQuery.NativeChronologicalOracle.proofReader i).term) := by
  obtain ⟨c,hc⟩ := fullAssemblyHistoricalMachine
  let P := Nat×List SrcInstruction
  let Q := Nat×List Instruction
  have h : Computable (fun p : P=>encode (p.1,p.2.map convert)) :=
    Computable.encode.comp (Computable.fst.pair (convertListComputable.comp Computable.snd))
  have h' : Partrec (fun p : P=>eval c (encode (p.1,p.2.map convert))) :=
    eval_part.comp (Computable.const c) h
  obtain ⟨d,hd⟩ := exists_code.mp h'
  refine ⟨d,fun i=>?_⟩
  rw [hd]
  change ((Encodable.decode (α:=P) (encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,sourceReaderInstructions i)):Option P):Part P).bind _=_
  rw [encodek,Part.coe_some,Part.bind_some]
  change (eval c (encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,(sourceReaderInstructions i).map convert))).map encode=_
  rw [readerInstructionsExact,hc,Part.map_some]
  rfl

#print axioms sourceInstructionsExact
#print axioms convertListComputable
#print axioms fromSourceInstructionsMachine
end NativeQuery.SourceInstructionTranslation

