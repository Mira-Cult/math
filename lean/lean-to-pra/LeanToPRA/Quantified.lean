import LeanToPRA.Certificates
import LeanToPRA.NatCertificate
import PRALogic.QuantifiedCertificates

/-! Reuse ordinary-Lean compact PRA certificates directly inside the
quantified first-order proof shell. The matrix DAG remains a flat portable
token stream, rather than an expanded proof tree. Free slots are bound
in the order of de Bruijn universal closure. -/
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA
open Aperture.PRA Aperture.PRA.Object
open Aperture.PRA.Object.Certificates.Compact

theorem CheckedPacked.tokensAccepted {p : Fm} (d : CheckedPacked ⟨[],p⟩) :
    tokenCheckFor (encodePacked d.table) ⟨[],p⟩ = true := by
  obtain ⟨rs,j,hd,_⟩ := d.table.sound d.accepted
  have target := d.target rs j hd
  unfold tokenCheckFor
  rw [decodeEncode]
  change (match d.table.decode with | none=>false | some (_,q)=>d.table.check && judgmentEq q ⟨[],p⟩)=true
  rw [hd,d.accepted]
  simp [judgmentEqExact,target]

def matrixFromPacked {p : Fm} (d : CheckedPacked ⟨[],p⟩) :
    Quantified.Certificates.Checked ⟨[],.matrix p⟩ :=
  Quantified.Certificates.Checked.fromTokens [] p (encodePacked d.table) (CheckedPacked.tokensAccepted d)

def universalPacked {p : Fm} (d : CheckedPacked ⟨[],p⟩) (n : Nat) :
    Quantified.Certificates.Checked ⟨[],universalClosure n (.matrix p)⟩ :=
  match n with
  | 0 => matrixFromPacked d
  | n+1 => Quantified.Certificates.Checked.allI (universalPacked d n)

#print axioms CheckedPacked.tokensAccepted
#print axioms universalPacked

open Lean Elab Command

/-- Compile the supported ordinary Nat proof, then bind its initial free
numerical slots. The resulting exact formula uses the matrix's independent
de Bruijn slot ordering, not a new host truth predicate. -/
private def compileSentence (decl : Name) : CommandElabM Name := do
  let arity : Nat ← liftTermElabM do
    let ci ← getConstInfo decl
    Meta.forallTelescope ci.type fun xs _ => do
      let mut n : Nat := 0
      for x in xs do
        if ← Meta.isDefEq (← Meta.inferType x) (mkConst ``Nat) then n := n+1
        else break
      pure n
  let certificate := mkIdent (decl.appendAfter "_nat_certificate")
  let name := decl.appendAfter "_nat_sentence"
  let ident := mkIdent ((Name.str .anonymous "_root_") ++ name)
  elabCommand (← `(def $ident := universalPacked $certificate $(quote arity)))
  if (← get).messages.hasErrors then
    throwError "PRA quantified compiler did not produce the requested sentence"
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
    throwError "PRA quantified compiler: unsupported axioms {axioms}"
  logInfo m!"Compact PRA quantified sentence: {name}; bound {arity} free numerical slots"
  pure name

def sentenceBackend : LeanToCalculus.Backend where
  name := `PRA.NatSentence
  compile := compileSentence

elab "pra_compile_nat_sentence " source:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let _ ← LeanToCalculus.runWith NatProof.backend decl NatProof.selectProof
  let _ ← LeanToCalculus.runWith NatCertificate.backend decl NatProof.selectProof
  let _ ← LeanToCalculus.runWith sentenceBackend decl (fun _ _=>false)

end LeanToPRA
