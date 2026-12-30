import StockSponsorPRAOriginalIndProviderOwner
import StockSponsorIndAssembly

/-! Exact q25 provider stencil. This is the same compiled make2 PR
program, exposing its matrix representatives and owned input projections
without a separate proposed replacement provider. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static.IndStencil
open Aperture.PRA
open StockSponsor.PRA
open StockTheoryLeafEnvelope (Request Rule)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectNode)
open RichGentzen (Br)
open Z3Source (Ctx Fm)
variable {X : Type} {u : X → Nat}
variable {l : X → Scope} {c : X → Ctx} {a : X → Fm} {d : X → Br}

def baseTerm : Rep u (fun _ => Z3Source.Tm.num .zero) := Rep.Tm_num Rep.NumTm_zero

def succTerm : Rep u (fun _ => Z3Source.Tm.num (.succ (.var 0))) :=
  Rep.Tm_num (Rep.NumTm_succ (Rep.NumTm_var (Rep.K 0)))

def emit (scope : Rep u l) (ctx : Rep u c) (matrix : Rep u a) (roof : Rep u d) :
    Rep u (fun x => Provider.ind (l x) (c x) (a x) (d x)) :=
  scope.Induction_whole ctx matrix
    (scope.Induction_matrix matrix)
    (scope.Induction_matrix matrix.Fm_substSucc)
    (scope.RichGentzen_form (matrix.Fm_subst Rep.sortNat (Rep.K 0) baseTerm))
    roof

theorem samePR (scope : Rep u l) (ctx : Rep u c) (matrix : Rep u a) (roof : Rep u d) :
    (emit scope ctx matrix roof).out.pr = (Rep.Provider_ind scope ctx matrix roof).out.pr := rfl

theorem succCircuit (matrix : Rep u a) :
    matrix.Fm_substSucc.out.pr =
      ((matrix.Fm_lift Rep.sortNat (Rep.K 1)).Fm_subst Rep.sortNat (Rep.K 0) succTerm).out.pr := rfl

abbrev Domain := Request × Fm
def key (x : Domain) := code (x.1,Rule.ind x.2)
def packet : Rep key (fun x => (x.1,Rule.ind x.2)) := Rep.ofInput _
def request : Rep key (fun x => x.1) := packet.first
def matrixInput : Rep key (fun x => x.2) :=
  Rep.extract packet.second.out 1 (fun x => x.2)
    (by intro x; change inspectWord (ruleCode (Rule.ind x.2)) 1 = _
        rw [ruleCode,inspectNode]; rfl)

theorem originalMake2 :
    Provider.make2.out.pr =
      (emit request.Scope_trace request.Request_context matrixInput request.Request_target).out.pr :=
  (samePR _ _ _ _).symm

variable {M : Type} [Ops M] [Model M]

private theorem indPacketRun (x : M) : at1 packet.out.pr x = x := by
  unfold packet
  exact Rep_ofInput_M _ _

private theorem indRequestRun (x : M) : at1 request.out.pr x = F x := by
  change at1 packet.first.out.pr x = F x
  rw [Rep_first_M packet,indPacketRun]

private theorem indFieldsRun (x : M) : at1 request.requestFields.out.pr x = F x :=
  indRequestRun x

theorem modelIndScope (b c d p : M) :
    at1 request.Scope_trace.out.pr (pairN (reqM b c d) p) = b := by
  change at1 request.requestFields.first.out.pr (pairN (reqM b c d) p) = b
  rw [Rep_first_M request.requestFields,indFieldsRun,fstPair]
  exact fstPair _ _

theorem modelIndCtx (b c d p : M) :
    at1 request.Request_context.out.pr (pairN (reqM b c d) p) = c := by
  change at1 request.requestFields.second.first.out.pr (pairN (reqM b c d) p) = c
  rw [Rep_first_M request.requestFields.second,Rep_second_M request.requestFields,indFieldsRun,fstPair]
  change F (G (pairN b (pairN c d))) = c
  rw [sndPair,fstPair]

theorem modelIndMatrix (b c d p : M) :
    at1 matrixInput.out.pr (pairN (reqM b c d) p) = fieldM p 1 := by
  unfold matrixInput
  rw [Rep_extract_M,Rep_second_M packet,indPacketRun,sndPair]

theorem modelIndRoof (b c d p : M) :
    at1 request.Request_target.out.pr (pairN (reqM b c d) p) = d := by
  change at1 request.requestFields.second.second.out.pr (pairN (reqM b c d) p) = d
  rw [Rep_second_M request.requestFields.second,Rep_second_M request.requestFields,indFieldsRun,fstPair]
  change G (G (pairN b (pairN c d))) = d
  rw [sndPair,sndPair]

#print axioms originalMake2
#print axioms succCircuit
#print axioms modelIndScope
#print axioms modelIndCtx
#print axioms modelIndMatrix
#print axioms modelIndRoof
end StockSponsor.Static.IndStencil
