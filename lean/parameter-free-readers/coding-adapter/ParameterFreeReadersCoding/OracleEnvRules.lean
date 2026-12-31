import ParameterFreeReadersCoding.OracleEnvCode
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.Code Aperture.KB ParameterFreeReaders.Numeric
open PRSource (graphAtom)
open Candidates (Guard graphGuard envConsPR)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def tableTagPR : PR 1 := hd (.proj 0)
def tableEnvPR : PR 1 := tl (.proj 0)

theorem tableTagExact (k : Nat) :
    unary tableTagPR k=(Aperture.Batch.decode (k-1)).1 := by
  simp [tableTagPR,unary,runHd,PR.eval]
  rfl

theorem tableEnvExact (k : Nat) :
    unary tableEnvPR k=(Aperture.Batch.decode (k-1)).2 := by
  simp [tableEnvPR,unary,runTl,PR.eval]
  rfl

theorem tableTagKey (t e : Nat) :
    unary tableTagPR (test tableKeyPR t e)=t := by
  rw [tableTagExact,tableKeyExact]
  simp [Aperture.Batch.decoded]

theorem tableEnvKey (t e : Nat) :
    unary tableEnvPR (test tableKeyPR t e)=e := by
  rw [tableEnvExact,tableKeyExact]
  simp [Aperture.Batch.decoded]

theorem tableKeyDecode (k : Nat) (hk : 0<k) :
    test tableKeyPR (unary tableTagPR k) (unary tableEnvPR k)=k := by
  rw [tableKeyExact,tableTagExact,tableEnvExact,Aperture.Batch.encoded]
  omega

theorem envTermGuard (parity : PRSource.GraphParity truth) (t : NTerm) (e z : NTerm) (env : Nat→Nat) :
    (graphGuard (envTermPR t) [e] z).holds truth env ↔
      z.eval env=t.eval (envLookup (e.eval env)) := by
  change truth (PRSource.graphSymbol (envTermPR t)) [z.eval env,e.eval env]=true ↔ _
  rw [parity (envTermPR t) _ _ rfl,←envTermExact]
  unfold unary
  have e1 : (fun i : Fin 1=>[e.eval env][i.val]?.getD 0)=cons (e.eval env) Fin.elim0 := by
    funext i
    have h : i=0 := by apply Fin.ext; have := i.isLt; change i.val=0; omega
    subst i; rfl
  rw [e1]

/-- Readback of arbitrary numerical terms under a fixed partial
assignment. The single variable lookup premise suffices for terms
which are variable+offset; constants need no premise. -/
def envTermGraphConst (parity : PRSource.GraphParity truth) (n : Nat) (e : NTerm) :
    StandardProof B truth [graphAtom (envTermPR (.num n)) [e] (.num n)] := by
  apply guardedArithmetic [] (graphGuard (envTermPR (.num n)) [e] (.num n))
  intro env _
  exact (envTermGuard parity _ _ _ _).mpr rfl

def envTermGraphVar (parity : PRSource.GraphParity truth) (i off : Nat) (e x : NTerm) :
    StandardProof B truth [graphAtom (envTermPR ((.var i : NTerm).add off)) [e] (x.add off),
      (graphAtom pathLookupPR [e,.num i] x).neg] := by
  apply guardedArithmetic [graphGuard pathLookupPR [e,.num i] x] (graphGuard (envTermPR ((.var i : NTerm).add off)) [e] (x.add off))
  intro env h
  have hx := (pathLookupGuard parity _ _ _ _).mp (h _ List.mem_cons_self)
  apply (envTermGuard parity _ _ _ _).mpr
  rw [NTerm.eval_add,NTerm.eval_add,hx,pathLookupAny]
  rfl

theorem envConsGuard (parity : PRSource.GraphParity truth) (a e e' : NTerm) (env : Nat→Nat) :
    (graphGuard envConsPR [a,e] e').holds truth env ↔
      e'.eval env=test envConsPR (a.eval env) (e.eval env) :=
  parity envConsPR _ _ rfl

def envLookupZero (parity : PRSource.GraphParity truth) (a e e' : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [e',.num 0] a,(graphAtom envConsPR [a,e] e').neg] := by
  apply guardedArithmetic [graphGuard envConsPR [a,e] e'] (graphGuard pathLookupPR [e',.num 0] a)
  intro env h
  have he:=(envConsGuard parity _ _ _ _).mp (h _ List.mem_cons_self)
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [he,pathLookupAny]
  exact (envConsLookupZero _ _).symm

def envLookupSucc (parity : PRSource.GraphParity truth) (i : Nat) (a e e' x : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [e',.num (i+1)] x,
      (graphAtom envConsPR [a,e] e').neg,(graphAtom pathLookupPR [e,.num i] x).neg] := by
  apply guardedArithmetic [graphGuard envConsPR [a,e] e',graphGuard pathLookupPR [e,.num i] x]
    (graphGuard pathLookupPR [e',.num (i+1)] x)
  intro env h
  have he:=(envConsGuard parity _ _ _ _).mp (h _ List.mem_cons_self)
  have hx:=(pathLookupGuard parity _ _ _ _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [he,pathLookupAny]
  rw [pathLookupAny] at hx
  exact hx.trans (envConsLookupSucc _ _ _).symm

#print axioms tableKeyDecode
#print axioms envTermGraphVar
#print axioms envLookupSucc
end ParameterFreeReaders.Buchholz.ID.ND
