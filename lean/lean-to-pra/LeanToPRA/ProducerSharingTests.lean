import LeanToPRA.NatCertificate
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace LeanToPRA.ProducerSharingTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact

theorem diamond (x : Nat) : x=x := by
  let p0 : x=x := Eq.refl x
  let p1 : x=x := Eq.trans p0 p0
  let p2 : x=x := Eq.trans p1 p1
  let p3 : x=x := Eq.trans p2 p2
  let p4 : x=x := Eq.trans p3 p3
  let p5 : x=x := Eq.trans p4 p4
  let p6 : x=x := Eq.trans p5 p5
  let p7 : x=x := Eq.trans p6 p6
  let p8 : x=x := Eq.trans p7 p7
  let p9 : x=x := Eq.trans p8 p8
  let p10 : x=x := Eq.trans p9 p9
  let p11 : x=x := Eq.trans p10 p10
  let p12 : x=x := Eq.trans p11 p11
  let p13 : x=x := Eq.trans p12 p12
  let p14 : x=x := Eq.trans p13 p13
  let p15 : x=x := Eq.trans p14 p14
  let p16 : x=x := Eq.trans p15 p15
  let p17 : x=x := Eq.trans p16 p16
  let p18 : x=x := Eq.trans p17 p17
  let p19 : x=x := Eq.trans p18 p18
  let p20 : x=x := Eq.trans p19 p19
  let p21 : x=x := Eq.trans p20 p20
  let p22 : x=x := Eq.trans p21 p21
  let p23 : x=x := Eq.trans p22 p22
  let p24 : x=x := Eq.trans p23 p23
  let p25 : x=x := Eq.trans p24 p24
  let p26 : x=x := Eq.trans p25 p25
  let p27 : x=x := Eq.trans p26 p26
  let p28 : x=x := Eq.trans p27 p27
  let p29 : x=x := Eq.trans p28 p28
  let p30 : x=x := Eq.trans p29 p29
  exact p30

open Lean Elab Command in
run_cmd do
  let ci←getConstInfo `LeanToPRA.ProducerSharingTests.diamond
  let some v:=ci.value? (allowOpaque:=true) | throwError "Missing actual kernel proof body"
  logInfo m!"Diamond stored input expression nodes (let syntax retained): {v.sizeWithoutSharing}; depth={v.approxDepth}"

pra_compile_nat_certificate diamond

@[calculus_source] theorem arithmetic (x : Nat) : x+0=x := Nat.add_zero x

-- The actual same instantiated dependency is used twice at every leaf.
theorem sharedInstances (x : Nat) : x+0=x+0 := by
  let p0 := Eq.trans (arithmetic x) (arithmetic x).symm
  let p1 := Eq.trans p0 p0
  let p2 := Eq.trans p1 p1
  let p3 := Eq.trans p2 p2
  let p4 := Eq.trans p3 p3
  let p5 := Eq.trans p4 p4
  let p6 := Eq.trans p5 p5
  let p7 := Eq.trans p6 p6
  let p8 := Eq.trans p7 p7
  let p9 := Eq.trans p8 p8
  let p10 := Eq.trans p9 p9
  let p11 := Eq.trans p10 p10
  let p12 := Eq.trans p11 p11
  let p13 := Eq.trans p12 p12
  let p14 := Eq.trans p13 p13
  let p15 := Eq.trans p14 p14
  let p16 := Eq.trans p15 p15
  let p17 := Eq.trans p16 p16
  let p18 := Eq.trans p17 p17
  let p19 := Eq.trans p18 p18
  let p20 := Eq.trans p19 p19
  let p21 := Eq.trans p20 p20
  let p22 := Eq.trans p21 p21
  let p23 := Eq.trans p22 p22
  let p24 := Eq.trans p23 p23
  let p25 := Eq.trans p24 p24
  let p26 := Eq.trans p25 p25
  let p27 := Eq.trans p26 p26
  let p28 := Eq.trans p27 p27
  let p29 := Eq.trans p28 p28
  let p30 := Eq.trans p29 p29
  exact p30

open Lean Elab Command in
run_cmd do
  let ci←getConstInfo `LeanToPRA.ProducerSharingTests.sharedInstances
  let some v:=ci.value? (allowOpaque:=true) | throwError "Missing actual kernel proof body"
  logInfo m!"Instantiated-diamond stored input expression nodes: {v.sizeWithoutSharing}; depth={v.approxDepth}"

pra_compile_nat_certificate sharedInstances

#print axioms diamond_nat_certificate
#print axioms sharedInstances_nat_certificate

def bench (label : String) (t : PackedTable) : IO Unit := do
  let start←IO.monoNanosNow
  let contents:=text t
  for _ in List.range 1000 do
    unless textCheck contents do throw (IO.userError "Shared table failed replay")
  let finish←IO.monoNanosNow
  IO.println s!"{label}: rows={t.rows.length} bytes={contents.utf8ByteSize} replay1000_ns={finish-start}"

#eval do
  unless diamond_nat_certificate.table.rows.length==31 do
    throw (IO.userError "Diamond producer expanded its proof tree")
  unless sharedInstances_nat_certificate.table.rows.length<50 do
    throw (IO.userError "Shared instantiated arithmetic proof expanded")
  bench "diamond" diamond_nat_certificate.table
  bench "sharedInstances" sharedInstances_nat_certificate.table

end LeanToPRA.ProducerSharingTests

namespace LeanToPRA.ProducerSharingTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact

-- Distinct argument vectors must produce distinct local proof rows, even
-- though they instantiate the same registered theorem.
theorem distinctArguments (x y : Nat) : (x+0)+(y+0)=x+y := by
  calc
    (x+0)+(y+0) = x+(y+0) := congrArg (fun z=>z+(y+0)) (arithmetic x)
    _ = x+y := congrArg (fun z=>x+z) (arithmetic y)

pra_compile_nat_certificate distinctArguments
example : Derives plain [] distinctArguments_nat_pra.formula :=
  distinctArguments_nat_certificate.derives

-- Independently compiled induction scopes have distinct hypothesis
-- contexts. Reusing a row from the wrong scope would fail the original
-- local-rule and context checker.
theorem nestedScope (a b : Nat) : (0+a)+(0+b)=a+b := by
  have u : 0+a=a := by
    induction a with
    | zero=>rfl
    | succ i ih=>exact congrArg Nat.succ ih
  have v : 0+b=b := by
    induction b with
    | zero=>rfl
    | succ i ih=>exact congrArg Nat.succ ih
  exact Eq.trans (congrArg (fun z=>z+(0+b)) u) (congrArg (fun z=>a+z) v)

pra_compile_nat_certificate nestedScope
example : Derives plain [] nestedScope_nat_pra.formula :=
  nestedScope_nat_certificate.derives

#print axioms distinctArguments_nat_certificate
#print axioms nestedScope_nat_certificate
#eval (distinctArguments_nat_certificate.table.rows.length,
  nestedScope_nat_certificate.table.rows.length)
end LeanToPRA.ProducerSharingTests
