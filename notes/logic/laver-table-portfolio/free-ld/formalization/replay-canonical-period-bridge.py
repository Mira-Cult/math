#!/usr/bin/env python3
"""Replay exact upstream canonical-table proofs plus the new pure row bridge.
All inputs are source files in the same repository, with exact Git-blob or
SHA256 pins. The one Lean 4.30 library compatibility edit is applied in memory.
No generated dependency or network fetch is used, and no checkout is modified.
"""
import argparse
import hashlib
import pathlib
import subprocess
import sys

UPSTREAM = (
    ("FiniteLD", "3e28ea7bd33b143f810725b659a417489ab6c17b"),
    ("IntervalTail", "9d1f12e4d0dea3a956b48bba40b4b16b7e4b6f21"),
    ("ImageTail", "879b145b3d43c41d4107734c53a0f94240d9141a"),
    ("WalkTail", "ed4badc22cfb740ff598517dbf2a6f73f8e14b26"),
    ("ProperTail", "e7204b363b09154e7c67342448eea6880f2adc39"),
    ("DyadicTail", "6d94bd3ca25fced966e2978953de49ee7b91b2b2"),
    ("RecurrenceTail", "df86f541504c55465091ce293c240011a1ed0a8d"),
    ("DoublingTail", "e622d2e30e0257c7777aecf1f07e5d5711335a45"),
    ("WrapTail", "07a59e9096c05869cb72fc5d171e532a0e178f78"),
    ("AccessTail", "ebc662f822001676880b2ac35d0ed27f08e95109"),
    ("InstallTail", "8e93fea238677cfa9bc59ff7cf534eb25ef15866"),
    ("AccumulatorTail", "fcef447d7d61c7aa64234cc25ce9880c8543ec29"),
    ("OldTail", "f811a0f31ea003ce5ea76eff6d6261dacaa57038"),
    ("FinalTail", "36b20565e52966659f24963d0a5e0a86cc53cb04"),
    ("CanonicalTail", "a4f7c039242fc7b5f83a692d2440ce33736306a0"),
)
BRIDGE = (
    "FinitePeriodTrace.lean",
    "TransportedGap.lean",
    "RangeSeparation.lean",
    "CanonicalPeriodBridge.tail.lean",
    "CanonicalResidueBridge.tail.lean",
    "CanonicalPeriodInstance.tail.lean",
    "CanonicalCriticalRank.tail.lean",
    "CanonicalLL.tail.lean",
    "CanonicalGoodActions.tail.lean",
    "CanonicalGoodAlgebra.tail.lean",
    "CanonicalGeneratorOrbit.tail.lean",
    "CanonicalInfiniteComposition.tail.lean",
    "CanonicalGeneratorBlocks.tail.lean",
    "CanonicalBlockGap.tail.lean",
    "CanonicalLLDistribution.tail.lean",
    "CanonicalBandSeparation.tail.lean",
    "CanonicalColoredComparison.tail.lean",
    "CanonicalFreeness.tail.lean",
    "CanonicalContinuum.tail.lean",
    "CanonicalFactorPair.tail.lean",
    "CanonicalFactorColor.tail.lean",
    "CanonicalFactorFinite.tail.lean",
    "CanonicalFactorUnbounded.tail.lean",
    "CanonicalExistentialTransfer.tail.lean",
    "CanonicalExistentialQF.tail.lean",
    "CanonicalFactorIdempotent.tail.lean",
    "CanonicalFactorProjection.tail.lean",
    "CanonicalFactorExistence.tail.lean",
)
BRIDGE_PINS = ('55b4c517db3574322b9320629aa8d46f0e544dc9f9818aeb70f5584cdf2b3f47', 'adbec459439651f334397479d6402caf4ccf0a3eb24bd52d0502b936363c53d7', '2940688de7148e63fd01ecdc2ed4bf08c0ed3ed36a1df5fdb7f19a8b9893ab05', '6c18b65918956ab8cccad3d215b1d0aa266d94f185d9567d73cb26db2e3546b4', 'e8819abc419b28b3690259cec6f4f1326211fe4876e1bbe0226cf84c644cd164', '897bdae4c39340829ab1d3a30f78544d2e162f1434a5e593cada4a35d3ed6fec', '83f2734061f556976a1316e67dc8b7137a7dc9af8e20fc47dd0ed8ff4fc82403', 'faf1f1a2b769ecd1f7f0eec92e7e14323ec882554beb9648921562260d61c89e', '7141a3d7c06fd051637f5601bac31bfbe93f809224074b5a381b44a46d199941', '2c851d3b64dc73859cb40cd2aec1b8ce44306ab299e9606de491e3c64f0dce24', 'ba4e31c55fd7039a1ee3ee664c1e7fa7acba5724521d92dc8202569526e9901d', 'd5321109b012e38481a0acff045acb50c2b23fa664fc6b843596639d3015b72a', 'c5da804e85b98f65ea3c890ba19b7c8187fe6587d9959765d6dae13429f6819a', 'c52f4c5a74ac73622ccfc0cf8802d9ebaaafb4878f28d2577837a5eb436cec67', '571063d265ef06adf98295c282bac4c3d8bcd956b99648f8161aef64ae2b392c', '058aeda7b5e004d25618de9dd261bf350374fb62621da73c7fe076a9263e0c05', '29c7d181e0bd8a1b621d9a8f24e0ff539f0a8850570078c151969f3f404ea06e', '6fae631b4d898cb91c1b5fde7385529dad369dd5375225f6979811b8818bbf6d', 'c1c4246ad511bd5cb535e1d6d8a0d98077a2c485a48cbac6b970066ebe6a6f0c', '4d72bc38250c08bc4460025b66797ac8efe05542e50b900ba8aab8d8522b8fba', '97174e6bd19c1f91f7633f565badb6bc6905a7f3125118d11b50d5de90216b78', '044bcac321fb56a57a1a40e024724acb7a9cb620bfe7659dfedbcbde535e281e', '2b15562b3d61f0687af33c8634683b1f208dcdb1002b79c72b2361e3ddb88910', 'cac5b1df49e99b17a384d48ab28621ad1498fcbf6a106ee0dd123c8a7df24ded', '2e7692ddce387206a47ac96da7bacbbab9a63b824df58d118d86ce29d53fe3fb', '9523809ad8298a2feaabcb9c27d7a1b2f3df31998f652b5aa87c9e63c1da4bbe', 'd079fbfea8c1c5806543b4f2cf4d38a7b43679f185fc059413a9602cd433b505', '62b397b7592629be40782c9454002af83bdd6449e44f7ba65985a32510c9b8ad')
COMPARATOR = (('C1Interpolation.lean', '1c5d711ffa18d7a1269e0cf92ce6ad4fbfb3d2f295ec07c055531050ce98f48c', ('import Lean',)), ('C1Elementarity.lean', 'eddf2cf87de9ccbe13b3ea99538d09b7b2f7b85ff37c59f4204cdb19470e1228', ('import Lean', 'import C1Interpolation')), ('C1DirectLimit.lean', '23fd0d42f1b7bdcab1c63751218b7dc526f55f0117e583ceb5f63aabe9a054ff', ('import Lean',)), ('C1Canonical.lean', '4c037201bd6abc14d0564486348911af652a0217f820b11d28fdfbefefcecf1e', ('import Lean', 'import C1Interpolation', 'import C1Elementarity', 'import C1DirectLimit')), ('C1WitnessBound.lean', '4b40cd0deb63c767d0debb085fa3d9f670a6517401ca0d4620bcfef84501d316', ('import Lean', 'import C1Interpolation')), ('C1CancellationFragment.lean', 'cd0a98d44890b22f2d432a4254186c7896c18348f7c043e42562dc85359897be', ('import Lean', 'import C1Canonical', 'import C1WitnessBound')), ('C1Comparison.lean', '452acf5db300481519ce71aa39f63546f241ab30c40b45ad9c38e1b1ec132724', ('import Lean', 'import C1CancellationFragment')), ('C1ColoredComparison.lean', '8e43b8ab206d03d7c85094e7247b35bfc0a2f4d5bd6fd608f581568ef620e3cc', ('import Lean', 'import C1Comparison')))
OLD = b"""  simpa only [Nat.zero_add, Nat.zero_mod] using
    (Nat.mul_sub_mod (x:=0) (n:=q) (p:=k) (by omega : 0<q*k))"""
NEW = b"""  have hpos : 0 < q*k := by omega
  have hq : 0 < q := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
  cases k with
  | zero => simp at hpos
  | succ k =>
    rw [Nat.mul_succ, show q*k+q-1=q*k+(q-1) by omega,
      Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : q-1<q)]"""
def sha(b): return hashlib.sha256(b).hexdigest()
def git_blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    here=pathlib.Path(__file__).resolve().parent
    ap.add_argument("--upstream", type=pathlib.Path, default=here.parent/"library/finite-ld/canonical-tables")
    ap.add_argument("--bridge-dir", type=pathlib.Path, default=here)
    ap.add_argument("--comparator-dir",type=pathlib.Path,default=here)
    ap.add_argument("--lean", default="lean")
    args=ap.parse_args()
    v=subprocess.check_output([args.lean,"--version"],text=True).strip()
    if "version 4.30.0," not in v: raise SystemExit("This compatibility receipt requires Lean 4.30.0")
    print(v,flush=True)
    parts=[]
    for name,pin in UPSTREAM:
        b=(args.upstream/(name+".lean")).read_bytes()
        if git_blob(b)!=pin: raise SystemExit("upstream Git blob mismatch: "+name)
        parts.append(b)
    up=b"\n".join(parts)
    if up.count(OLD)!=1: raise SystemExit("unexpected compatibility patch occurrence count")
    up430=up.replace(OLD,NEW)
    if not up430.startswith(b"import Init\n"): raise SystemExit("upstream import mismatch")
    files=[(args.bridge_dir/name).read_bytes() for name in BRIDGE]
    for name,b,expected in zip(BRIDGE,files,BRIDGE_PINS,strict=True):
        if sha(b)!=expected: raise SystemExit("bridge SHA256 mismatch: "+name)
        print(name,sha(b),flush=True)
    # Recheck the full independent comparator source dependency closure,
    # not an externally supplied .olean. Import Lean and Std exactly once.
    comp=[]
    for name,pin,imports in COMPARATOR:
        b=(args.comparator_dir/name).read_bytes()
        if sha(b)!=pin: raise SystemExit("comparator SHA256 mismatch: "+name)
        prefix=b"".join(i.encode()+b"\n" for i in imports)
        if not b.startswith(prefix): raise SystemExit("comparator import mismatch: "+name)
        body=b.removeprefix(prefix)
        # C1Comparison uses the binder x twice, matching a constructor name.
        # Suppress only this stylistic linter in that pinned source, then
        # restore it. Kernel proof checking and all other warnings stay strict.
        if name=="C1Comparison.lean":
            body=b"set_option linter.constructorNameAsVariable false\n"+body+b"\nset_option linter.constructorNameAsVariable true\n"
        comp.append(body)
        print(name,sha(b),flush=True)
    src=b"\n".join([b"import Lean",b"import Std",*comp,files[0].removeprefix(b"import Std\n"),files[1].removeprefix(b"import Std\n"),files[2].removeprefix(b"import Std\n"),up430.removeprefix(b"import Init\n"),*files[3:]])
    print("upstream exact SHA256",sha(up),flush=True)
    print("upstream compatibility SHA256",sha(up430),flush=True)
    print("combined input SHA256",sha(src),flush=True)
    r=subprocess.run([args.lean,"--stdin","-j1","--trust=0","-DwarningAsError=true"],input=src,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    sys.stdout.buffer.write(r.stdout);sys.stderr.buffer.write(r.stderr)
    if r.returncode or b"sorryAx" in r.stdout or b"sorryAx" in r.stderr: raise SystemExit(1)

if __name__=="__main__":
    main()
