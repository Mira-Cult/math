import StockPackedPAShift
import StockRetainedAllPABits
import SourceProofTransport.Sponsor.StockSponsorInstalled
import SourceProofTransport.Sponsor.StockSponsorRoster

/-! PA provider in the newly pinned Static Tree dialect. Reuse the actual
fixed PA historical-shift templates and exact retained source theorem; only
the literal Tree/Line tag emission is specialized to the consumer ABI.
No second provider policy, indexed annotation, or synthesizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace StockIndexedSponsorPAStaticDialect
open RichGentzen Z3Source
open Aperture.Bridge
open Aperture.Code (add runAdd unary)
open StockIndexedSuccNeNumerical (W small pack runSmall runPack)
open StockIndexedUnifiedPRScaffold (nodeCode)
open StockIndexedUnifiedPRPaint (termWord)
open StockTheoryLeafEnvelope (Root Sealed)
open StockSponsor.Static

def linePR : Line → W
  | .hyp x y => pack 0 [StockPackedPAShift.emit x,StockPackedPAShift.emit y]
  | .refl x => pack 1 [StockPackedPAShift.emit x]
  | .sym e => pack 2 [linePR e]
  | .trans e f => pack 3 [linePR e,linePR f]
  | .succ e => pack 4 [linePR e]
  | .add e f => pack 5 [linePR e,linePR f]
  | .mul e f => pack 6 [linePR e,linePR f]
  | .inj x y e => pack 7 [StockPackedPAShift.emit x,StockPackedPAShift.emit y,linePR e]
  | .addZ x => pack 8 [StockPackedPAShift.emit x]
  | .addS x y => pack 9 [StockPackedPAShift.emit x,StockPackedPAShift.emit y]
  | .mulZ x => pack 10 [StockPackedPAShift.emit x]
  | .mulS x y => pack 11 [StockPackedPAShift.emit x,StockPackedPAShift.emit y]

theorem lineExact (t : Line) (x : Fin 4 → Nat) :
    (linePR t).eval x = lineCode (StockPAOuterShift.line (x 3) t) := by
  induction t <;> simp_all only [linePR,lineCode,StockPAOuterShift.line,StockPackedPAShift.eval,
    runPack,code,List.map_cons,List.map_nil]


def rawPR : Tree → W
  | .bot => pack 0 []
  | .clash x y => pack 1 [StockPackedPAShift.emit x,StockPackedPAShift.emit y]
  | .clashE d => pack 2 [linePR d]
  | .impossible x d => pack 3 [StockPackedPAShift.emit x,linePR d]
  | .notT a p => pack 4 [StockPackedPAShift.emit a,rawPR p]
  | .notF a p => pack 5 [StockPackedPAShift.emit a,rawPR p]
  | .andT a b p => pack 6 [StockPackedPAShift.emit a,StockPackedPAShift.emit b,rawPR p]
  | .andF a b p q => pack 7 [StockPackedPAShift.emit a,StockPackedPAShift.emit b,rawPR p,rawPR q]
  | .allT s a w p => pack 8 [small s,StockPackedPAShift.emit a,StockPackedPAShift.emit w,rawPR p]
  | .fresh s a i p => pack 9 [small s,StockPackedPAShift.emit a,add (.proj 3) (small i),rawPR p]
  | .betaT s a w p => pack 10 [small s,StockPackedPAShift.emit a,StockPackedPAShift.emit w,rawPR p]
  | .betaF s a w p => pack 11 [small s,StockPackedPAShift.emit a,StockPackedPAShift.emit w,rawPR p]

theorem rawExact (t : Tree) (x : Fin 4 → Nat) :
    (rawPR t).eval x = treeCode (StockPAOuterShift.tree (x 3) t) := by
  induction t <;> simp_all only [rawPR,treeCode,StockPAOuterShift.tree,StockPackedPAShift.eval,
    runPack,runSmall,runAdd,PR.eval,code,id_eq,List.map_cons,List.map_nil,lineExact]


def template (a : PAAxiom) : W := rawPR (StockPALeavesSymbolicSix.kit [] a)

def opcode (a : PAAxiom) : PR 1 :=
  .comp (template a) (fun i => if i=3 then .proj 0 else .zero)

def produce (a : PAAxiom) (C : Br) : Tree :=
  StockPALeavesSymbolicSix.kit C a

theorem opcodeExact (a : PAAxiom) (C : Br) :
    unary (opcode a) (bound C)=treeCode (produce a C) := by
  let h := (fun i : Fin 4 => if i=3 then bound C else 0)
  unfold unary opcode
  change (template a).eval (fun i => ((if i=3 then .proj 0 else .zero) : PR 1).eval (cons (bound C) Fin.elim0)) = _
  have raw : (fun i : Fin 4 => ((if i=3 then .proj 0 else .zero) : PR 1).eval (cons (bound C) Fin.elim0)) = h := by
    funext i
    by_cases same : i=3 <;> simp [h,same,PR.eval]
    rfl
  rw [raw,template,rawExact]
  have q : h 3 = bound C := by simp [h]
  rw [q,← StockPAAllShape.rigid (StockScopeFieldShift.base C) a]
  rfl

def Rep.paMaterial {X : Type} {u : X→Nat} {c : X→Br} (a : PAAxiom) (roof : Rep u c) :
    Rep u (fun x => produce a (c x)) :=
  ⟨roof.RichGentzen_bound.out.map (opcode a) (fun x => opcodeExact a (c x))⟩

theorem retained {R : Root} {p : List Nat} (s : Sealed R p) (a : PAAxiom)
    (rule : s.request.rule = .pa a) (hk : 1 < s.request.context.length) :
    StockRetainedTheory.constructRetained s =
      some ⟨s.request,StockLogicalBase.embed (produce a s.request.target)⟩ :=
  (StockRetainedAllPABits.exact s a hk rule).1

theorem exactPlan {R : Root} {k : Nat} {F : StockIndexedCutTree.Frame}
    (hk : 1<k) {u : StockLazyShellLocal.Handle R k F} (p : StockLazyShellLocal.Leaf u)
    {a : PAAxiom} (kind : p.request.rule=.pa a) :
    StockSponsor.literal (StockSponsor.material hk p) =
      fromTree (produce a p.request.target) (StockIndexedCutTree.bracket F) :=
  material_literal hk p _ (retained p.seal a kind (by change 1 < p.request.context.length; rw [p.exactHeight]; exact hk))

#print axioms opcodeExact
#print axioms retained
#print axioms exactPlan
end StockIndexedSponsorPAStaticDialect
