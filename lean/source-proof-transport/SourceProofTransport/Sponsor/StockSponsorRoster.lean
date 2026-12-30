import SourceProofTransport.Sponsor.StockSponsorTranslate
import SourceProofTransport.Indexed.StockIndexedSourcePRInferRoot
/-!
**Search terms** · source sequent word | sorted guard rows |
exact nominal bracket | unconditional whole inference |
PR assembly of frontiers | successive guard indices

The input to the checker is the unmodified pair of context and
original proof words. Its Optional result uses zero for failure
and the packed two lists themselves for success.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)
open Aperture.Tier.RigidLazyCompiler
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun srcTag tagRun)
open Z3Source (Ctx)
open StockTheoryLeafEnvelope (Binder nominal)
open StockNominalShells (guardsAt bracket)

open StockTheoryLeafEnvelope (Root)
open Z3Source (infer)
open StockIndexedSourcePRInferRoot (wholeInfer inferExact)
open StockIndexedSourcePRContext (pushPR pushExact)

def down : PR 1 := .recN .zero (inc (pair (.proj 1) (.proj 0)))

theorem down_ok (i : Nat) : unary down i = code (List.range i).reverse := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,code_cons]
    change (inc (pair (.proj 1) (.proj 0)) : PR 2).eval
      (Aperture.Bridge.cons (unary down i) (Aperture.Bridge.cons i Fin.elim0)) = _
    rw [Aperture.Code.runInc,Aperture.Code.runPair,h]; rfl

def Rep.List_range (p : Rep u v) : Rep u (fun x => List.range (v x)) := by
  let q : Rep u (fun x => (List.range (v x)).reverse) := ⟨p.nat.map down (fun _ => down_ok _)⟩
  exact q.List_reverse.change (fun _ => List.reverse_reverse _)

def Rep.List_replicate [Pack A] {a : X → A} (p : Rep u v) (h : Rep u a) :
    Rep u (fun x => List.replicate (v x) (a x)) :=
  (Rep.tabulate (fun x _ => a x) p.List_range (h.param Nat)).change
    (by intro x; rw [List.map_const',List.length_range])

def Rep.List_getD [Pack A] {f : X → List A} {a : X → A} (p : Rep u f) (i : Rep u v) (h : Rep u a) :
    Rep u (fun x => (f x).getD (v x) (a x)) :=
  ((p.get? i).getD h).change (fun _ => List.getD_eq_getElem?_getD.symm)

def Rep.SortTy_ofLevel (p : Rep u v) : Rep u (fun x => SortTy.ofLevel (v x)) :=
  ⟨p.nat.change (fun _ => (SortTy.level_ofLevel _).symm)⟩

variable {c : X → Ctx} {a : X → Fm} {q : X → Seq} {s : X → SortTy}
  {l : X → Scope} {p : X → Pf}

theorem ns_eq (l : List Nat) : code l = vec l := by
  rw [list_code,show (code : Nat → Nat) = id from rfl,List.map_id]

def Rep.Ctx_depth (z : Rep u c) (p : Rep u s) :
    Rep u (fun x => Ctx.depth (c x) (s x)) :=
  z.List_getD p.level (Rep.K 0)

def Rep.Ctx_empty (z : Rep u v) : Rep u (fun x => Ctx.empty (v x)) :=
  z.List_replicate (Rep.K 0)

def Rep.Ctx_push (z : Rep u c) (p : Rep u s) : Rep u (fun x => Ctx.push (c x) (s x)) := by
  refine ⟨(z.out.zip p.out).map pushPR ?_⟩
  intro x
  rw [ns_eq,ns_eq,pushExact]
  rfl

theorem seq_code (q : Seq) : code q = vec [code q.ant,code q.suc] := by
  change SourceCodes.seq q = _
  simp only [SourceCodes.seq,packVec,list_code]
  rfl

def Rep.Seq_mk {l r : X → List Fm} (z : Rep u l) (p : Rep u r) :
    Rep u (fun x => Z3Source.Seq.mk (l x) (r x)) :=
  ⟨((z.out.cons (p.out.cons (l:=fun _ => []) (Static.K 0))).change fun x => (seq_code ⟨l x,r x⟩).symm)⟩

def Rep.Seq_ant (z : Rep u q) : Rep u (fun x => (q x).ant) :=
  Rep.extract z.out 0 _ (by intro x; rw [seq_code]; simp [inspectVec])

def Rep.Seq_suc (z : Rep u q) : Rep u (fun x => (q x).suc) :=
  Rep.extract z.out 1 _ (by intro x; rw [seq_code]; simp [inspectVec])

def rootWord (z : Rep u c) (h : Rep u p) :
    Calc u (fun x => SourceCodes.root ⟨c x,p x⟩) :=
  (z.out.cons (h.out.cons (Static.K 0))).change (by
    intro x; rw [SourceCodes.root,packVec,packVec,ns_eq]; rfl)

def Rep.checked (z : Rep u c) (h : Rep u p) (ok : ∀ x, infer (c x) (p x) = Option.some (q x)) :
    Rep u q := by
  refine ⟨(rootWord z h).map wholeInfer ?_⟩
  intro x
  rw [inferExact]
  simp only [ok]
  rfl

def Rep.Z3Source_infer (z : Rep u c) (h : Rep u p) :
    Rep u (fun x => infer (c x) (p x)) := by
  let e := (rootWord z h).pr
  let y := one wholeInfer e
  refine ⟨⟨chooseZero y (constant 0) (inc y),?_⟩⟩
  intro x
  have ee := (rootWord z h).run x
  simp only [y,e,clock_code,one_run,ee,inferExact]
  cases infer (c x) (p x) with
  | none => rfl
  | some b =>
    change (if code b = 0 then 0 else code b + 1) = code b + 1
    rw [seq_code,ite_eq_right (by exact Nat.succ_ne_zero _)]

namespace Scope
def keys (c : Ctx) : List (SortTy × Nat) :=
  (List.range c.length).flatMap fun i =>
    let s := SortTy.ofLevel i
    (List.range (c.depth s)).map fun j => (s,j)

def header (l : Scope) (c : Ctx) := guardsAt (names l) c
def roof (l : Scope) (c : Ctx) (q : Seq) := bracket (names l) c q

theorem header_eq (l : Scope) (c : Ctx) :
    header l c = (keys c).map fun p => pos (.guard p.1 (names l p.1 p.2)) := by
  simp only [header,guardsAt,keys,List.map_flatMap,List.map_map,Function.comp_def]
end Scope

def Rep.Scope_keys (z : Rep u c) : Rep u (fun x => Scope.keys (c x)) := by
  apply Rep.flatMap _ z.length.List_range
  let s := (Rep.item (A:=Nat) u).SortTy_ofLevel
  have d := (z.param Nat).Ctx_depth s
  exact Rep.tabulate _ d.List_range ((s.param Nat).pair (Rep.item (A:=Nat) (fun z : Nat × X => encode (code z.1) (u z.2))))

def Rep.Scope_header (p : Rep u l) (z : Rep u c) :
    Rep u (fun x => Scope.header (l x) (c x)) := by
  let h := Rep.item (A:=SortTy × Nat) u
  exact (Rep.tabulate (fun x d => pos (.guard d.1 (Scope.names (l x) d.1 d.2)))
    z.Scope_keys (h.first.E_guard ((p.param _).Scope_names h.first h.second)).Signed_pos).change
      (fun _ => (Scope.header_eq ..).symm)

def Rep.Scope_roof (p : Rep u l) (z : Rep u c) (h : Rep u q) :
    Rep u (fun x => Scope.roof (l x) (c x) (q x)) := by
  let t := (p.param Fm).Scope_expression (Rep.item (A:=Fm) u)
  let left := Rep.tabulate (fun x b => pos (Scope.expression (l x) b)) h.Seq_ant t.Signed_pos
  let right := Rep.tabulate (fun x b => neg (Scope.expression (l x) b)) h.Seq_suc t.Signed_neg
  exact ((p.Scope_header z).append left).append right

#print axioms Rep.Z3Source_infer
#print axioms Rep.Scope_roof

end StockSponsor.Static
