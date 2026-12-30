import SourceProofTransport.Sponsor.StockSponsorMatrixAtoms
/-!
**Search terms** · one primitive recursive formula traversal | subformula
compiler | variance at implication | shared quantified covariance |
genuine fresh scopes under arbitrarily nested formulas

Descend structurally on the authored formula. Only the arguments of the
recursive calls change. No formula obtained from the evaluator or a
prior material tree is the subject of a new recursive call.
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

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockTheoryLeafEnvelope (nominal Binder)
open StockRetainedTheory (produce)
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
variable {path : List Nat}

open StockNatMatrixCov (NumPlan NatPair)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (Layout)
open StockNatPairHistorical (leftRoof rightRoof)

open StockNatMatrixCov (Cell selfBasis selfCell Basis)
open Relate (D)

open Matrix

namespace Matrix

open StockCanonicalSpec (identity)

def build : Fm → View × Br → Tree
  | .bot,_ => .bot
  | .eq s a b,(v,C) => eq v s a b C
  | .mem s a b,(v,C) => mem v s a b C
  | .neg f,(v,C) =>
    let l := Scope.expression v.l f
    let r := Scope.expression v.r f
    let p := build f (v.rev, (pos r::neg l::C))
    Tree.notT l (Tree.notF r p)
  | .and f g,(v,C) =>
    let l := Scope.expression v.l f
    let r := Scope.expression v.l g
    let x := Scope.expression v.r f
    let y := Scope.expression v.r g
    let F := pos l::pos r::C
    let p := build f (v, (neg x::F))
    let q := build g (v, (neg y::F))
    Tree.andT l r (Tree.andF x y p q)
  | .imp f g,(v,C) =>
    let l := Scope.expression v.l f
    let r := Scope.expression v.l g
    let x := Scope.expression v.r f
    let y := Scope.expression v.r g
    let AL := E.conj l (.neg r)
    let AR := E.conj x (.neg y)
    let F := pos x::pos (.neg y)::pos AR::neg AL::C
    let p := build f (v.rev, (neg l::F))
    let q := build g (v, (neg y::pos r::neg (.neg r)::F))
    Tree.notT AL (Tree.notF AR (Tree.andT x (.neg y)
      (Tree.andF l (.neg r) p (Tree.notF r (Tree.notT y q)))))
  | .or f g,(v,C) =>
    let l := Scope.expression v.l f
    let r := Scope.expression v.l g
    let x := Scope.expression v.r f
    let y := Scope.expression v.r g
    let AL := E.conj (.neg l) (.neg r)
    let AR := E.conj (.neg x) (.neg y)
    let F := pos (.neg x)::pos (.neg y)::pos AR::neg AL::C
    let p := build f (v, (neg x::pos l::neg (.neg l)::F))
    let q := build g (v, (neg y::pos r::neg (.neg r)::F))
    Tree.notT AL (Tree.notF AR (Tree.andT (.neg x) (.neg y)
      (Tree.andF (.neg l) (.neg r) (Tree.notF l (Tree.notT x p)) (Tree.notF r (Tree.notT y q)))))
  | .all s f,(v,C) =>
    let left := Scope.expression (v.l.bind s) f
    let right := Scope.expression (v.r.bind s) f
    let G0 := E.guard s (.slot 0)
    let a := bound C
    let w := E.p s.level a
    let g := E.guard s w
    let l := E.plug w 0 left
    let r := E.plug w 0 right
    let F := rightF g r (neg (E.arr g r)::C)
    let D := pos (E.arr g l)::F
    let E' := rightT g l D
    let H' := v.push s w E' 5
    let p := build f (H', E')
    let gg := StockCanonicalSpec.identity g (leftT g l D)
    Tree.fresh s.level (E.arr G0 right) a
      (impF g r (Tree.allT s.level (E.arr G0 left) w (impT g l gg p)))
  | .ex s f,(v,C) =>
    let left := Scope.expression (v.l.bind s) f
    let right := Scope.expression (v.r.bind s) f
    let G0 := E.guard s (.slot 0)
    let aL := E.conj G0 left
    let aR := E.conj G0 right
    let uL := E.all s.level (.neg aL)
    let uR := E.all s.level (.neg aR)
    let a := bound (neg uL::C)
    let w := E.p s.level a
    let g := E.guard s w
    let l := E.plug w 0 left
    let r := E.plug w 0 right
    let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL] ++ C
    let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR] ++ F
    let E' := neg r::D
    let H' := v.push s w E' 4
    let p := build f (H', E')
    let gg := StockCanonicalSpec.identity g (neg g::D)
    Tree.notT uL (Tree.fresh s.level (.neg aL) a (Tree.notF (.conj g l)
      (Tree.andT g l (Tree.notF uR (Tree.allT s.level (.neg aR) w (Tree.notT (.conj g r) (Tree.andF g r gg p)))))))

def rules : FmRec.Rules build where
  botCase _ := Rep.Tree_bot.finish
  eqCase h s a b := (h.first.Matrix_eq s a b h.second).finish
  memCase h s a b := (h.first.Matrix_mem s a b h.second).finish
  negCase := by
    intro X u r j f hj hf one
    have paraP : Rep u (fun x =>
      let v := (j x).1
      let C := (j x).2
      let f' := f x
      let l := Scope.expression v.l f'
      let r := Scope.expression v.r f'
      (v.rev, (pos r::neg l::C))) := by
      simp only
      assemble_words
    simp only [build]
    refine (one paraP).endWith ?_
    intro _ g' p
    have base := hj.via id g'
    have f1 := hf.via id g'
    apply Rep.Tree_notT
    all_goals assemble_words
  andCase := by
    intro X u r j f g hj hf hg one two
    have paraP : Rep u (fun x =>
      let v := (j x).1
      let C := (j x).2
      let f' := f x
      let g' := g x
      let l := Scope.expression v.l f'
      let r := Scope.expression v.l g'
      let x := Scope.expression v.r f'
      let y := Scope.expression v.r g'
      let F := pos l::pos r::C
      ((v, (neg x::F)),(v, (neg y::F)))) := by
      simp only
      assemble_words
    simp only [build]
    refine (one paraP.first).thenBoth (two paraP.second) ?_
    intro _ g' p q
    have base := hj.via id g'
    have f1 := hf.via id g'
    have g1 := hg.via id g'
    apply Rep.Tree_andT
    all_goals assemble_words
  impCase := by
    intro X u r j f g hj hf hg one two
    have paraP : Rep u (fun x =>
      let v := (j x).1
      let C := (j x).2
      let f' := f x
      let g' := g x
      let l := Scope.expression v.l f'
      let r := Scope.expression v.l g'
      let x := Scope.expression v.r f'
      let y := Scope.expression v.r g'
      let AL := E.conj l (.neg r)
      let AR := E.conj x (.neg y)
      let F := pos x::pos (.neg y)::pos AR::neg AL::C
      ((v.rev, (neg l::F)),(v, (neg y::pos r::neg (.neg r)::F)))) := by
      simp only
      assemble_words
    simp only [build]
    refine (one paraP.first).thenBoth (two paraP.second) ?_
    intro _ g' p q
    have base := hj.via id g'
    have f1 := hf.via id g'
    have g1 := hg.via id g'
    apply Rep.Tree_notT
    all_goals assemble_words
  orCase := by
    intro X u r j f g hj hf hg one two
    have paraP : Rep u (fun x =>
      let v := (j x).1
      let C := (j x).2
      let f' := f x
      let g' := g x
      let l := Scope.expression v.l f'
      let r := Scope.expression v.l g'
      let x := Scope.expression v.r f'
      let y := Scope.expression v.r g'
      let AL := E.conj (.neg l) (.neg r)
      let AR := E.conj (.neg x) (.neg y)
      let F := pos (.neg x)::pos (.neg y)::pos AR::neg AL::C
      ((v, (neg x::pos l::neg (.neg l)::F)),(v, (neg y::pos r::neg (.neg r)::F)))) := by
      simp only
      assemble_words
    simp only [build]
    refine (one paraP.first).thenBoth (two paraP.second) ?_
    intro _ g' p q
    have base := hj.via id g'
    have f1 := hf.via id g'
    have g1 := hg.via id g'
    apply Rep.Tree_notT
    all_goals assemble_words
  allCase := by
    intro X u r j s f hj hs hf one
    have paraP : Rep u (fun x =>
      let v := (j x).1
      let C := (j x).2
      let s' := s x
      let f' := f x
      let left := Scope.expression (v.l.bind s') f'
      let right := Scope.expression (v.r.bind s') f'
      let G0 := E.guard s' (.slot 0)
      let a := bound C
      let w := E.p s'.level a
      let g := E.guard s' w
      let l := E.plug w 0 left
      let r := E.plug w 0 right
      let F := rightF g r (neg (E.arr g r)::C)
      let D := pos (E.arr g l)::F
      let E' := rightT g l D
      let H' := v.push s' w E' 5
      (H', E')) := by
      simp only
      assemble_words
    simp only [build]
    refine (one paraP).endWith ?_
    intro _ g' p
    have base := hj.via id g'
    have s1 := hs.via id g'
    have f1 := hf.via id g'
    apply Rep.Tree_fresh
    all_goals assemble_words
  exCase := by
    intro X u r j s f hj hs hf one
    have paraP : Rep u (fun x =>
      let v := (j x).1
      let C := (j x).2
      let s' := s x
      let f' := f x
      let left := Scope.expression (v.l.bind s') f'
      let right := Scope.expression (v.r.bind s') f'
      let G0 := E.guard s' (.slot 0)
      let aL := E.conj G0 left
      let aR := E.conj G0 right
      let uL := E.all s'.level (.neg aL)
      let uR := E.all s'.level (.neg aR)
      let a := bound (neg uL::C)
      let w := E.p s'.level a
      let g := E.guard s' w
      let l := E.plug w 0 left
      let r := E.plug w 0 right
      let F := [pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL] ++ C
      let D := [neg (.conj g r),pos (.neg (.conj g r)),pos uR] ++ F
      let E' := neg r::D
      let H' := v.push s' w E' 4
      (H', E')) := by
      simp only [List.cons_append,List.nil_append]
      assemble_words
    simp only [build]
    refine (one paraP).endWith ?_
    intro _ g' p
    have base := hj.via id g'
    have s1 := hs.via id g'
    have f1 := hf.via id g'
    simp only [List.cons_append,List.nil_append]
    apply Rep.Tree_notT
    all_goals assemble_words

end Matrix

def Rep.Matrix_build {a : X → Fm} {j : X → View × Br} (p : Rep u a) (h : Rep u j) :
    Rep u (fun x => Matrix.build (a x) (j x)) :=
  FmRec.applyAt Matrix.rules p h

#print axioms Rep.Matrix_build
end StockSponsor.Static
