import StockModelStandardPart
import StockD4RootPlanPort
import StockD4OldRootSigned

/-! Exact check of d4 valuation against historical StockSponsor desk.
The source-scope parameter remains arbitrary M, while the selected
negative contradiction row is proved to be a standard syntax word. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4SameSeats
open Bridge Code
open StockSponsor.PRA
open StockSponsor.Static (Occurrence Rep)
open StockD4OldRootSigned (cons_lit pair_lit named_lit)
open StockD4RootRoof (rootM named)
open StockModelStandardPart (unary_lit)
open StockModelEmptyGuardRoster (one_m two_m src_m first_m binary_m)
open StockModelRootCutBoundary (cfg)
open StockSponsorOriginalImageBase (rootAddress)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
variable {M : Type} [Ops M] [Model M]

private theorem node0_lit (tag : Nat) :
    (node0M tag : M) = lit (StockIndexedUnifiedPRScaffold.nodeCode tag []) := by
  unfold node0M
  exact cons_lit tag 0

private theorem node1_lit (tag a : Nat) :
    node1M tag (lit a : M) = lit (StockIndexedUnifiedPRScaffold.nodeCode tag [a]) := by
  unfold node1M
  rw [show (Z : M) = lit 0 from rfl,cons_lit,cons_lit]
  rfl

private theorem node2_lit (tag a b : Nat) :
    node2M tag (lit a : M) (lit b) = lit (StockIndexedUnifiedPRScaffold.nodeCode tag [a,b]) := by
  unfold node2M
  rw [show (Z : M) = lit 0 from rfl,cons_lit,cons_lit,cons_lit]
  rfl

private theorem node3_lit (tag a b c : Nat) :
    node3M tag (lit a : M) (lit b) (lit c) = lit (StockIndexedUnifiedPRScaffold.nodeCode tag [a,b,c]) := by
  unfold node3M
  rw [show (Z : M) = lit 0 from rfl,cons_lit,cons_lit,cons_lit,cons_lit]
  rfl

private theorem store_cons_lit (u : StockSponsor.V) (vs : List StockSponsor.V) :
    consN (lit (StockSponsor.Number.value u) : M) (lit (StockSponsor.Number.store vs)) =
      lit (StockSponsor.Number.store (u::vs)) := cons_lit _ _

private theorem fn_lit (p : StockSponsor.Plan) (vs : List StockSponsor.V) :
    valFnM (lit (StockSponsor.Number.plan p) : M) (lit (StockSponsor.Number.store vs)) =
      lit (StockSponsor.Number.value (.fn p vs)) := node2_lit 2 _ _

private theorem both_lit (b : Bool) (p q : StockSponsor.Plan) :
    planBothM (lit b.toNat : M) (lit (StockSponsor.Number.plan p)) (lit (StockSponsor.Number.plan q)) =
      lit (StockSponsor.Number.plan (.both b p q)) := node3_lit 8 _ _ _

private theorem split_lit (p : StockSponsor.Plan) :
    planSplitM (lit (StockSponsor.Number.plan p) : M) =
      lit (StockSponsor.Number.plan (.split p)) := node1_lit 12 _

private theorem use_lit (f x : StockSponsor.Arg) :
    planUseM (lit (StockSponsor.Number.arg f) : M) (lit (StockSponsor.Number.arg x)) =
      lit (StockSponsor.Number.plan (.use f x)) := node2_lit 9 _ _

private theorem slot_lit (i : Nat) :
    argSlotM (lit i : M) = lit (StockSponsor.Number.arg (.slot i)) := node1_lit 0 i

private theorem stop_lit : (stopVM : M) = lit (StockSponsor.Number.value StockSponsor.stop) := by
  have pp : (planStopM : M) = lit (StockSponsor.Number.plan .stop) := node0_lit 6
  have gv : (consN valUnitM Z : M) = lit (StockSponsor.Number.store [.unit]) := cons_lit 0 0
  rw [stopVM,pp,gv]
  exact fn_lit .stop [.unit]

private theorem conj_lit (flag : Bool) (v u : StockSponsor.V) :
    sinkConjVM (lit flag.toNat : M) (lit (StockSponsor.Number.value v)) (lit (StockSponsor.Number.value u)) =
      lit (StockSponsor.Number.value (.fn (.split (.both flag (.use (.slot 0) (.slot 2)) (.use (.slot 1) (.slot 3)))) [v,u])) := by
  unfold sinkConjVM inspectPairM
  rw [show (O : M) = lit 1 from rfl,show (Z : M) = lit 0 from rfl,
    slot_lit,slot_lit,slot_lit,slot_lit,use_lit,use_lit,both_lit,split_lit]
  have v0 : (lit 0 : M) = lit (StockSponsor.Number.store []) := rfl
  rw [v0,store_cons_lit,store_cons_lit]
  exact fn_lit _ _

def tag : RichGentzen.E → Nat
  | .p .. => 0 | .slot .. => 1 | .zero => 2 | .succ .. => 3 | .add .. => 4 | .mul .. => 5
  | .abs .. => 6 | .bot => 7 | .eq .. => 8 | .ap .. => 9 | .neg .. => 10
  | .conj .. => 11 | .all .. => 12

theorem tag_exact (a : RichGentzen.E) : fieldM (named a : M) 0 = lit (tag a) := by
  cases a <;> simp only [named,tag,ePM,eZeroM,eSuccM,eAddM,eMulM,eAbsM,eBotM,eEqM,eApM,eNegM,
    eConjM,eAllM,fieldM_node0_0,fieldM_node1_0,fieldM_node2_0]

theorem rawbad_lit (e : RichGentzen.E) :
    rawBadM (named e : M) = lit (StockArithmeticTerminal.bad e).toNat := by
  unfold rawBadM
  rw [named_lit,unary_lit]
  exact congrArg (fun n => (lit n : M)) (StockIndexedUnifiedPRRawBad.badFromWord e)

theorem sink_other_exact (a : RichGentzen.E) (h : tag a ≠ 11) (q : StockSponsor.sink a = StockSponsor.stop) :
    sinkM (named a : M) = lit (StockSponsor.Number.value (StockSponsor.sink a)) := by
  have hn : fieldM (named a : M) 0 ≠ lit 11 := by
    rw [tag_exact]
    exact lit_ne h
  rw [sinkM_other hn,q]
  exact stop_lit

theorem sink_lit (a : RichGentzen.E) :
    sinkM (named a : M) = lit (StockSponsor.Number.value (StockSponsor.sink a)) := by
  induction a with
  | conj x y ih1 ih2 =>
    rw [named,sinkM_conj,rawbad_lit,ih1,ih2]
    exact conj_lit (StockArithmeticTerminal.bad y) (StockSponsor.sink x) (StockSponsor.sink y)
  | _ => exact sink_other_exact _ (by simp [tag]) rfl

theorem sign_standard (a : RichGentzen.E) :
    (sNegM (named a) : M) = lit (signWord (.neg a)) := by
  rw [named_lit]
  exact node1_lit 18 _

theorem desk_lit (a : RichGentzen.E) :
    deskM (lit (signWord (.neg a)) : M) = lit (StockSponsor.Number.value (StockSponsor.desk (.neg a))) := by
  rw [← sign_standard,deskM_neg]
  exact sink_lit a

def oldDesk : PR 1 := ((StockSponsor.Static.Rep.item (A:=RichGentzen.Signed) Occurrence.key).deskAt).pr
def unitDesk : PR 1 := ((StockSponsor.Static.Rep.item (A:=RichGentzen.Signed) (fun _ : Unit => 0)).deskAt).pr
def oldDeskBody (x yes sink : PR 1) : PR 1 :=
  two StockSponsor.Number.fillPR
    (eqIf (field x 0) (constant 17) yes (one sink (field x 1))) (constant 0)

theorem old_desk_bytes : oldDesk =
    oldDeskBody (left (.proj 0))
      (constant (StockSponsor.Static.code (.one .stop .unit : StockSponsor.Arg)))
      StockSponsor.Static.Sink.fields.out.pr := by
  simp only [oldDesk,oldDeskBody,StockSponsor.Static.Rep.deskAt,StockSponsor.Static.Rep.seat,
    StockSponsor.Static.Rep.ifNat,StockSponsor.Static.Rep.pick,StockSponsor.Static.Rep.extract,
    StockSponsor.Static.Rep.sink,StockSponsor.Static.Rep.via,StockSponsor.Static.Rep.item,
    StockSponsor.Static.Rep.K,StockSponsor.Static.Rep.fixed,StockSponsor.Static.Calc.combine,
    StockSponsor.Static.Rep.change,StockSponsor.Static.Calc.pick,StockSponsor.Static.Calc.before,
    StockSponsor.Static.Calc.change,StockSponsor.Static.Calc.atField,StockSponsor.Static.Calc.fst,
    StockSponsor.Static.K,StockSponsor.Static.input,StockSponsor.Static.fromCalc]

theorem old_unit_bytes : unitDesk = oldDesk := rfl

theorem field_model (x : PR 1) (i : Nat) (w : M) :
    at1 (field x i) w = fieldM (at1 x w) i := by unfold at1; rw [fieldE]

theorem closed_source (s : M) (x y : M) : at1 oldDesk (pairN s x) = at1 oldDesk (pairN s y) := by
  rw [old_desk_bytes]
  let xv := push (pairN s x) Fin.elim0
  let yv := push (pairN s y) Fin.elim0
  have x0 : xv 0 = pairN s x := rfl
  have y0 : yv 0 = pairN s y := rfl
  have a : eval (left (.proj 0)) xv = s := by rw [left,oneE,Equations.proj,x0,fE,fstPair]
  have b : eval (left (.proj 0)) yv = s := by rw [left,oneE,Equations.proj,y0,fE,fstPair]
  change eval (oldDeskBody (left (.proj 0)) _ _) xv = eval (oldDeskBody (left (.proj 0)) _ _) yv
  unfold oldDeskBody
  simp only [twoE]
  have xa : eval (field (left (.proj 0)) 0) xv = fieldM s 0 := by rw [fieldE,a]
  have ya : eval (field (left (.proj 0)) 0) yv = fieldM s 0 := by rw [fieldE,b]
  have xf : eval (field (left (.proj 0)) 1) xv = fieldM s 1 := by rw [fieldE,a]
  have yf : eval (field (left (.proj 0)) 1) yv = fieldM s 1 := by rw [fieldE,b]
  by_cases h : fieldM s 0 = (lit 17 : M)
  · rw [eqIfSame _ _ _ _ xv (by rw [xa,constE,h]),eqIfSame _ _ _ _ yv (by rw [ya,constE,h])]
    simp only [constE]
  · rw [eqIfDiff _ _ _ _ xv (by rw [xa,constE]; exact h),eqIfDiff _ _ _ _ yv (by rw [ya,constE]; exact h)]
    simp only [oneE,xf,yf,constE]

theorem old_matches (a : RichGentzen.E) (x : M) :
    at1 oldDesk (pairN (lit (signWord (.neg a))) x) = deskM (lit (signWord (.neg a)) : M) := by
  let s := RichGentzen.Signed.neg a
  rw [closed_source _ x Z,show (Z : M) = lit 0 from rfl,pair_lit,← old_unit_bytes,unary_lit]
  have q : Aperture.Code.unary unitDesk (Aperture.Batch.encode (signWord s) 0) =
      StockSponsor.Number.value (StockSponsor.desk s) :=
    ((StockSponsor.Static.Rep.item (A:=RichGentzen.Signed) (fun _ : Unit => 0)).deskAt).run (s,())
  rw [q,desk_lit]

theorem old_map (w : M) :
    at1 StockModelRootSponsorImage.storeAt w =
      at2 (mapVec (StockSponsor.Static.binary oldDesk)) (at1 Occurrence.target.out.pr w) w := by
  change at1 (two (mapVec (StockSponsor.Static.binary oldDesk)) Occurrence.target.out.pr (.proj 0)) w = _
  rw [two_m,src_m]

theorem same_seats (p : M) (h : at1 StockSponsorOriginalRawProof.provesPR p = O) :
    StockModelRootSponsorImage.seedStore (cfg p) = seatsM (rootM : M) := by
  let s := RichGentzen.Signed.neg StockLegacyRootCursor.equation
  have w := StockD4OldRootSigned.roof p h
  unfold StockModelRootSponsorImage.seedStore
  rw [old_map,w,rootM,StockModelPackedMap.cons,StockModelPackedMap.nil,binary_m]
  unfold seatsM
  rw [mapM_cons,mapM_Z,sign_standard,old_matches]
  rfl

theorem actual_init_price (a : PR 1) (p : M) (ok : at1 StockSponsorOriginalRawProof.provesPR p = O) :
    at2 StockSponsor.Number.fillPR
      (at1 StockD4CodeHeader.planPR (G (at1 (StockD4RootPlanPort.init a) p)))
      (seatsM (F (at1 (StockD4RootPlanPort.init a) p))) = at1 StockSponsor.Number.closedPR p :=
  StockD4RootPlanPort.price a p ok (same_seats p ok).symm

#print axioms sink_lit
#print axioms old_matches
#print axioms same_seats
#print axioms actual_init_price
end Aperture.PRA.StockD4SameSeats
