import SourceProofTransport.Sponsor.StockSponsorFormRec
import SourceProofTransport.Sponsor.StockSponsorNominals
import SourceProofTransport.Indexed.StockIndexedSourcePRLift
/-!
**Search terms** · complete source translation | staged nominal scope |
primitive recursive RichGentzen.form | symmetric existential shell |
source formula lifting | arbitrary finite sorts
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


namespace Scope

def term (l : Scope) (a : Tm) := obj (names l) a
def numeral (l : Scope) (t : NumTm) := num (names l) t
def expression (l : Scope) (a : Fm) := form (names l) a

def terms : TmRec.Rules (fun a l => term l a) where
  numCase l t := (l.numAt t).finish
  setVarCase l s i := (l.Scope_names s.sortSet i).finish

end Scope

variable {l : X → Scope} {s : X → SortTy} {t : X → Tm} {a : X → Fm}

def Rep.Scope_term (p : Rep u l) (h : Rep u t) :
    Rep u (fun x => Scope.term (l x) (t x)) := TmRec.applyAt Scope.terms h p

def Rep.Scope_numeral {n : X → NumTm} (p : Rep u l) (q : Rep u n) :
    Rep u (fun x => Scope.numeral (l x) (n x)) := p.numAt q

namespace Scope

def formulas : FmRec.Rules (fun a l => expression l a) where
  botCase _ := Rep.E_bot.finish
  eqCase l s x y := (s.E_equality (l.Scope_term x) (l.Scope_term y)).finish
  memCase l _ x y := ((l.Scope_term y).E_ap (l.Scope_term x)).finish
  negCase l _ a := (a l).endWith fun _ p => p.E_neg
  impCase l _ _ a b := (a l).thenBoth (b l) fun _ p q => p.E_arr q
  andCase l _ _ a b := (a l).thenBoth (b l) fun _ p q => p.E_conj q
  orCase l _ _ a b := (a l).thenBoth (b l) fun _ p q => p.E_disj q
  allCase l s _ a := (a (l.Scope_bind s)).endWith fun g p => by
    have v := s.via id g
    exact (v.level.E_all ((v.E_guard (Rep.K 0).E_slot).E_arr p)).change
      (by intro x; simp only [expression,id_eq,bind_eq,form])
  exCase l s _ a := (a (l.Scope_bind s)).endWith fun g p => by
    have v := s.via id g
    exact (v.level.E_ex ((v.E_guard (Rep.K 0).E_slot).E_conj p)).change
      (by intro x; simp only [expression,id_eq,bind_eq,form])

end Scope

def Rep.Scope_expression (p : Rep u l) (h : Rep u a) :
    Rep u (fun x => Scope.expression (l x) (a x)) := FmRec.applyAt Scope.formulas h p

def Rep.RichGentzen_form (p : Rep u l) (h : Rep u a) :
    Rep u (fun x => form (Scope.names (l x)) (a x)) := p.Scope_expression h

def Rep.RichGentzen_obj (p : Rep u l) (h : Rep u t) :
    Rep u (fun x => obj (Scope.names (l x)) (t x)) := p.Scope_term h

def Rep.RichGentzen_num {n : X → NumTm} (p : Rep u l) (h : Rep u n) :
    Rep u (fun x => num (Scope.names (l x)) (n x)) := p.numAt h

def Rep.under (p : Rep u l) (q : Rep u s) (h : Rep u a) :
    Rep u (fun x => form (enter (Scope.names (l x)) (s x)) (a x)) :=
  ((p.Scope_bind q).RichGentzen_form h).change (fun x => by rw [Scope.bind_eq])

open StockIndexedUnifiedPRTableAt (three runThree run3)
open StockIndexedSourcePRLift (fullLiftPR fullLiftExact)

def Calc.triple {d : X → Nat} (h : Calc u v) (q : Calc u w) (k : Calc u d) (f : PR 3) :
    Calc u (fun x => run3 f (v x) (w x) (d x)) := by
  refine ⟨three f h.pr q.pr k.pr,?_⟩
  intro x
  unfold unary
  rw [runThree]
  exact congrArg (fun z => run3 f z _ _) (h.run x) |>.trans (by rw [← q.run x,← k.run x]; rfl)

def Rep.Fm_lift (p : Rep u a) (q : Rep u s) (h : Rep u v) :
    Rep u (fun x => (a x).lift (s x) (v x)) :=
  ⟨(p.out.triple q.out h.nat fullLiftPR).change (fun _ => fullLiftExact ..)⟩

#print axioms Rep.RichGentzen_form
#print axioms Rep.Fm_lift

end StockSponsor.Static
