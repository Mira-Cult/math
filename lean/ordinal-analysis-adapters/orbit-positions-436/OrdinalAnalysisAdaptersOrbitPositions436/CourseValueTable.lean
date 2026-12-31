import OrdinalAnalysisAdaptersOrbitPositions436.NumericOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

def table {A:Type}(step:Nat→List A→A):Nat→List A
 | 0=>[]
 | n+1=>step n (table step n)::table step n

def tableAt {A:Type}(step:Nat→List A→A)(n:Nat):A:=step n (table step n)

def prev {A:Type}(d:A)(n:Nat)(l:List A)(i:Nat):A:=(l[n-1-i]?).getD d

theorem prevTable {A:Type}(d:A)(step:Nat→List A→A)(n i:Nat)(h:i<n):
    prev d n (table step n) i=tableAt step i:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases e:i=n
    · subst i;simp [prev,table,tableAt]
    · have hi:i<n:=by omega
      have q:n+1-1-i=(n-1-i)+1:=by omega
      simp only [prev,q,table,List.getElem?_cons_succ]
      exact ih hi

theorem tableComp {A:Type}[Primcodable A]{step:Nat→List A→A}(h:Computable₂ step):
    Computable (table step):=by
  have stepComp:Computable₂ (fun (_:Nat) (p:Nat×List A)=>step p.1 p.2::p.2):=
    (Computable.list_cons.comp (h.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  exact (Computable.nat_rec Computable.id (Computable.const ([]:List A)) stepComp).of_eq
    (fun n=>by
      induction n with
      | zero=>rfl
      | succ n ih=>
        change Nat.rec [] (fun y IH=>step y IH::IH) n=table step n at ih
        change step n (Nat.rec [] (fun y IH=>step y IH::IH) n)::Nat.rec [] (fun y IH=>step y IH::IH) n=table step (n+1)
        rw [ih]
        rfl)

theorem tableAtComp {A:Type}[Primcodable A]{step:Nat→List A→A}(h:Computable₂ step):
    Computable (tableAt step):=h.comp Computable.id (tableComp h)

theorem subComp {X:Type}[Primcodable X]{f g:X→Nat}(hf:Computable f)(hg:Computable g):
    Computable (fun x=>f x-g x):=(Primrec.nat_sub.to_comp.comp hf hg)

theorem prevComp {X A:Type}[Primcodable X][Primcodable A]{n:X→Nat}{l:X→List A}{i:X→Nat}
    (d:A)(hn:Computable n)(hl:Computable l)(hi:Computable i):
    Computable (fun x=>prev d (n x) (l x) (i x)):=
  Computable.option_getD (Computable.list_getElem?.comp hl
    (subComp (predComp.comp hn) hi)) (Computable.const d)


end NativeLongAsk.OrderSemantic.OrbitPosition
