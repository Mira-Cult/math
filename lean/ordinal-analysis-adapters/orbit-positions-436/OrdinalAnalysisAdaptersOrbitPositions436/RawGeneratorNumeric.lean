import OrdinalAnalysisAdaptersOrbitPositions436.RawCompareNumeric
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

def paramTable {X A:Type}(f:X→Nat→List A→A)(x:X)(n:Nat):List A:=table (f x) n
def paramTableAt {X A:Type}(f:X→Nat→List A→A)(x:X)(n:Nat):A:=f x n (paramTable f x n)

theorem paramTableComp {A X:Type}[Primcodable A][Primcodable X]
    {f:X→Nat→List A→A}(h:Computable (fun p:X×Nat×List A=>f p.1 p.2.1 p.2.2)):
    Computable₂ (paramTable f):=by
  have H:Computable₂ (fun (p:X×Nat)(q:Nat×List A)=>f p.1 q.1 q.2::q.2):=
    (Computable.list_cons.comp (h.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  exact (Computable.nat_rec Computable.snd (Computable.const ([]:List A)) H).to₂.of_eq
    (fun p=>by
      rcases p with ⟨x,n⟩
      induction n with
      | zero=>rfl
      | succ n ih=>
        change Nat.rec [] (fun y IH=>f x y IH::IH) n=table (f x) n at ih
        change f x n (Nat.rec [] (fun y IH=>f x y IH::IH) n)::Nat.rec [] (fun y IH=>f x y IH::IH) n=table (f x) (n+1)
        rw [ih]
        rfl)

theorem paramAtComp {A X:Type}[Primcodable A][Primcodable X]
    {f:X→Nat→List A→A}(h:Computable (fun p:X×Nat×List A=>f p.1 p.2.1 p.2.2)):
    Computable₂ (paramTableAt f):=
  (h.comp (Computable.fst.pair (Computable.snd.pair (paramTableComp h)))).to₂

def generatorStep (f:Nat→Nat→Bool)(i n:Nat)(l:List (List Nat)):List Nat:=
  if n=0 then [] else
    (if f (rawTag n) i then [] else rawLeft n::prev [] n l (rawLeft n))++prev [] n l (rawRight n)

def generatorsNum (f:Nat→Nat→Bool)(i n:Nat):List Nat:=paramTableAt (generatorStep f) i n

theorem generatorStepComp {f:Nat→Nat→Bool}(hf:Computable₂ f):
    Computable (fun p:Nat×Nat×List (List Nat)=>generatorStep f p.1 p.2.1 p.2.2):=by
  let N:Nat×Nat×List (List Nat)→Nat:=fun p=>p.2.1
  let L:Nat×Nat×List (List Nat)→List (List Nat):=fun p=>p.2.2
  have hn:Computable N:=Computable.fst.comp Computable.snd
  have hl:Computable L:=Computable.snd.comp Computable.snd
  have ha:=rawLeftComp.comp hn
  have hb:=rawRightComp.comp hn
  exact (ifComp (boolEqComp hn (Computable.const 0)) (Computable.const [])
    (Computable.list_append.comp
      (ifComp (hf.comp (rawTagComp.comp hn) Computable.fst) (Computable.const [])
        (Computable.list_cons.comp ha (prevComp [] hn hl ha)))
      (prevComp [] hn hl hb))).of_eq
    (fun p=>by by_cases h:N p=0 <;>simp [generatorStep,N,L,h])

theorem generatorsNumComp {f:Nat→Nat→Bool}(hf:Computable₂ f):Computable₂ (generatorsNum f):=
  paramAtComp (generatorStepComp hf)

theorem generatorsNumExact (I:Index)(i:Nat)(t:RawTerm):
    generatorsNum I.before i (code t)=(generators I i t).map ParameterFreeReaders.Buchholz.code:=by
  induction t with
  | zero=>rfl
  | cons j a b ia ib=>
    unfold generatorsNum paramTableAt generatorStep paramTable
    simp only [show code (.cons j a b)≠0 from by simp [ParameterFreeReaders.Buchholz.code],
      ite_false,rawTagCode,rawLeftCode,rawRightCode]
    rw [prevTable _ _ _ _ (code_arg_lt ..),prevTable _ _ _ _ (code_tail_lt ..)]
    change (if I.before j i then [] else code a::generatorsNum I.before i (code a))++
      generatorsNum I.before i (code b)=_
    rw [ia,ib]
    simp [generators]
    split <;>simp

def scanAll (f:Nat→Nat→Bool)(a:Nat)(l:List Nat):Nat→Bool
 | 0=>true
 | n+1=>scanAll f a l n&&f (l[n]?.getD 0) a

theorem scanAllComp {f:Nat→Nat→Bool}(hf:Computable₂ f):
    Computable₂ (fun a (l:List Nat)=>scanAll f a l l.length):=by
  have hg:Computable₂ (fun p:Nat×List Nat => fun q:Nat×Bool=>q.2&&f (p.2[q.1]?.getD 0) p.1):=
    (boolAndComp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.option_getD (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)) (Computable.const 0)) (Computable.fst.comp Computable.fst))).to₂
  exact (Computable.nat_rec (Computable.list_length.comp Computable.snd) (Computable.const true) hg).to₂.of_eq
    (fun p=>by
      rcases p with ⟨a,l⟩
      change Nat.rec true (fun y IH=>IH&&f (l[y]?.getD 0) a) l.length=scanAll f a l l.length
      generalize l.length=n
      induction n with
      | zero=>rfl
      | succ n ih=>
        change Nat.rec true (fun y IH=>IH&&f (l[y]?.getD 0) a) n=scanAll f a l n at ih
        change (Nat.rec true (fun y IH=>IH&&f (l[y]?.getD 0) a) n&&f (l[n]?.getD 0) a)=scanAll f a l (n+1)
        rw [ih]
        rfl)

theorem scanAllExact (f:Nat→Nat→Bool)(a:Nat)(l:List Nat)(n:Nat):
    scanAll f a l n=true↔∀ i,i<n→f (l[i]?.getD 0) a=true:=by
  induction n with
  | zero=>simp [scanAll]
  | succ n ih=>
    simp only [scanAll,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,k⟩ i hi
      by_cases e:i=n
      · subst i;exact k
      · exact h i (by omega)
    · intro h;exact ⟨fun i hi=>h i (by omega),h n (by omega)⟩

theorem scanAllList (f:Nat→Nat→Bool)(a:Nat)(l:List Nat):
    scanAll f a l l.length=l.all (fun g=>f g a):=by
  apply Bool.eq_iff_iff.mpr
  rw [scanAllExact,List.all_eq_true,List.forall_mem_iff_forall_getElem]
  constructor
  · intro h i hi;simpa [List.getElem?_eq_getElem hi] using h i hi
  · intro h i hi;simpa [List.getElem?_eq_getElem hi] using h i hi


end NativeLongAsk.OrderSemantic.OrbitPosition
