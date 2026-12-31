import ArithmeticCodingMathlib.SyntaxPR

/-! Generic numerical fold of literal primitive-recursive syntax.
The output can be a second program code, a numerical formula
template, or any primitively codable datatype. -/
namespace Aperture.ComputabilityBridge
open Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Index

theorem unpackPrim : Primrec unpack := by
  let step (_ : Unit) (l : List (List Nat)) : Option (List Nat) :=
    some (if l.length=0 then [] else
      (decode (l.length-1)).1 :: l.getD (decode (l.length-1)).2 [])
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    unfold step
    apply Primrec.option_some.comp
    apply Primrec.ite
    · exact Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0)
    · exact Primrec.const []
    · exact Primrec.list_cons.comp (firstPrim.comp (Primrec.nat_sub.comp
        (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)))
        ((Primrec.list_getD []).comp Primrec.snd (secondPrim.comp (Primrec.nat_sub.comp
          (Primrec.list_length.comp Primrec.snd) (Primrec.const 1))))
  have H := Primrec.nat_strong_rec (fun (_ : Unit) (n : Nat)=>unpack n) hs (by
    intro a n
    cases n with
    | zero => simp [step,unpack]
    | succ n =>
      have h := small n
      simp [step,unpack, List.getD,h])
  exact (H.comp (Primrec.const ()) Primrec.id)

structure FoldOps (S : Type) where
  zero : S
  succ : S
  proj : Nat→S
  comp : Nat→S→List S→S
  recN : S→S→S

namespace FoldOps
variable {S : Type} [Inhabited S]

def step (o : FoldOps S) (l : List S) : S :=
  let (tag,v) := decode l.length
  if tag=0 then o.zero else if tag=1 then o.succ else
  if tag=2 then o.proj v else
  if tag=3 then
    let (m,fg) := decode v
    let (f,gs) := decode fg
    o.comp m (l.getD f default) ((unpack gs).map fun j=>l.getD j default)
  else if tag=4 then
    o.recN (l.getD (decode v).1 default) (l.getD (decode v).2 default)
  else default

def fold (o : FoldOps S) (n : Nat) : S :=
  o.step (List.ofFn fun i : Fin n=>fold o i.val)
termination_by n
decreasing_by exact i.isLt

theorem fold_eq (o : FoldOps S) (n : Nat) :
    o.fold n=o.step ((List.range n).map o.fold) := by
  rw [fold]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem foldPrim [Primcodable S] (o : FoldOps S)
    (hp : Primrec o.proj) (hc : Primrec fun a : Nat × S × List S=>o.comp a.1 a.2.1 a.2.2)
    (hr : Primrec₂ o.recN) : Primrec o.fold := by
  have f := firstPrim.comp (Primrec.list_length : Primrec (@List.length S))
  have v := secondPrim.comp (Primrec.list_length : Primrec (@List.length S))
  have m := firstPrim.comp v
  have fg := secondPrim.comp v
  have h : Primrec o.step := by
    unfold step
    apply Primrec.ite (Primrec.eq.comp f (Primrec.const 0)) (Primrec.const _)
    apply Primrec.ite (Primrec.eq.comp f (Primrec.const 1)) (Primrec.const _)
    apply Primrec.ite (Primrec.eq.comp f (Primrec.const 2)) (hp.comp v)
    apply Primrec.ite (Primrec.eq.comp f (Primrec.const 3))
    · exact hc.comp (Primrec.pair m (Primrec.pair
        ((Primrec.list_getD default).comp Primrec.id (firstPrim.comp fg))
        (Primrec.list_map (unpackPrim.comp (secondPrim.comp fg)) (Primrec.list_getD default))))
    · exact Primrec.ite (Primrec.eq.comp f (Primrec.const 4))
        (hr.comp ((Primrec.list_getD default).comp Primrec.id (firstPrim.comp v))
          ((Primrec.list_getD default).comp Primrec.id (secondPrim.comp v))) (Primrec.const _)
  exact (Primrec.nat_strong_rec (fun (_ : Unit) n=>o.fold n)
    (Primrec.to₂ (Primrec.option_some.comp (h.comp Primrec.snd))) (by
      intro _ n; rw [fold_eq])).comp (Primrec.const ()) Primrec.id
def direct (o : FoldOps S) : {n : Nat}→PR n→S
  | _, .zero => o.zero
  | _, .succ => o.succ
  | _, .proj i => o.proj i.val
  | _, .comp (m:=m) f gs => o.comp m (direct o f) (List.ofFn fun i=>direct o (gs i))
  | _, .recN b f => o.recN (direct o b) (direct o f)

theorem tri_ge (n : Nat) : n≤tri n := by induction n with | zero => rfl | succ n ih => simp only [tri]; omega
theorem pair_ge (a b : Nat) : a+b≤encode a b := by
  unfold encode
  have h:=tri_ge (a+b)
  omega
theorem pack_ge {x : Nat} {l : List Nat} (h : x∈l) : x≤pack l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    have b:=pair_ge a (pack t)
    simp only [pack,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · omega
    · have e:=ih h
      omega
theorem prev_eq (f : Nat→S) {i n : Nat} (h : i<n) :
    ((List.range n).map f).getD i default=f i := by
  simp [List.getD,h]

theorem fold_serial (o : FoldOps S) {n : Nat} (p : PR n) :
    o.fold (serial p)=o.direct p := by
  induction p with
  | zero => rw [fold_eq]; rfl
  | succ => rw [fold_eq]; rfl
  | proj i => rw [fold_eq]; simp [step,direct,serial,decoded]
  | @comp n m f gs hf hg =>
    rw [fold_eq]
    let cs := List.ofFn fun i=>serial (gs i)
    let fg := encode (serial f) (pack cs)
    let k := encode 3 (encode m fg)
    have h1 : fg≤encode m fg := by have h:=pair_ge m fg; omega
    have h2 : encode m fg<k := by have h:=pair_ge 3 (encode m fg); omega
    have hb : serial f<k := by have h:=pair_ge (serial f) (pack cs); omega
    have ha (i : Fin m) : serial (gs i)<k := by
      have h := pack_ge (show serial (gs i)∈cs from List.mem_ofFn.mpr ⟨i,rfl⟩)
      have e := pair_ge (serial f) (pack cs)
      omega
    change o.step ((List.range k).map o.fold)=_
    unfold step k fg
    simp only [List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_false,ite_true]
    change o.comp m (((List.range k).map o.fold).getD (serial f) default)
      ((unpack (pack cs)).map fun j=>((List.range k).map o.fold).getD j default)=_
    rw [prev_eq _ hb,hf,unpack_pack]
    congr 1
    simp only [cs,List.map_ofFn]
    change List.ofFn (fun i=>((List.range k).map o.fold).getD (serial (gs i)) default)=List.ofFn (fun i=>o.direct (gs i))
    apply congrArg List.ofFn
    funext i
    rw [prev_eq _ (ha i),hg i]
  | @recN n b f hb hf =>
    rw [fold_eq]
    have h := pair_ge (serial b) (serial f)
    have e := pair_ge 4 (encode (serial b) (serial f))
    have p : serial b<encode 4 (encode (serial b) (serial f)) := by omega
    have q : serial f<encode 4 (encode (serial b) (serial f)) := by omega
    simp only [step,serial,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_false,ite_true,direct]
    rw [prev_eq _ p,prev_eq _ q,hb,hf]
end FoldOps

#print axioms unpackPrim
#print axioms FoldOps.foldPrim
#print axioms FoldOps.fold_serial
end Aperture.ComputabilityBridge
