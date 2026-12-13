import Z2Prelude94Local

namespace Z2Prelude94Trace
open TMLib.Sparse TMLib.Stream Z2Prelude94Chart Z2Prelude94Transport Z2Prelude94Safety Z2Prelude94Local
open Z2WarmExact

def Trace (c : Config) (m : Nat) (d : Config) (w : List Nat) : Prop :=
  Leg raw93 c m d w ∧ SafeLeg c m

theorem Trace.comp {c d e : Config} {m n : Nat} {u v : List Nat}
    (x : Trace c m d u) (y : Trace d n e v) : Trace c (m+n) e (u++v) :=
  ⟨x.1.comp y.1,safeComp x.1 x.2 y.2⟩

theorem safeScanRows {q : Nat} {h : Int} {t : Int→Nat} {d : Direction} {n : Nat}
    (rows : ∀ i<n, let a:=t (atHead d h i); raw93 q a=some ⟨a,d,.work q,none⟩) :
    Trace (C q h t) n (C q (atHead d h n) t) [] := by
  refine ⟨Z2WarmExact.scan raw93 q h t d n rows,safeScan rows ?_⟩
  intro i hi ph
  have eqs : q=1 ∧ t (atHead d h i)=27 := by simpa [phase,C] using ph
  have ar := rows i hi
  change raw93 q (t (atHead d h i)) = some ⟨t (atHead d h i),d,.work q,none⟩ at ar
  rw [eqs.1,eqs.2] at ar
  have bad : raw93 1 27=some ⟨6,.right,.work 23,none⟩ := by decide
  rw [bad] at ar
  have contra : (6:Nat)=27 := congrArg Arm.write (Option.some.inj ar)
  contradiction

theorem safeOne {q q' a b : Nat} {h : Int} {t : Int→Nat}
    {dir : Direction} {mark : Option Nat}
    (read : t h=a) (arm : raw93 q a=some ⟨b,dir,.work q',mark⟩)
    (guard : q=1 → a=27 → t (h+1)=1 ∨ t (h+1)=2) :
    Trace (C q h t) 1 (C q' (dir.move h) (patch t h b)) mark.toList := by
  refine ⟨one read arm,safeSingle ?_⟩
  intro hp
  have h : q=1 ∧ a=27 := by simpa [phase,C,read] using hp
  exact guard h.1 h.2

theorem safeOneElse {q q' a b : Nat} {h : Int} {t : Int→Nat}
    {dir : Direction} {mark : Option Nat}
    (read : t h=a) (arm : raw93 q a=some ⟨b,dir,.work q',mark⟩)
    (elseDest : q'≠23) :
    Trace (C q h t) 1 (C q' (dir.move h) (patch t h b)) mark.toList := by
  apply safeOne read arm
  intro qs ink
  subst q
  have row : raw93 1 27=some ⟨6,.right,.work 23,none⟩ := by decide
  rw [ink,row] at arm
  have next := congrArg Arm.next (Option.some.inj arm)
  exact False.elim (elseDest (Destination.work.inj next).symm)

end Z2Prelude94Trace
#print axioms Z2Prelude94Trace.safeScanRows
