import Z2Reply97Ownership
import Z2Prelude93BootExact

namespace Z2Reply97Boot
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Local Z2Reply97Ownership Z2Prelude93BootExact

private theorem bootMap (xs : List (Int×Nat)) (t : Int → Nat) :
    (xs.map (fun z => (z.1,Z2Prelude94Chart.ink z.2))).foldl
      (fun u (x,a)=>patch u x a) (fun x=>Z2Prelude94Chart.ink (t x))
    = (fun x=>Z2Prelude94Chart.ink ((xs.foldl (fun u (x,a)=>patch u x a) t) x)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [show patch (fun x=>Z2Prelude94Chart.ink (t x)) b.1 (Z2Prelude94Chart.ink b.2) =
      (fun x=>Z2Prelude94Chart.ink (patch t b.1 b.2 x)) by
        funext x; by_cases h:x=b.1 <;> simp [patch,h]]
    exact ih _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bootOwned :
    Bound tagged.initial 35
      (.ordinary,C 19 7 (fun x=>Z2Prelude94Chart.ink (firstTape x))) := by
  constructor
  · change (ReplyMode.ordinary,C 19 7 ((bootWrites.map (fun z => (z.1,Z2Prelude94Chart.ink z.2))).foldl
      (fun u (x,a)=>patch u x a) (fun x=>Z2Prelude94Chart.ink ((fun (_ :Int)=>0) x)))) = _
    rw [bootMap,bootWritesEq]
  · have finite : ∀ j : Fin 35, owned (tagged.advance tagged.initial j) := by
      unfold owned
      decide
    intro i hi
    exact finite ⟨i,hi⟩

end Z2Reply97Boot
#print axioms Z2Reply97Boot.bootOwned
