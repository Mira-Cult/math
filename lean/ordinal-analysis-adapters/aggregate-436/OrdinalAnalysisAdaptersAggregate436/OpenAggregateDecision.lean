import OrdinalAnalysisAdaptersAggregate436.OpenAggregateAddress
import OrdinalAnalysisAdaptersAggregate436.EvaluationFuel
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis

def word : Address → Option (List Address)
  | .expNil => some []
  | .expCons a tail => (word tail).map (a::·)
  | _ => none

theorem wordExponent (xs : List Address) : word (Address.exponent xs)=some xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [word,Address.exponent,ih]

theorem wordSound {a : Address} {xs : List Address} (h : word a=some xs) : a=Address.exponent xs := by
  induction a generalizing xs <;> simp [word] at h
  · subst xs; rfl
  · rename_i a t ia it
    cases hw : word t with
    | none=>simp [hw] at h
    | some ys=>
      simp [hw] at h
      subst xs
      rw [it hw]
      rfl

def sorted : List Address → Bool
  | []=>true
  | a::xs=>xs.all (fun b=>!(Address.before a b)) && sorted xs

theorem sortedExact (xs : List Address) :
    sorted xs=true ↔ xs.Pairwise (fun a b=>Address.before a b=false) := by
  induction xs with
  | nil=>simp [sorted]
  | cons a xs ih=>simp [sorted,ih,List.pairwise_cons,List.all_eq_true]

/-- The fuel-bounded literal admission test; the comparison itself is
the already verified numerical address comparison, independent of fuel. -/
def checkFuel (k : Nat) : Nat → Value → Address → Bool
  | 0,_,_=>false
  | n+1,v,a=>
    match v,a with
    | .add .plus .sum,.indexed i .unit=>decide (i%2=0 ∧ i/2<k)
    | .one,.unit=>true
    | .add b _,.left x=>checkFuel k n b x
    | .add _ c,.right x=>checkFuel k n c x
    | .product b c,.product x y=>checkFuel k n c x && checkFuel k n b y
    | .exp b,x=>match word x with
      | none=>false
      | some xs=>sorted xs && xs.all (checkFuel k n b)
    | .indexed f,.indexed i x=>
      if i%2=1 then
        match runFuel n (.app f (numeral (i/2))) with
        | none=>false
        | some w=>checkFuel k n w x
      else false
    | _,_=>false

theorem checkFuelSound {k n : Nat} {v : Value} {a : Address}
    (h : checkFuel k n v a=true) : OpenAdmits k v a := by
  induction n generalizing v a with
  | zero=>simp [checkFuel] at h
  | succ n ih=>
    unfold checkFuel at h
    split at h <;> try simp_all only [Bool.and_eq_true,decide_eq_true_eq]
    · rename_i i
      obtain ⟨h₀,h₁⟩:=h
      have e : 2*(i/2)=i := by omega
      rw [←e]
      exact .atom _ h₁
    · exact .one
    · exact .left (ih h)
    · exact .right (ih h)
    · exact .product (ih h.1) (ih h.2)
    · split at h
      · contradiction
      · rename_i xs hw
        simp only [Bool.and_eq_true] at h
        obtain ⟨hs,hall⟩:=h
        rw [wordSound hw]
        exact .exponent (fun x hx=>ih ((List.all_eq_true.mp hall) x hx)) ((sortedExact _).mp hs)
    · split at h
      · rename_i hi
        split at h
        · contradiction
        · rename_i w hr
          rename_i f i x opt
          have he : 2*(i/2)+1=i := by omega
          have H := OpenAdmits.indexed (runFuelSound hr) (ih h)
          simpa only [he] using H
      · contradiction
    · contradiction


theorem listBound {A : Type} (xs : List A) (P : A→Nat→Prop)
    (h : ∀ x∈xs,∃ m,∀ n≥m,P x n) : ∃ m,∀ n≥m,∀ x∈xs,P x n := by
  induction xs with
  | nil=>exact ⟨0,by simp⟩
  | cons x xs ih=>
    obtain ⟨a,ha⟩:=h x (by simp)
    obtain ⟨b,hb⟩:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    refine ⟨max a b,?_⟩
    intro n hn y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ha n (by omega)
    · exact hb n (by omega) y hy

theorem OpenAdmits.fuelComplete {k : Nat} {v : Value} {a : Address}
    (h : OpenAdmits k v a) : ∃ m,∀ n≥m,checkFuel k n v a=true := by
  induction h with
  | atom i hi => refine ⟨1,?_⟩; intro n hn; cases n with
    | zero=>omega
    | succ n=>simp [checkFuel,marker,hi]
  | one => exact ⟨1,fun n hn=>by cases n <;> simp_all [checkFuel]⟩
  | left ha ih =>
    obtain ⟨m,hm⟩:=ih
    refine ⟨m+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>
      rw [checkFuel]
      exact hm _ (by omega)
  | right ha ih =>
    obtain ⟨m,hm⟩:=ih
    refine ⟨m+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>
      rw [checkFuel]
      exact hm _ (by omega)
  | product _ _ ia ib =>
    obtain ⟨m,hm⟩:=ia
    obtain ⟨r,hr⟩:=ib
    refine ⟨max m r+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>simp [checkFuel,hm n (by omega),hr n (by omega)]
  | exponent _ hs ih =>
    obtain ⟨m,hm⟩:=listBound _ _ ih
    refine ⟨m+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>
      simp [checkFuel,wordExponent,(sortedExact _).mpr hs,List.all_eq_true]
      exact hm n (by omega)
  | indexed hr ha ih =>
    obtain ⟨m,hm⟩:=hr.fuelComplete
    obtain ⟨r,hs⟩:=ih
    refine ⟨max m r+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>
      rename_i f v j a
      have he : (2*j+1)/2=j := by omega
      simp [checkFuel,he,hm n (by omega),hs n (by omega)]

theorem checkFuelExact {k : Nat} {v : Value} {a : Address} :
    OpenAdmits k v a ↔ ∃ n,checkFuel k n v a=true := by
  constructor
  · intro h
    obtain ⟨m,hm⟩:=h.fuelComplete
    exact ⟨m,hm m (Nat.le_refl _)⟩
  · rintro ⟨n,h⟩
    exact checkFuelSound h

end NativeLongAsk.OrderSemantic.OpenAggregate
