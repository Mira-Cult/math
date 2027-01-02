import EquationalReceipts
import OrdinalAnalysisAdaptersAggregate436.EquationalDecide
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk

/-- Finite constructor-equation certificates for a bare address.
They are not executions of the order operator. -/
inductive AddressReceipt where
  | unit (p:EqReceipt)
  | base (i n:Nat) (p:EqReceipt)
  | left (a b:Ty) (p:EqReceipt) (x:AddressReceipt)
  | right (a b:Ty) (p:EqReceipt) (x:AddressReceipt)
  | pair (a b:Ty) (p:EqReceipt) (x y:AddressReceipt)
  | word (a:Ty) (p:EqReceipt) (xs:List AddressReceipt)
  | index (f:Ty) (n:Nat) (p:EqReceipt) (x:AddressReceipt)

def sortedBool (r:Nat→Nat→Nat→Bool):List Position→Bool
  | []=>true
  | x::xs=>xs.all (fun y=> !(beforeBool r x y)) && sortedBool r xs

theorem sortedExact (r:Nat→Nat→Nat→Bool)(R:Nat→Nat→Nat→Prop)(h:∀ i a b,r i a b=true↔R i a b)(xs:List Position):
    sortedBool r xs=true↔xs.Pairwise (fun x y=>¬Before R x y):=by
  induction xs with
  | nil=>simp [sortedBool]
  | cons x xs ih=>
    simp only [sortedBool,Bool.and_eq_true,List.all_eq_true,ih,List.pairwise_cons]
    constructor <;> rintro ⟨a,b⟩ <;> refine ⟨?_,b⟩
    · intro y hy lt
      have e:=a y hy
      rw [Bool.not_eq_true',(beforeExact r R h x y).mpr lt] at e
      contradiction
    · intro y hy
      have hlt:=a y hy
      cases e:beforeBool r x y
      · rfl
      · exact False.elim (hlt ((beforeExact r R h _ _).mp e))

mutual
def AddressReceipt.read (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)(e:Ty):AddressReceipt→Option Position
  | .unit eq=>if eq.accept e one then some .unit else none
  | .base i n eq=>if eq.accept e (param i) && p i n then some (.base i n) else none
  | .left a b eq x=>if eq.accept e (plus a b) then (x.read p r a).map Position.left else none
  | .right a b eq x=>if eq.accept e (plus a b) then (x.read p r b).map Position.right else none
  | .pair a b eq x y=>if eq.accept e (product a b) then do
      let u←x.read p r a
      let v←y.read p r b
      pure (.pair u v)
    else none
  | .word a eq xs=>if eq.accept e (power a) then do
      let ys←readList p r a xs
      if sortedBool r ys then pure (.word ys) else none
    else none
  | .index f n eq x=>if eq.accept e (indexedSum f) then (x.read p r (.app f (num n))).map (Position.index n) else none
termination_by c=>sizeOf c
decreasing_by all_goals simp_wf <;> omega

def readList (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)(e:Ty):List AddressReceipt→Option (List Position)
  | []=>some []
  | x::xs=>do
    let y←x.read p r e
    let ys←readList p r e xs
    pure (y::ys)
termination_by cs=>sizeOf cs
decreasing_by all_goals simp_wf <;> omega
end

section
variable (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)
variable (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)
variable (hp:∀ i n,p i n=true↔P i n)(hr:∀ i a b,r i a b=true↔R i a b)
include hp hr

theorem soundFuel (n:Nat):
    (∀ e c x,sizeOf c<n→AddressReceipt.read p r e c=some x→Valid P R e x) ∧
    (∀ e cs xs,sizeOf cs<n→readList p r e cs=some xs→∀ x∈xs,Valid P R e x):=by
  induction n with
  | zero=>exact ⟨fun _ _ _ h=>False.elim (Nat.not_lt_zero _ h),fun _ _ _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih=>
    constructor
    · intro e c x hSize h
      cases c with
      | unit eq=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          cases h;exact .unit (EqReceipt.acceptSound ok)
        · contradiction
      | base i n eq=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          have q:eq.accept e (param i)=true∧p i n=true:=by simpa only [Bool.and_eq_true] using ok
          cases h;exact .base (EqReceipt.acceptSound q.1) ((hp _ _).mp q.2)
        · contradiction
      | left a b eq y=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          cases hv:y.read p r a with
          | none=>simp [hv] at h
          | some v=>simp [hv] at h;subst x;exact .left (EqReceipt.acceptSound ok) (ih.1 a y _ (by simp at hSize;omega) hv)
        · contradiction
      | right a b eq y=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          cases hv:y.read p r b with
          | none=>simp [hv] at h
          | some v=>simp [hv] at h;subst x;exact .right (EqReceipt.acceptSound ok) (ih.1 b y _ (by simp at hSize;omega) hv)
        · contradiction
      | pair a b eq y z=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          cases hy:y.read p r a with
          | none=>simp [hy] at h
          | some u=>
            cases hz:z.read p r b with
            | none=>simp [hy,hz] at h
            | some v=>simp [hy,hz] at h;subst x
                      exact .pair (EqReceipt.acceptSound ok) (ih.1 a y _ (by simp at hSize;omega) hy) (ih.1 b z _ (by simp at hSize;omega) hz)
        · contradiction
      | word a eq xs=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          cases hx:readList p r a xs with
          | none=>simp [hx] at h
          | some ys=>
            rw [hx] at h
            change (if sortedBool r ys=true then some (.word ys) else none)=some x at h
            split at h
            · rename_i hs
              simp at h;subst x
              exact .word (EqReceipt.acceptSound ok) (ih.2 a xs _ (by simp at hSize;omega) hx) ((sortedExact r R hr _).mp hs)
            · contradiction
        · contradiction
      | index f n eq y=>
        simp only [AddressReceipt.read] at h
        split at h
        · rename_i ok
          cases hv:y.read p r (.app f (num n)) with
          | none=>simp [hv] at h
          | some v=>simp [hv] at h;subst x;exact .index (EqReceipt.acceptSound ok) (ih.1 _ y _ (by simp at hSize;omega) hv)
        · contradiction
    · intro e cs xs hSize h
      cases cs with
      | nil=>simp [readList] at h;subst xs;simp
      | cons c cs=>
        simp only [readList] at h
        cases hc:c.read p r e with
        | none=>simp [hc] at h
        | some y=>
          cases hs:readList p r e cs with
          | none=>simp [hc,hs] at h
          | some ys=>
            simp [hc,hs] at h;subst xs
            intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · exact ih.1 e c _ (by simp at hSize;omega) hc
            · exact ih.2 e cs _ (by simp at hSize;omega) hs x hx

theorem AddressReceipt.sound (e:Ty)(c:AddressReceipt){x:Position}(h:c.read p r e=some x):Valid P R e x:=
  (soundFuel p r P R hp hr (sizeOf c+1)).1 e c x (Nat.lt_succ_self _) h

theorem readListSound (e:Ty)(cs:List AddressReceipt){xs:List Position}(h:readList p r e cs=some xs):
    ∀ x∈xs,Valid P R e x:=
  (soundFuel p r P R hp hr (sizeOf cs+1)).2 e cs xs (Nat.lt_succ_self _) h
end

theorem readListComplete (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)(e:Ty)(xs:List Position)
    (h:∀ x∈xs,∃ c:AddressReceipt,c.read p r e=some x):
    ∃ cs,readList p r e cs=some xs:=by
  induction xs with
  | nil=>exact ⟨[],by rw [readList]⟩
  | cons x xs ih=>
    obtain ⟨c,hc⟩:=h x (by simp)
    obtain ⟨cs,hs⟩:=ih (fun y hy=>h y (by simp [hy]))
    exact ⟨c::cs,by simp [readList,hc,hs]⟩

theorem AddressReceipt.complete (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)
    (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)
    (hp:∀ i n,p i n=true↔P i n)(hr:∀ i a b,r i a b=true↔R i a b)
    {e:Ty}{x:Position}(h:Valid P R e x):∃ c:AddressReceipt,c.read p r e=some x:=by
  induction h with
  | unit eq=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    exact ⟨.unit q,by simp [AddressReceipt.read,hq]⟩
  | @base e i n eq hx=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    exact ⟨.base i n q,by simp [AddressReceipt.read,hq,(hp _ _).mpr hx]⟩
  | @left e a b x eq _ ih=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    obtain ⟨c,hc⟩:=ih
    exact ⟨.left a b q c,by simp [AddressReceipt.read,hq,hc]⟩
  | @right e a b x eq _ ih=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    obtain ⟨c,hc⟩:=ih
    exact ⟨.right a b q c,by simp [AddressReceipt.read,hq,hc]⟩
  | @pair e a b x y eq _ _ ih jh=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    obtain ⟨c,hc⟩:=ih
    obtain ⟨d,hd⟩:=jh
    exact ⟨.pair a b q c d,by simp [AddressReceipt.read,hq,hc,hd]⟩
  | @word e a xs eq v sorted ih=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    obtain ⟨cs,hs⟩:=readListComplete p r _ _ ih
    exact ⟨.word a q cs,by simp [AddressReceipt.read,hq,hs,(sortedExact r R hr _).mpr sorted]⟩
  | @index e f n x eq _ ih=>
    obtain ⟨q,hq⟩:=EqReceipt.acceptComplete eq
    obtain ⟨c,hc⟩:=ih
    exact ⟨.index f n q c,by simp [AddressReceipt.read,hq,hc]⟩

theorem literalReceiptExact (p:Nat→Nat→Bool)(r:Nat→Nat→Nat→Bool)
    (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)
    (hp:∀ i n,p i n=true↔P i n)(hr:∀ i a b,r i a b=true↔R i a b)
    (e:Ty)(x:Position):
    (∃ c:AddressReceipt,c.read p r e=some x)↔Valid P R e x:=
  ⟨fun ⟨c,h⟩=>AddressReceipt.sound p r P R hp hr e c h,AddressReceipt.complete p r P R hp hr⟩

#print axioms AddressReceipt.complete
#print axioms literalReceiptExact
#print axioms AddressReceipt.sound
#print axioms readListSound
end NativeLongAsk.EquationalOrders
