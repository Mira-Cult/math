import OrdinalAnalysisAdaptersAggregate436.EquationalPositions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk

mutual
def equalBool :Position→Position→Bool
  | .unit,.unit=>true
  | .base i a,.base j b=>decide (i=j) && decide (a=b)
  | .left a,.left b=>equalBool a b
  | .right a,.right b=>equalBool a b
  | .pair a b,.pair c d=>equalBool a c && equalBool b d
  | .word xs,.word ys=>wordEqualBool xs ys
  | .index n a,.index m b=>decide (n=m) && equalBool a b
  | _,_=>false
termination_by a b=>sizeOf a+sizeOf b
decreasing_by all_goals simp_wf <;> omega

def wordEqualBool :List Position→List Position→Bool
  | [],[]=>true
  | a::as,b::bs=>equalBool a b && wordEqualBool as bs
  | _,_=>false
termination_by xs ys=>sizeOf xs+sizeOf ys
decreasing_by all_goals simp_wf <;> omega
end

mutual
theorem equalExact (a b:Position):equalBool a b=true↔a=b:=by
  cases a <;> cases b <;> simp only [equalBool,Bool.and_eq_true,decide_eq_true_eq]
  all_goals try solve | simp
  case left.left a b =>simp [equalExact a b]
  case right.right a b=>simp [equalExact a b]
  case pair.pair a b c d=>simp [equalExact a c,equalExact b d]
  case word.word xs ys=>simp [wordEqualExact xs ys]
  case index.index n a m b=>simp [equalExact a b]
termination_by sizeOf a+sizeOf b
decreasing_by all_goals simp_wf <;> omega

theorem wordEqualExact (xs ys:List Position):wordEqualBool xs ys=true↔xs=ys:=by
  cases xs with
  | nil=>cases ys <;> simp [wordEqualBool]
  | cons a as=>
    cases ys with
    | nil=>simp [wordEqualBool]
    | cons b bs=>simp [wordEqualBool,equalExact a b,wordEqualExact as bs]
termination_by sizeOf xs+sizeOf ys
decreasing_by all_goals simp_wf <;> omega
end

mutual
def beforeBool (r:Nat→Nat→Nat→Bool):Position→Position→Bool
  | .base i a,.base j b=>decide (i=j) && r i a b
  | .left a,.left b=>beforeBool r a b
  | .right a,.right b=>beforeBool r a b
  | .left _,.right _=>true
  | .pair a b,.pair c d=>beforeBool r b d || (equalBool b d && beforeBool r a c)
  | .word xs,.word ys=>wordBeforeBool r xs ys
  | .index n a,.index m b=>decide (n<m) || (decide (n=m) && beforeBool r a b)
  | _,_=>false
termination_by a b=>sizeOf a+sizeOf b
decreasing_by all_goals simp_wf <;> omega

def wordBeforeBool (r:Nat→Nat→Nat→Bool):List Position→List Position→Bool
  | [],_:: _=>true
  | a::as,b::bs=>beforeBool r a b || (equalBool a b&&wordBeforeBool r as bs)
  | _,_=>false
termination_by xs ys=>sizeOf xs+sizeOf ys
decreasing_by all_goals simp_wf <;> omega
end

mutual
theorem beforeExact (r:Nat→Nat→Nat→Bool)(R:Nat→Nat→Nat→Prop)
    (h:∀i a b,r i a b=true↔R i a b)(a b:Position):
    beforeBool r a b=true↔Before R a b:=by
  cases a <;> cases b <;> simp only [beforeBool]
  all_goals try solve | exact ⟨by intro h;contradiction,by intro he;cases he⟩
  case left.right=>exact ⟨fun _=>.across,fun _=>True.intro⟩
  case base.base i a j b=>
    simp only [Bool.and_eq_true,decide_eq_true_eq,h]
    constructor
    · rintro ⟨rfl,p⟩;exact .base p
    · intro p;cases p with | base p=>exact ⟨rfl,p⟩
  case left.left a b=>
    rw [beforeExact r R h a b]
    exact ⟨Before.left,by intro p;cases p with | left p=>exact p⟩
  case right.right a b=>
    rw [beforeExact r R h a b]
    exact ⟨Before.right,by intro p;cases p with | right p=>exact p⟩
  case pair.pair a b c d=>
    simp only [Bool.or_eq_true,Bool.and_eq_true,equalExact,beforeExact r R h b d,beforeExact r R h a c]
    constructor
    · rintro (v|⟨rfl,v⟩)
      · exact .pairR v
      · exact .pairL v
    · intro v;cases v with
      | pairR v=>exact .inl v
      | pairL v=>exact .inr ⟨rfl,v⟩
  case word.word xs ys=>
    rw [wordBeforeExact r R h xs ys]
    exact ⟨Before.word,by intro p;cases p with | word p=>exact p⟩
  case index.index n a m b=>
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beforeExact r R h a b]
    constructor
    · rintro (v|⟨rfl,v⟩)
      · exact .indexN v
      · exact .indexP v
    · intro v;cases v with
      | indexN v=>exact .inl v
      | indexP v=>exact .inr ⟨rfl,v⟩
termination_by sizeOf a+sizeOf b
decreasing_by all_goals simp_wf <;> omega

theorem wordBeforeExact (r:Nat→Nat→Nat→Bool)(R:Nat→Nat→Nat→Prop)
    (h:∀i a b,r i a b=true↔R i a b)(xs ys:List Position):
    wordBeforeBool r xs ys=true↔List.Lex (Before R) xs ys:=by
  cases xs with
  | nil=>cases ys <;> simp [wordBeforeBool]
  | cons a as=>
    cases ys with
    | nil=>simp [wordBeforeBool]
    | cons b bs=>
      simp only [wordBeforeBool,Bool.or_eq_true,Bool.and_eq_true,equalExact,
        beforeExact r R h a b,wordBeforeExact r R h as bs,List.cons_lex_cons_iff]
termination_by sizeOf xs+sizeOf ys
decreasing_by all_goals simp_wf <;> omega
end

#print axioms beforeExact
#print axioms wordBeforeExact
end NativeLongAsk.EquationalOrders
