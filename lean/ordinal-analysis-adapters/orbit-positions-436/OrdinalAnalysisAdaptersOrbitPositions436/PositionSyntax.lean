import OrdinalAnalysisAdaptersAggregate436.AddressValidityPR

/-! Uniform first-order positions for the ordinal algebra. The primitive-
recursive comparison reuses the canonical structural address comparator;
it never executes a higher-type expression or a proof predicate. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open NativeLongAsk.OrderSemantic Aperture.Bridge Aperture.Code

inductive Key where
 | atom (tag:Nat)
 | pair (tag:Nat)(left right:Key)
 deriving DecidableEq,Repr

def Key.tag : Key→Nat
 | .atom n | .pair n _ _=>n

inductive Key.LT : Key→Key→Prop where
 | tag {a b:Key}:a.tag<b.tag→LT a b
 | shorter {n a b}:LT (.atom n) (.pair n a b)
 | first {n a b c d}:LT a c→LT (.pair n a b) (.pair n c d)
 | second {n a b c}:LT b c→LT (.pair n a b) (.pair n a c)

theorem Key.LT.tagLE {a b:Key}(h:LT a b):a.tag≤b.tag:=by
  cases h with
  | tag h=>exact Nat.le_of_lt h
  | _=>exact Nat.le_refl _

theorem Key.irrefl (a:Key):¬LT a a:=by
  induction a with
  | atom n=>intro h;cases h with | tag h=>exact (Nat.lt_irrefl _ h)
  | pair n a b ih jh=>
    intro h;cases h with
    | tag h=>exact Nat.lt_irrefl _ h
    | first h=>exact ih h
    | second h=>exact jh h

theorem Key.LT.trans {a b c:Key}(h:LT a b)(e:LT b c):LT a c:=by
  induction h generalizing c with
  | tag h=>exact .tag (Nat.lt_of_lt_of_le h e.tagLE)
  | shorter=>
    cases e with
    | tag e=>exact .tag e
    | first | second=>exact .shorter
  | first h ih=>
    cases e with
    | tag e=>exact .tag e
    | first e=>exact .first (ih e)
    | second=>exact .first h
  | second h ih=>
    cases e with
    | tag e=>exact .tag e
    | first e=>exact .first e
    | second e=>exact .second (ih e)

theorem Key.trichotomy (a b:Key):LT a b∨a=b∨LT b a:=by
  induction a generalizing b with
  | atom n=>
    cases b with
    | atom m=>
      rcases Nat.lt_trichotomy n m with h|rfl|h
      · exact .inl (.tag h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.tag h))
    | pair m x y=>
      rcases Nat.lt_trichotomy n m with h|rfl|h
      · exact .inl (.tag h)
      · exact .inl .shorter
      · exact .inr (.inr (.tag h))
  | pair n x y ix iy=>
    cases b with
    | atom m=>
      rcases Nat.lt_trichotomy n m with h|rfl|h
      · exact .inl (.tag h)
      · exact .inr (.inr .shorter)
      · exact .inr (.inr (.tag h))
    | pair m z w=>
      rcases Nat.lt_trichotomy n m with h|rfl|h
      · exact .inl (.tag h)
      · rcases ix z with h|rfl|h
        · exact .inl (.first h)
        · rcases iy w with h|rfl|h
          · exact .inl (.second h)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.second h))
        · exact .inr (.inr (.first h))
      · exact .inr (.inr (.tag h))

def Key.address : Key→Address
 | .atom n=>.indexed n .expNil
 | .pair n a b=>.indexed n (.expCons a.address (.expCons b.address .expNil))

def Key.parse : Address→Option Key
 | .indexed n .expNil=>some (.atom n)
 | .indexed n (.expCons a (.expCons b .expNil))=>
   match parse a,parse b with
   | some x,some y=>some (.pair n x y)
   | _,_=>none
 | _=>none

theorem Key.parseAddress (a:Key):parse a.address=some a:=by
  induction a with
  | atom n=>rfl
  | pair n a b ih jh=>simp [address,parse,ih,jh]

theorem Key.addressInj {a b:Key}(h:a.address=b.address):a=b:=by
  have e:=congrArg parse h
  simpa [parseAddress] using e

theorem Key.beforeIff (a b:Key):Address.before a.address b.address=true↔LT a b:=by
  induction a generalizing b with
  | atom n=>
    cases b with
    | atom m=>
      simp [address,Address.before,tag]
      exact ⟨fun h=>.tag h,fun h=>by cases h with | tag h=>exact h⟩
    | pair m x y=>
      simp [address,Address.before,tag]
      constructor
      · intro h;rcases h with h|rfl
        · exact .tag h
        · exact .shorter
      · intro h;cases h with
        | tag h=>exact .inl h
        | shorter=>exact .inr rfl
  | pair n x y ix iy=>
    cases b with
    | atom m=>
      simp [address,Address.before,tag]
      exact ⟨fun h=>.tag h,fun h=>by cases h with | tag h=>exact h⟩
    | pair m z w=>
      simp [address,Address.before,tag,Bool.or_eq_true,Bool.and_eq_true,ix,iy]
      constructor
      · intro h;rcases h with h|⟨rfl,h⟩
        · exact .tag h
        · rcases h with h|⟨h,h'⟩
          · exact .first h
          · have eq:=addressInj h;subst z
            exact .second h'
      · intro h;cases h with
        | tag h=>exact .inl h
        | first h=>exact .inr ⟨rfl,.inl h⟩
        | second h=>exact .inr ⟨rfl,.inr ⟨rfl,h⟩⟩

def Key.code (a:Key):Nat:=a.address.code

def Key.decode (n:Nat):Option Key:=(Address.decode n).bind parse

theorem Key.decodeCode (a:Key):decode a.code=some a:=by
  simp [decode,code,Address.decodeCode,parseAddress]

theorem Key.codeInj {a b:Key}(h:a.code=b.code):a=b:=by
  have e:=congrArg decode h
  simpa [decodeCode] using e

/-- One shared numerical comparison for all structural position names,
including the raw finite Buchholz syntax used inside C. -/
def positionComparePR:PR 2:=addressTotalComparePR

theorem positionCompareExact (a b:Key):
    test positionComparePR a.code b.code=1↔Key.LT a b:=by
  rw [positionComparePR,addressTotalCompareExact]
  simp only [Key.code,Address.numericBeforeExact]
  rw [←Key.beforeIff]
  by_cases h:Address.before a.address b.address=true <;>simp [h]

-- The actual paper constructors and their common finite representation.
def Z:Key:=.atom 0
def S:Key:=.atom 1
def L (a:Key):Key:=.pair 2 a (.atom 0)
def R (a:Key):Key:=.pair 3 a (.atom 0)
def B (i:Nat)(a:Key):Key:=.pair 4 (.atom i) a
def BTop:Key:=.atom 5
def C (a:Key):Key:=.pair 6 a (.atom 0)
def CTop:Key:=.atom 7
def rawZero:Key:=.atom 8
def rawCons (i a b:Key):Key:=.pair 9 i (.pair 10 a b)

mutual
def positionSyntax : Key→Bool
 | .atom n=>n=0||n=1||n=5||n=7
 | .pair 2 p (.atom 0) | .pair 3 p (.atom 0)=>positionSyntax p
 | .pair 4 (.atom _) p=>positionSyntax p
 | .pair 6 r (.atom 0)=>rawSyntax r
 | _=>false
def rawSyntax : Key→Bool
 | .atom 8=>true
 | .pair 9 i (.pair 10 a b)=>positionSyntax i&&rawSyntax a&&rawSyntax b
 | _=>false
end

theorem LBeforeR (a b:Key):Key.LT (L a) (R b):=.tag (by change 2<3;decide)
theorem BBeforeTop (i:Nat)(a:Key):Key.LT (B i a) BTop:=.tag (by change 4<5;decide)
theorem CBeforeTop (a:Key):Key.LT (C a) CTop:=.tag (by change 6<7;decide)
theorem compareL (a b:Key):Key.LT (L a) (L b)↔Key.LT a b:=by
  constructor
  · intro h;cases h with
    | tag h=>exact (Nat.lt_irrefl _ h).elim
    | first h=>exact h
    | second h=>exact (Key.irrefl _ h).elim
  · exact Key.LT.first
theorem compareR (a b:Key):Key.LT (R a) (R b)↔Key.LT a b:=by
  constructor
  · intro h;cases h with
    | tag h=>exact (Nat.lt_irrefl _ h).elim
    | first h=>exact h
    | second h=>exact (Key.irrefl _ h).elim
  · exact Key.LT.first
theorem compareB (i j:Nat)(a b:Key):Key.LT (B i a) (B j b)↔i<j∨(i=j∧Key.LT a b):=by
  constructor
  · intro h;cases h with
    | tag h=>exact (Nat.lt_irrefl _ h).elim
    | first h=>cases h with | tag e=>exact .inl e
    | second h=>exact .inr ⟨rfl,h⟩
  · rintro (h|⟨rfl,h⟩)
    · exact .first (.tag h)
    · exact .second h
theorem compareC (a b:Key):Key.LT (C a) (C b)↔Key.LT a b:=by
  constructor
  · intro h;cases h with
    | tag h=>exact (Nat.lt_irrefl _ h).elim
    | first h=>exact h
    | second h=>exact (Key.irrefl _ h).elim
  · exact Key.LT.first

theorem rawZeroBefore (i a b:Key):Key.LT rawZero (rawCons i a b):=.tag (by change 8<9;decide)
theorem compareRawCons (i j a b t u:Key):
    Key.LT (rawCons i a t) (rawCons j b u)↔
      Key.LT i j∨(i=j∧(Key.LT a b∨(a=b∧Key.LT t u))):=by
  constructor
  · intro h;cases h with
    | tag h=>exact (Nat.lt_irrefl _ h).elim
    | first h=>exact .inl h
    | second h=>
      cases h with
      | tag h=>exact (Nat.lt_irrefl _ h).elim
      | first h=>exact .inr ⟨rfl,.inl h⟩
      | second h=>exact .inr ⟨rfl,.inr ⟨rfl,h⟩⟩
  · rintro (h|⟨rfl,h|⟨rfl,h⟩⟩)
    · exact .first h
    · exact .second (.first h)
    · exact .second (.second h)

#print axioms positionCompareExact
#print axioms compareRawCons
end NativeLongAsk.OrderSemantic.OrbitPosition
