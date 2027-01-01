import PRALogic.CompactSyntaxTable

/-! Compact token wire format. Tags, lengths and references are ordinary
natural tokens in a flat stream, never a recursively nested pairing
integer. Every decoder is proved to read the encoder's exact prefix.
The text envelope is convenient for portable file replay. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact

structure TokenCodec (α : Type) where
  encode : α → List Nat
  parse : List Nat → Option (α × List Nat)
  roundtrip : ∀ a tail, parse (encode a ++ tail)=some (a,tail)

namespace TokenCodec
variable {α β : Type}

def nat : TokenCodec Nat :=
  ⟨fun n=>[n],fun | n::tail=>some (n,tail) | []=>none,fun _ _=>rfl⟩

def pair (a : TokenCodec α) (b : TokenCodec β) : TokenCodec (α×β) where
  encode p:=a.encode p.1++b.encode p.2
  parse ts:=do
    let (x,tail) ← a.parse ts
    let (y,tail') ← b.parse tail
    pure ((x,y),tail')
  roundtrip := by
    intro p tail
    rcases p with ⟨x,y⟩
    simp [List.append_assoc,a.roundtrip,b.roundtrip]

def parseN (c : TokenCodec α) : Nat→List Nat→Option (List α × List Nat)
  | 0,ts=>some ([],ts)
  | n+1,ts=>do
    let (x,tail) ← c.parse ts
    let (xs,tail') ← parseN c n tail
    pure (x::xs,tail')

theorem parseN_roundtrip (c : TokenCodec α) (xs : List α) (tail : List Nat) :
    parseN c xs.length (xs.flatMap c.encode++tail)=some (xs,tail) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp [List.append_assoc,parseN,c.roundtrip,ih]

def list (c : TokenCodec α) : TokenCodec (List α) where
  encode xs := xs.length::xs.flatMap c.encode
  parse := fun
    | []=>none
    | n::tail=>parseN c n tail
  roundtrip := by
    intro xs tail
    exact parseN_roundtrip c xs tail

end TokenCodec
end Aperture.PRA.Object.Certificates.Compact

namespace Aperture.PRA.Object.Certificates.Compact
open TokenCodec

private def refsCodec := TokenCodec.list TokenCodec.nat

def encodePR : PRNode→List Nat
  | .zero n=>[0,n]
  | .succ=>[1]
  | .proj n i=>[2,n,i]
  | .comp n h as=>[3,n,h]++refsCodec.encode as
  | .recN b s=>[4,b,s]

def parsePR : List Nat→Option (PRNode×List Nat)
  | 0::n::ts=>some (.zero n,ts)
  | 1::ts=>some (.succ,ts)
  | 2::n::i::ts=>some (.proj n i,ts)
  | 3::n::h::ts=>do let (as,tail)←refsCodec.parse ts;pure (.comp n h as,tail)
  | 4::b::s::ts=>some (.recN b s,ts)
  | _=>none

def prCodec : TokenCodec PRNode :=
  ⟨encodePR,parsePR,by intro p tail;cases p <;> simp [encodePR,parsePR,TokenCodec.roundtrip]⟩

def encodeTerm : TermNode→List Nat
  | .var i=>[0,i]
  | .op f as=>[1,f]++refsCodec.encode as

def parseTerm : List Nat→Option (TermNode×List Nat)
  | 0::i::ts=>some (.var i,ts)
  | 1::f::ts=>do let (as,tail)←refsCodec.parse ts;pure (.op f as,tail)
  | _=>none

def termCodec : TokenCodec TermNode :=
  ⟨encodeTerm,parseTerm,by intro p tail;cases p <;> simp [encodeTerm,parseTerm,TokenCodec.roundtrip]⟩

def encodeForm : FormNode→List Nat
  | .eq a b=>[0,a,b]
  | .bot=>[1]
  | .imp a b=>[2,a,b]

def parseForm : List Nat→Option (FormNode×List Nat)
  | 0::a::b::ts=>some (.eq a b,ts)
  | 1::ts=>some (.bot,ts)
  | 2::a::b::ts=>some (.imp a b,ts)
  | _=>none

def formCodec : TokenCodec FormNode :=
  ⟨encodeForm,parseForm,by intro p tail;cases p <;> rfl⟩

def encodeRule : RuleRef→List Nat
  | .hyp g p=>[0,g,p]
  | .weaken g d p=>[1,g,d,p]
  | .refl g t=>[2,g,t]
  | .symm g t u=>[3,g,t,u]
  | .trans g t u v=>[4,g,t,u,v]
  | .cong g f v w=>[5,g,f]++refsCodec.encode v++refsCodec.encode w
  | .nz g t=>[6,g,t]
  | .inj g t u=>[7,g,t,u]
  | .zero g v=>[8,g]++refsCodec.encode v
  | .proj g i v=>[9,g,i]++refsCodec.encode v
  | .comp g f as v=>[10,g,f]++refsCodec.encode as++refsCodec.encode v
  | .recZ g b r v=>[11,g,b,r]++refsCodec.encode v
  | .recS g b r t v=>[12,g,b,r,t]++refsCodec.encode v
  | .falseE g p=>[13,g,p]
  | .impI g p q=>[14,g,p,q]
  | .impE g p q=>[15,g,p,q]
  | .classical g p=>[16,g,p]
  | .induction g p t k=>[17,g,p,t,k]

def parseRule : List Nat→Option (RuleRef×List Nat)
  | 0::g::p::ts=>some (.hyp g p,ts)
  | 1::g::d::p::ts=>some (.weaken g d p,ts)
  | 2::g::t::ts=>some (.refl g t,ts)
  | 3::g::t::u::ts=>some (.symm g t u,ts)
  | 4::g::t::u::v::ts=>some (.trans g t u v,ts)
  | 5::g::f::ts=>do
    let (v,tail)←refsCodec.parse ts
    let (w,tail')←refsCodec.parse tail
    pure (.cong g f v w,tail')
  | 6::g::t::ts=>some (.nz g t,ts)
  | 7::g::t::u::ts=>some (.inj g t u,ts)
  | 8::g::ts=>do let (v,tail)←refsCodec.parse ts;pure (.zero g v,tail)
  | 9::g::i::ts=>do let (v,tail)←refsCodec.parse ts;pure (.proj g i v,tail)
  | 10::g::f::ts=>do
    let (as,tail)←refsCodec.parse ts
    let (v,tail')←refsCodec.parse tail
    pure (.comp g f as v,tail')
  | 11::g::b::r::ts=>do let (v,tail)←refsCodec.parse ts;pure (.recZ g b r v,tail)
  | 12::g::b::r::t::ts=>do let (v,tail)←refsCodec.parse ts;pure (.recS g b r t v,tail)
  | 13::g::p::ts=>some (.falseE g p,ts)
  | 14::g::p::q::ts=>some (.impI g p q,ts)
  | 15::g::p::q::ts=>some (.impE g p q,ts)
  | 16::g::p::ts=>some (.classical g p,ts)
  | 17::g::p::t::k::ts=>some (.induction g p t k,ts)
  | _=>none

def ruleCodec : TokenCodec RuleRef :=
  ⟨encodeRule,parseRule,by intro r tail;cases r <;> simp [encodeRule,parseRule,List.append_assoc,TokenCodec.roundtrip]⟩

def rowCodec : TokenCodec PackedRow where
  encode r:=ruleCodec.encode r.rule++refsCodec.encode r.refs
  parse ts:=do
    let (r,tail)←ruleCodec.parse ts
    let (refs,tail')←refsCodec.parse tail
    pure (⟨r,refs⟩,tail')
  roundtrip := by intro r tail;cases r;simp [List.append_assoc,TokenCodec.roundtrip]

def encodePacked (t : PackedTable) : List Nat :=
  [1]++(TokenCodec.list prCodec).encode t.syntaxTables.programs++
  (TokenCodec.list termCodec).encode t.syntaxTables.terms++
  (TokenCodec.list formCodec).encode t.syntaxTables.forms++
  (TokenCodec.list refsCodec).encode t.syntaxTables.contexts++
  (TokenCodec.list rowCodec).encode t.rows++[t.root,t.targetContext,t.targetFormula]

def parsePacked : List Nat→Option (PackedTable×List Nat)
  | 1::ts=>do
    let (ps,ts)←(TokenCodec.list prCodec).parse ts
    let (terms,ts)←(TokenCodec.list termCodec).parse ts
    let (forms,ts)←(TokenCodec.list formCodec).parse ts
    let (contexts,ts)←(TokenCodec.list refsCodec).parse ts
    let (rows,ts)←(TokenCodec.list rowCodec).parse ts
    match ts with
    | root::ctx::f::tail=>some (⟨⟨ps,terms,forms,contexts⟩,rows,root,ctx,f⟩,tail)
    | _=>none
  | _=>none

theorem parsePackedRoundtrip (t : PackedTable) (tail : List Nat) :
    parsePacked (encodePacked t++tail)=some (t,tail) := by
  cases t with
  | mk st rows root ctx f =>
    cases st
    simp [encodePacked,parsePacked,List.append_assoc,TokenCodec.roundtrip]

def decodeTokens (ts : List Nat) : Option PackedTable :=
  match parsePacked ts with
  | some (t,[])=>some t
  | _=>none

theorem decodeEncode (t : PackedTable) : decodeTokens (encodePacked t)=some t := by
  unfold decodeTokens
  rw [←List.append_nil (encodePacked t),parsePackedRoundtrip]

def tokenCheck (ts : List Nat) : Bool :=
  match decodeTokens ts with
  | some t=>t.check
  | none=>false

theorem tokenCheckSound (ts : List Nat) (h:tokenCheck ts=true) :
    ∃ t rs j, decodeTokens ts=some t ∧ t.decode=some (rs,j) ∧ j.derivable := by
  unfold tokenCheck at h
  cases e:decodeTokens ts with
  | none=>simp [e] at h
  | some t =>
    rw [e] at h
    obtain ⟨rs,j,eq,ok⟩:=t.sound h
    exact ⟨t,rs,j,rfl,eq,ok⟩

def text (t : PackedTable) : String :=
  String.intercalate " " ((encodePacked t).map toString)

def parseText (s : String) : Option (List Nat) :=
  ((s.splitToList Char.isWhitespace).filter (fun x=> !x.isEmpty)).mapM String.toNat?

def textCheck (s : String) : Bool :=
  match parseText s with
  | some ts=>tokenCheck ts
  | none=>false

theorem textCheckSound (s : String) (h:textCheck s=true) :
    ∃ ts t rs j,parseText s=some ts ∧ decodeTokens ts=some t ∧
      t.decode=some (rs,j) ∧ j.derivable := by
  unfold textCheck at h
  cases e:parseText s with
  | none=>simp [e] at h
  | some ts =>
    rw [e] at h
    obtain ⟨t,rs,j,eq,eq',ok⟩:=tokenCheckSound ts h
    exact ⟨ts,t,rs,j,rfl,eq,eq',ok⟩

/-- Explicit caller-supplied expected judgment, checked separately from the
declared target in the portable table. -/
def tokenCheckFor (ts : List Nat) (expected : Judgment) : Bool :=
  match decodeTokens ts with
  | none=>false
  | some t=>match t.decode with
    | none=>false
    | some (_,j)=>t.check && judgmentEq j expected

theorem tokenCheckForSound (ts : List Nat) (expected : Judgment)
    (h:tokenCheckFor ts expected=true) : expected.derivable := by
  unfold tokenCheckFor at h
  cases e:decodeTokens ts with
  | none=>simp [e] at h
  | some t=>
    rw [e] at h
    change (match t.decode with | none=>false | some (_,j)=>t.check && judgmentEq j expected)=true at h
    cases eq:t.decode with
    | none=>simp [eq] at h
    | some p=>
      rcases p with ⟨rs,j⟩
      rw [eq,Bool.and_eq_true,judgmentEqExact] at h
      obtain ⟨rs',j',hm,hj⟩:=t.sound h.1
      rw [eq,Option.some.injEq,Prod.mk.injEq] at hm
      rw [←h.2,hm.2]
      exact hj

#print axioms decodeEncode
#print axioms textCheckSound
end Aperture.PRA.Object.Certificates.Compact

namespace Aperture.PRA.Object.Certificates.Compact

/-- Validate the decoded syntax and its requested target in one pass.
Unlike the historical token checker, this does not decode the packed
table a second time through PackedTable.check. -/
def tokenCheckForFast (ts : List Nat) (expected : Judgment) : Bool :=
  match decodeTokens ts with
  | none=>false
  | some t=>match t.decode with
    | none=>false
    | some (rs,j)=>checkTable rs t.root j && judgmentEq j expected

theorem tokenCheckForFast_eq (ts : List Nat) (expected : Judgment) :
    tokenCheckForFast ts expected = tokenCheckFor ts expected := by
  unfold tokenCheckForFast tokenCheckFor
  cases h : decodeTokens ts with
  | none => rfl
  | some t =>
    change (match t.decode with
      | none=>false
      | some (rs,j)=>checkTable rs t.root j && judgmentEq j expected) =
      (match t.decode with
      | none=>false
      | some (_,j)=>t.check && judgmentEq j expected)
    cases e : t.decode with
    | none => rfl
    | some p =>
      rcases p with ⟨rs,j⟩
      simp only [PackedTable.check,e]

#print axioms tokenCheckForFast_eq
end Aperture.PRA.Object.Certificates.Compact
