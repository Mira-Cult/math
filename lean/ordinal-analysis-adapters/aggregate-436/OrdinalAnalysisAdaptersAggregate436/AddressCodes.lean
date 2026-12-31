import OrdinalAnalysisAdaptersAggregate436.Addresses
import ArithmeticCoding.Pairing
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis
open Aperture.Batch (encode decode decoded encoded tri)

theorem triGe (n : Nat) : n≤tri n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp [Aperture.Batch.tri]

theorem encodeGeLeft (a b : Nat) : a≤encode a b := by
  unfold encode
  have h := triGe (a+b)
  omega

theorem encodeGeRight (a b : Nat) : b≤encode a b := by
  unfold encode
  omega

def Address.code : Address → Nat
  | .unit => 0
  | .left a => encode 0 a.code+1
  | .right a => encode 1 a.code+1
  | .product a b => encode 2 (encode a.code b.code)+1
  | .expNil => encode 3 0+1
  | .expCons a b => encode 4 (encode a.code b.code)+1
  | .indexed n a => encode 5 (encode n a.code)+1

/-- Fuel-bounded canonical parsing using the shared Cantor pairing.
A malformed tag or impossible empty-word field is rejected. -/
def Address.parse : Nat → Nat → Option Address
  | 0,_ => none
  | _+1,0 => some .unit
  | fuel+1,n+1 =>
    let p := decode n
    match p.1 with
    | 0 => (parse fuel p.2).map .left
    | 1 => (parse fuel p.2).map .right
    | 2 =>
      let q := decode p.2
      match parse fuel q.1,parse fuel q.2 with
      | some a,some b => some (.product a b)
      | _,_ => none
    | 3 => if p.2=0 then some .expNil else none
    | 4 =>
      let q := decode p.2
      match parse fuel q.1,parse fuel q.2 with
      | some a,some b => some (.expCons a b)
      | _,_ => none
    | 5 => (parse fuel (decode p.2).2).map (Address.indexed (decode p.2).1)
    | _ => none

def Address.decode (n : Nat) : Option Address := parse (n+1) n

theorem Address.parseCode (a : Address) (fuel : Nat) (h : a.code<fuel) :
    parse fuel a.code=some a := by
  induction a generalizing fuel with
  | unit => cases fuel with
    | zero => simp [code] at h
    | succ f => rfl
  | left a ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have h' := encodeGeRight 0 a.code
      simp [code] at h
      have ha : a.code<f := by omega
      simp [code,parse,decoded,ih f ha]
  | right a ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have h' := encodeGeRight 1 a.code
      simp [code] at h
      have ha : a.code<f := by omega
      simp [code,parse,decoded,ih f ha]
  | product a b ia ib =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ha := encodeGeLeft a.code b.code
      have hb := encodeGeRight a.code b.code
      have hc := encodeGeRight 2 (encode a.code b.code)
      simp [code] at h
      have ha' : a.code<f := by omega
      have hb' : b.code<f := by omega
      simp [code,parse,decoded,ia f ha',ib f hb']
  | expNil =>
    cases fuel with
    | zero => omega
    | succ f => simp [code,parse,decoded]
  | expCons a b ia ib =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ha := encodeGeLeft a.code b.code
      have hb := encodeGeRight a.code b.code
      have hc := encodeGeRight 4 (encode a.code b.code)
      simp [code] at h
      have ha' : a.code<f := by omega
      have hb' : b.code<f := by omega
      simp [code,parse,decoded,ia f ha',ib f hb']
  | indexed n a ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ha := encodeGeRight n a.code
      have hc := encodeGeRight 5 (encode n a.code)
      simp [code] at h
      have ha' : a.code<f := by omega
      simp [code,parse,decoded,ih f ha']

theorem Address.decodeCode (a : Address) : Address.decode a.code=some a :=
  parseCode a _ (Nat.lt_succ_self _)

theorem Address.codeInjective {a b : Address} (h : a.code=b.code) : a=b := by
  have q := congrArg Address.decode h
  simpa [decodeCode] using q

def Address.numericBefore (a b : Nat) : Bool :=
  match Address.decode a,Address.decode b with
  | some x,some y => x.before y
  | _,_ => false

theorem Address.numericBeforeExact (a b : Address) :
    Address.numericBefore a.code b.code=a.before b := by
  simp [numericBefore,decodeCode]

theorem Address.parseSound {fuel n : Nat} {a : Address}
    (h : parse fuel n=some a) : a.code=n := by
  induction fuel generalizing n a with
  | zero => simp [parse] at h
  | succ f ih =>
    cases n with
    | zero =>
      simp [parse] at h
      subst a
      rfl
    | succ n =>
      cases hp : Aperture.Batch.decode n with
      | mk tag payload =>
        have hp' : encode tag payload=n := by
          have e := encoded n
          simpa [hp] using e
        rcases tag with (_|tag)
        · cases e : parse f payload <;> simp [parse,hp,e] at h
          subst a
          simp [code,ih e,hp']
        · rcases tag with (_|tag)
          · cases e : parse f payload <;> simp [parse,hp,e] at h
            subst a
            simp [code,ih e,hp']
          · rcases tag with (_|tag)
            · cases hq : Aperture.Batch.decode payload with
              | mk x y =>
                have hq' : encode x y=payload := by simpa [hq] using encoded payload
                cases e : parse f x <;> cases e' : parse f y <;> simp [parse,hp,hq,e,e'] at h
                subst a
                simp [code,ih e,ih e',hq',hp']
            · rcases tag with (_|tag)
              · by_cases e : payload=0 <;> simp [parse,hp,e] at h
                subst a
                subst payload
                simp [code,hp']
              · rcases tag with (_|tag)
                · cases hq : Aperture.Batch.decode payload with
                  | mk x y =>
                    have hq' : encode x y=payload := by simpa [hq] using encoded payload
                    cases e : parse f x <;> cases e' : parse f y <;> simp [parse,hp,hq,e,e'] at h
                    subst a
                    simp [code,ih e,ih e',hq',hp']
                · rcases tag with (_|tag)
                  · cases hq : Aperture.Batch.decode payload with
                    | mk x y =>
                      have hq' : encode x y=payload := by simpa [hq] using encoded payload
                      cases e : parse f y <;> simp [parse,hp,hq,e] at h
                      subst a
                      simp [code,ih e,hq',hp']
                  · simp [parse,hp] at h

theorem Address.decodeSound {n : Nat} {a : Address} (h : Address.decode n=some a) : a.code=n :=
  parseSound h

theorem Address.decodeExact (n : Nat) (a : Address) :
    Address.decode n=some a ↔ a.code=n := by
  constructor
  · exact decodeSound
  · rintro rfl; exact decodeCode a

def NumericAdmits (v : Value) (n : Nat) : Prop :=
  ∃ a, Address.decode n=some a ∧ Admits v a

/-- Literal numeral codes of the actual finite address order. The
comparison is the one concrete executable numerical comparator above,
not an arbitrary chosen ordinal-valued comparison. -/
def AddressRep.numericOrder {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalOrder.{0} where
  Carrier := {n : Nat // NumericAdmits v n}
  lt x y := Address.numericBefore x.val y.val=true
  irrefl := by
    intro x h
    obtain ⟨u,hu,ok⟩ := x.property
    obtain ⟨a,ha⟩ := e.complete u ok
    have hcode := Address.decodeSound hu
    rw [←hcode,←ha,Address.numericBeforeExact] at h
    exact A.irrefl a ((e.exact a a).mp h)
  trans := by
    intro x y z h k
    obtain ⟨u,hu,oku⟩ := x.property
    obtain ⟨v,hv,okv⟩ := y.property
    obtain ⟨w,hw,okw⟩ := z.property
    obtain ⟨a,ha⟩ := e.complete u oku
    obtain ⟨b,hb⟩ := e.complete v okv
    obtain ⟨c,hc⟩ := e.complete w okw
    have hcu := Address.decodeSound hu
    have hcv := Address.decodeSound hv
    have hcw := Address.decodeSound hw
    rw [←hcu,←hcv,←ha,←hb,Address.numericBeforeExact] at h
    rw [←hcv,←hcw,←hb,←hc,Address.numericBeforeExact] at k
    rw [←hcu,←hcw,←ha,←hc,Address.numericBeforeExact]
    exact (e.exact a c).mpr (A.trans _ _ _ ((e.exact a b).mp h) ((e.exact b c).mp k))
  total := by
    intro x y
    obtain ⟨u,hu,oku⟩ := x.property
    obtain ⟨v,hv,okv⟩ := y.property
    obtain ⟨a,ha⟩ := e.complete u oku
    obtain ⟨b,hb⟩ := e.complete v okv
    have hcu := Address.decodeSound hu
    have hcv := Address.decodeSound hv
    rcases A.total a b with rfl|h|h
    · exact .inl (Subtype.ext (hcu.symm.trans ((congrArg Address.code (ha.symm.trans hb)).trans hcv)))
    · exact .inr (.inl (by rw [←hcu,←hcv,←ha,←hb,Address.numericBeforeExact]; exact (e.exact a b).mpr h))
    · exact .inr (.inr (by rw [←hcv,←hcu,←hb,←ha,Address.numericBeforeExact]; exact (e.exact b a).mpr h))

def AddressRep.numericEmbedding {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalEmbedding A e.numericOrder where
  embed x := ⟨(e.name x).code, e.name x, Address.decodeCode _,e.valid x⟩
  injective _ _ h := e.injective _ _ (Address.codeInjective (congrArg Subtype.val h))
  exact a b := by
    change Address.numericBefore (e.name a).code (e.name b).code=true ↔ A.lt a b
    rw [Address.numericBeforeExact,e.exact]

theorem AddressRep.numericSurjective {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    ∀ y : e.numericOrder.Carrier, ∃ x, e.numericEmbedding.embed x=y := by
  intro y
  obtain ⟨u,hu,ok⟩ := y.property
  obtain ⟨a,ha⟩ := e.complete u ok
  exact ⟨a,Subtype.ext ((congrArg Address.code ha).trans (Address.decodeSound hu))⟩

noncomputable def AddressRep.numericInverse {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    e.numericOrder.Carrier → A.Carrier := fun y=>Classical.choose (e.numericSurjective y)

theorem AddressRep.numericInverseSpec {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (y : e.numericOrder.Carrier) : e.numericEmbedding.embed (e.numericInverse y)=y :=
  Classical.choose_spec (e.numericSurjective y)

theorem AddressRep.numericWF {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (hA : WellFounded A.lt) : WellFounded e.numericOrder.lt := by
  apply Subrelation.wf (r:=InvImage A.lt e.numericInverse) ?_ (InvImage.wf _ hA)
  intro a b h
  apply (e.numericEmbedding.exact _ _).mp
  simpa [e.numericInverseSpec] using h

#print axioms AddressRep.numericSurjective
#print axioms AddressRep.numericWF
#print axioms Address.decodeSound
#print axioms Address.decodeCode
#print axioms Address.numericBeforeExact
end NativeLongAsk.OrderSemantic