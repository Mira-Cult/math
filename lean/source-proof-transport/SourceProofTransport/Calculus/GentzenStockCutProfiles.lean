import SourceProofTransport.Calculus.GentzenStockHandedCut

namespace Aperture.Tier.GentzenTypedECompositional.StockProfiles
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open StockHanded (Profile eqAnswer canonical_quoting_eq)

structure Family where
  Quote : Fm → Type
  Value : (a : Fm) → Quote a → Data → Prop

inductive PortsQuote (Q : Fm → Type) : List Fm → Type where
  | nil : PortsQuote Q []
  | cons {a L} : Q a → PortsQuote Q L → PortsQuote Q (a::L)

def PortsQuote.head {Q a L} : PortsQuote Q (a::L) → Q a
  | .cons x _ => x

def PortsQuote.tail {Q a L} : PortsQuote Q (a::L) → PortsQuote Q L
  | .cons _ t => t

def Fits {Γ : List Ty} {T : Fm → Ty} {Q : Fm → Type} (ρ : Env)
    (value : (a : Fm) → Q a → Data → Prop) :
    {L : List Fm} → Source.Ports Γ T L → PortsQuote Q L → Prop
  | [],.nil,.nil => True
  | a::_,.add i _ rest,.cons q tail => value a q (ρ i) ∧ Fits ρ value rest tail

theorem Fits.head {Γ : List Ty} {T : Fm → Ty} {Q : Fm → Type} {ρ : Env}
    {rel : (a : Fm) → Q a → Data → Prop} {a L} {p : Source.Ports Γ T (a::L)}
    {q : PortsQuote Q (a::L)} (h : Fits ρ rel p q) :
    rel a q.head (ρ p.top) := by
  cases p; cases q; exact h.1

theorem Fits.tail {Γ : List Ty} {T : Fm → Ty} {Q : Fm → Type} {ρ : Env}
    {rel : (a : Fm) → Q a → Data → Prop} {a L} {p : Source.Ports Γ T (a::L)}
    {q : PortsQuote Q (a::L)} (h : Fits ρ rel p q) :
    Fits ρ rel p.tail q.tail := by
  cases p; cases q; exact h.2

theorem Fits.up {Γ : List Ty} {T : Fm → Ty} {Q : Fm → Type} {ρ : Env}
    {rel : (a : Fm) → Q a → Data → Prop} {L} {p : Source.Ports Γ T L}
    {q : PortsQuote Q L} (h : Fits ρ rel p q) (t : Ty) (x : Data) :
    Fits (extend x ρ) rel (p.up t) q := by
  induction p with
  | nil => cases q; exact h
  | add i v rest ih =>
    cases q with
    | cons q tail => exact ⟨h.1,ih h.2⟩

abbrev Pos (F : Family) := PortsQuote F.Quote
abbrev Neg (F : Family) := PortsQuote (fun a => F.Quote a → Nat)

def consumer (F : Family) (R : Candidate) (a : Fm) (quote : F.Quote a → Nat) : Candidate :=
  fun k => ∀ q, BFn (quote q) (F.Value a q) R k

/-- The ordinal algebra uses the result of this independent latent
function. Each ordered source port has its own quantitative candidate,
including when its displayed formula is repeated. -/
structure Quoted (F : Family) (R : Candidate) {c L K} (d : Source.Proof c L K) where
  quote : Pos F L → Neg F K → Nat
  sound : ∀ (Δ : Source.Frame c) (l : Source.Ls Δ L) (k : Source.Rs Δ K)
    (ρ : Env) (p : Pos F L) (q : Neg F K),
    Fits ρ F.Value l p → Fits ρ (consumer F R) k q →
    Budget (.run (d.term Δ l k) ρ) (quote p q) R

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q := h.chain more Bill.bind

def cutLatent {F R c L K a} {e : Source.Proof c (a::L) K}
    (right : Quoted F R e) (p : Pos F L) (q : Neg F K) : F.Quote a → Nat :=
  fun x => right.quote (.cons x p) q + 1

def Quoted.cut {F R c L K a} {d : Source.Proof c L (a::K)} {e : Source.Proof c (a::L) K}
    (left : Quoted F R d) (right : Quoted F R e) : Quoted F R (Source.cut d e) where
  quote p q := left.quote p (.cons (cutLatent right p q) q) + 2
  sound Δ l k ρ p q fitL fitK := by
    let delayed := e.term (Δ.push (Source.ty a)) (.add 0 rfl (l.up _)) (k.up _)
    let latent := cutLatent right p q
    have newPort : consumer F R a latent (.clos delayed ρ) := by
      intro u x hx
      have inner := right.sound (Δ.push (Source.ty a)) (.add 0 rfl (l.up _)) (k.up _)
        (extend x ρ) (.cons u p) q ⟨hx,fitL.up _ x⟩ (fitK.up _ x)
      exact inner.map (Bill.beta (b:=delayed) (ρ:=ρ) (x:=x)) (fun _ y => y)
    have result := seq (Budget.leaf (Bill.lam (m:=delayed) (ρ:=ρ)) newPort)
      (fun h hh => left.sound (Δ.push (Source.dual a)) (l.up _) (.add 0 rfl (k.up _))
        (extend h ρ) p (.cons latent q) (fitL.up _ h) ⟨hh,fitK.up _ h⟩)
    have fee : 1 + left.quote p (.cons latent q) + 1 = left.quote p (.cons latent q) + 2 := by omega
    exact fee ▸ result

def Quoted.identity (F : Family) (R : Candidate) (c : Ctx) (a : Fm) :
    Quoted F R (Source.ident c a) where
  quote p q := q.head p.head + 1
  sound _Δ l k ρ p _q fitL fitK :=
    ((fitK.head p.head) _ fitL.head).map
      (Bill.call (ρ:=ρ) (i:=k.top) (j:=l.top)) (fun _ x => x)

def Quoted.weakLeft {F R c L K a} {p : Source.Proof c L K}
    (q : Quoted F R p) : Quoted F R (Source.wkL a p) where
  quote l k := q.quote l.tail k
  sound Δ l k ρ p r h hp := q.sound Δ l.tail k ρ p.tail r h.tail hp

def Quoted.weakRight {F R c L K a} {p : Source.Proof c L K}
    (q : Quoted F R p) : Quoted F R (Source.wkR a p) where
  quote l k := q.quote l k.tail
  sound Δ l k ρ p r h hp := q.sound Δ l k.tail ρ p r.tail h hp.tail

def Quoted.contractLeft {F R c L K a} {p : Source.Proof c (a::a::L) K}
    (q : Quoted F R p) : Quoted F R (Source.ctrL p) where
  quote l k := q.quote (.cons l.head l) k
  sound Δ l k ρ p r h hp :=
    q.sound Δ (.add l.top l.typed l) k ρ (.cons p.head p) r ⟨h.head,h⟩ hp

def Quoted.contractRight {F R c L K a} {p : Source.Proof c L (a::a::K)}
    (q : Quoted F R p) : Quoted F R (Source.ctrR p) where
  quote l k := q.quote l (.cons k.head k)
  sound Δ l k ρ p r h hp :=
    q.sound Δ l (.add k.top k.typed k) ρ p (.cons r.head r) h ⟨hp.head,hp⟩

/-- A finite authored Cut tree. Registered leaves are explicit
quantitative source facts, not acceptance of opaque ordinary proofs.
Its index is the actual original ordered source proof. -/
inductive Recipe (F : Family) (R : Candidate) (c : Ctx) :
    {L K : List Fm} → Source.Proof c L K → Type where
  | sealed {L K} {d : Source.Proof c L K} : Quoted F R d → Recipe F R c d
  | id (a : Fm) : Recipe F R c (Source.ident c a)
  | weakLeft {L K a} {d : Source.Proof c L K} :
      Recipe F R c d → Recipe F R c (Source.wkL a d)
  | weakRight {L K a} {d : Source.Proof c L K} :
      Recipe F R c d → Recipe F R c (Source.wkR a d)
  | contractLeft {L K a} {d : Source.Proof c (a::a::L) K} :
      Recipe F R c d → Recipe F R c (Source.ctrL d)
  | contractRight {L K a} {d : Source.Proof c L (a::a::K)} :
      Recipe F R c d → Recipe F R c (Source.ctrR d)
  | cut {L K a} {d : Source.Proof c L (a::K)} {e : Source.Proof c (a::L) K} :
      Recipe F R c d → Recipe F R c e → Recipe F R c (Source.cut d e)

def Recipe.compile {F R c L K} {d : Source.Proof c L K} (q : Recipe F R c d) :
    Quoted F R d :=
  match q with
  | .sealed known => known
  | .id a => .identity F R c a
  | .weakLeft t => t.compile.weakLeft
  | .weakRight t => t.compile.weakRight
  | .contractLeft t => t.compile.contractLeft
  | .contractRight t => t.compile.contractRight
  | .cut d e => d.compile.cut e.compile

def eqFamily (_g : Aperture.Descent.Stream) (w : Source.Assignment) (R : Candidate) : Family where
  Quote _ := Nat → Nat
  Value p q x :=
    match p with
    | .eq .nat (.num a) (.num b) =>
      Profile q (eqAnswer (Source.num w.nums a) (Source.num w.nums b)) R x
    | _ => False

def reflexivity (c : Ctx) (t : NumTm) (g : Aperture.Descent.Stream)
    (w : Source.Assignment) (R : Candidate) :
    Quoted (eqFamily g w R) R (Source.equalN c t) where
  quote _ n := n.head (fun m => m+4) + 3
  sound Δ l k ρ p q fitL fitK := by
    let known : Nat → Nat := fun m => m+4
    have refl : (eqFamily g w R).Value (.eqN t t) known (.clos StockHanded.eqCode ρ) :=
      fun m => canonical_quoting_eq (a:=Source.num w.nums t)
    have go := seq (Budget.leaf (show Bill (.run Source.yes ρ) (.leaf (.clos StockHanded.eqCode ρ)) 1 from .lam) refl)
      (fun x hx => ((fitK.head known) x hx).map
        (Bill.call (ρ:=extend x ρ) (i:=k.top+1) (j:=0)) (fun _ v => v))
    have fee : 1 + (q.head known + 1) + 1 = q.head known + 3 := by omega
    exact fee ▸ go

#print axioms Quoted.cut
#print axioms Recipe.compile
#print axioms reflexivity

end Aperture.Tier.GentzenTypedECompositional.StockProfiles
