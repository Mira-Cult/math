import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalImplicationIntro
/-! Actual hypothesis selection by an occurrence in the finite context.
The request vector challenges only the selected assumption, supplying
elementary defaults for the unused occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

inductive Position (p : Form) : List Form→Type where
  | head {ps} : Position p (p::ps)
  | tail {q ps} : Position p ps→Position p (q::ps)

def Position.ofMem (p : Form) : (ps : List Form)→p∈ps→Position p ps
  | [],h=>False.elim (List.not_mem_nil h)
  | q::ps,h=>
    if e:q=p then e.symm ▸ Position.head else
      .tail (ofMem p ps ((List.mem_cons.mp h).resolve_left (fun h=>e h.symm)))

def Position.select {Γ ps p} (i : Position p ps) :
    Pack Γ (contextWitness ps)→Pack Γ (shape p).witness :=
  match i with
  | .head=>fun x=>(Pack.split (shape p).witness x).1
  | @Position.tail _ q _ j=>fun x=>j.select (Pack.split (shape q).witness x).2

def Position.challenge {Γ ps p} (i : Position p ps) :
    Pack Γ (shape p).counter→Pack Γ (contextCounter ps) :=
  match i with
  | @Position.head _ qs=>fun y=>y.append (Pack.defaults Γ (contextCounter qs))
  | @Position.tail _ q _ j=>fun y=>(Pack.defaults Γ (shape q).counter).append (j.challenge y)

def Position.selectV {ps p} (i : Position p ps) :
    Values (contextWitness ps)→Values (shape p).witness :=
  match i with
  | .head=>fun x=>(Values.split (shape p).witness x).1
  | @Position.tail _ q _ j=>fun x=>j.selectV (Values.split (shape q).witness x).2

theorem Position.selectExact {Γ ps p} (i : Position p ps) (x : Pack Γ (contextWitness ps))
    (f : Nat→Nat) (ρ : DEnv Γ) : (i.select x).den f ρ=i.selectV (x.den f ρ) := by
  induction i with
  | head=>exact congrArg Prod.fst (Pack.den_split (shape p).witness f ρ x)
  | @tail q ps i ih=>
    simp only [select,selectV,ih]
    have h:=Pack.den_split (shape q).witness f ρ x
    have eq : (Pack.split (shape q).witness x).2.den f ρ=
        (Values.split (shape q).witness (x.den f ρ)).2 := congrArg Prod.snd h
    rw [eq]

theorem Position.challengeValid {Γ ps p} (i : Position p ps) (e : DEnvS)
    (x : Values (contextWitness ps)) (y : Pack Γ (shape p).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    contextHolds e ps x ((i.challenge y).den f ρ)→holds e p (i.selectV x) (y.den f ρ) := by
  induction i with
  | head=>
    simp only [challenge,selectV,contextHolds,Pack.den_append,Values.split_append]
    exact And.left
  | @tail q ps i ih=>
    simp only [challenge,selectV,contextHolds,Pack.den_append,Values.split_append]
    exact fun h=>ih _ h.2

def SequentCode.hyp {Γ ps p} (i : Position p ps) : SequentCode Γ ps p :=
  let X:=contextWitness ps
  let Z:=X++(shape p).counter
  ⟨Pack.abstract X Γ (i.select (Pack.args X Γ)),
    Pack.abstract Z Γ (i.challenge (Pack.split X (Pack.args Z Γ)).2)⟩

theorem SequentCode.hyp_valid {Γ ps p} (i : Position p ps) (e : Env Γ) : (hyp (Γ:=Γ) i).Valid e := by
  intro f ρ x y h
  let X:=contextWitness ps
  let Z:=X++(shape p).counter
  let δ : DEnv (bindCtx Z Γ):=bindEnv Z ρ (x.append y)
  let a:=Pack.args Z Γ
  let YY:=(Pack.split X a).2
  have q:=Pack.den_split X f δ a
  rw [Pack.args_den,Values.split_append] at q
  have yy : YY.den f δ=y:=congrArg Prod.snd q
  change contextHolds (e.den f ρ) ps x
    (Values.call Z (contextCounter ps) ((Pack.abstract Z Γ (i.challenge YY)).den f ρ) (x.append y)) at h
  rw [Pack.abstract_den] at h
  have post:=i.challengeValid (e.den f ρ) x YY f δ h
  rw [yy] at post
  change holds (e.den f ρ) p
    (Values.call X (shape p).witness ((Pack.abstract X Γ (i.select (Pack.args X Γ))).den f ρ) x) y
  rw [Pack.abstract_den,i.selectExact,Pack.args_den]
  exact post

#print axioms Position.ofMem
#print axioms SequentCode.hyp_valid
end Ground.Elementary.Functional
