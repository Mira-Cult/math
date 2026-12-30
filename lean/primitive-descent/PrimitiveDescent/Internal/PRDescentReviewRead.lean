import PrimitiveDescent.Internal.PRDescentProofCode
/-! Total parsing with a final re-encoding check. This gives a literal arithmetic input
  convention and rejects malformed tags, side fields, and spurious padding. -/
namespace DescentReview.Read
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk (num term form axiomNo sequent node proof input)

theorem sort_ok (s : SortTy) : SortTy.ofLevel s.level = s :=
  SortTy.level_injective (SortTy.level_ofLevel _)

theorem bound (a b : Nat) : a+b ≤ encode a b := by
  have h (n : Nat) : n ≤ tri n := by cases n <;> simp [tri]
  have := h (a+b)
  unfold encode
  omega

grind_pattern bound => encode a b

def getNum : Nat → Nat → NumTm
  | 0,_ => .zero
  | n+1,z =>
    let q := (decode z).2
    match (decode z).1 with
    | 0 => .var q
    | 1 => .zero
    | 2 => .succ (getNum n q)
    | 3 => .add (getNum n (decode q).1) (getNum n (decode q).2)
    | _ => .mul (getNum n (decode q).1) (getNum n (decode q).2)

theorem num_ok (t : NumTm) (k : Nat) (h : num t < k) : getNum k (num t) = t := by
  induction t generalizing k <;> cases k <;> try omega
  all_goals simp only [num,getNum,decoded] at *
  all_goals congr 1 <;> first | apply_assumption <;> grind | grind

def readNum (k : Nat) := getNum (k+1) k
theorem readNum_ok (t : NumTm) : readNum (num t) = t := num_ok _ _ (Nat.lt_succ_self _)

def readTerm (k : Nat) : Tm :=
  match (decode k).1 with
  | 0 => .num (readNum (decode k).2)
  | s+1 => .setVar (SortTy.ofLevel s) (decode k).2

theorem readTerm_ok (t : Tm) : readTerm (term t) = t := by
  cases t <;> simp only [term,readTerm,decoded,sort_ok,readNum_ok]

def getForm : Nat → Nat → Fm
  | 0,_ => .bot
  | n+1,z =>
    let q := (decode z).2
    let v := (decode q).1
    let w := (decode q).2
    let s := SortTy.ofLevel v
    let x := readTerm (decode w).1
    let y := readTerm (decode w).2
    match (decode z).1 with
    | 0 => .bot
    | 1 => .eq s x y
    | 2 => .mem s x y
    | 3 => .neg (getForm n q)
    | 4 => .imp (getForm n v) (getForm n w)
    | 5 => .and (getForm n v) (getForm n w)
    | 6 => .or (getForm n v) (getForm n w)
    | 7 => .all s (getForm n w)
    | _ => .ex s (getForm n w)

theorem form_ok (a : Fm) (k : Nat) (h : form a < k) : getForm k (form a) = a := by
  induction a generalizing k <;> cases k <;> try omega
  all_goals simp only [form,getForm,decoded,sort_ok,readTerm_ok] at *
  all_goals congr 1 <;> first | apply_assumption <;> grind | grind

def readForm (k : Nat) := getForm (k+1) k
theorem readForm_ok (a : Fm) : readForm (form a) = a := form_ok _ _ (Nat.lt_succ_self _)

def readSeq (k : Nat) : Seq :=
  ⟨(unpack (decode k).1).map readForm,(unpack (decode k).2).map readForm⟩

theorem readList_ok (l : List Fm) : (l.map form).map readForm = l := by
  induction l <;> simp_all only [List.map_nil,List.map_cons,readForm_ok]

theorem readSeq_ok (s : Seq) : readSeq (sequent s) = s := by
  simp only [sequent,readSeq,decoded,unpack_pack,readList_ok]

def getAx : Nat → PAAxiom
 | 0 => .succNeZero
 | 1 => .succInj
 | 2 => .addZero
 | 3 => .addSucc
 | 4 => .mulZero
 | _ => .mulSucc

theorem ax_ok (a : PAAxiom) : getAx (axiomNo a) = a := by cases a <;> rfl

def getPf : Nat → Nat → Pf
  | 0,_ => .botL
  | n+1,z =>
    let d := (decode (decode z).2).1
    let pq := (decode (decode z).2).2
    let s := SortTy.ofLevel (decode d).1
    let u := (decode d).2
    let a := (decode u).1
    let b := (decode u).2
    match (decode z).1 with
    | 1 => .id (readForm d)
    | 2 => .botL
    | 3 => .wkL (readForm d) (getPf n (decode pq).1)
    | 4 => .wkR (readForm d) (getPf n (decode pq).1)
    | 5 => .ctrL (getPf n (decode pq).1)
    | 6 => .ctrR (getPf n (decode pq).1)
    | 7 => .unfocusL d (getPf n (decode pq).1)
    | 8 => .unfocusR d (getPf n (decode pq).1)
    | 9 => .cut (readForm d) (getPf n (decode pq).1) (getPf n (decode pq).2)
    | 10 => .negL (getPf n (decode pq).1)
    | 11 => .negR (getPf n (decode pq).1)
    | 12 => .impL (getPf n (decode pq).1) (getPf n (decode pq).2)
    | 13 => .impR (getPf n (decode pq).1)
    | 14 => .andL1 (readForm d) (getPf n (decode pq).1)
    | 15 => .andL2 (readForm d) (getPf n (decode pq).1)
    | 16 => .andR (getPf n (decode pq).1) (getPf n (decode pq).2)
    | 17 => .orL (getPf n (decode pq).1) (getPf n (decode pq).2)
    | 18 => .orR1 (readForm d) (getPf n (decode pq).1)
    | 19 => .orR2 (readForm d) (getPf n (decode pq).1)
    | 20 => .allL s (readForm a) (readTerm b) (getPf n (decode pq).1)
    | 21 => .allR s (readForm a) (readSeq b) (getPf n (decode pq).1)
    | 22 => .exR s (readForm a) (readTerm b) (getPf n (decode pq).1)
    | 23 => .exL s (readForm a) (readSeq b) (getPf n (decode pq).1)
    | 24 => .comp s (readForm u)
    | 25 => .ext (SortTy.ofLevel d)
    | 26 => .ind (readForm d)
    | 27 => .eqRefl s (readTerm u)
    | 28 => .eqSubst s (readTerm a) (readTerm (decode b).1) (readForm (decode b).2)
    | 29 => .pa (getAx d)
    | _ => .botL

theorem pf_ok (p : Pf) (k : Nat) (h : proof p < k) : getPf k (proof p) = p := by
  induction p generalizing k <;> cases k <;> try omega
  all_goals simp only [proof,node,getPf,decoded,sort_ok,readForm_ok,readSeq_ok,readTerm_ok,ax_ok] at *
  all_goals congr 1 <;> first | apply_assumption <;> grind | grind

def parse (x : Nat) : Option Pf :=
  let p := getPf (x+1) x
  if proof p = x then some p else none

theorem parse_ok (p : Pf) (x : Nat) : parse x = some p ↔ proof p = x := by
  constructor
  · unfold parse
    dsimp only
    split
    · intro e
      exact (Option.some.inj e) ▸ ‹proof _ = x›
    · simp
  · rintro rfl
    simp [parse,pf_ok _ _ (Nat.lt_succ_self _)]

theorem faithful {p q : Pf} (h : proof p = proof q) : p = q :=
  Option.some.inj (((parse_ok p _).mpr h).symm.trans ((parse_ok q _).mpr rfl))

def check (g x : Nat) : Option Seq := (parse x).bind (infer (Ctx.empty (g+2)))

theorem check_ok (g x : Nat) (s : Seq) :
    check g x = some s ↔ ∃ p : Pf, proof p = x ∧ infer (Ctx.empty (g+2)) p = some s := by
  simp only [check,Option.bind_eq_some_iff,parse_ok]

def checkRaw (x : Nat) := check (decode x).1 (decode x).2

theorem raw_ok (x : Nat) (s : Seq) :
    checkRaw x = some s ↔ ∃ g p, input g p = x ∧ infer (Ctx.empty (g+2)) p = some s := by
  rw [checkRaw,check_ok]
  constructor
  · rintro ⟨p,h,k⟩
    exact ⟨(decode x).1,p,by rw [input,h,encoded],k⟩
  · rintro ⟨g,p,rfl,k⟩
    exact ⟨p,by rw [input,decoded],by rw [input,decoded];exact k⟩

example : parse 0 = none := by decide
example : parse 1 = some (.id .bot) := by decide
example : parse 3 = some .botL := by decide
example : parse (node 2 1 0 0) = none := by decide
example : parse (node 2 0 1 0) = none := by decide
example : parse (node 2 0 0 1) = none := by decide

#print axioms pf_ok
#print axioms raw_ok
#print axioms faithful
end DescentReview.Read
