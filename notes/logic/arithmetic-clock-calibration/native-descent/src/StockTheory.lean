import StockConj
import ApertureDiagramAudited

/-! Global same-language derivation translation. Move the sole induction
    axiom to the right end of every antecedent, and replace a formula-
    induction leaf by its checked induction-free derivation. Logical
    rules, levels, substitution terms and eigenvariables are unchanged. -/
namespace Z3Source.Standard
open Diagram

def ambient (q : Seq) : Seq := ⟨q.ant ++ [setInd],q.suc⟩

theorem fixedLift (s : SortTy) : setInd.lift s 0 = setInd := by
  cases s with
  | nat => rfl
  | set x =>
    by_cases h : x = .nat
    · subst x;rfl
    · simp [setInd,setBody,member,indFormula,Fm.substSucc,Fm.memN,Fm.lift,Fm.subst,under,Tm.lift,Tm.subst,h]

theorem ambientLift (s : SortTy) (q : Seq) : (ambient q).lift s 0 = ambient (q.lift s 0) := by
  simp only [ambient,Seq.lift,List.map_append,List.map_cons,List.map_nil,fixedLift]

theorem ambientWf {c : Ctx} {q : Seq} (h : c.allows I = true) (w : q.wf c = true) :
    (ambient q).wf c = true := by
  simpa [ambient,Seq.wf,List.all_append,setIndFits h] using w

theorem appendInsert {l t : List Fm} {a : Fm} {i : Nat} (h : insertAt? i a l = some t) :
    insertAt? i a (l++[setInd]) = some (t++[setInd]) := by
  induction i generalizing l t with
  | zero => simp only [insertAt?,Option.some.injEq] at h;cases h;rfl
  | succ i ih =>
    cases l with
    | nil => simp [insertAt?] at h
    | cons b l =>
      simp only [insertAt?,Option.map_eq_some_iff] at h
      obtain ⟨t,e,rfl⟩ := h
      simp only [List.cons_append,insertAt?,ih e,Option.map_some]

def useAxiom (c : Ctx) : Pf → Pf
  | .id a => .unfocusL 1 (.wkL setInd (.id a))
  | .botL => .unfocusL 1 (.wkL setInd .botL)
  | .wkL a p => .wkL a (useAxiom c p)
  | .wkR a p => .wkR a (useAxiom c p)
  | .ctrL p => .ctrL (useAxiom c p)
  | .ctrR p => .ctrR (useAxiom c p)
  | .unfocusL k p => .unfocusL k (useAxiom c p)
  | .unfocusR k p => .unfocusR k (useAxiom c p)
  | .cut a p q => .cut a (useAxiom c p) (useAxiom c q)
  | .negL p => .negL (useAxiom c p)
  | .negR p => .negR (useAxiom c p)
  | .impL p q => .impL (useAxiom c p) (useAxiom c q)
  | .impR p => .impR (useAxiom c p)
  | .andL1 a p => .andL1 a (useAxiom c p)
  | .andL2 a p => .andL2 a (useAxiom c p)
  | .andR p q => .andR (useAxiom c p) (useAxiom c q)
  | .orL p q => .orL (useAxiom c p) (useAxiom c q)
  | .orR1 a p => .orR1 a (useAxiom c p)
  | .orR2 a p => .orR2 a (useAxiom c p)
  | .allL s a w p => .allL s a w (useAxiom c p)
  | .allR s a t p => .allR s a (ambient t) (useAxiom (c.push s) p)
  | .exR s a w p => .exR s a w (useAxiom c p)
  | .exL s a t p => .exL s a (ambient t) (useAxiom (c.push s) p)
  | .comp s a => .wkL setInd (.comp s a)
  | .ext s => .wkL setInd (.ext s)
  | .ind a =>
    if h : c.allows I = true ∧ a.wf (c.push .nat) = true then (Nd.schemaFromAxiom h.1 h.2).code
    else .botL
  | .eqRefl s w => .wkL setInd (.eqRefl s w)
  | .eqSubst s u v a => .unfocusL 2 (.wkL setInd (.eqSubst s u v a))
  | .pa a => .wkL setInd (.pa a)

theorem avoidsAxiom {c : Ctx} (p : Pf) : pure (useAxiom c p) = true := by
  induction p generalizing c <;> simp_all only [useAxiom,pure,Bool.and_self]
  next a =>
    split
    · rename_i u
      exact (Nd.schemaFromAxiom u.1 u.2).avoids
    · rfl

theorem checkAxiom {c : Ctx} {p : Pf} {q : Seq} (h : c.allows I = true)
    (e : infer c p = some q) : infer c (useAxiom c p) = some (ambient q) := by
  induction p generalizing c q with
  | id a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,w,setIndFits h,ambient,insertAt?]
  | botL =>
    simp only [infer,Option.some.injEq] at e
    subst q
    simp [useAxiom,infer,setIndFits h,ambient,insertAt?]
  | wkL a p ih | wkR a p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,z,w,ambient]
  | ctrL p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases x with _|⟨a,x⟩
    · simp [infer,v] at e
    rcases x with _|⟨b,x⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,z,w,ambient]
  | ctrR p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases y with _|⟨a,y⟩
    · simp [infer,v] at e
    rcases y with _|⟨b,y⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,z,w,ambient]
  | unfocusL k p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases x with _|⟨a,x⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,Option.map_eq_some_iff] at e
    obtain ⟨w,t,rfl⟩ := e
    simp [useAxiom,infer,z,ambient,appendInsert t]
  | unfocusR k p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases y with _|⟨a,y⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,Option.map_eq_some_iff] at e
    obtain ⟨w,t,rfl⟩ := e
    simp [useAxiom,infer,z,ambient,t]
  | cut a p l ih jh =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases inputs (infer c l) with n|⟨u,w,t⟩
    · simp [infer,n,v] at e
    rcases y with _|⟨b,y⟩
    · simp [infer,v,t] at e
    rcases u with _|⟨d,u⟩
    · simp [infer,v,t] at e
    have xx := ih h v
    have yy := jh h t
    simp only [infer,v,t,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨ab,⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := e
    simp [useAxiom,infer,xx,yy,ambient,ab]
  | negL p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases y with _|⟨a,y⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,Option.some.injEq] at e
    subst q
    simp [useAxiom,infer,z,ambient]
  | negR p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases x with _|⟨a,x⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,Option.some.injEq] at e
    subst q
    simp [useAxiom,infer,z,ambient]
  | impL p l ih jh =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases inputs (infer c l) with n|⟨u,w,t⟩
    · simp [infer,n,v] at e
    rcases y with _|⟨b,y⟩
    · simp [infer,v,t] at e
    rcases u with _|⟨d,u⟩
    · simp [infer,v,t] at e
    have xx := ih h v
    have yy := jh h t
    simp only [infer,v,t,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    simp [useAxiom,infer,xx,yy,ambient]
  | impR p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases x with _|⟨a,x⟩ <;> rcases y with _|⟨b,y⟩
    all_goals try (simp [infer,v] at e;done)
    have z := ih h v
    simp only [infer,v,Option.some.injEq] at e
    subst q
    simp [useAxiom,infer,z,ambient]
  | andL1 a p ih | andL2 a p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases x with _|⟨b,x⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,z,w,ambient]
  | andR p l ih jh =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases inputs (infer c l) with n|⟨u,w,t⟩
    · simp [infer,n,v] at e
    rcases y with _|⟨b,y⟩ <;> rcases w with _|⟨d,w⟩
    all_goals try (simp [infer,v,t] at e;done)
    have xx := ih h v
    have yy := jh h t
    simp only [infer,v,t,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    simp [useAxiom,infer,xx,yy,ambient]
  | orL p l ih jh =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases inputs (infer c l) with n|⟨u,w,t⟩
    · simp [infer,n,v] at e
    rcases x with _|⟨b,x⟩ <;> rcases u with _|⟨d,u⟩
    all_goals try (simp [infer,v,t] at e;done)
    have xx := ih h v
    have yy := jh h t
    simp only [infer,v,t,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    simp [useAxiom,infer,xx,yy,ambient]
  | orR1 a p ih | orR2 a p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases y with _|⟨b,y⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,z,w,ambient]
  | allL s a u p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases x with _|⟨b,x⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,eq,rfl⟩ := e
    simp [useAxiom,infer,z,w,eq,ambient]
  | exR s a u p ih =>
    rcases inputs (infer c p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    rcases y with _|⟨b,y⟩
    · simp [infer,v] at e
    have z := ih h v
    simp only [infer,v,needed,Option.some.injEq] at e
    obtain ⟨w,b,rfl⟩ := e
    simp [useAxiom,infer,z,w,b,ambient]
  | allR s a t p ih | exL s a t p ih =>
    rcases inputs (infer (c.push s) p) with n|⟨x,y,v⟩
    · simp [infer,n] at e
    have z := ih (by rwa [Ctx.allows_push]) v
    simp only [infer,v,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨⟨⟨w,m⟩,u⟩,j,rfl⟩ := e
    cases j
    simp only [useAxiom,infer,z,w,m,ambientWf h u,ambientLift,Bool.and_self,ite_true]
    simp [ambient]
  | comp s a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,setIndFits h,w,ambient]
  | ext s =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,setIndFits h,w,ambient]
  | ind a =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨⟨_,w⟩,rfl⟩ := e
    simpa only [useAxiom,dite_eq_left (show c.allows I = true ∧ a.wf (c.push .nat) = true from ⟨h,w⟩),
      ambient,List.nil_append] using (Nd.schemaFromAxiom h w).checks
  | eqRefl s u =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,setIndFits h,w,ambient]
  | eqSubst s u v a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,setIndFits h,w,ambient,insertAt?]
  | pa a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨w,rfl⟩ := e
    simp [useAxiom,infer,setIndFits h,w,ambient]

theorem equivalent {c : Ctx} {a : Fm} (h : c.allows I = true) (w : a.wf c = true) :
    (∃ p, infer c p = some ⟨[],[a]⟩) ↔
      (∃ p, pure p = true ∧ infer c p = some ⟨[setInd],[a]⟩) := by
  constructor
  · rintro ⟨p,e⟩
    exact ⟨useAxiom c p,avoidsAxiom p,checkAxiom h e⟩
  · rintro ⟨p,_,e⟩
    refine ⟨.cut setInd (.unfocusR 1 (.wkR a setProof)) p,?_⟩
    simp [infer,setIndFits h,acceptsSetInd h,w,e,insertAt?]

theorem replaceAxiom {c : Ctx} {a b x : Fm}
    (wa : a.wf c = true) (wb : b.wf c = true) (wx : x.wf c = true)
    (move : Nd c [b] a)
    (e : ∃ p, pure p = true ∧ infer c p = some ⟨[a],[x]⟩) :
    ∃ p, pure p = true ∧ infer c p = some ⟨[b],[x]⟩ := by
  obtain ⟨p,h,j⟩ := e
  refine ⟨.cut a (.unfocusR 1 (.wkR x move.code)) (.unfocusL 1 (.wkL b p)),?_,?_⟩
  · simp [pure,h,move.avoids]
  · simp [infer,wa,wb,wx,move.checks,j,insertAt?]

theorem equivalentConjunctive {c : Ctx} {a : Fm}
    (h : c.allows I = true) (w : a.wf c = true) :
    (∃ p, infer c p = some ⟨[],[a]⟩) ↔
      (∃ p, pure p = true ∧ infer c p = some ⟨[Nd.conjunctive],[a]⟩) := by
  rw [equivalent h w]
  exact ⟨replaceAxiom (setIndFits h) (Nd.conjunctiveFits h) w (Nd.curry h),
    replaceAxiom (Nd.conjunctiveFits h) (setIndFits h) w (Nd.uncurry h)⟩

#print axioms equivalentConjunctive

#print axioms checkAxiom
#print axioms equivalent

#print axioms avoidsAxiom
end Z3Source.Standard
