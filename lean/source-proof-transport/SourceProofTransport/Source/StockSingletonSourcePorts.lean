import SourceProofTransport.Source.StockIndOriginalGuardTable

/-! Generic positive admission of singleton-result Stock source leaves. -/
namespace StockSingletonSourcePorts
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockIndOriginalGuardTable

def singleton : Rule → Bool
  | .eqSubst .. => false
  | _ => true

def row (p : Nat) (ν : Names) (a : Fm) : Port :=
  ⟨p,.result,.right 0,neg (form ν a)⟩

def rows (N : Cursor) (a : Fm) : List Port :=
  let guards := guardPorts N
  guards ++ [row guards.length (nominal N.binders) a]

theorem issuedAt (R : Root) (path : Site) (N : Cursor) (k : Rule) (a : Fm)
    (h : asRule N.proof = some k) (o : singleton k = true) :
    let q : Seq := ⟨[],[a]⟩
    let ps := rows N a
    let C := StockNominalShells.bracket (nominal N.binders) N.ctx q
    reserveAt R path N q =
      if ps.map Port.row = C ∧ ps.map Port.index = List.range C.length then
        some ⟨R,path,N.targetPath,N.binders,N.ctx,k,q,ps,C⟩
      else none := by
  cases k <;> simp_all [singleton,reserveAt,rows,row]

theorem guardSign {N : Cursor} {p : Port} (hm : p ∈ guardPorts N) :
    ∃ s i, p.coordinate = .guard s i := by
  unfold guardPorts at hm
  obtain ⟨⟨⟨t,i⟩,j⟩,_,rfl⟩ := List.mem_map.mp hm
  exact ⟨t,i,rfl⟩

theorem notSideGuard (N : Cursor) (j : Nat) :
    (guardPorts N).find? (fun x => decide (x.coordinate = .right j)) = none := by
  apply List.find?_eq_none.mpr
  intro p here
  obtain ⟨s,i,m⟩ := guardSign here
  simp [m]

structure View (r : Request) (a : Fm) : Prop where
  table : Table r
  last : ∃ p, r.ports.getLast? = some p ∧
    (r.ports.find? (fun x => decide (x.coordinate = .right 0))) = some p ∧
    p.source = .result ∧ p.coordinate = .right 0 ∧ p.row = neg (form (nominal r.scope) a) ∧
    r.target[p.index]? = some p.row

theorem source {R : Root} {path : Site} (s : Sealed R path) (a : Fm)
    (one : singleton s.request.rule = true)
    (out : s.request.originalSequent = ⟨[],[a]⟩) : View s.request a := by
  obtain ⟨N,q,S,I,V⟩ := StockTheorySourceView.ownView s
  have Q : q = ⟨[],[a]⟩ := V.originalSequent.symm.trans out
  subst q
  let r := s.request
  let ps := rows N a
  let p := row (guardPorts N).length (nominal N.binders) a
  let C := StockNominalShells.bracket (nominal N.binders) N.ctx ⟨[],[a]⟩
  have obs : reserveAt R path N ⟨[],[a]⟩ = some r := by
    have e := s.issued
    unfold reserve at e
    rw [S] at e
    change (infer N.ctx N.proof).bind (reserveAt R path N) = _ at e
    rwa [I] at e
  rw [issuedAt R path N r.rule a V.sourceRule one] at obs
  change (if ps.map Port.row = C ∧ ps.map Port.index = List.range C.length then
    some (Request.mk R path N.targetPath N.binders N.ctx r.rule ⟨[],[a]⟩ ps C) else none) = some r at obs
  split at obs
  · rename_i good
    have R' := Option.some.inj obs
    have ep : r.ports = ps := (congrArg Request.ports R').symm
    have eC : r.target = C := (congrArg Request.target R').symm
    have T : Table r := by
      refine ⟨by rw [ep,eC]; exact good.1,by rw [ep,eC]; exact good.2,?_,?_⟩
      · intro x at' t i key
        rw [ep] at at'
        change x ∈ guardPorts N ++ [p] at at'
        rcases List.mem_append.mp at' with fromGuard | fromTail
        · rw [V.scope]
          exact sign fromGuard key
        · have eq := List.mem_singleton.mp fromTail
          rw [eq] at key
          cases key
      · intro t i allow index
        rw [V.context] at allow index
        obtain ⟨y,M,Y⟩ := boxed N t i allow index
        exact ⟨y,by rw [ep]; exact List.mem_append_left [p] M,Y⟩
    have last : r.ports.getLast? = some p := by rw [ep]; simp [ps,rows,p]
    have m : p ∈ r.ports := by rw [ep]; exact List.mem_append_right _ (List.Mem.head _)
    have face : p.row = neg (form (nominal r.scope) a) := by rw [V.scope]; rfl
    have find : (r.ports.find? (fun x => decide (x.coordinate = .right 0))) = some p := by
      rw [ep,show ps = guardPorts N ++ [p] from rfl,List.find?_append,notSideGuard]
      rfl
    exact ⟨T,p,last,find,rfl,rfl,face,(physical T m).2⟩
  · contradiction

end StockSingletonSourcePorts
