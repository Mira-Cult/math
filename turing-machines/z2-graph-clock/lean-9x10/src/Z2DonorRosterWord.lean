import Z2SingleDonorWord
namespace Z2DonorRosterWord
open Z2HeaderWave93Exact Z2HeaderCaller93Exact Z2DonorSchedule93Exact Z2DonorCreditOrdinal

def literal (j : Nat) (tail : List Nat) : List Nat :=
  match j with
  | 0 => 2::tail
  | j+1 => 3::paint j tail

def roster (j : Nat) : List (List Nat) → List Nat
  | [] => []
  | [w] => literal j w
  | w::v::ws => literal j w ++ 1::roster j (v::ws)

theorem plainOn {w} (p : PlainBody w) : TailOK true w := by
  induction w with
  | nil => exact .nil _
  | cons a w ih =>
    have pp : PlainBody w := fun x h=>p x (List.mem_cons_of_mem a h)
    rcases p a (by simp) with rfl|rfl
    · exact .slot (offOK true (ih pp))
    · exact .rod (ih pp)

theorem paintOK (j : Nat) {w} (p : PlainBody w) : TailOK false (paint j w) := by
  induction w generalizing j with
  | nil => exact .nil _
  | cons a w ih =>
    have pp : PlainBody w := fun x h=>p x (List.mem_cons_of_mem a h)
    rcases p a (by simp) with rfl|rfl
    · cases j with
      | zero => exact .credit (plainOn pp)
      | succ j => exact .slot (ih j pp)
    · exact .rod (ih j pp)

theorem literalOK (j : Nat) {w} (p : PlainBody w) : Body (literal j w) := by
  cases j with
  | zero => exact .new (plainOn p)
  | succ j => exact .earlier (paintOK j p)

theorem literalPass (j : Nat) {w} (p : PlainBody w) :
    ∃ m, pass .first (literal j w)=some (m,literal (j+1) w) := by
  cases j with
  | zero => exact ⟨_,newBody p⟩
  | succ j => exact oldBody j p

theorem rosterPassExact (j : Nat) (w : List Nat) (ws : List (List Nat))
    (p : ∀ x∈w::ws, PlainBody x) :
    Roster (roster j (w::ws)) ∧
      ∃ m, pass .first (roster j (w::ws))=some (m,roster (j+1) (w::ws)) := by
  induction ws generalizing w with
  | nil =>
    have q := p w (by simp)
    exact ⟨.last (literalOK j q),literalPass j q⟩
  | cons v vs ih =>
    have q := p w (by simp)
    obtain ⟨ok,m,h⟩ := ih v (fun x hx=>p x (List.mem_cons_of_mem w hx))
    obtain ⟨n,e⟩ := literalPass j q
    obtain ⟨f,u,r,_⟩ := firstBodyPass (literalOK j q)
    have hn : n = modeOf f := congrArg Prod.fst (Option.some.inj (e.symm.trans r))
    have sep : pass n (1::roster j (v::vs))=some (m,1::roster (j+1) (v::vs)) := by
      rw [hn]
      cases f <;> simp [pass,rule,h,modeOf]
    exact ⟨.more (literalOK j q) ok, m,passAppend e sep⟩

#print axioms rosterPassExact
end Z2DonorRosterWord
