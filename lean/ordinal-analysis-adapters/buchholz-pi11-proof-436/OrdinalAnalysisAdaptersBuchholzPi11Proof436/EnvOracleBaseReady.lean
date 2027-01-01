import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LookupEquivReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Numeric ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphBody graphFunctional)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem envLiteralTransportReplace (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (l : EnvLiteral) (b : Bool)
    (j : Nat) (W : Formula) (pre post : List NTerm) (v w : NTerm) {Γ : Sequent}
    (d : Candidates.ND.Derives B truth Γ ((l.form b (pre++[v]++post)).replace j W))
    (deq : Candidates.ND.Derives B truth Γ (.arith eqSymbol [v,w] true))
    (hd : PRAReady history op d) (he : PRAReady history op deq) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.envLiteralTransportReplace eqSymbol hEq l b j W pre post v w d deq) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.envLiteralTransportReplace
  apply Candidates.useSequent_ready
  · apply PRAReady.weaken
    repeat' first | apply PRAReady.equalityTransport | strip_ready_cast | strip_ready_id | rfl | rw [replaceAtEnv] | simp only [Formula.at,EnvLiteral.formSubst,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,PRSource.NTerm.shiftAt,List.append_assoc,List.map_id_fun] | rw [show (fun x : NTerm=>x)=id from rfl,List.map_id] | simp only [show ∀ z : NTerm,(NTerm.var 0).subst (argSub z)=z from fun _=>rfl,List.map_id_fun] | rw [show (fun x : NTerm=>x)=id from rfl,List.map_id]
  · intro a ha
    split
    · subst a;exact hd
    · rename_i hne
      have h := List.mem_singleton.mp ((List.mem_cons.mp ha).resolve_left hne)
      subst a;exact he

theorem envLiteralTransport (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (l : EnvLiteral) (b : Bool)
    (pre post : List NTerm) (v w : NTerm) {Γ : Sequent}
    (d : Candidates.ND.Derives B truth Γ (l.form b (pre++[v]++post)))
    (deq : Candidates.ND.Derives B truth Γ (.arith eqSymbol [v,w] true))
    (hd : PRAReady history op d) (he : PRAReady history op deq) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.envLiteralTransport eqSymbol hEq l b pre post v w d deq) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.envLiteralTransport
  apply Candidates.useSequent_ready
  · apply PRAReady.weaken
    repeat' first | apply PRAReady.equalityTransport | strip_ready_cast | strip_ready_id | rfl | simp only [Formula.at,EnvLiteral.formSubst,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,PRSource.NTerm.shiftAt,List.append_assoc,List.map_id_fun] | rw [show (fun x : NTerm=>x)=id from rfl,List.map_id] | simp only [show ∀ z : NTerm,(NTerm.var 0).subst (argSub z)=z from fun _=>rfl,List.map_id_fun] | rw [show (fun x : NTerm=>x)=id from rfl,List.map_id]
  · intro a ha
    split
    · subst a;exact hd
    · rename_i hne
      have h := List.mem_singleton.mp ((List.mem_cons.mp ha).resolve_left hne)
      subst a;exact he

theorem consLookupProof (parity : PRSource.GraphParity truth) (xs : List Nat) (e e' n : NTerm) (σ : Nat→NTerm)
    {Γ : Sequent} (hG : Candidates.ND.Derives B truth Γ (graphAtom envConsPR [n,e] e'))
    (hOld : ∀ i∈bindFree xs,Candidates.ND.Derives B truth Γ (lookup e σ i)) (i : Nat) (hi : i∈xs)
    (hGr : PRAReady history op hG) (hOldr : ∀ i hi,PRAReady history op (hOld i hi)) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.consLookupProof parity xs e e' n σ hG hOld i hi) := by
  cases i with
  | zero=>
    unfold ParameterFreeReaders.Buchholz.ID.ND.consLookupProof
    apply Candidates.useSequent_ready
    · apply envLookupZero
    · intro a ha; have h:=List.mem_singleton.mp ha;subst a;exact hGr
  | succ i=>
    unfold ParameterFreeReaders.Buchholz.ID.ND.consLookupProof
    apply Candidates.useSequent_ready
    · apply envLookupSucc
    · intro a ha
      split
      · subst a;exact hGr
      · rename_i hne
        have h:=List.mem_singleton.mp ((List.mem_cons.mp ha).resolve_left hne)
        subst a;exact hOldr _ _
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
#print axioms ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady.envLiteralTransportReplace
#print axioms ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady.consLookupProof
