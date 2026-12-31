import ParameterFreeReadersCoding.DomainArithmetic
import ParameterFreeReadersCoding.BoundConclusionProof

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- Word domain with an arbitrary formula S on principal codes. It
uses only the literal legality and membership graph predicates. -/
def wordMembersAt (S : Formula) (k v : Nat) : Formula :=
  .all (.imp (memberAtom (.var 0) (.var (v+1))) (unaryAt S (k+1) 0))

def wordDomain (S : Formula) : Formula :=
  (legalAtom (.var 0)).conj (wordMembersAt S 1 0)

def wordDomainAt (S : Formula) (k v : Nat) : Formula :=
  (legalAtom (.var v)).conj (wordMembersAt S k v)

theorem unaryWordDomain (S : Formula) (k v : Nat) :
    unaryAt (wordDomain S) k v=wordDomainAt S k v := by
  unfold unaryAt wordDomain wordDomainAt Formula.conj Formula.neg wordMembersAt legalAtom memberAtom
  simp only [Formula.rename,Argument.rename,List.map_cons,List.map_nil,unaryMap,liftRen]
  have h : (unaryAt S 2 0).rename (liftRen (unaryMap k v))=unaryAt S (k+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro i; change (i+k)+1=i+(k+1); omega
  rw [h]

namespace ScopedProof

def wordMemberAt {Γ S k v n : _} (h : ScopedProof Γ (wordMembersAt S k v) n)
    (i : Nat) (hi : i<n) :
    ScopedProof Γ (.imp (memberAtom (.var i) (.var v)) (unaryAt S k i)) n := by
  have h' := allE i hi (show ScopedProof Γ (.all (.imp (memberAtom (.var 0) (.var (v+1))) (unaryAt S (k+1) 0))) n from h)
  have e : (.imp (memberAtom (.var 0) (.var (v+1))) (unaryAt S (k+1) 0) : Formula).inst i =
      .imp (memberAtom (.var i) (.var v)) (unaryAt S k i) := by
    unfold Formula.inst
    simp only [Formula.rename,memberAtom,Argument.rename,List.map_cons,List.map_nil,instRen]
    rw [← Formula.inst,unaryAtInst]
    rfl
  rw [e] at h'
  exact h'

end ScopedProof

def domainPrefixDNE1 : Formula := .all (.all (dneStatement (legalAtom (.var 0))))
def domainPrefixDNE2 (S : Formula) : Formula :=
  .all (.all (dneStatement (wordMembersAt S 2 0)))

def domainPrefixContext (S : Formula) : List Formula :=
  [domainPrefixLegalStatement,domainPrefixMemberStatement,domainPrefixDNE1,domainPrefixDNE2 S]

def domainPrefixConclusion (S : Formula) : Formula :=
  .all (.all (.imp (prefixAtom (.var 1) (.var 0))
    (.imp (wordDomainAt S 2 0) (wordDomainAt S 2 1))))

namespace ScopedProof

/-- Literal proof of arbitrary principal-family domain preservation
under actual native word prefix. The two arithmetic structural
theorems and the explicit DNE instances are its only premises. -/
def domainPrefixProof (S : Formula) :
    ScopedProof (domainPrefixContext S) (domainPrefixConclusion S) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := domainPrefixContext S
  let H := prefixAtom (.var 1) (.var 0)
  let Γz := wordDomainAt S 2 0::H::(Γ.map Formula.shift).map Formula.shift
  change ScopedProof Γz (wordDomainAt S 2 1) 2
  let lift2 {q} (h : ScopedProof Γ (.all (.all q)) 0) : ScopedProof Γz q 2 :=
    weakenLeft (weakenLeft (openShifted (openShifted h)))
  have hdL : ScopedProof Γz (dneStatement (legalAtom (.var 0))) 2 :=
    lift2 (show ScopedProof Γ domainPrefixDNE1 0 from .hypMem (by simp [Γ,domainPrefixContext]))
  have hdM : ScopedProof Γz (dneStatement (wordMembersAt S 2 0)) 2 :=
    lift2 (show ScopedProof Γ (domainPrefixDNE2 S) 0 from .hypMem (by simp [Γ,domainPrefixContext]))
  have hL : ScopedProof Γz (.imp H (.imp (legalAtom (.var 0)) (legalAtom (.var 1)))) 2 :=
    lift2 (show ScopedProof Γ domainPrefixLegalStatement 0 from .hypMem (by simp [Γ,domainPrefixContext]))
  have hMember : ScopedProof Γz (.all (.imp (prefixAtom (.var 2) (.var 1))
      (.imp (memberAtom (.var 0) (.var 2)) (memberAtom (.var 0) (.var 1))))) 2 :=
    lift2 (show ScopedProof Γ domainPrefixMemberStatement 0 from .hypMem (by simp [Γ,domainPrefixContext]))
  have hD : ScopedProof Γz ((legalAtom (.var 0)).conj (wordMembersAt S 2 0)) 2 := .hyp 0 rfl
  have hP : ScopedProof Γz H 2 := .hyp 1 rfl
  change ScopedProof Γz ((legalAtom (.var 1)).conj (wordMembersAt S 2 1)) 2
  apply conjI
  · exact .impE (.impE hL hP) (conjLeft hdL hD)
  · apply ScopedProof.allI
    apply ScopedProof.impI
    let Γp := memberAtom (.var 0) (.var 2)::Γz.map Formula.shift
    change ScopedProof Γp (unaryAt S 3 0) 3
    have hm := weakenLeft (q:=memberAtom (.var 0) (.var 2)) (openShifted hMember)
    have hz : ScopedProof Γp (.imp (memberAtom (.var 0) (.var 1)) (unaryAt S 3 0)) 3 :=
      weakenLeft (openShifted (conjRight hdM hD))
    exact .impE hz (.impE (.impE hm (weakenLeft (shift hP))) (.hyp 0 rfl))

end ScopedProof

def domainExtensionDNE (S : Formula) : Formula :=
  allFour (dneStatement (wordMembersAt S 4 0))
def domainExtensionContext (S : Formula) : List Formula :=
  [domainExtensionMemberStatement,domainExtensionDNE S]
def domainExtensionConclusion (S : Formula) : Formula :=
  allFour (.imp (wordDomainAt S 4 0)
    (.imp (.atom 0 [.lit 7,.var 3,.var 2,.var 1,.var 0]) (unaryAt S 4 2)))

namespace ScopedProof

/-- Literal member hypothesis for a smaller principal obtained from
the actual prefix-extension graph and the arbitrary-family word domain. -/
def domainExtensionProof (S : Formula) :
    ScopedProof (domainExtensionContext S) (domainExtensionConclusion S) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := domainExtensionContext S
  let E := Formula.atom 0 [.lit 7,.var 3,.var 2,.var 1,.var 0]
  let Γ' := E::wordDomainAt S 4 0::(((Γ.map Formula.shift).map Formula.shift).map Formula.shift).map Formula.shift
  change ScopedProof Γ' (unaryAt S 4 2) 4
  let lift4 {q} (h : ScopedProof Γ (allFour q) 0) : ScopedProof Γ' q 4 :=
    weakenLeft (weakenLeft (openShifted (openThree h)))
  have hd : ScopedProof Γ' (dneStatement (wordMembersAt S 4 0)) 4 :=
    lift4 (show ScopedProof Γ (domainExtensionDNE S) 0 from .hypMem (by simp [Γ,domainExtensionContext]))
  have hmem : ScopedProof Γ' (.imp E (memberAtom (.var 2) (.var 0))) 4 :=
    lift4 (show ScopedProof Γ domainExtensionMemberStatement 0 from .hypMem (by simp [Γ,domainExtensionContext]))
  have hD : ScopedProof Γ' ((legalAtom (.var 0)).conj (wordMembersAt S 4 0)) 4 := .hyp 1 rfl
  have hM := wordMemberAt (conjRight hd hD) 2 (by decide)
  exact .impE hM (.impE hmem (.hyp 0 rfl))

end ScopedProof

#print axioms ScopedProof.domainPrefixProof
#print axioms ScopedProof.domainExtensionProof

end ParameterFreeReaders.ObjectID
