import PRALogic.CompactSyntaxTable
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Object.Certificates.Compact.Tests

def simpleSyntax : SyntaxTables :=
  ⟨[.zero 0],[.op 0 []],[.eq 0 0,.bot],[[],[1]]⟩

def chain (depth : Nat) : PackedTable :=
  ⟨simpleSyntax,⟨.refl 0 0,[]⟩::(List.range depth).map
    (fun i=>⟨.symm 0 0 0,[i]⟩),depth,0,0⟩

def shared : PackedTable :=
  ⟨simpleSyntax,[⟨.refl 0 0,[]⟩,⟨.trans 0 0 0 0,[0,0]⟩],1,0,0⟩

example : (chain 30).check=true := by decide
example : shared.check=true := by decide
example : ({shared with root:=2}).check=false := by decide
example : ({shared with targetFormula:=1}).check=false := by decide
example : ({shared with rows:=[⟨.refl 0 0,[]⟩,⟨.symm 0 0 0,[2]⟩]}).check=false := by decide
example : ({shared with rows:=[⟨.refl 0 0,[]⟩,⟨.symm 0 0 0,[]⟩]}).check=false := by decide
example : ({shared with rows:=[⟨.refl 0 0,[]⟩,⟨.symm 1 0 0,[0]⟩],targetContext:=1}).check=false := by decide

-- A forward reference in each syntax sort, an invalid arity and a missing formula.
example : ({shared with syntaxTables:={simpleSyntax with programs:=[.comp 0 0 []]}}).check=false := by decide
example : ({shared with syntaxTables:={simpleSyntax with terms:=[.op 0 [0]]}}).check=false := by decide
example : ({shared with syntaxTables:={simpleSyntax with forms:=[.imp 0 0]}}).check=false := by decide
example : ({shared with syntaxTables:={simpleSyntax with programs:=[.succ]}}).check=false := by decide
example : ({shared with targetFormula:=5}).check=false := by decide

-- A real induction rule and its exact fresh-variable side condition.
def inductionTable : PackedTable :=
  ⟨⟨[.zero 0,.succ],[.op 0 [],.var 0,.var 1,.op 1 [2]],
      [.eq 1 1,.eq 2 2,.eq 0 0,.eq 3 3],[[],[1]]⟩,
    [⟨.refl 0 0,[]⟩,⟨.refl 1 3,[]⟩,⟨.induction 0 0 1 1,[0,1]⟩],2,0,0⟩

example : inductionTable.check=true := by decide
example : ({inductionTable with rows:=
  [⟨.refl 0 0,[]⟩,⟨.refl 1 3,[]⟩,⟨.induction 0 0 1 0,[0,1]⟩]}).check=false := by decide

-- A literal primitive recursion zero axiom through the shared PR table.
def recursionTable : PackedTable :=
  ⟨⟨[.zero 0,.proj 2 0,.recN 0 1],[.op 0 [],.op 2 [0]],[.eq 1 0],[[]]⟩,
    [⟨.recZ 0 0 1 [],[]⟩],0,0,0⟩

example : recursionTable.check=true := by decide
theorem chainSound : ∃ rs j,(chain 30).decode=some (rs,j) ∧ j.derivable :=
  (chain 30).sound (by decide)
theorem sharedSound : ∃ rs j p,shared.decode=some (rs,j) ∧
    (expandRows rs #[])[shared.root]?=some p ∧ Accepted p j :=
  shared.treeAgreement (by decide)

#print axioms chainSound
#print axioms sharedSound
end Aperture.PRA.Object.Certificates.Compact.Tests
