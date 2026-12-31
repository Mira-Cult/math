import re, json, hashlib, argparse
from pathlib import Path
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description="Check or regenerate the printed main-theorem status table using final TeX labels.")
parser.add_argument("--write",action="store_true",help="write updated table and claim index; otherwise verify them")
args=parser.parse_args()
claims=[]
families={
  1: ('01-methodology', {
      "th:main":("Paper","Exact Turing-degree separation for comparisons of rank-omega trees."),
      "th:reader":("Paper","Structural reader comparison via decreasing labels."),
      "prop:one":("Paper","Uniform finite-bound obstruction after one reply."),
      "th:copy":("Paper","Computability depends on the presentation of omega+1."),
      "prop:cover":("Paper","Exact labelling criterion."),
      "prop:length":("Paper","Sharp controlled length bound."),
      "prop:list":("Paper","Bounded listing counterexample; generic library example is not this full PR-presentation theorem."),
      "prop:slice":("Paper","Initial-segment realization with stated presentation hypotheses."),
      "prop:sharp":("Paper","Matching upper and strategy lower bounds."),
      "prop:select":("Paper","No uniform effective exact rank selector."),
      "prop:private":("Paper","Finite private-work bound."),
      "prop:induction":("Paper","Weak-base witness implication."),
      "cor:segments":("Paper","Externally equal presentations with different provable segments."),
      "th:walsh":("Imported","Walsh's theorem (Article 1, exact cited locator)."),
      "prop:goodstein-separator":("Paper","Explicit fixed-norm separation of provably total functions."),
      "prop:ceiling-obstruction":("Paper","Unprovability of the whole exact ceiling."),
      "prop:grammar-obstruction":("Paper","Uniform closure grammar lies below the exact ceiling."),
      "prop:evaluator-obstruction":("Paper","No single internally typed cofinal evaluator."),
      "prop:orbit-comparison":("Paper","Extensional comparison undecidable."),
      "prop:majorant-obstruction":("Paper","No effective extensional majorant below ceiling."),
      "thm:rank-obstruction":("Paper","Low-rank diagonal obstruction to recursive labels."),
      "prop:limit-kind-obstruction":("Paper","No computable limit/successor dispatcher in fixed order type omega-cubed."),
  }),
  2: ('02-graded-clock',{
      "th:scale":("Partly checked",r"Clock equality, certified-order and compiled-reader comparisons: \ttt{Calibration.finite}, \ttt{omegaLimit}, \ttt{strictGrowth}. Unrestricted typed-reader equality: paper proof of Theorem 3.1."),
      "th:pra-contradiction":("Partly checked",r"Exact rootless numerical comparator endpoint (\ttt{Recode.descent}) and native fixed-grade matrices have historical strict Lean replay; paper describes recoding and invariant."),
      "cor:rank-selector":("Paper","Recursive exact reader-rank selector from a fixed primitive-recursive order, using search for source proofs."),
      "cor:master-rank-selector":("Paper","Single recursive exact reader selector from the primitive-recursive union order, retaining grade locality."),
      "cor:grade-roots":("Paper","Exact position of each grade root in the literal master history order, and rooted width-choice order type."),
      "th:controlled-pi2":("Paper","Controlled-reply arithmetic termination sentence for the fixed native driver, with exact theory boundary; checked native legality matrix as input."),
      "th:reader-rank":("Partly checked","Fixed-root and source reader components; arbitrary typed-dialogue exact supremum is a paper theorem."),
      "prop:clock-cal":("Checked core",r"\ttt{Levels.Zero.sameMeasure}, \ttt{Calibration.finite}, \ttt{strictGrowth}; matching rank comparisons, not tree identities."),
      "cor:spectrum":("Checked core",r"\ttt{allFiniteRanks}, \ttt{unionRanks} (actual all-natural-number order convention)."),
      "alg:thm:fixed-upper":("Partly checked","Independent fixed-root arithmetic marker comparison and accepted Stock proof-existence components; shared full paper argument."),
      "prop:stop":("Checked core",r"\ttt{Aperture.Graded.clockStops}, the actual universal machine."),
      "prop:read":("Checked core",r"\ttt{Target.funded}, \ttt{delivered}, \ttt{orderCap} on admitted source and computed width; no generic optimality."),
      "prop:internal":("Checked core",r"\ttt{Levels.Zero.two}, \ttt{original}; fixed-width literal proof existence, not a uniform materialized printer."),
      "th:arrow-floor":("Paper",r"Bare all-legal arrow-only $\varepsilon_0$ theorem; fixed-width PA with fresh predicate induction. Distinct from selected stored-fold protocol."),
      "th:arithmetic-policy":("Partly checked",r"\ttt{PAStock.transportedCompiler}, exact domain/cap/policy/receipt; the selected policy's $\varepsilon_0$ calibration and cofinal family are mathematical proofs."),
  }),
  3: ('03-left-distributive-charts',{
      "th:calintro":("Partly checked","Actual intrinsic rank components and fixed-root proof existence; current direct all-grade supremum is a paper theorem."),
      "alg:thm:main":("Partly checked","Compiled safe lifts and quotient exactness; concrete ordinal arithmetic interpretation in the paper."),
      "alg:thm:lift":("Checked core",r"\ttt{NativeLazyReceipt.Semantic.Good.lift}, given legal safe reserve and staircase premises."),
      "alg:thm:quotient":("Partly checked",r"\ttt{allCompiledStair}, \ttt{classProductExact}, \ttt{classMapCovers} for actual constructed classes."),
      "alg:thm:exp":("Partly checked",r"\ttt{compileGreatestType} with explicit ordinal-operation and valuation premises; no concrete ordinal-library instantiation claimed."),
      "alg:prop:marker-address":("Partly checked",r"\ttt{beforeCodeExact}, \ttt{localLiteralDescent}; quotient address identification in paper."),
      "alg:thm:fixed-upper":("Partly checked","Exact PR comparator and checked fixed-root Stock proof existence for explicit typed grammar; shared proof and quotient identification in paper."),
      "alg:thm:cal":("Partly checked","Direct intrinsic calibration paper proof, using exact typed source coverage and fixed-root evidence; historical paid-order endpoints distinct."),
      "alg:cor:intrinsic-block":("Paper","Computable intrinsic-block order, not a literal object-source selector."),
  }),
  4: ('04-collapsing-functions',{
      "th:shared":("Imported","Exact typed-reader and clock calibration from Article 2; corresponding kernel tree-rank roots listed above."),
      "th:legacycollapse":("Partly checked","History-based collapsing notation source compiler and local comparison checked; ordinal supremum and interpretation paper-level."),
      "th:orbitcal":("Paper","Pure ordinal grammar with exact all-grade cofinality, syntax-directed majorants and same-grade realization."),
      "th:orbit-exact":("Paper","Exact fair-orbit exponential of reader rank, with decreasing visible history positions."),
      "cor:orbit-spectrum":("Paper","Exact reader and pure-expression spectra; recursive selectors from fixed numerical and Cantor-list names."),
      "th:omega-fixedpoint":("Paper","Direct same-sort well-foundedness of the countable-index Buchholz term system, independently of pure transformer implementation."),
      "th:iterative":("Paper","Iterative generalized collapsing transformer on coherent nonzero index records; ordinary ordinal value and pure implementation."),
      "cor:orbit-beyond":("Paper",r"Explicit strict lower estimate $\psi_0(\varepsilon_{\Omega_\omega+1})<\alpha_2$, and iterated generalized collapse increases."),
      "th:orbitsyntax":("Paper","Recursive isomorphism to one PR-compared first-order position syntax; local comparison and normalized cofinal sequences, not a global well-order."),
      "th:orbitptyx":("Paper","Pure actions yield effective dilators and specified action transformers ptykes, with finite support laws."),
      "prop:rank-one-majorant":("Paper","Syntax-dependent effective decorated majorants necessarily overestimate at least one rank-one reader by an infinite value."),
      "prop:orbitobstruction":("Paper","Undecidability and extensional-majorant obstruction; see also Article 1."),
      "prop:continuation-substitution":("Paper","Exact continuation substitution profile; extensional comparison obstruction."),
      "th:collapsebound":("Partly checked","Exact finite marker construction and strict source comparisons are checked; literal terminal ordinal value is mathematical."),
      "th:clockcollapse":("Partly checked","Concrete effective source-step/marker comparator; no separate entire mathematical collapse calibration theorem in Lean."),
      "cor:clock-collapse-pra":("Paper","Raw clock-native collapse: literal PRA derivability from the original contradiction checker by prefix map and model completeness."),
      "th:uniform-z3":("Partly checked","Grade-zero checker projection and original source retained; class-table uniform WF at every grade is a paper proof."),
      "th:classical-collapse-prefix":("Paper","Classical collapsed initial segments; no exact kernel theorem assigned."),
      "th:buchholz-boundary":("Paper","Buchholz boundary, using cited collapsing inputs."),
      "cor:buchholz-prefix":("Paper","Boundary separator at the specified notation prefix."),
  }),
  5: ('05-reading-strategies',{
      "th:batch":("Paper","Minimum over every correct deterministic finite-batch strategy."),
      "th:single":("Paper","Exact individual-query minimum, including finite-to-limit boundary."),
      "th:effective-position":("Paper","Oracle-relative finite batch optimality on any computable copy of omega+1, equivalent to effective finite position map."),
      "th:effective-batch":("Paper","Exact oracle-relative batch dichotomy for the coded c.e. set example; individual-query optimum remains omega."),
      "th:recurrent":("Paper","Exact optimal chronology criterion."),
      "th:cofinal":("Paper","Cofinal family of actual certified orders, independent of the clock compiler."),
      "cor:spectra":("Paper","Exact minima spectra under the stated order convention."),
      "prop:private":("Paper","Bound when finite private work is counted; not a finite worst-case time cap."),
  }),
  6: ('06-parameter-free-readers',{
      "thm:positive":("Paper","Positive local-domain extension over all finite acyclic declarations; fixed-list bounds, finite-ID accessibility and effective labels."),
      "thm:id-label":("Paper","Effective labels on the paths of a supplied finite ID accessibility proof."),
      "thm:main":("Paper","Parameter-free reader calibration to the Buchholz ordinal; no exact checked endpoint claimed."),
      "thm:finite-levels":("Paper","Finite-level bounds between consecutive finite iterated-inductive-definition ordinals; no exact per-level upper equality claimed."),
  })
}
names={"theorem":"Thm.","corollary":"Cor.","proposition":"Prop."}
out=[r"\small", r"\begin{longtable}{@{}p{.23\linewidth}p{.16\linewidth}>{\raggedright\arraybackslash}p{.53\linewidth}@{}}",
     r"\caption{Status of the numbered main theorems, propositions and corollaries. Internal locators refer to the final article numbering.}\label{tab:status}\\",
     r"\toprule Article and result & Status & Scope or named witness\\ \midrule\endfirsthead",
     r"\toprule Article and result & Status & Scope or named witness\\ \midrule\endhead"]
missing=[]
for i,(folder,details) in families.items():
    source=(root/folder/"manuscript.tex").read_text()
    aux=(root/folder/"manuscript.aux").read_text()
    nums={label:num for label,num in re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{",aux)}
    for m in re.finditer(r"\\begin\{(theorem|proposition|corollary)\}",source):
        end=source.index(r"\end{"+m[1]+"}",m.end())
        chunk=source[m.end():end]
        labmatch=re.search(r"\\label\{([^}]+)\}",chunk[:300])
        if not labmatch:
            missing.append((i,m[1],chunk[:160]));continue
        label=labmatch[1]
        num=nums.get(label)
        if not num:
            missing.append((i,label,"no number"));continue
        status,scope=details.get(label,("UNASSESSED",label))
        if status=="UNASSESSED": missing.append((i,label,"unassessed"))
        out.append(f"Article {i}, {names[m[1]]}~{num} & {status} & {scope}"+r"\\[3pt]")
        claims.append({"id":f"{i}:{label}","article":i,"kind":m[1],"label":label,
                       "number":num,"source":folder+"/manuscript.tex",
                       "line":source.count("\n",0,m.start())+1,
                       "statement":chunk.strip(),"formalization_status":status,
                       "scope":scope,"source_sha256":hashlib.sha256(source.encode()).hexdigest()})
out += [r"Article 7, Prop.~1 & Paper & General trace-reduction lemma; the specific literal weak-base endpoints in Table~\ref{tab:roots} are checked separately.\\",
        r"\bottomrule\end{longtable}",r"\normalsize"]
if missing:
    raise SystemExit(f"Missing theorem labels / scope assignments: {missing}")
p=root/"07-formalization/manuscript.tex"
s=p.read_text()
updated=re.sub(r"% STATUS-TABLE-BEGIN.*?% STATUS-TABLE-END",lambda _: "% STATUS-TABLE-BEGIN\n"+"\n".join(out)+"\n% STATUS-TABLE-END",s,flags=re.S)
assert updated.count("% STATUS-TABLE-BEGIN")==1 and updated.count("% STATUS-TABLE-END")==1
if args.write:
    p.write_text(updated)
else:
    assert updated==s, "Theorem status table is stale: run --write after building Articles 1--6."
source=updated
m=re.search(r"\\begin\{proposition\}\[Formalizing a trace reduction\]",source)
end=source.index(r"\end{proposition}",m.end())
claims.append({"id":"7:prop:trace-reduction","article":7,"kind":"proposition","label":"prop:trace-reduction","number":"1",
               "source":"07-formalization/manuscript.tex","line":source.count("\n",0,m.start())+1,
               "statement":source[m.end():end].strip(),"formalization_status":"Paper",
               "scope":"General trace-reduction lemma; literal source-specific object-PRA endpoints checked separately.",
               "source_sha256":hashlib.sha256(source.encode()).hexdigest()})
index={"format":1,"scope":"Named main theorem, proposition and corollary statements; formalization status scoped in Article 7. Numbered technical lemmas retain local article numbering.","claims":claims}
j=json.dumps(index,ensure_ascii=False,indent=2)+"\n"
outpath=root/"claim-index.json"
if args.write:
    outpath.write_text(j)
else:
    assert outpath.read_text()==j, "Claim index is stale."
print(f"Verified {len(claims)} named main statements against source and TeX numbering.")
