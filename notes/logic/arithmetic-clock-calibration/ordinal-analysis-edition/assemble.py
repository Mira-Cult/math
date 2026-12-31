"""Create linked research edition from individually rendered articles.
Run beside folders 01-methodology through 07-formalization.
Requires PyMuPDF. Each folder must contain manuscript.pdf.
"""
from pathlib import Path
import json, re, hashlib, fitz
ROOT=Path(__file__).resolve().parent
ARTICLES=[
("01-methodology","What Should an Ordinal Analysis Provide?",
 "The meaning of an ordinal analysis, from Goodstein and Gentzen to effective comparison."),
("02-graded-clock","The Graded Clock and the Ordinal of Finite-Order Arithmetic",
 "Universal graded clock, exact calibration and the arithmetic floor."),
("03-left-distributive-charts","Ordinal Ranks in Left-Distributive Binary-Tree Algebras",
 "Intrinsic chart orders, direct same-sort bounds and the algebraic rank theorem."),
("04-collapsing-functions","Pure Ordinal Operators and Collapsing Functions for Finite-Order Arithmetic",
 "Pure ordinal algebra, iterative collapse, fixed-position syntax and proof descent."),
("05-reading-strategies","Optimal Reading Strategies for Well-Ordering Problems",
 "Exact lower bounds on every correct strategy, batching and proof-producing readings."),
("06-parameter-free-readers","Parameter-Free Polymorphism and the Ordinal of Query Computations",
 "Restricted typed readers, positive extensions and conventional ordinal labels."),
("07-formalization","From Derivations to Ordinal Terms",
 "Exact theorem statements, source-transport dictionaries, and formalization status."),
]
out=fitz.open()
W,H=595.28,841.89
ink=(.05,.22,.29); muted=(.30,.34,.36); accent=(.55,.28,.15)
def textbox(p, rect, text, size=12, font="hebo", color=ink):
    if p.insert_textbox(fitz.Rect(*rect),text,fontsize=size,fontname=font,color=color,lineheight=1.24)<0:
        raise ValueError(f"text overflow: {text}")
def rule(p,y): p.draw_line(fitz.Point(58,y),fitz.Point(W-58,y),color=ink,width=.65)
p=out.new_page(width=W,height=H)
textbox(p,(58,68,W-58,105),"RESEARCH EDITION   /   DECEMBER 2026",11,"hebo",accent)
rule(p,114)
textbox(p,(58,182,W-58,375),"Ordinal Analysis\nof Finite-Order\nArithmetic",38,"hebo")
textbox(p,(60,400,W-60,465),"Clocks, algebras and ordinal operators",19,"hebo",muted)
textbox(p,(60,514,W-60,550),"Mira",20,"hebo")
textbox(p,(60,625,W-60,704),"Seven articles relating distinct constructions of the finite-order arithmetic ordinals, structural benchmarks and effective proof reductions.",14,"helv",muted)
textbox(p,(60,713,W-60,768),"Mira posed and directed the research. OpenAI assistants developed mathematical arguments, formalizations and the exposition; Claude and Gemini supplied reviews; Claude also contributed an introduction draft. Article 7 identifies the verification scope.",9,"helv",muted)
rule(p,773)
textbox(p,(58,786,W-58,812),"Collected manuscripts  |  Linked contents and individual article bookmarks",9,"helv",muted)
p=out.new_page(width=W,height=H)
textbox(p,(58,43,W-58,90),"Contents",27)
rule(p,90)
guide=fitz.open(ROOT/"frontmatter.pdf")
guide_pages=len(guide)
assert guide_pages>=1
textbox(p,(58,108,W-58,145),f"A Game That Measures Arithmetic: introduction and reading guide (pp. 3 to {2+guide_pages}). Each article has its own numbering.",11,"helv",muted)
out.insert_pdf(guide,links=True,annots=True)
toc=[[1,"Cover",1],[1,"Contents",2],[1,"A Game That Measures Arithmetic",3]]
for level,label,page in guide.get_toc():
    if page>0: toc.append([level+1,label,2+page])
for i,original in enumerate(guide):
    for ln in original.get_links():
        if ln["kind"]==fitz.LINK_NAMED and 0<=ln.get("page",-1)<len(guide):
            j=ln["page"]
            x,y=ln["to"]
            out[2+i].insert_link({"kind":fitz.LINK_GOTO,"from":ln["from"],
                                 "page":2+j,"to":fitz.Point(x,guide[j].rect.height-y)})
guide.close()
starts=[]; rows=[]
guide_rect=fitz.Rect(58,108,W-58,145)
out[1].insert_link({"kind":fitz.LINK_GOTO,"from":guide_rect,"page":2,"to":fitz.Point(0,0)})
for n,(folder,title,desc) in enumerate(ARTICLES,1):
    src=fitz.open(ROOT/folder/"manuscript.pdf")
    start=len(out); starts.append({"article":folder,"title":title,"page":start+1,"pages":len(src)})
    out.insert_pdf(src,links=True,annots=True)
    toc.append([1,title,start+1])
    for level,label,page in src.get_toc():
        if page>0: toc.append([level+1,label,start+page])
    rows.append((n,title,desc,start,len(src)))
    # pdfTeX emits named destinations; insert_pdf preserves URI links
    # but drops named destinations. Rebase those destinations explicitly.
    for i, original in enumerate(src):
        for ln in original.get_links():
            if ln["kind"] == fitz.LINK_NAMED and 0 <= ln.get("page", -1) < len(src):
                j=ln["page"]
                x,y=ln["to"]
                dest=fitz.Point(x,src[j].rect.height-y)
                out[start+i].insert_link({"kind":fitz.LINK_GOTO,"from":ln["from"],
                                          "page":start+j,"to":dest})
    src.close()
p=out[1]
for n,title,desc,start,count in rows:
    y=153+(n-1)*92
    textbox(p,(58,y,91,y+30),f"{n:02d}",16,"hebo",accent)
    textbox(p,(103,y,W-105,y+45),title,13,"hebo")
    textbox(p,(103,y+42,W-90,y+75),desc,10.5,"helv",muted)
    textbox(p,(W-91,y,W-56,y+26),str(start+1),14,"hebo")
    p.draw_line(fitz.Point(58,y+80),fitz.Point(W-58,y+80),color=(.78,.81,.82),width=.4)
    p.insert_link({"kind":fitz.LINK_GOTO,"from":fitz.Rect(58,y,W-55,y+78),"page":start,"to":fitz.Point(0,0)})
for row in starts:
    pg=out[row["page"]-1]
    # unobtrusive navigation in the top margin outside the article text
    x=pg.rect.width-94
    pg.insert_text((x,18),"Edition contents",fontsize=8,fontname="helv",color=ink)
    pg.insert_link({"kind":fitz.LINK_GOTO,"from":fitz.Rect(x,8,pg.rect.width-8,24),"page":1,"to":fitz.Point(0,0)})
# Use actual TeX labels and recorded pages for cross-article theorem,
# section and appendix references where a printed locator is present.
# Citations remaining in standalone articles have immutable URI links.
locators={}
for n,row in enumerate(starts,1):
    base=row["page"]-1
    aux=(ROOT/row["article"]/"manuscript.aux").read_text()
    for m in re.finditer(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}\{",aux):
        key,num,local=m.groups()
        if not re.fullmatch(r"(?:[A-Z]|\d+)(?:\.\d+)*",num): continue
        endline=aux.find("\n",m.end())
        line=aux[m.start():endline if endline!=-1 else len(aux)]
        if "{theorem." in line or "{proposition." in line or "{lemma." in line or "{corollary." in line:
            for word in ("Theorem","Theorems","Thm.","Proposition","Propositions","Prop.","Corollary","Corollaries","Cor.","Lemma","Lemmas","Lem."):
                locators[(n,word+" "+num)]=base+int(local)-1
        elif "{section." in line or "{subsection." in line or "{appendix." in line:
            for word in ("Section","Sec.","Appendix","Appendices","§"):
                locators[(n,word+" "+num)]=base+int(local)-1
    for m in re.finditer(r"\\contentsline \{(?:section|subsection)\}\{\\numberline \{([^}]+)\}[^\n]*?\}\{(\d+)\}\{(?:section|subsection|appendix)\.",aux):
        num,local=m.groups()
        if re.fullmatch(r"(?:[A-Z]|\d+)(?:\.\d+)*", num):
            for word in ("Section","Sec.","Appendix","Appendices","§"):
                locators[(n,word+" "+num)]=base+int(local)-1
crosslinks=[]
occupied={}
def insert_once(page,j,n,rect,target,phrase):
    known=occupied.setdefault(j,[link["from"] for link in page.get_links()])
    if any(rect.intersects(prev) for prev in known):
        return
    page.insert_link({"kind":fitz.LINK_GOTO,"from":rect,
                       "page":target,"to":fitz.Point(0,0)})
    known.append(rect)
    crosslinks.append((j,n,rect,target,phrase))
# Links from the guide plus all articles. Long locator phrases take
# priority, so generic article links cannot overwrite exact destinations.
for j in range(2,len(out)):
    source=next((i for i,row in enumerate(starts,1)
                 if row["page"]-1 <= j < row["page"]-1+row["pages"]),0)
    page=out[j]
    raw_text=re.sub(r"(?<=[A-Za-z])-\s+(?=[A-Za-z])","",page.get_text())
    actual_text=" ".join(raw_text.split())
    for n,row in enumerate(starts,1):
        if n==source: continue
        phrases=[(f"Article {n}, {loc}",target) for (m,loc),target in locators.items() if m==n]
        phrases += [(f"Article {n}, {loc}",target) for (m,loc),target in locators.items() if m==n and loc.startswith("Appendices")]
        for phrase,target in sorted(set(phrases),key=lambda x:-len(x[0])):
            if phrase not in actual_text: continue
            for rect in page.search_for(phrase):
                insert_once(page,j,n,rect,target,phrase)
        for phrase in (f"Article {n} of this edition",f"Article {n}"):
            if phrase not in actual_text: continue
            for rect in page.search_for(phrase):
                insert_once(page,j,n,rect,row["page"]-1,phrase)
out.set_toc(toc)
out.set_metadata({"title":"Ordinal Analysis of Finite-Order Arithmetic","author":"Mira","subject":"Research edition: operational, algebraic and collapsing representations"})
out.save(ROOT/"ordinal-analysis-research-edition.pdf",garbage=4,deflate=True)
check=fitz.open(ROOT/"ordinal-analysis-research-edition.pdf")
assert all(q.get_text().strip() for q in check)
links=[link for pg in check for link in pg.get_links()]
assert all(0<=link["page"]<len(check) for link in links if link["kind"]==fitz.LINK_GOTO)
for j,n,rect,target,phrase in crosslinks:
    assert any(link["kind"]==fitz.LINK_GOTO and link["page"]==target and link["from"].intersects(rect) for link in check[j].get_links()), (j,n,target)
# Verify each included article's extracted page text against its
# standalone source (first pages have the added navigation header).
for row in starts:
    src=fitz.open(ROOT/row["article"]/"manuscript.pdf")
    for i,orig in enumerate(src):
        rendered=check[row["page"]-1+i].get_text()
        if i==0: rendered=rendered.replace("Edition contents\n","")
        assert rendered.strip()==orig.get_text().strip(), (row["article"],i)
    src.close()
receipt={"article_crosslinks":len(crosslinks),"precise_crosslinks":sum(len(phrase.split(","))>1 for _,_,_,_,phrase in crosslinks),
         "pages":len(check),"bookmarks":len(check.get_toc()),"links":len(links),
         "guide_pages":guide_pages,"articles":starts,
         "source_sha256":{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                           for p in [ROOT/"frontmatter.tex",ROOT/"assemble.py",ROOT/"build.sh",ROOT/"check-theorem-status.py",ROOT/"claim-index.json"]+
                           [ROOT/row["article"]/"manuscript.tex" for row in starts]},
         "pdf_sha256":hashlib.sha256((ROOT/"ordinal-analysis-research-edition.pdf").read_bytes()).hexdigest()}
(ROOT/"render-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,indent=2))
