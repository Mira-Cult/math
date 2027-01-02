#!/usr/bin/env python3
"""Generate the separately printable theorem-to-source table from the canonical claim index.

Example:
  python generate-status.py --index /path/to/claim-index.json \
    --edition-url https://github.com/OWNER/REPO/blob/REVISION/PATH \
    --output formalization-supplement.tex
The edition URL is the GitHub blob directory containing the source index.
The script neither infers nor upgrades formalization status.
"""
import argparse
import json
import re
from pathlib import Path
from urllib.parse import quote

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--index', type=Path, required=True)
parser.add_argument('--edition-url', required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
data = json.loads(args.index.read_text(encoding='utf-8'))
claims = data['claims']
statuses = {'Checked core': 'Checked core', 'Partly checked': 'Partial',
            'Paper': 'Paper', 'Imported': 'Imported'}
assert len({c['id'] for c in claims}) == len(claims), 'Duplicate claim ID'
assert all(c['formalization_status'] in statuses for c in claims), 'Unknown formalization status'
assert all(c['scope'].strip() for c in claims), 'Empty scope'
assert args.edition_url.startswith('https://'), 'Expected a resolvable HTTPS edition source directory'
base = args.edition_url.rstrip('/')
ESC = dict(zip('\\{}$&#_%^~', (
    r'\textbackslash{}', r'\{', r'\}', r'\$', r'\&', r'\#', r'\_', r'\%',
    r'\textasciicircum{}', r'\textasciitilde{}')))
UNICODE = {'ω':r'\ensuremath{\omega}', 'ε':r'\ensuremath{\varepsilon}',
           'α':r'\ensuremath{\alpha}', 'γ':r'\ensuremath{\gamma}', 'β':r'\ensuremath{\beta}',
           'Γ':r'\ensuremath{\Gamma}', 'Ω':r'\ensuremath{\Omega}',
           'ψ':r'\ensuremath{\psi}', 'Π':r'\ensuremath{\Pi}', 'Σ':r'\ensuremath{\Sigma}',
           '≤':r'\ensuremath{\le}', '≥':r'\ensuremath{\ge}', '≠':r'\ensuremath{\ne}',
           '→':r'\ensuremath{\to}', '↔':r'\ensuremath{\leftrightarrow}',
           '∧':r'\ensuremath{\wedge}', '∀':r'\ensuremath{\forall}', '∃':r'\ensuremath{\exists}',
           '∈':r'\ensuremath{\in}', '∪':r'\ensuremath{\cup}', '×':r'\ensuremath{\times}',
           '₀':r'\ensuremath{{}_0}', '₁':r'\ensuremath{{}_1}', '₂':r'\ensuremath{{}_2}',
           '₃':r'\ensuremath{{}_3}', '¹':r'\ensuremath{{}^1}', '²':r'\ensuremath{{}^2}',
           'ν':r'\ensuremath{\nu}', '³':r'\ensuremath{{}^3}',
           '∞':r'\ensuremath{\infty}', '∅':r'\ensuremath{\varnothing}'}
def tex(s):
    return ''.join(ESC.get(c, UNICODE.get(c, c)) for c in s)
def href(url, label):
    # hyperref reads a literal URL argument; these two characters need TeX quoting.
    assert url.startswith('https://'), url
    return r'\href{' + url.replace('%',r'\%').replace('#',r'\#') + '}{' + tex(label) + '}'
def stmt_url(c):
    return base + '/' + quote(c['source'], safe='/') + '#L' + str(c['line'])
head = r"""\PassOptionsToPackage{expansion=false}{microtype}
\documentclass[11pt]{article}
\usepackage[a4paper,hmargin=19mm,vmargin=21mm]{geometry}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,booktabs,array,longtable,microtype}
\usepackage[colorlinks=true,urlcolor=blue,linkcolor=blue]{hyperref}
\hypersetup{pdftitle={Ordinal Analysis: Formalization Scope Supplement},pdfauthor={Mira}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{4pt}
\setlength{\LTpre}{4pt}
\setlength{\LTpost}{6pt}
\setlength{\tabcolsep}{5pt}
\setlength{\emergencystretch}{2em}
\raggedbottom
\begin{document}
\begin{center}
{\Large\bfseries Ordinal Analysis of Finite-Order Arithmetic}\\[3pt]
{\large Formalization scope supplement}\\[3pt]
Mira \quad January 2027
\end{center}
This companion is the printable crosswalk for the edition's indexed main
statements. The table is generated directly from the canonical claim index.
The statement links open the exact source locator, and the witness links
open the associated source or reference. The scope column is decisive;
it records the precise correspondence rather than inferring a stronger
result from a theorem or module name.

\textbf{Checked core:} a checked formal counterpart of the central claim
at the stated scope (not a blanket audit of every clause).
\textbf{Partial:} checked components, with the remaining formal
correspondence identified.
\textbf{Paper:} a mathematical proof in the edition or its cited
supporting proof, without a checked counterpart for the stated claim.
\textbf{Imported:} an explicitly cited external mathematical theorem.
These classifications concern the formalization correspondence, not
the mathematical truth of the statement or the quality of its proof.
"""
head += '\n' + href(base+'/claim-index.json','Canonical claim index') + ' · ' + href(base+'/EVIDENCE.md','Evidence table') + ' · ' + href(base+'/LEAN-WITNESSES.md','Individual Lean witnesses') + '.\n'
out = [head]
article = None
for c in claims:
    a = c['article']
    if a != article:
        if article is not None:
            out.append(r'\bottomrule\end{longtable}')
        title = 'Introduction' if a == 0 else f'Article {a}'
        out.append(r'\ifdim\dimexpr\pagegoal-\pagetotal\relax<12\baselineskip\clearpage\fi' + '\n' + r'\section*{' + tex(title) + '}')
        out.append(r'\begin{longtable}{@{}>{\raggedright\arraybackslash}p{.15\linewidth}>{\raggedright\arraybackslash}p{.13\linewidth}>{\raggedright\arraybackslash}p{.66\linewidth}@{}}' + '\n' +
                   r'\toprule Statement & Status & Evidence scope\\ \midrule\endfirsthead' + '\n' +
                   r'\toprule Statement & Status & Evidence scope\\ \midrule\endhead')
        article = a
    label = c['kind'].capitalize() + ' ' + c['number']
    scope = tex(re.sub(r'\\(?:ttt|texttt)\{([^{}]+)\}', r'\1', c['scope']))
    # Allow long programming identifiers to wrap at semantic boundaries.
    scope = re.sub(r'(?<=[a-z0-9])(?=[A-Z])', lambda _: r'\allowbreak{}', scope)
    scope = re.sub(r'(?<=[A-Za-z0-9])\.(?=[A-Za-z])', lambda _: r'.\allowbreak{}', scope)
    source = c.get('witness_url')
    tail = (' ' + href(source, 'Witness')) if source else ' ' + href(stmt_url(c), 'Proof in edition')
    for j,url in enumerate(c.get('additional_witness_urls',[]),start=2):
        tail += ' ' + href(url, 'Witness '+str(j))
    out.append(href(stmt_url(c),label) + ' & ' + tex(statuses[c['formalization_status']]) + ' & ' + scope + tail + r'\\[5pt]')
out.extend([r'\bottomrule\end{longtable}', r'\end{document}'])
args.output.write_text('\n'.join(out)+'\n', encoding='utf-8')
print(f'Wrote {len(claims)} canonical claims to {args.output}')
