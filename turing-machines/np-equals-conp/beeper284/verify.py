#!/usr/bin/env python3
"""Check source identity, closed local imports, pins, and the exact finite table.

This is not a Lean kernel check and proves no unbounded execution claim.
Requires Python 3.11 or newer and only its standard library.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parent
FORM = ROOT / 'formalization'
PIN = '6108c93565701e64775a3f1cbf9627d35c4c30e3'
TABLE_SHA256 = '0c924f63d3cdd89f97078aef409010fa868b189466ab186a17e105f81e9279aa'
ENDPOINT = 'Shared.Beeping.NPcoNP.Bootstrap284AlignedFromBlank'
TMLIB_PIN = 'c95b19f49915812159e52bd22a59fa802c627908'
ORIGINAL_LOCK = 'a3af4646b5c5e2edb9adf073c7b74ac105d5d6100c95dc8f13df3def299da649'
MIGRATED_METADATA = {'formalization/' + path for path in (
    'lakefile.toml', 'lake-manifest.json', 'scripts/axiom_gate.py',
)}
# SHA-256 and direct import headers of the four modules now owned by tmlib.
# SOURCE-MANIFEST.json and IMPORT-CLOSURE.json remain frozen release receipts.
EXTRACTED = {
    'Shared.Beeping.Events': (
        '0307ae66bbf99f80c24ddcb3b46a4cb1b52f72b82fc04b4f4f44e8d7d4940b6e',
        ('Std',)),
    'Shared.Beeping.Machines': (
        '65f157047a207d3d9b2421715b9df6cad24825d8770b731793222e1d40a7d984',
        ('Shared.Beeping.Events',)),
    'Shared.Beeping.Refinement': (
        'ef8280276ec5191c9289675d141fafaa7823730520b0e97231af22e7a7a688c1',
        ('Shared.Beeping.Events',)),
    'Shared.Beeping.RefinementEventCount': (
        'caf3ac037da81ea34ab349bd2a50af7a0add601fd89c5337c5b1342878c7b99a',
        ('Shared.Beeping.Refinement',)),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def uncomment(text):
    """Remove nested Lean comments while preserving quoted literal contents."""
    out = []; i = depth = 0; quoted = False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '/-': depth += 1; i += 2
            elif pair == '-/': depth -= 1; i += 2
            else:
                if text[i] == '\n': out.append('\n')
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == '\\' and i+1 < len(text):
                out.append(text[i+1]); i += 2; continue
            if text[i] == '"': quoted = False
            i += 1
        elif pair == '/-': depth = 1; i += 2
        elif pair == '--':
            newline = text.find('\n', i)
            i = len(text) if newline < 0 else newline
        else:
            if text[i] == '"': quoted = True
            out.append(text[i]); i += 1
    require(depth == 0, 'Unterminated Lean comment')
    return ''.join(out)


def source_files():
    inventory = json.loads((ROOT / 'SOURCE-MANIFEST.json').read_text())
    require(inventory['source_commit'] == PIN, 'Unexpected source commit')
    replacements = {'formalization/' + name.replace('.', '/') + '.lean' for name in EXTRACTED}
    seen = set()
    for entry in inventory['files']:
        path = entry['release_path']
        require(path not in seen, 'Duplicate manifest path: ' + path)
        seen.add(path)
        file = ROOT / path
        if path in replacements:
            require(not file.exists() and not file.is_symlink(), 'Local source shadows tmlib: ' + path)
            continue
        require(file.is_file() and not file.is_symlink(), 'Missing source: ' + path)
        if path in MIGRATED_METADATA:
            continue
        data = file.read_bytes()
        require(len(data) == entry['bytes'], 'Length mismatch: ' + path)
        require(hashlib.sha256(data).hexdigest() == entry['sha256'], 'SHA-256 mismatch: ' + path)
        git_blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        require(git_blob == entry['git_blob'], 'Git blob mismatch: ' + path)
    require(replacements | MIGRATED_METADATA <= seen, 'Frozen source receipt omitted a migrated file')
    return len(seen) - len(replacements | MIGRATED_METADATA)


def imported_modules(text):
    return tuple(imp
                 for line in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([^\n]+)', text, re.M)
                 for imp in line.split())


def lean_closure(tmlib_source):
    expected = json.loads((ROOT / 'IMPORT-CLOSURE.json').read_text())
    todo = [ENDPOINT]; seen = set(); external = set(); includes = set()
    while todo:
        module = todo.pop()
        if module in seen: continue
        seen.add(module)
        path = Path(*module.split('.')).with_suffix('.lean')
        file = FORM / path
        if module in EXTRACTED:
            digest, imports = EXTRACTED[module]
            text = ''
            if tmlib_source is not None:
                dependency = tmlib_source / path
                require(dependency.is_file() and not dependency.is_symlink(),
                        'Missing tmlib source: ' + str(path))
                data = dependency.read_bytes()
                require(hashlib.sha256(data).hexdigest() == digest,
                        'Mismatched tmlib source: ' + str(path))
                text = uncomment(data.decode())
                require(imported_modules(text) == imports, 'Changed tmlib imports: ' + str(path))
                require('include_str' not in text, 'Unexpected tmlib literal include: ' + str(path))
        else:
            require(file.is_file(), 'Missing local import: ' + str(path))
            text = uncomment(file.read_text())
            imports = imported_modules(text)
        for imp in imports:
            if imp.startswith('Shared.') or imp == 'Shared': todo.append(imp)
            else:
                require(imp.split('.')[0] in {'Mathlib', 'FormalConjecturesForMathlib', 'Lean', 'Std', 'Init'},
                        'Unexpected external import: ' + imp)
                external.add(imp)
        for name in re.findall(r'include_str\s+"([^"\n]+)"', text):
            included = (file.parent / name).resolve()
            require(included.is_relative_to(FORM) and included.is_file(), 'Missing literal include: ' + name)
            includes.add(included.relative_to(FORM).as_posix())
    local = sorted(m.replace('.', '/') + '.lean' for m in seen)
    require(local == expected['local_lean_files'], 'Import closure changed')
    require(sorted(external) == expected['external_modules'], 'External import list changed')
    require(sorted(includes) == expected['literal_includes'], 'Literal include list changed')
    actual = sorted(p.relative_to(FORM).as_posix() for p in (FORM/'Shared').rglob('*.lean'))
    require(EXTRACTED.keys() <= seen, 'Missing dependency modules in endpoint closure')
    current = sorted(set(local) - {m.replace('.', '/') + '.lean' for m in EXTRACTED})
    require(actual == current, 'Unexpected or omitted project Lean source')
    require(not (FORM/'Shared.lean').exists(), 'Local umbrella shadows tmlib')
    require((FORM/'Beeper284.lean').read_text() == 'import '+ENDPOINT+'\n', 'Unexpected public umbrella')
    return len(current), len(external)


def table():
    data = (ROOT/'events.tm').read_bytes()
    require(hashlib.sha256(data).hexdigest() == TABLE_SHA256, 'Wrong machine digest')
    require(data == (FORM/'Shared/Beeping/NPcoNP/Inputs/selected284-events.tm').read_bytes(), 'Embedded table differs')
    headers = {}; rows = []
    for line in data.decode('ascii').splitlines():
        if line.startswith('#! '):
            key, value = line[3:].split(maxsplit=1)
            require(key not in headers, 'Duplicate header')
            headers[key] = value
        elif line and not line.startswith('#'):
            q, read, write, direction, target, flag = line.split()
            q, read, write, target, flag = map(int, (q,read,write,target,flag))
            require(direction in ('L','R') and write in (0,1) and flag in (0,1) and 0 <= target < 284,
                    'Invalid table row')
            rows.append((q,read,write,direction,target,flag))
    require(headers == {'format':'beeper-events-v1','states':'284','start':'0','blank':'0','head':'0'}, 'Wrong table headers')
    require([(r[0],r[1]) for r in rows] == [(q,b) for q in range(284) for b in (0,1)], 'Rows not complete and ordered')
    require([r for r in rows if r[-1]] == [(99,1,0,'L',1,1)], 'Wrong event row')
    lean = (FORM/'Shared/Beeping/NPcoNP/Table284Data.lean').read_text()
    chunk = lean.split('def data : RawMachine := ',1)[1].split('\n\nend ',1)[0].strip()
    parsed = ast.literal_eval(re.sub(r'\bfalse\b','False',re.sub(r'\btrue\b','True',chunk)))
    require(parsed[0] == (0,(False,0)) and len(parsed[1]) == 284, 'Wrong numeric Lean header')
    literal = []
    for q,pair in enumerate(parsed[1]):
        for b,(w,(right,(target,flag))) in enumerate(pair):
            literal.append((q,b,int(w),'R' if right else 'L',target,int(flag)))
    require(rows == literal, 'Table differs from numeric Lean machine')
    return len(rows)


def pins():
    require((FORM/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1', 'Wrong Lean version')
    lake = tomllib.loads((FORM/'lakefile.toml').read_text())
    lock = json.loads((FORM/'lake-manifest.json').read_text())
    direct = {p['name']:(p['git'],p['rev']) for p in lake['require']}
    expected = {'mathlib':('https://github.com/leanprover-community/mathlib4.git','0df444a360eaa60ab8c11dca51a86af692955474'),
                'formal_conjectures':('https://github.com/google-deepmind/formal-conjectures.git','5a2fb85045c86e4a184b15ce7531ba199a3c4580'),
                'tmlib':('https://github.com/Mira-Cult/tmlib.git',TMLIB_PIN)}
    require(direct == expected, 'Wrong direct dependency pins')
    previous = dict(lock, packages=[p for p in lock['packages'] if p['name'] != 'tmlib'])
    original = json.dumps(previous, sort_keys=True, separators=(',', ':')).encode()
    require(hashlib.sha256(original).hexdigest() == ORIGINAL_LOCK, 'Preexisting dependency lock changed')
    require(len(lock['packages']) == 11, 'Unexpected locked package count')
    require(len({p['name'] for p in lock['packages']}) == 11, 'Duplicate locked package')
    for p in lock['packages']:
        require(p['type'] == 'git' and re.fullmatch('[0-9a-f]{40}',p['rev']), 'Unpinned package')
        require(p['url'].startswith('https://github.com/'), 'Non-public dependency destination')
        if p['name'] in direct: require((p['url'],p['rev']) == direct[p['name']], 'Lock mismatch')
    libs = {lib['name']: lib for lib in lake['lean_lib']}
    require(set(libs) == {'Beeper284', 'Beeper284Sources'} and lake['defaultTargets'] == ['Beeper284'],
            'Unexpected Lake library ownership')
    require(libs['Beeper284'] == {'name': 'Beeper284'} and libs['Beeper284Sources']['roots'] == [],
            'Unexpected Lake library roots')
    globs = libs['Beeper284Sources']['globs']
    local = {p.relative_to(FORM).with_suffix('').as_posix().replace('/', '.')
             for p in (FORM/'Shared').rglob('*.lean')}
    owned = set()
    for glob in globs:
        matches = {m for m in local if m.startswith(glob[:-1])} if glob.endswith('.+') else {glob} & local
        require(matches and not matches & owned, 'Empty or overlapping source glob: ' + glob)
        require(not any((m.startswith(glob[:-1]) if glob.endswith('.+') else m == glob)
                        for m in EXTRACTED.keys() | {'Shared', 'Shared.Beeping.RefinementIntervals'}),
                'Source glob shadows a tmlib module: ' + glob)
        owned.update(matches)
    require(owned == local, 'Unclaimed public Lean source')
    return len(lock['packages'])


def companion():
    inputs=FORM/'Shared/Beeping/NPcoNP/Inputs'
    raw=(ROOT/'companion.tm').read_bytes()
    require(raw==(inputs/'selected285-exit.tm').read_bytes(),'Embedded companion differs')
    require(hashlib.sha256(raw).hexdigest()=='5b2e39f9df0b872c0854273df7f2b7f050fdce525363538dea5c9dfabdcad868','Wrong companion hash')
    quotient=json.loads((inputs/'selected284-event-quotient.json').read_text())
    mapping=quotient['mapping']
    require(len(mapping)==285 and set(mapping)==set(range(284)) and mapping[0]==0,'Wrong quotient map')
    target={}
    for line in (ROOT/'events.tm').read_text().splitlines():
        if line and not line.startswith('#'):
            q,b,w,d,n,event=line.split()
            target[int(q),int(b)]=(int(w),d,int(n),int(event))
    headers={};seen=[]
    for line in raw.decode('ascii').splitlines():
        if line.startswith('#! '):
            key,value=line[3:].split(maxsplit=1)
            require(key not in headers,'Duplicate companion header')
            headers[key]=value
        elif line and not line.startswith('#'):
            q,b,w,d,n=line.split();q,b,w,n=map(int,(q,b,w,n))
            require(0<=q<285 and b in (0,1) and w in (0,1) and 0<=n<285 and d in ('L','R'),'Invalid companion row')
            require((w,d,mapping[n],int(n==1))==target[mapping[q],b],'Companion quotient mismatch')
            seen.append((q,b))
    require(headers=={'format':'beeper-v1','states':'285','start':'0','beep':'1','blank':'0','head':'0'},'Wrong companion headers')
    require(seen==[(q,b) for q in range(285) for b in (0,1)],'Companion rows not complete and ordered')
    return len(seen)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--tmlib-source', type=Path, metavar='DIR',
                     help='also byte-check the four imported modules in a tmlib checkout')
    source = cli.parse_args().tmlib_source
    n = source_files(); m, e = lean_closure(source); rows = table(); packages = pins(); other = companion()
    print(f'PASS: {n} unchanged upstream source/data files; {m} local Lean modules; '
          f'{len(EXTRACTED)} extracted tmlib modules; {e} other external import modules; '
          f'{rows} literal rows; {other} companion quotient rows; {packages} locked packages.')
    print('Extracted tmlib source bytes checked.' if source is not None else
          'Extracted import headers checked against the frozen receipt; use --tmlib-source to check bytes.')
    print('No Lean kernel replay or infinite-run claim follows from these finite checks.')


if __name__ == '__main__':
    main()
