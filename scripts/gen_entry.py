"""DICTO Heptahedra networks entry (DICTO, 14 Dec 2026; with Claude (Anthropic)): move every definition the statements use into
DictoHeptahedra/Statement.lean (one module, verbatim), make each library file a Lean module importing it, and write Challenge.lean
(the same definitions block, then every `theorem` of the library restated in namespace DictoHeptahedra.Networks with sorry) and
Solution.lean (the same statements, each proved by the library theorem). Run once from the repository root on the plain sources."""
import re, pathlib
R = pathlib.Path('.'); L = R / 'DictoHeptahedra'
MOVE = {'Seams': ['SameLattice', 'Seam'], 'Families': ['P3', 'sig', 'nsum', 'cube', 'piece', 'K'], 'Box': ['U'],
        'Lift': ['E', 'N', 'S', 'φ', 'v', 'faces', 'd2']}
NS = {'Seams': 'DictoHeptahedra.Seams', 'Families': 'DictoHeptahedra.Families', 'Box': 'DictoHeptahedra.Families',
      'Lift': 'DictoHeptahedra.Lift'}
ORDER = ['Seams', 'Families', 'Box', 'Lift']
def take(lines, name):
    """remove the definition `name` (with a one-line doc comment just above) and return its text"""
    pat = re.compile(rf'^(noncomputable )?(def|abbrev) {re.escape(name)}[ :]')
    i = next(k for k, l in enumerate(lines) if pat.match(l))
    j = i + 1
    while j < len(lines) and lines[j].startswith(' '): j += 1
    s = i - 1 if i > 0 and lines[i - 1].startswith('/--') and lines[i - 1].rstrip().endswith('-/') else i
    block = lines[s:j]; del lines[s:j]
    return block
blocks = {}; texts = {}
for m in ORDER:
    lines = (L / f'{m}.lean').read_text().split('\n')
    blocks[m] = [take(lines, n) for n in MOVE[m]]
    t = '\n'.join(lines)
    t = re.sub(r'\n{3,}', '\n\n', t)
    imps = re.findall(r'^import (\S+)$', t, re.M)
    t = re.sub(r'^import \S+\n', '', t, flags=re.M).lstrip('\n')
    head = 'module\n\npublic import Mathlib\npublic import DictoHeptahedra.Statement\n' + ''.join(
        f'public import {i}\n' for i in imps if i != 'Mathlib') + '\n@[expose] public section\n\n'
    texts[m] = head + t
# the definitions block
blk = ['namespace DictoHeptahedra', '', 'open Real', '']
for ns in ['DictoHeptahedra.Seams', 'DictoHeptahedra.Families', 'DictoHeptahedra.Lift']:
    short = ns.split('.')[1]; blk += [f'namespace {short}', '']
    for m in ORDER:
        if NS[m] == ns:
            for b in blocks[m]: blk += b + ['']
    blk += [f'end {short}', '']
blk += ['end DictoHeptahedra', '', '-- END DEFINITIONS']
DEF = '\n'.join(blk)
HDR = 'module\n\npublic import Mathlib\n\n@[expose] public section\n\n'
DOC_S = ('/-!\n# DICTO Heptahedra networks: the definitions of the statements (copied from Challenge.lean)\n\n'
         'All the definitions of `Challenge.lean`, word for word, in one module (Lean names auxiliary proof terms after the first\n'
         'definition of a module that needs one, so the comparator accepts the library only when the block is one verbatim copy).\n'
         'The library files import this module.\n\nWith Claude (Anthropic).\n-/\n\n')
(L / 'Statement.lean').write_text(HDR + DOC_S + DEF + '\n')
for m in ORDER: (L / f'{m}.lean').write_text(texts[m])
# theorems
th = []
for m in ORDER:
    for mt in re.finditer(r'^theorem (\S+)(.*?):=', texts[m], re.S | re.M):
        th.append((NS[m] + '.' + mt.group(1), 'theorem ' + mt.group(1) + mt.group(2).rstrip() + ' :='))
OPEN = 'open Real DictoHeptahedra.Seams DictoHeptahedra.Families DictoHeptahedra.Lift\n\nnamespace DictoHeptahedra.Networks\n\n'
DOC_C = open('scripts/challenge_doc.txt').read()
ch = HDR + DOC_C + DEF + '\n\n' + OPEN + ''.join(f'{s}\n  sorry\n\n' for _, s in th) + 'end DictoHeptahedra.Networks\n'
(R / 'Challenge.lean').write_text(ch)
def binders(stmt):
    """names of the binders before the top-level colon of `theorem name binders : type :=`"""
    t = stmt.split(None, 2)[2]; names = []; i = 0
    while i < len(t) and t[i] in ' \n({':
        if t[i] in '({':
            close = ')' if t[i] == '(' else '}'; d = 0; j = i
            while True:
                d += t[j] in '({'; d -= t[j] in ')}'
                if d == 0: break
                j += 1
            names += t[i + 1:j].split(' : ')[0].split(); i = j + 1
        else: i += 1
    return names
so = 'module\n\npublic import Mathlib\npublic import DictoHeptahedra.Seams\npublic import DictoHeptahedra.Families\npublic import DictoHeptahedra.Box\npublic import DictoHeptahedra.Lift\n\n@[expose] public section\n\n' + OPEN + ''.join(
    f'{s}\n  @_root_.{q}' + ''.join(' ' + n for n in binders(s)) + '\n\n' for q, s in th) + 'end DictoHeptahedra.Networks\n'
(R / 'Solution.lean').write_text(so.replace(' := by\n  first', ' := by\n  first'))
(R / 'theorem_names.txt').write_text('\n'.join('DictoHeptahedra.Networks.' + s.split()[1] for _, s in th) + '\n')
print(len(th), 'theorems')
