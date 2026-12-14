# DICTO Heptahedra networks entry (DICTO, 14 Dec 2026, with Claude (Anthropic)): check that every theorem stated in Challenge.lean
# is stated word for word in Solution.lean, and that the definitions block of Challenge.lean (from `namespace DictoHeptahedra` to
# `-- END DEFINITIONS`) is exactly the definitions block of DictoHeptahedra/Statement.lean, verbatim, in one module (Lean names
# auxiliary proof terms after the first definition of a module that needs one, so a block split across modules gives different
# constants), and that no other library file defines a name of the block again. The comparator (scripts/verify-comparator.sh) is
# the final judge. Usage: python3 scripts/compare_statements.py   (from the repository root). Prints OK or the differences.
import re, os
norm = lambda t: ' '.join(t.split())
theorems = lambda text: {m.group(1): norm(m.group(0)) for m in re.finditer(r'^theorem (\S+)(.*?):=', text, re.S | re.M)}
block = lambda text: text[text.index('namespace DictoHeptahedra\n'):text.index('-- END DEFINITIONS') + len('-- END DEFINITIONS')]
C, S = open('Challenge.lean').read(), open('Solution.lean').read()
tc, ts = theorems(C), theorems(S); bad = 0
for n, t in tc.items():
    if ts.get(n) != t: bad += 1; print('THEOREM DIFFERS OR MISSING:', n)
for n in ts:
    if n not in tc: bad += 1; print('SOLUTION THEOREM NOT IN CHALLENGE:', n)
if C.count('sorry') != len(tc): bad += 1; print('Challenge.lean: sorry count is not the theorem count')
stmt = open('DictoHeptahedra/Statement.lean').read()
if block(C) != block(stmt): bad += 1; print('DEFINITIONS BLOCK OF Challenge.lean IS NOT THAT OF DictoHeptahedra/Statement.lean, verbatim')
names = set(re.findall(r'^(?:noncomputable )?(?:def|abbrev) (\S+)', block(stmt), re.M))
for f in sorted(os.listdir('DictoHeptahedra')):
    if f.endswith('.lean') and f != 'Statement.lean':
        for n in re.findall(r'^(?:noncomputable )?(?:def|abbrev) (\S+)', open('DictoHeptahedra/' + f).read(), re.M):
            if n in names: bad += 1; print(f'{f}: defines {n} again')
print(f'{len(tc)} theorems, {len(names)} definitions:', 'OK' if bad == 0 else f'{bad} PROBLEMS')
raise SystemExit(1 if bad else 0)
