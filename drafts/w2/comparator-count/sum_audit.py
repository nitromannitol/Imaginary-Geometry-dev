# the line counts of NOTE.md, for the statements of the audit pairs as they are now (rows_audit.tsv)
src = open('sum2.py').read()
src = src[:src.index("groups = {")].replace("open('rows.tsv')", "open('rows_audit.tsv')")
exec(src)
rows = [r for r in rows if not r[2].startswith('IGBlueprintAudit')]
def count(names):
    d, l, pr, _ = stat(names, 'defs' if any(r[1] == 'defs' for r in rows) else 'full')
    return sum(map(len, l.values())), len(l)
G = {'IV 1.2': ['iv_1_2'], 'IV 1.16/1.19': ['iv_1_16_19_forms', 'iv_1_16_19_reversal', 'iv_1_16_19_graph'],
     'IV 1.20': ['iv_1_20'], 'II 1.1': ['ii_1_1_below_four', 'ii_1_1_at_four'], 'III 1.1': ['iii_1_1']}
G['without 1.16'] = sum((G[k] for k in ('IV 1.2', 'IV 1.20', 'II 1.1', 'III 1.1')), [])
G['ALL'] = G['without 1.16'] + G['IV 1.16/1.19']
print('modes', sorted({r[1] for r in rows}))
for k, v in G.items(): print(f'{k:14} lines, files: {count(v)}')
