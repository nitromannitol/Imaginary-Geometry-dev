"""Supplement the unchanged independent strict/modulo/open audit with
proof-filled nodes that depend only on already declared blueprint inputs.
"""
from pathlib import Path
import csv
import sys

out = Path(sys.argv[1])
board = out.parent
with (out / 'nodes.tsv').open() as f:
    nodes = {row['node']: row for row in csv.DictReader(f, delimiter='\t')}
by_decl = {row['declaration']: node for node, row in nodes.items()}
assert len(nodes) == len(by_decl) == 367
with (board / 'external-register.tsv').open() as f:
    reviewed = {r['theorem'] for r in csv.DictReader(f, delimiter='\t') if r['verdict'] == 'MATCHES' and r['author'] != r['reviewer']}
# The original external-result protocol permits an independently reviewed
# external directly cited by the node, as well as inherited citations.
# This register records exact original citations; it never supplies proof credit.
with (board / 'direct-external-citations.tsv').open() as f:
    direct_external = {}
    for row in csv.DictReader(f, delimiter='\t'):
        assert row['node'] in nodes and row['theorem'] in reviewed, row
        assert row['printed_locator'] and row['statement_review'] and row['lead_citation_review'], row
        direct_external.setdefault(row['node'], set()).add(row['theorem'])
register = board / 'conditional-register.tsv'
with register.open() as f:
    approvals = {row['node']: row for row in csv.DictReader(f, delimiter='\t')}

def ancestors(node):
    seen = set()
    queue = nodes[node]['uses'].split()
    while queue:
        current = queue.pop()
        if current not in seen:
            seen.add(current)
            queue.extend(nodes[current]['uses'].split())
    assert node not in seen
    return seen

rows = []
for node, r in nodes.items():
    carriers = set(r['open_carriers'].split())
    if node in approvals:
        allowed = set(approvals[node]['allowed_carriers'].split())
        assert r['text'] == 'filled', (node, 'missing proof body')
        assert r['declaration'] not in carriers, (node, 'own proof hole')
        assert carriers <= allowed, (node, 'unexpected carrier', carriers - allowed)
    if r['audit'] != 'open' or r['text'] != 'filled' or r['declaration'] in carriers:
        continue
    inherited = ancestors(node)
    inherited_external = set().union(*(set(nodes[a]['open_carriers'].split()) & reviewed for a in inherited))
    permitted = ({nodes[a]['declaration'] for a in inherited} | inherited_external
                 | direct_external.get(node, set()))
    assert carriers and carriers <= permitted, (node, 'non-declared conditional dependency', carriers-permitted)
    rows.append((node, r['declaration'], r['title'], ' '.join(sorted(carriers)), ' '.join(sorted(by_decl[c] for c in carriers if c in by_decl)), ' '.join(sorted(carriers & reviewed))))
with (out / 'conditional.tsv').open('w') as f:
    writer = csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['node', 'declaration', 'title', 'actual_carriers', 'open_input_nodes', 'reviewed_named_externals'])
    writer.writerows(rows)
print(f'Verified conditional proof bodies: {len(rows)} (included in open audit count).')
