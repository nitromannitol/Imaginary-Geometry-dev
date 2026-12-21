"""Read-only proposed 25.6 closure check. Run from the worker Lean root."""
from pathlib import Path
import sys

board = Path(__file__).resolve().parent
team_board = board.parent.parent
owner_paths = [
    board / 'projection-factor-reconcile-1052',
    board / 'projection-factor-proposal',
    team_board / 'n4/staged-24_1-fixes',
    board / 'tilt-factor-proposal',
    team_board / 'lead/outage-worker-source-checkpoints/n4/source/IGBlueprint/Lib',
    team_board / 'lead/downstream-27_5',
    board / 'stage-edge-extraction',
]
seen, active = set(), set()
stack, order, missing, cycles = [], [], [], []
borrowed = {}

def visit(module):
    if module in active:
        cycles.append(stack[stack.index(module):] + [module])
        return
    if module in seen:
        return
    seen.add(module)
    active.add(module)
    stack.append(module)
    path = Path(*module.split('.')).with_suffix('.lean')
    name = path.name
    if module.startswith('IGBlueprint.Lib.N25_6') and not path.exists() and (board / name).exists():
        path = board / name
    if not path.exists():
        for directory in owner_paths:
            candidate = directory / name
            if candidate.exists():
                path = candidate
                borrowed[module] = str(candidate)
                break
    if module == 'IGBlueprint.S25Interior':
        path = board / 'S25Interior-root-proposed.lean'
    if not path.is_file():
        missing.append((module, stack[-2] if len(stack) > 1 else ''))
    else:
        for line in path.read_text().splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:
                    if dep.startswith('IGBlueprint.'):
                        visit(dep)
        order.append(module)
    stack.pop()
    active.remove(module)

visit('IGBlueprint.Lib.N25_6RootAssembly')
terminal_only = '--terminal-only' in sys.argv
if not terminal_only:
    visit('IGBlueprint.Lib.N25_6InteriorComplete')
report = (f'closure {len(seen)}\nmissing {missing}\ncycles {cycles}\n'
          f'S25Interior? {"IGBlueprint.S25Interior" in seen}\n'
          'External board-only draft source locations (pending owner verification):\n')
report += '\n'.join(f'{module}\t{path}' for module, path in borrowed.items())
(board / ('TERMINAL-STATIC-OVERLAY.txt' if terminal_only else 'ROOT-STATIC-OVERLAY.txt')).write_text(report + '\n')
(board / ('TERMINAL-CLOSURE.txt' if terminal_only else 'ROOT-CLOSURE.txt')).write_text('\n'.join(order) + '\n')
print(report)
