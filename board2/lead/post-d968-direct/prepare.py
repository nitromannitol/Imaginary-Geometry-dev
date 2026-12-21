"""Prepare independent board trials against an exact built lead checkout."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys

board = Path(__file__).resolve().parent
root = board.parent
checkout = Path.cwd()
sha = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
assert sha == sys.argv[1]
assert not subprocess.check_output(['git', 'status', '--porcelain'], text=True).strip()
source_dirs = [root/'sixtyfirst-integration'/'lead-sources', root/'seventy-six-measure']
sources = {'IGBlueprint.Lib.'+p.stem: p for base in source_dirs for p in base.glob('N*.lean')}
trial_groups = {
    'IndependentGeometry': ['N42_1SurvivingMarks', 'N42_1JoinGeometry'],
    'ClosedVersion': ['N42_1StopVersion', 'N42_1ClosedCurveLaw', 'N42_1GivenChar'],
    'InitialAndCongruence': ['N42_1InitialLaw', 'N42_1CutLawCongr', 'N42_1CompleteFlag', 'N42_1UniformTermination'],
    'PhysicalProfile': ['N42_1PhysicalMarks', 'N42_1ForwardFresh', 'N42_1InverseOrder', 'N42_1RayProfile'],
    'RecordUpdate': ['N42_1RecordUpdate', 'N42_1FieldUpdate', 'N42_1EventRead'],
    'ComponentLaw': ['N42_1ComponentCutoff', 'N42_1ComponentExtend', 'N42_1ComponentPair', 'N42_1RefinedMean', 'N42_1HarmonicUnion', 'N42_1PassiveMean'],
    'QuantumBasics': ['N76_1ReadBasics', 'N76_1CircleKernel', 'N76_1WeightedReader'],
    'VagueLocal': ['N76_1VagueLocal', 'N76_1VagueCertificate', 'N76_1VagueReader'],
    'Reflection': ['N76_1Reflection'],
}

def prepare(name, targets):
    selected = []
    imports = []
    seen = set()
    visiting = set()
    def visit(module):
        if module in seen:
            return
        assert module not in visiting, f'cyclic draft import {module}'
        visiting.add(module)
        actual = checkout/(module.replace('.','/')+'.lean')
        if actual.exists() or module not in sources:
            imports.append(module)
        else:
            p = sources[module]
            body = p.read_text()
            for dep in re.findall(r'^import (\S+)$', body, re.M):
                visit(dep)
            selected.append((module,p,body))
        seen.add(module)
        visiting.remove(module)
    for m in targets:
        visit('IGBlueprint.Lib.'+m)
    assert selected, name
    output = board/(name+'.lean')
    output.write_text(''.join('import '+m+'\n' for m in dict.fromkeys(imports))+'\n'+
        '\n\n'.join(re.sub(r'^import .*\n','',body,flags=re.M) for _,_,body in selected))
    return output, [(m,str(p),hashlib.sha256(body.encode()).hexdigest()) for m,p,body in selected]

with (board/'source-manifest.tsv').open('w') as manifest, (board/'sources.txt').open('w') as listing:
    manifest.write('trial\tmodule\tfile\tsha256\n')
    for name, targets in trial_groups.items():
        path, sources_used = prepare(name, targets)
        listing.write(str(path)+'\n')
        for row in sources_used:
            manifest.write(name+'\t'+'\t'.join(row)+'\n')
with (board/'sources.sha256').open('w') as out:
    for line in (board/'sources.txt').read_text().splitlines():
        path = Path(line)
        out.write(hashlib.sha256(path.read_bytes()).hexdigest()+'  '+line+'\n')
(board/'HEAD').write_text(sha+'\n')
print(f'Prepared {len(trial_groups)} exact trials against {sha}.')
