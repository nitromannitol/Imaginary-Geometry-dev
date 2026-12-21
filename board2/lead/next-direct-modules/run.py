"""Run only inside an admitted LQ slot. Keep all trial outputs private."""
from pathlib import Path
import csv,hashlib,os,shutil,subprocess,sys
board=Path(__file__).resolve().parent
root=board/'trial-root'
stable=Path(sys.argv[1]).resolve()
assert stable.is_dir()
assert (board/'HEAD').read_text().strip()==(stable.parent/'cache-HEAD').read_text().strip()
base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
live=Path('.lake/build/lib/lean').resolve()
paths=[str(stable)]
paths.extend(s for s in base.split(':') if s and Path(s).resolve()!=live)
env=os.environ.copy()
env['LEAN_PATH']=':'.join(paths)
lean=subprocess.check_output(['elan','which','lean'],text=True).strip()
rows=list(csv.DictReader((board/'manifest.tsv').open(),delimiter='\t'))
for r in rows:
    assert hashlib.sha256(Path(r['file']).read_bytes()).hexdigest()==r['sha256']
results=board/'results-modular'
results.mkdir(exist_ok=True)
ok={}
with (results/'status.tsv').open('w') as status:
    for r in rows:
        m=r['module'];p=Path(r['file'])
        failed=[d for d in r['trial_dependencies'].split(',') if d and not ok.get(d,False)]
        if failed:
            code='SKIP'
            (results/(p.stem+'.log')).write_text('Unverified dependency: '+', '.join(failed)+'\n')
        else:
            with (results/(p.stem+'.log')).open('w') as log:
                rc=subprocess.run([lean,'--root='+str(root),'-o',str(p.with_suffix('.olean')),'-i',str(p.with_suffix('.ilean')),str(p)],env=env,stdout=log,stderr=subprocess.STDOUT).returncode
            code='PASS' if rc==0 and p.with_suffix('.olean').exists() else 'FAIL'
            if code=='PASS':
                # Lean chooses a package root before locating its modules.
                # Publish only the successful trial objects into the private
                # snapshot, never into the live Lake cache. Retain the exact
                # old objects if this is an intentional prospective revision.
                target=stable / p.relative_to(root)
                archive=board/'overridden-originals'/p.relative_to(root).parent
                if target.with_suffix('.olean').exists():
                    archive.mkdir(parents=True,exist_ok=True)
                    for old in target.parent.glob(target.stem+'.*'):
                        if old.name.startswith(target.stem+'.olean') or old.name.startswith(target.stem+'.ilean'):
                            backup=archive/old.name
                            assert not backup.exists(),backup
                            shutil.move(old,backup)
                target.parent.mkdir(parents=True,exist_ok=True)
                for obj in p.parent.glob(p.stem+'.*'):
                    if obj.name.startswith(p.stem+'.olean') or obj.name.startswith(p.stem+'.ilean'):
                        shutil.copy2(obj,target.parent/obj.name)
        ok[m]=code=='PASS'
        print(m,code,flush=True)
        status.write(m+'\t'+code+'\n');status.flush()
        if m=='IGBlueprint.Lib.N42_1Spec' and ok[m]:
            spec=root/'AcyclicSpecCheck.lean'
            with (results/'AcyclicSpecCheck.log').open('w') as log:
                rc=subprocess.run([lean,'--root='+str(root),str(spec)],env=env,stdout=log,stderr=subprocess.STDOUT).returncode
            status.write('AcyclicSpecCheck\t'+('PASS' if rc==0 else 'FAIL')+'\n');status.flush()
sys.exit(0 if all(ok.values()) else 1)
