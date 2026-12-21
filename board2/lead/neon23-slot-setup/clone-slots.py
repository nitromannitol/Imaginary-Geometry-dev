from pathlib import Path
import subprocess as sp
import shutil
run=Path(__file__).resolve().parents[3]
lead=run/'lead/lean'; old=run/'neon1/lean'; board=run/'board2/lead/neon23-slot-setup'
expected='fffa09cdaa0360afe99b515ccd0fdbe99adc0e64';sealed='969e8c57734fd2c5c4564d5e2aed1ebe5e9dfcfa'
def git(p,*args):return sp.check_output(['git','-C',str(p),*args],text=True).strip()
def go(p,*args):sp.run(['git','-C',str(p),*args],check=True)
assert git(lead,'ls-remote','github','refs/heads/main').split()[0]==expected
assert git(lead,'rev-parse','frozen-base')==sealed
helper=git(old,'config','--local','--get','credential.https://github.com.helper')
remote=git(lead,'remote','get-url','github')
main=git(old,'rev-parse','main')
for i in [2,3]:
    name=f'neon{i}';branch=f'ig-{name}';slot=run/name/'lean';assert not slot.exists(),slot
    sp.run(['git','clone','--no-hardlinks','--no-checkout',str(lead),str(slot)],check=True)
    go(slot,'checkout','-b',branch,expected)
    go(slot,'branch','main',main)
    # This is a new private clone; remove its unused cloned lead branch.
    if git(slot,'branch','--list','ig-lead'):go(slot,'branch','-D','ig-lead')
    go(slot,'remote','add','github',remote)
    go(slot,'config','--local','credential.https://github.com.helper',helper)
    shutil.copy2(lead/'.git/info/exclude',slot/'.git/info/exclude')
    assert git(slot,'rev-parse','HEAD')==expected and git(slot,'rev-parse','frozen-base')==sealed
    assert not git(slot,'status','--porcelain')
    go(slot,'push','-u','github',f'HEAD:team/n{i}')
    assert git(slot,'ls-remote','github',f'refs/heads/team/n{i}').split()[0]==expected
    for sub in ['.lake/packages','.lake/build/lib','.lake/build/ir']:(slot/sub).mkdir(parents=True,exist_ok=True)
    print(name,expected,'independent git clone, remote worker branch verified',flush=True)
