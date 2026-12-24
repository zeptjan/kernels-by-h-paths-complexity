"""Rebuild the proofs and run the finite checks. No third-party dependencies."""
from pathlib import Path
import argparse, os, re, shutil, subprocess, sys, tempfile
ROOT=Path(__file__).resolve().parent
modules='Paths Bundles Logic Linkage Colour Chains Ports Stronger Unified Review Extra Survival Bridge Consequences Counts Exact Uniform Result'.split()
if not __debug__ or sys.version_info<(3,10):raise SystemExit('Use Python 3.10+ with assertions enabled.')
assert {p.stem for p in (ROOT/'lean').glob('*.lean')}==set(modules)
env={k:v for k,v in os.environ.items() if not k.startswith('LEAN_') and k not in ('PYTHONPATH','PYTHONHOME','ELAN_TOOLCHAIN')}
env.update(PYTHONUTF8='1',PYTHONIOENCODING='utf-8',PYTHONOPTIMIZE='0')
def run(args,where,extra=None):
    proc=subprocess.run(args,cwd=where,encoding='utf-8',stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,env={**env,**(extra or {})})
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    return proc.stdout
def proofs(t):
    targets=[]
    for file in (ROOT/'lean').glob('*.lean'):shutil.copy(file,t/file.name)
    shutil.copy(ROOT/'lean-toolchain',t)
    cfg={'LEAN_PATH':str(t)}
    version=run(['lean','--version'],t,cfg).strip()
    print(version,flush=True)
    assert 'version 4.26.0,' in version
    for m in modules:
        f=m+'.lean'
        txt=(t/f).read_text(encoding='utf-8')
        assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',txt),m
        stack=[]
        for line in txt.splitlines():
            if line.startswith('namespace '):stack.append(line.split()[1])
            if line.startswith('end '):assert stack.pop()==line.split()[1]
            if line.startswith('theorem '):targets.append('.'.join(stack+[line.split()[1]]))
        assert not stack
        print('Checking',f,flush=True)
        out=run(['lean','-DwarningAsError=true','-o',m+'.olean',f],t,cfg)
        assert all('axioms' in line for line in out.splitlines() if line.strip()),out
    assert len(set(targets))==len(targets)==152,len(targets)
    (t/'Audit.lean').write_text('\n'.join(['import '+m for m in modules]+
        ['#print axioms '+n for n in targets]+['#print Exact.Realizes','#check Exact.logarithmic'])+'\n',encoding='utf-8')
    msg=run(['lean','-DwarningAsError=true','Audit.lean'],t,cfg)
    print(msg,end='')
    for n in targets:
        hit=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        assert hit,n
        if hit[1]:assert set(re.split(r',\s*',hit[1])) <= {'propext','Classical.choice','Quot.sound'},n
    print(len(targets),'named theorems passed the dependency audit',flush=True)
def tests(group,t):
    base=t/'checks'
    shutil.copytree(ROOT/'checks',base)
    def test(name,*args):
        f=base/name
        print('Checking',name,*args,flush=True)
        print(run([sys.executable,'-B',f.name,*args],f.parent),end='',flush=True)
    if group=='base':
        for p in ['test','colour','circuit','pair']:test(p+'.py')
        for p in ['check','stress','examples','second']:test('independent/'+p+'.py')
        assert (base/'independent/examples.json').read_text(encoding='utf-8')==(ROOT/'verification/examples.json').read_text(encoding='utf-8')
    if group=='relay':
        for p in ['survival','relay_review','check_counts']:test(p+'.py')
    if group=='counts':
        test('pass4/verify.py','words','small','four','large')
        for p in ['controls','stronger','patterns','circulant']:test('pass4/'+p+'.py')
    if group=='audit':test('final_audit.py')
groups=['lean','base','relay','counts','audit']
parser=argparse.ArgumentParser()
parser.add_argument('--only',choices=groups)
args=parser.parse_args()
for group in ([args.only] if args.only else groups):
    with tempfile.TemporaryDirectory() as name:
        if group=='lean':proofs(Path(name))
        else:tests(group,Path(name))
    print('PASS',group,flush=True)
