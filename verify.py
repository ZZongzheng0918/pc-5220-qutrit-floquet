"""Verify the local research bundle, then replay all finite-size checks."""
from pathlib import Path
import hashlib,sys,subprocess,json

def need(x,msg):
    if not x:raise ArithmeticError(msg)

def main():
    root=Path(__file__).resolve().parent
    for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,f=line.split('  ',1)
        need(hashlib.sha256((root/f).read_bytes()).hexdigest()==h,f)
    print('PASS file integrity.',flush=True)
    for f,last,stored in [
        ('exact_checks','PASS exact checks.','exact-output.txt'),
        ('orbit_checks','PASS orbit and exact gap checks.','orbit-output.txt'),
        ('matrix_checks','PASS dense circuit checks.','matrix-output.txt'),
        ('check_frames','All finite diagnostics passed. Lean verification is separate.','frame-checks.txt')]:
        run=subprocess.run([sys.executable,'-I','-B',f+'.py'],cwd=root/'analysis',capture_output=True,text=True)
        if run.returncode:print(run.stderr,flush=True)
        run.check_returncode()
        print(run.stdout.strip(),flush=True)
        need(run.stdout.strip().endswith(last),f)
        if f!='matrix_checks':
            need(run.stdout.strip()==(root/'analysis'/stored).read_text(encoding='utf8').strip(),'exact output '+f)
    verdict=json.loads((root/'check_output.txt').read_text(encoding='utf8'))
    need(verdict['valid'] is True and verdict['milestone']=='L4' and verdict['score']==1
         and verdict['level']=='A' and 'exists_localFloquet_strongETH_nonclock' in verdict['message'],'recorded checker verdict')
    need([p.name for p in (root/'submission').iterdir()]==['Solution.lean'],'submission contents')
    print('PASS scientific checks and recorded Lean verdict. See FORMAL.md to rerun the comparator.')
if __name__=='__main__':main()
