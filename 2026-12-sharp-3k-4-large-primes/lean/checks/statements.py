from pathlib import Path
import re
def spans(s):
 pattern=re.compile(r'--[^\n]*|/-|-/' + r'|"(?:[^"\\]|\\.)*"')
 i=0
 while m:=pattern.search(s,i):
  i=m.end()
  if m[0]=='/-':
   dep=1
   while dep:
    x=s.find('/-',i); y=s.find('-/',i)
    assert y!=-1, s[m.start():m.start()+125]
    if x>=0 and x<y:dep+=1;i=x+2
    else:dep-=1;i=y+2
   yield m.start(),i
  elif m[0].startswith('--'):yield m.start(),i
def noc(s):
 i=0
 for a,b in spans(s):
  yield s[i:a]
  yield ' '+('\n'*s.count('\n',a,b))
  i=b
 yield s[i:]
root=Path('/workspace/initial/campaigns/dense-core/wall/lean-final')
for f in [Path('P/Statement.lean'),Path('P/Bridge/Statement.lean'),Path('LowDensity/Statement.lean')]:
 s=(root/f).read_text()
 t=f.read_text()
 assert ''.join(noc(s)).split()==''.join(noc(t)).split(),f
 print('Original declaration text matches',f)
