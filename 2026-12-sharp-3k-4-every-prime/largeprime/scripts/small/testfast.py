import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
import sys, time, json
sys.path.insert(0, '.')
from fractions import Fraction as Fr
import fastF, vpc2
from ptcert import PtCert
D = json.load(open((ROOT + '/cover/cells.json')))
for ci in (42, 3, 18):
    C = vpc2.Cert.from_export(D['cells'][ci]['cert']); C.rho = Fr(1)
    t0 = time.time(); r1 = vpc2.check_F(C); t1 = time.time() - t0
    t0 = time.time(); r2 = fastF.check_F_fast(C); t2 = time.time() - t0
    print(ci, 'vpc2', r1['F_ok'], f'{t1:.1f}s', 'fast', r2['F_ok'], f'{t2:.1f}s', 'pieces', r1.get('npieces_m1'), r2.get('npieces_m1'), flush=True)
d = json.load(open('results/G9.json'))
for c in d['certs'][:3]:
    q = {k: Fr(v) for k, v in c['q'].items()}; pts = c['pts']; R = 9
    amax = max(a for a, b in pts); bmax = max(b for a, b in pts)
    C = PtCert(q, Fr(amax, R), Fr(bmax, R), Fr(R - 3, R))
    t0 = time.time(); r1 = vpc2.check_F(C); t1 = time.time() - t0
    t0 = time.time(); r2 = fastF.check_F_fast(C); t2 = time.time() - t0
    print('G9', c['box'], 'vpc2', r1['F_ok'], f'{t1:.1f}s', 'fast', r2['F_ok'], f'{t2:.1f}s', flush=True)
