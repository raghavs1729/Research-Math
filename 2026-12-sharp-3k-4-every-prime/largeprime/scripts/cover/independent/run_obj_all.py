import time, json, copy
from multiprocessing import Pool
from gmpy2 import mpq
from objective import check_cell, load_cells
_, cells = load_cells()
def work(i):
    r = check_cell(cells[i], verbose=False)
    return dict(idx=i, ok=r['ok'], boxes=r['boxes'], time=r['time'], reason=r.get('reason'), point=[str(v) for v in r.get('point',())])
if __name__ == '__main__':
    t0=time.time(); out=[]
    with Pool(4) as pool:
        for r in pool.imap_unordered(work, range(len(cells))):
            out.append(r); print('cell %2d %s boxes=%d %.1fs %s' % (r['idx'], 'PASS' if r['ok'] else 'FAIL', r['boxes'], r['time'], '' if r['ok'] else r), flush=True)
    out.sort(key=lambda r: r['idx']); json.dump(out, open('obj_results.json','w'), indent=1)
    print('ALL PASS' if all(r['ok'] for r in out) else 'SOME FAIL', 'total %.1fs' % (time.time()-t0))
    # perturbation sanity: z0 += 1e-4 on cell 42 -> obj(63/4) increases by ~ N^2*1e-4 = 0.025 > 2.6e-5
    c = copy.deepcopy(cells[42]); a,bl,bm = c['P']['z0']; c['P']['z0'] = (a+mpq(1,10**4), bl, bm)
    r = check_cell(c, verbose=False); print('perturbed z0+1e-4 on cell 42:', r['ok'], r.get('reason'), [float(v) for v in r.get('point',())])
    c = copy.deepcopy(cells[42]); a,bl,bm = c['P']['z0']; c['P']['z0'] = (a+mpq(1,10**8), bl, bm)
    r = check_cell(c, verbose=False); print('perturbed z0+1e-8 on cell 42 (dobj ~2.5e-6 < 2.6e-5):', r['ok'])
