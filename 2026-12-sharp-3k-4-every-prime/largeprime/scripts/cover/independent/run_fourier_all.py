import sys, time, json
from multiprocessing import Pool
from fourier import check_cell, load_cells
_, cells = load_cells()
def work(i):
    r = check_cell(cells[i], verbose=False)
    parts = [(p[0], p[1], p[-1]['ok'], p[-1]['boxes'], p[-1].get('reason'), [str(v) for v in p[-1].get('point', ())], str(p[-1].get('value',''))) for p in r['parts']]
    return dict(idx=i, ok=r['ok'], boxes=r['boxes'], time=r['time'], parts=parts)
if __name__ == '__main__':
    t0 = time.time()
    idxs = list(range(len(cells)))
    out = []
    with Pool(4) as pool:
        for r in pool.imap_unordered(work, idxs):
            out.append(r)
            print('cell %2d  %s  boxes=%6d  %.1fs' % (r['idx'], 'PASS' if r['ok'] else 'FAIL', r['boxes'], r['time']), flush=True)
            if not r['ok']:
                for p in r['parts']:
                    if not p[2]: print('    ', p, flush=True)
    out.sort(key=lambda r: r['idx'])
    json.dump(out, open('fourier_results.json','w'), indent=1)
    print('ALL PASS' if all(r['ok'] for r in out) else 'SOME FAIL', 'total %.1fs' % (time.time()-t0))
