import sys, time, json
from multiprocessing import Pool
from phys import check_cell, load_cells
_, cells = load_cells()
mode = sys.argv[1]
def work(i):
    r = check_cell(cells[i], sigma_cap=mode, verbose=False)
    return dict(idx=i, ok=r['ok'], time=r['time'], items=[(it[0], it[1], str(it[2]), float(it[2])) + tuple(it[3:]) for it in r['items']])
if __name__ == '__main__':
    t0 = time.time(); out = []
    with Pool(4) as pool:
        for r in pool.imap_unordered(work, range(len(cells))):
            out.append(r)
            mins = {it[0]: it[3] for it in r['items']}
            print('cell %2d %s %.1fs  min(D) per pattern: %s' % (r['idx'], 'PASS' if r['ok'] else 'FAIL', r['time'],
                  ' '.join('%.3g' % v for k, v in mins.items() if k.startswith('pattern'))), flush=True)
            if not r['ok']:
                for it in r['items']:
                    if not it[1]: print('    FAIL', it, flush=True)
    out.sort(key=lambda r: r['idx'])
    json.dump(out, open('phys_results_%s.json' % mode, 'w'), indent=1)
    print('ALL PASS' if all(r['ok'] for r in out) else 'SOME FAIL', 'total %.1fs' % (time.time()-t0))
