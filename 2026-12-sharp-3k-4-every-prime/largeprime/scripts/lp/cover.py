import sys, time
from multiprocessing import Pool
from boxlp import box_certificate
G = int(sys.argv[1]) if len(sys.argv) > 1 else 8
def job(b):
    l1, l2, m1, m2 = b
    try:
        r = box_certificate(l1, l2, m1, m2, g=G, nsamp=3)
        return b, r.status == 0
    except Exception as e:
        return b, False
def split(b):
    l1, l2, m1, m2 = b; lm = (l1+l2)/2; mm = (m1+m2)/2
    out = []
    for (a1,a2) in ((l1,lm),(lm,l2)):
        for (c1,c2) in ((m1,mm),(mm,m2)):
            if c2 >= a1 - 1e-12 and a1 <= 3 and c1 <= min(2*a2, 3) + 1e-12:  # intersects region mu>=lam, mu<=2lam, mu<=3
                out.append((a1,a2,max(c1,a1) if c2 > a1 else c1,c2))
    return out
if __name__ == '__main__':
    todo = [(1.0, 1.5, 1.0, 1.5), (1.0, 1.5, 1.5, 3.0), (1.5, 3.0, 1.5, 3.0)]
    done, failed = [], []
    t0 = time.time()
    with Pool(4) as pool:
        while todo:
            res = pool.map(job, todo)
            todo = []
            for b, ok in res:
                if ok: done.append(b)
                elif (b[1]-b[0]) < 0.004: failed.append(b)
                else: todo += split(b)
            print(f'{time.time()-t0:.0f}s certified={len(done)} pending={len(todo)} failed={len(failed)}', flush=True)
    print('DONE certified', len(done), 'failed', failed)
    import json; json.dump({'done': done, 'failed': failed}, open(f'cover_g{G}.json','w'))
