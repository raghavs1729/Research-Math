from multiprocessing import Pool
from exfin import certify
pts = [(1.0,1.0,12),(1.0,1.0,20),(1.0,1.0,40),(1.0,1.05,40),(1.0,1.2,40),(1.0,2.0,40),(1.25,1.25,40),(1.0,1.02,100),(1.05,1.1,100),(1.5,1.6,40),(2.0,2.5,40),(1.0,1.5,20)]
def job(p):
    lam, mu, R = p
    ok, y, it = certify(lam, mu, 1.0/R, 15.75)
    return p, ok, it
if __name__ == '__main__':
    with Pool(3) as pool:
        for r in pool.imap_unordered(job, pts): print(*r, flush=True)
