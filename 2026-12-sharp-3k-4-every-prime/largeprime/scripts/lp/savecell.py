import sys, json, numpy as np
import param4
l1, l2, v1, v2 = map(float, sys.argv[1:5])
ok, C = param4.run(l1, l2, v1, v2, 1, verbose=True)
json.dump({'cell': [l1, l2, v1, v2], 'ok': bool(ok), 'CELL': list(param4.CELL), 'C': (C.tolist() if ok else None)},
          open(f'cell_{l1}_{l2}_{v1}_{v2}.json', 'w'))
print('saved', ok)
