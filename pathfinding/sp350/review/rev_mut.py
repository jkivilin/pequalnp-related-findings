import sys
sys.path.insert(0, sys.argv[1])
import importlib
K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
for mod in ("cr_lib2","cr_lib3"):
    m = importlib.import_module(mod)
    for t1 in (False, True):
        try:
            m.run(mod, 4, K4, [1,0,0,0], 3, t1=t1, mutate=True); print(mod, "t1", t1, "NOT CAUGHT")
        except AssertionError as e:
            print(mod, "t1", t1, "caught:", e)
