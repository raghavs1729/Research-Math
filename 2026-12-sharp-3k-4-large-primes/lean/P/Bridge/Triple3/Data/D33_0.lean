import P.Bridge.Triple3.Sound

/-! Verdict data, run counts `(3, 3, 3)`. -/

namespace BridgePlan.Triple3.Data

open BridgePlan.Finite2 BridgePlan.Finite2.SysB BridgePlan.Finite2.Cert

def t0 : Table := [[0,0,1],[0,0,1],[1,1,2]]
def v0 : Verdict := .rankF [1,1,-2]
theorem ok0 : check33 t0 v0 = true := by decide +kernel

def t1 : Table := [[0,0,1],[0,0,1],[1,1,3]]
def v1 : Verdict := .rankF [0,1,-1]
theorem ok1 : check33 t1 v1 = true := by decide +kernel

def t2 : Table := [[0,0,1],[0,0,1],[1,2,2]]
def v2 : Verdict := .rankF [0,0,1]
theorem ok2 : check33 t2 v2 = true := by decide +kernel

def t3 : Table := [[0,0,1],[0,0,1],[1,2,3]]
def v3 : Verdict := .rankF [1,0,1]
theorem ok3 : check33 t3 v3 = true := by decide +kernel

def t4 : Table := [[0,0,1],[0,0,1],[2,2,3]]
def v4 : Verdict := .rankF [-1,2,-1]
theorem ok4 : check33 t4 v4 = true := by decide +kernel

def t5 : Table := [[0,0,1],[0,0,2],[1,2,2]]
def v5 : Verdict := .rankF [0,0,1]
theorem ok5 : check33 t5 v5 = true := by decide +kernel

def t6 : Table := [[0,0,1],[0,0,2],[1,2,3]]
def v6 : Verdict := .rankF [1,0,1]
theorem ok6 : check33 t6 v6 = true := by decide +kernel

def t7 : Table := [[0,0,1],[0,1,1],[1,1,2]]
def v7 : Verdict := .rankF [0,0,1]
theorem ok7 : check33 t7 v7 = true := by decide +kernel

def t8 : Table := [[0,0,1],[0,1,1],[1,1,3]]
def v8 : Verdict := .rankF [0,-1,1]
theorem ok8 : check33 t8 v8 = true := by decide +kernel

def t9 : Table := [[0,0,1],[0,1,1],[1,2,2]]
def v9 : Verdict := .rankF [0,0,1]
theorem ok9 : check33 t9 v9 = true := by decide +kernel

def t10 : Table := [[0,0,1],[0,1,1],[1,2,3]]
def v10 : Verdict := .rankInv [[-1,1,1],[0,1,1],[1,2,3]] [1,1,0]
theorem ok10 : check33 t10 v10 = true := by decide +kernel

def t11 : Table := [[0,0,1],[0,1,2],[1,2,2]]
def v11 : Verdict := .rankF [0,0,1]
theorem ok11 : check33 t11 v11 = true := by decide +kernel

def t13 : Table := [[0,0,1],[0,1,2],[1,2,4]]
def v13 : Verdict := .tree (.farkas [(8,16),(39,8),(23,16),(26,8),(17,8),(36,8),(31,8),(1,8),(30,8),(28,8),(11,8)])
theorem ok13 : check33 t13 v13 = true := by decide +kernel

def t14 : Table := [[0,0,1],[0,1,2],[1,3,3]]
def v14 : Verdict := .tree (.farkas [(27,1),(8,1),(37,2),(23,2),(34,3),(26,3),(0,1),(36,3),(31,1),(1,1),(33,2),(2,1),(9,1),(35,1),(3,1)])
theorem ok14 : check33 t14 v14 = true := by decide +kernel

def t15 : Table := [[0,0,1],[0,1,2],[1,3,4]]
def v15 : Verdict := .tree (.farkas [(27,1),(8,1),(37,2),(23,2),(34,3),(26,3),(0,1),(36,3),(31,1),(1,1),(33,2),(2,1),(9,1),(35,1),(3,1)])
theorem ok15 : check33 t15 v15 = true := by decide +kernel

def t16 : Table := [[0,0,1],[0,1,2],[2,2,3]]
def v16 : Verdict := .tree (.farkas [(27,2),(33,2),(18,2),(35,4),(39,2),(0,2),(38,6),(31,4),(1,2),(30,6),(23,4),(2,2),(28,6),(17,2),(3,2)])
theorem ok16 : check33 t16 v16 = true := by decide +kernel

def t17 : Table := [[0,0,1],[0,1,2],[2,2,4]]
def v17 : Verdict := .tree (.farkas [(33,1),(18,1),(35,1),(39,1),(0,2),(38,2),(31,1),(1,1),(30,2),(23,2),(2,1),(28,2),(17,1),(3,1)])
theorem ok17 : check33 t17 v17 = true := by decide +kernel

def t20 : Table := [[0,0,1],[0,1,3],[1,3,3]]
def v20 : Verdict := .rankF [0,-1,1]
theorem ok20 : check33 t20 v20 = true := by decide +kernel

def t21 : Table := [[0,0,1],[0,1,3],[1,3,4]]
def v21 : Verdict := .rankF [0,-1,1]
theorem ok21 : check33 t21 v21 = true := by decide +kernel

def t22 : Table := [[0,0,1],[0,1,3],[2,2,3]]
def v22 : Verdict := .tree (.farkas [(27,4),(35,8),(16,4),(38,4),(21,4),(5,4),(17,4),(33,4),(31,4),(30,8),(7,4),(2,4),(28,8)])
theorem ok22 : check33 t22 v22 = true := by decide +kernel

def t23 : Table := [[0,0,1],[0,1,3],[2,2,4]]
def v23 : Verdict := .rankInv [[-1,1,1],[0,2,2],[2,2,4]] [-1,1,1]
theorem ok23 : check33 t23 v23 = true := by decide +kernel

def t25 : Table := [[0,0,1],[0,1,3],[2,3,4]]
def v25 : Verdict := .rankInv [[-1,1,1],[0,2,2],[2,3,4]] [0,1,1]
theorem ok25 : check33 t25 v25 = true := by decide +kernel

def t26 : Table := [[0,0,1],[0,2,2],[1,2,4]]
def v26 : Verdict := .tree (.farkas [(27,12),(34,8),(14,8),(13,4),(35,4),(31,16),(26,16),(5,8),(36,12),(11,8),(7,8),(23,8),(2,4),(28,4),(19,4),(3,4)])
theorem ok26 : check33 t26 v26 = true := by decide +kernel

def t27 : Table := [[0,0,1],[0,2,2],[1,3,4]]
def v27 : Verdict := .tree (.farkas [(27,12),(34,8),(14,8),(13,4),(35,4),(31,16),(26,16),(5,8),(36,12),(11,8),(7,8),(23,8),(2,4),(28,4),(19,4),(3,4)])
theorem ok27 : check33 t27 v27 = true := by decide +kernel

def t28 : Table := [[0,0,1],[0,2,3],[1,3,4]]
def v28 : Verdict := .rankF [1,-1,1]
theorem ok28 : check33 t28 v28 = true := by decide +kernel

def t29 : Table := [[0,0,1],[1,1,2],[2,2,3]]
def v29 : Verdict := .rankF [1,1,1]
theorem ok29 : check33 t29 v29 = true := by decide +kernel

def t30 : Table := [[0,0,1],[1,1,2],[2,2,4]]
def v30 : Verdict := .rankF [1,1,0]
theorem ok30 : check33 t30 v30 = true := by decide +kernel

def t31 : Table := [[0,0,1],[1,1,2],[2,3,4]]
def v31 : Verdict := .rankF [1,1,0]
theorem ok31 : check33 t31 v31 = true := by decide +kernel

def t32 : Table := [[0,0,1],[1,1,3],[1,2,3]]
def v32 : Verdict := .rankF [1,0,1]
theorem ok32 : check33 t32 v32 = true := by decide +kernel

def t33 : Table := [[0,1,2],[1,2,3],[2,3,4]]
def v33 : Verdict := .rankF [1,1,1]
theorem ok33 : check33 t33 v33 = true := by decide +kernel

end BridgePlan.Triple3.Data
