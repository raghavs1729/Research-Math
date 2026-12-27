import P.Bridge.Triple3.Data.D33_0
import P.Bridge.Triple3.Data.D33_1
import P.Bridge.Triple3.Data.D33_2
import P.Bridge.Triple3.Data.D33_3
import P.Bridge.Triple3.Data.D33_4

/-! `All33` from the data files, and `Triple3R10` from the input statements. -/

namespace BridgePlan.Triple3.Data

open BridgePlan.Finite2 BridgePlan.Finite2.SysB

theorem leaves_eq : ((leavesB 3 3).filter fun F => colsOK 3 F && canonical 3 3 F) =
    ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33] : List Table) := by
  decide +kernel

theorem oks : ∀ Fv ∈ ([(t0, v0), (t1, v1), (t2, v2), (t3, v3), (t4, v4), (t5, v5), (t6, v6), (t7, v7), (t8, v8), (t9, v9), (t10, v10), (t11, v11), (t12, v12), (t13, v13), (t14, v14), (t15, v15), (t16, v16), (t17, v17), (t18, v18), (t19, v19), (t20, v20), (t21, v21), (t22, v22), (t23, v23), (t24, v24), (t25, v25), (t26, v26), (t27, v27), (t28, v28), (t29, v29), (t30, v30), (t31, v31), (t32, v32), (t33, v33)] : List (Table × Verdict)),
    check33 Fv.1 Fv.2 = true :=
  List.forall_mem_cons.2 ⟨ok0, List.forall_mem_cons.2 ⟨ok1, List.forall_mem_cons.2 ⟨ok2, List.forall_mem_cons.2 ⟨ok3, List.forall_mem_cons.2 ⟨ok4, List.forall_mem_cons.2 ⟨ok5, List.forall_mem_cons.2 ⟨ok6, List.forall_mem_cons.2 ⟨ok7, List.forall_mem_cons.2 ⟨ok8, List.forall_mem_cons.2 ⟨ok9, List.forall_mem_cons.2 ⟨ok10, List.forall_mem_cons.2 ⟨ok11, List.forall_mem_cons.2 ⟨ok12, List.forall_mem_cons.2 ⟨ok13, List.forall_mem_cons.2 ⟨ok14, List.forall_mem_cons.2 ⟨ok15, List.forall_mem_cons.2 ⟨ok16, List.forall_mem_cons.2 ⟨ok17, List.forall_mem_cons.2 ⟨ok18, List.forall_mem_cons.2 ⟨ok19, List.forall_mem_cons.2 ⟨ok20, List.forall_mem_cons.2 ⟨ok21, List.forall_mem_cons.2 ⟨ok22, List.forall_mem_cons.2 ⟨ok23, List.forall_mem_cons.2 ⟨ok24, List.forall_mem_cons.2 ⟨ok25, List.forall_mem_cons.2 ⟨ok26, List.forall_mem_cons.2 ⟨ok27, List.forall_mem_cons.2 ⟨ok28, List.forall_mem_cons.2 ⟨ok29, List.forall_mem_cons.2 ⟨ok30, List.forall_mem_cons.2 ⟨ok31, List.forall_mem_cons.2 ⟨ok32, List.forall_mem_cons.2 ⟨ok33, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all33 : All33 := all33_of [(t0, v0), (t1, v1), (t2, v2), (t3, v3), (t4, v4), (t5, v5), (t6, v6), (t7, v7), (t8, v8), (t9, v9), (t10, v10), (t11, v11), (t12, v12), (t13, v13), (t14, v14), (t15, v15), (t16, v16), (t17, v17), (t18, v18), (t19, v19), (t20, v20), (t21, v21), (t22, v22), (t23, v23), (t24, v24), (t25, v25), (t26, v26), (t27, v27), (t28, v28), (t29, v29), (t30, v30), (t31, v31), (t32, v32), (t33, v33)] leaves_eq oks

end BridgePlan.Triple3.Data

namespace BridgePlan.Triple3

open BridgePlan.Finite2

/-- **`Triple3R10`** (run counts `(3, 3, 3)`, `10 ≤ r`) from the input statements `rigid_rational` and `diam_pair`. -/
theorem triple3R10 (hR : RigidH) (hD : DiamPairH) : Triple3R10 :=
  triple3R10_of hR hD Data.all33

end BridgePlan.Triple3
