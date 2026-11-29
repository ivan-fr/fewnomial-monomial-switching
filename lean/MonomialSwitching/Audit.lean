import MonomialSwitching

/-! # Formal Axiom Audit for `MonomialSwitching`

Verifies that every exported theorem depends STRICTLY on the three standard foundational
axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and
zero `native_decide` / `Lean.ofReduceBool`.
-/

#print axioms MonomialSwitching.SwitchableSystem.lift
#print axioms MonomialSwitching.BivariateBase.bivariate_codim_switchable
#print axioms MonomialSwitching.bihan_circuit_bound
#print axioms MonomialSwitching.bound_B32_ge_9
#print axioms MonomialSwitching.bound_B33_ge_15
#print axioms MonomialSwitching.bound_B34_ge_24
#print axioms MonomialSwitching.bound_B35_ge_33
#print axioms MonomialSwitching.bound_B36_ge_45
#print axioms MonomialSwitching.bound_B37_ge_57
#print axioms MonomialSwitching.bound_B3k_quadratic
#print axioms MonomialSwitching.bound_Bn2_ge_3n
#print axioms MonomialSwitching.bound_B42_ge_12
#print axioms MonomialSwitching.bound_B52_ge_15
#print axioms MonomialSwitching.bound_Bn3_ge_9n_sub_12
#print axioms MonomialSwitching.bound_B43_ge_24
#print axioms MonomialSwitching.bound_B53_ge_33
#print axioms MonomialSwitching.bound_B44_ge_39
#print axioms MonomialSwitching.bound_B54_ge_63
#print axioms MonomialSwitching.bound_B55_ge_102
#print axioms MonomialSwitching.bound_B56_ge_165
#print axioms MonomialSwitching.bound_B77_ge_699
#print axioms MonomialSwitching.fibonacci_diagonal_bound
#print axioms MonomialSwitching.exponential_B3r_3r_ge_15_pow
#print axioms MonomialSwitching.exponential_B5r_5r_ge_102_pow
#print axioms MonomialSwitching.exponential_B7r_7r_ge_699_pow
#print axioms MonomialSwitching.exponential_B3r_2r_ge_9_pow
#print axioms MonomialSwitching.exponential_B4r_2r_ge_12_pow
#print axioms MonomialSwitching.exponential_B5r_2r_ge_15_pow
#print axioms MonomialSwitching.exponential_B4r_3r_ge_24_pow
#print axioms MonomialSwitching.exponential_B5r_3r_ge_33_pow
#print axioms MonomialSwitching.exponential_B3r_4r_ge_24_pow
#print axioms MonomialSwitching.exponential_B3r_5r_ge_33_pow
#print axioms MonomialSwitching.exponential_B3r_6r_ge_45_pow
#print axioms MonomialSwitching.exponential_B3r_7r_ge_57_pow
#print axioms MonomialSwitching.exponential_B5r_4r_ge_63_pow
#print axioms MonomialSwitching.exponential_B5r_6r_ge_165_pow
#print axioms MonomialSwitching.conditional_odd_diagonal_15_mul_7_pow
#print axioms MonomialSwitching.SwitchableSystem.liftBlockRight
#print axioms MonomialSwitching.SwitchableSystem.liftBlockLeft
#print axioms MonomialSwitching.bound_Bn2_quadratic
#print axioms MonomialSwitching.bound_B62_ge_19
#print axioms MonomialSwitching.bound_B82_ge_29
#print axioms MonomialSwitching.bound_Bn3_cubic
#print axioms MonomialSwitching.bound_B63_ge_45
#print axioms MonomialSwitching.bound_B83_ge_72
#print axioms MonomialSwitching.bound_B10_3_ge_115
#print axioms MonomialSwitching.bound_B16_3_ge_329
#print axioms MonomialSwitching.switchingEigenvalue_gt_brs
#print axioms MonomialSwitching.switching_right_eigenvalue_bound
#print axioms MonomialSwitching.switching_left_eigenvalue_bound
