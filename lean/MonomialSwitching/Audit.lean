import MonomialSwitching

/-! # Formal Axiom Audit for `MonomialSwitching`

Verifies that every headline theorem depends STRICTLY on the three standard foundational
axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and
zero `native_decide` / `Lean.ofReduceBool`.
-/

#print axioms MonomialSwitching.SwitchableSystem.lift
#print axioms MonomialSwitching.BivariateBase.bivariate_codim_switchable
#print axioms MonomialSwitching.bihan_circuit_bound
#print axioms MonomialSwitching.record_B32_ge_9
#print axioms MonomialSwitching.record_B33_ge_15
#print axioms MonomialSwitching.record_B34_ge_24
#print axioms MonomialSwitching.record_B35_ge_33
#print axioms MonomialSwitching.record_B36_ge_45
#print axioms MonomialSwitching.record_B37_ge_57
#print axioms MonomialSwitching.record_B3k_quadratic
#print axioms MonomialSwitching.record_Bn2_ge_3n
#print axioms MonomialSwitching.record_B42_ge_12
#print axioms MonomialSwitching.record_B52_ge_15
#print axioms MonomialSwitching.record_Bn3_ge_9n_sub_12
#print axioms MonomialSwitching.record_B43_ge_24
#print axioms MonomialSwitching.record_B53_ge_33
#print axioms MonomialSwitching.record_B44_ge_39
#print axioms MonomialSwitching.record_B54_ge_63
#print axioms MonomialSwitching.record_B55_ge_102
#print axioms MonomialSwitching.record_B56_ge_165
#print axioms MonomialSwitching.record_B77_ge_699
#print axioms MonomialSwitching.fibonacci_diagonal_bound
#print axioms MonomialSwitching.exponential_B3r_3r_ge_15_pow
#print axioms MonomialSwitching.exponential_B5r_5r_ge_102_pow
#print axioms MonomialSwitching.exponential_B7r_7r_ge_699_pow
#print axioms MonomialSwitching.exponential_B3r_2r_ge_9_pow
#print axioms MonomialSwitching.exponential_B4r_2r_ge_12_pow
#print axioms MonomialSwitching.exponential_B4r_3r_ge_24_pow
#print axioms MonomialSwitching.conditional_odd_diagonal_beats_el_hilany
