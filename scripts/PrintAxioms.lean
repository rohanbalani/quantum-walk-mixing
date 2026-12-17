import QuantumWalkMixing

/-! Run with `lake env lean scripts/PrintAxioms.lean`.
Each line should report only `propext`, `Classical.choice` and `Quot.sound`. -/

-- Even cycles (unconditional)
#print axioms EvenCycleMixing.even_cycle_deviation
#print axioms EvenCycleMixing.even_cycle_not_eps_uniform
#print axioms EvenCycleMixing.even_cycle_no_uniform_mixing

-- All cycles, assuming Schanuel's conjecture (an explicit hypothesis, not an axiom)
#print axioms AllCycles.cycle_mixing_of_schanuel
#print axioms AllCycles.cycle_no_uniform_mixing_of_schanuel
#print axioms AllCycles.no_uniform_mixing_21
#print axioms AllCycles.no_uniform_mixing_25

-- The hypothesis, for inspection
#print AllCycles.SchanuelConjecture
