import Mathlib

#check Classical.em

#check irrational_sqrt_two

#check Real.rpow_mul

theorem irrat_pow_irrat_rat
    : ∃ (x y : ℝ), Irrational x ∧ Irrational y ∧ ¬ Irrational (x ^ y) := by
        have elimination :=
            Classical.em (Irrational (√2^√2))
        rcases elimination with Caso_1 | Caso_2
        · use √2^√2, √2
          have irracional : Irrational √2 := by
              exact irrational_sqrt_two

          have ecuacion : (√2^√2)^√2 = 2 := by
              calc
                (√2^√2)^√2 = √2^(√2*√2) := by 
                    have positivo : 0 ≤ √2 := by
                        simp
                    have multiplicacion_de_exponentes := Real.rpow_mul positivo √2 √2
                    rw [multiplicacion_de_exponentes]
                _ = √2^2 := by simp
                _ = 2 := by simp
          have racional : ¬ Irrational ((√2^√2)^√2) := by
            rw [ecuacion]
            simp
          exact ⟨Caso_1, irracional, racional⟩
        · use √2, √2
          have irracional : Irrational √2 := by
              exact irrational_sqrt_two
          exact ⟨irracional, irracional, Caso_2⟩

