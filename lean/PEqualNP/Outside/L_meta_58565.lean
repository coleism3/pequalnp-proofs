import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58565 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297145 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 12]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
