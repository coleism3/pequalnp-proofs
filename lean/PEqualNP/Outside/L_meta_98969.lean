import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98969 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1230350450601973247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446742951864093696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [9, 14]⟩], 17⟩, ?_, by decide, ?_, 16, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g h a ha
    have key : ∀ k : Fin 12, ∀ g ∈ ([⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [9, 14]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k.val]?, ∀ a ∈ g.inputs, a < 6 + k.val := by decide
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
    exact key ⟨k, hk⟩ g h a ha
