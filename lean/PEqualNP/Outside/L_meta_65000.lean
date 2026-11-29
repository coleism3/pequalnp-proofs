import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366950 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [18, 13]⟩, ⟨.and, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
