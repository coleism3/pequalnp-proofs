import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65028 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18395462 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [16, 0]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
