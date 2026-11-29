import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790183 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [15, 0]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [18, 16]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
