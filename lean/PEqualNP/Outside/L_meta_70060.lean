import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9707750 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [17, 15]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
