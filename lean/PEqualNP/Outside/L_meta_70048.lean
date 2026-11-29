import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706690 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [16, 0]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
