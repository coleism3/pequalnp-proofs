import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51580733216 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [19, 0]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [22, 18]⟩, ⟨.or, [16, 23]⟩, ⟨.or, [24, 15]⟩], 25⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
