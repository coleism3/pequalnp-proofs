import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65194 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444007 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [19, 14]⟩, ⟨.or, [17, 20]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
