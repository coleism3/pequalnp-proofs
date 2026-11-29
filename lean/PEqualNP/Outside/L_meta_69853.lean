import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69853 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8555553 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [8]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
