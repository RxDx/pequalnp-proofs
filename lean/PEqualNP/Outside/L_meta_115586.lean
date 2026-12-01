import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_115586_aux

def C : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.and, [11, 12]⟩
  ], 0⟩

end PEqualNP.Outside.L_meta_115586_aux

open PEqualNP.Outside.L_meta_115586_aux in
theorem PEqualNP.Outside.L_meta_115586 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1))) := by
  refine ⟨C, ?_, ?_, ?_, 14, 13, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · simp [C, PEqualNP.CircuitLowerBounds.Circuit.size]
  · intro k g hk
    have hklt : k < 9 := by
      by_contra h
      have hnone : C.gates[k]? = none := List.getElem?_eq_none (by simpa [C] using Nat.le_of_not_lt h)
      simp [hnone] at hk
    have hall : ∀ k : Fin 9, (C.gates[k]).inputs.all (fun a => decide (a < 6 + k)) = true := by
      decide
    have hg : g = C.gates[k] := by
      rw [List.getElem?_eq_getElem (by simpa [C] using hklt)] at hk
      exact (Option.some.inj hk).symm
    subst hg
    intro a ha
    have h := (List.all_eq_true.mp (hall ⟨k, hklt⟩)) a ha
    simpa using h
  · decide
  · decide
