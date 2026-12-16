import Target
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-- The printed bound fails already for the free matroid on two elements with two
distinct weights, so the frozen proposition is false. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  have hground : (Matroid.freeOn (Set.univ : Set (Fin 2))).E = Set.univ := Matroid.freeOn_ground
  have key := h 2 Nat.prime_two (Fin 2) (Matroid.freeOn (Set.univ : Set (Fin 2))) hground ![0, 1]
  have hbase : (Matroid.freeOn (Set.univ : Set (Fin 2))).IsBase
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [Matroid.freeOn_isBase_iff, Finset.coe_univ]
  have hsum : ∑ b ∈ (Finset.univ : Finset (Fin 2)), (![0, 1] : Fin 2 → ZMod 2) b = 1 := by
    rw [Fin.sum_univ_two]
    decide
  have hsums : primeSums369 (Matroid.freeOn (Set.univ : Set (Fin 2)))
      (![0, 1] : Fin 2 → ZMod 2) = {1} := by
    ext s
    constructor
    · rintro ⟨B, hB, rfl⟩
      have hBu : (B : Set (Fin 2)) = Set.univ := Matroid.freeOn_isBase_iff.1 hB
      have hBe : B = Finset.univ := Finset.coe_injective (by rw [hBu, Finset.coe_univ])
      rw [hBe]
      exact hsum
    · intro hs
      refine ⟨Finset.univ, hbase, ?_⟩
      rw [hsum]
      exact (Set.mem_singleton_iff.1 hs).symm
  have hpre0 : ((![0, 1] : Fin 2 → ZMod 2) ⁻¹' {0}) = {0} := by
    ext i
    fin_cases i <;> simp
  have hpre1 : ((![0, 1] : Fin 2 → ZMod 2) ⁻¹' {1}) = {1} := by
    ext i
    fin_cases i <;> simp
  have hranks : primeRanks369 (Matroid.freeOn (Set.univ : Set (Fin 2)))
      (![0, 1] : Fin 2 → ZMod 2) = 2 := by
    unfold primeRanks369
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton, hpre0, hpre1,
      Matroid.eRk_freeOn (Set.subset_univ _), Matroid.eRk_freeOn (Set.subset_univ _)]
    simp
  rw [hranks, hsums, Set.ncard_singleton] at key
  omega
