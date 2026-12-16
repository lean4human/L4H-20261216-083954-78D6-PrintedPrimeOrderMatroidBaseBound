import Target
import Mathlib.Data.Set.Card

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro bound
  let M : Matroid (Fin 2) := Matroid.freeOn Set.univ
  let w : Fin 2 → ZMod 2 := fun _ => 0
  have proposed := bound 2 Nat.prime_two (Fin 2) M (by simp [M]) w
  have zeroFiber : w ⁻¹' ({0} : Set (ZMod 2)) = Set.univ := by
    ext i
    simp [w]
  have fullRank : (M.eRk (w ⁻¹' ({0} : Set (ZMod 2)))).toNat = 2 := by
    rw [zeroFiber, Matroid.eRk_freeOn (Set.Subset.refl Set.univ)]
    simp
  have rankLower : 2 ≤ primeRanks369 M w := by
    calc
      2 = (M.eRk (w ⁻¹' ({0} : Set (ZMod 2)))).toNat := fullRank.symm
      _ ≤ primeRanks369 M w :=
        Finset.single_le_sum (fun g _ => Nat.zero_le ((M.eRk (w ⁻¹' {g})).toNat))
          (Finset.mem_univ (0 : ZMod 2))
  have sumsSubset : primeSums369 M w ⊆ {0} := by
    rintro s ⟨B, _, hB⟩
    simpa [w] using hB.symm
  have sumsUpper : (primeSums369 M w).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard sumsSubset (Set.finite_singleton 0)
  rw [min_eq_left rankLower] at proposed
  omega
