import IGBlueprint.Lib.N21_1DiskCutCov

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Merge two compact cutoffs by taking the complement of the
product of their complements. -/
def mergeDiskCutoff {U : Window} (φ ψ : Test U) : Test U :=
  ⟨fun z => φ z+ψ z-φ z*ψ z,
    (φ.contDiff.add ψ.contDiff).sub (φ.contDiff.mul ψ.contDiff),
    (φ.hasCompactSupport.add ψ.hasCompactSupport).sub φ.hasCompactSupport.mul_right,
    (tsupport_sub _ _).trans (union_subset ((tsupport_add _ _).trans (union_subset φ.tsupport_subset ψ.tsupport_subset))
      (tsupport_mul_subset_left.trans φ.tsupport_subset))⟩

theorem mergeDiskCutoff_bounds {U : Window} {φ ψ : Test U} (hφ : ∀ z,φ z∈Icc 0 1) (hψ : ∀ z,ψ z∈Icc 0 1) (z : ℂ) :
    mergeDiskCutoff φ ψ z∈Icc 0 1 ∧ φ z≤ mergeDiskCutoff φ ψ z ∧ ψ z≤ mergeDiskCutoff φ ψ z := by
  have h₁ := hφ z
  have h₂ := hψ z
  change φ z+ψ z-φ z*ψ z ∈ Icc 0 1 ∧ φ z≤φ z+ψ z-φ z*ψ z ∧ ψ z≤φ z+ψ z-φ z*ψ z
  have ha := mul_nonneg h₁.1 (sub_nonneg.2 h₂.2)
  have hb := mul_nonneg h₂.1 (sub_nonneg.2 h₁.2)
  have hc := mul_nonneg (sub_nonneg.2 h₁.2) (sub_nonneg.2 h₂.2)
  exact ⟨⟨by nlinarith [h₁.1,h₂.1],by nlinarith⟩,by nlinarith,by nlinarith⟩

/-- An increasing sequence of smooth compact cutoffs can be chosen
which is eventually exactly one on each compact subset of the domain. -/
theorem exists_monotone_disk_cutoffs (U : Window) : ∃ χ : ℕ → Test U,
    (∀ n z,χ n z∈Icc 0 1) ∧ (∀ z,Monotone fun n => χ n z) ∧ ∀ K : Set ℂ,IsCompact K → K⊆U →
      ∀ᶠ n in atTop,EqOn (χ n) 1 K := by
  obtain ⟨φ,hφ,hOne⟩ := exists_disk_cutoffs U
  let χ : ℕ → Test U := fun n => Nat.rec (φ 0) (fun m χm => mergeDiskCutoff χm (φ (m+1))) n
  have hχ (n : ℕ) : ∀ z,χ n z∈Icc 0 1 := by
    induction n with
    | zero => exact hφ 0
    | succ n hn => exact fun z => (mergeDiskCutoff_bounds hn (hφ (n+1)) z).1
  have hmono (z : ℂ) : Monotone fun n => χ n z := monotone_nat_of_le_succ fun n =>
    (mergeDiskCutoff_bounds (hχ n) (hφ (n+1)) z).2.1
  have hle (n : ℕ) (z : ℂ) : φ n z≤χ n z := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (mergeDiskCutoff_bounds (hχ n) (hφ (n+1)) z).2.2
  refine ⟨χ,hχ,hmono,fun K hK hKU => ?_⟩
  filter_upwards [hOne K hK hKU] with n hn z hz
  exact le_antisymm (hχ n z).2 (by have h := hle n z;rw [hn hz] at h;exact h)

end IGBlueprint.Lib.N21_1Pair
