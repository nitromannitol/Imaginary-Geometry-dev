import IGBlueprint.Lib.RadGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib

/-! # Sewing radial Loewner chains: solutions, maps and domains

With `W' = shiftW W s` (the driver after time `s`), a radial trajectory on `[0, s + r]` is a
trajectory on `[0, s]` followed by a trajectory of `W'` on `[0, r]`. Hence
`radialMap W (s + r) = radialMap W' r ∘ radialMap W s` and the radial domain at `s + r` is the
preimage of the domain of `W'` at `r` (`mem_radialDomain_add_iff`). -/

/-- The driver after time `s`. -/
def shiftW (W : Angle) (s : ℝ≥0) : Angle := fun r => W (s + r)

theorem toNNReal_add {s : ℝ≥0} {u : ℝ} (hu : 0 ≤ u) : ((s : ℝ) + u).toNNReal = s + u.toNNReal := by
  rw [Real.toNNReal_add s.coe_nonneg hu, Real.toNNReal_coe]

theorem radField_shift (W : Angle) (s : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) (ζ : ℂ) :
    radField (shiftW W s) u ζ = radField W ((s : ℝ) + u) ζ := by
  simp only [radField, shiftW, toNNReal_add hu]

variable {W : Angle}

/-- A trajectory on `[0, s + r]` splits at `s`. -/
theorem diskSol_split {s r : ℝ≥0} {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W (s + r) z y) :
    DiskSol W s z y ∧ DiskSol (shiftW W s) r (y s) (fun u => y (s + u)) := by
  obtain ⟨h0, hD, hd⟩ := h
  have hsr : ((s + r : ℝ≥0) : ℝ) = s + r := NNReal.coe_add s r
  rw [hsr] at hD hd
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 (s + r) := Icc_subset_Icc_right (by linarith [r.coe_nonneg])
  refine ⟨⟨h0, hD.mono_left hsub, fun u hu => (hd u (hsub hu)).mono hsub⟩,
    ⟨by simp, fun u hu => hD ⟨by linarith [hu.1, s.coe_nonneg], by linarith [hu.2]⟩,
      fun u hu => ?_⟩⟩
  have hmem : (s : ℝ) + u ∈ Icc (0 : ℝ) (s + r) := ⟨by linarith [hu.1, s.coe_nonneg],
    by linarith [hu.2]⟩
  have hmaps : MapsTo (fun v : ℝ => (s : ℝ) + v) (Icc 0 (r : ℝ)) (Icc 0 (s + r)) :=
    fun v hv => ⟨by linarith [hv.1, s.coe_nonneg], by linarith [hv.2]⟩
  have htr : HasDerivWithinAt (fun v : ℝ => (s : ℝ) + v) 1 (Icc 0 (r : ℝ)) u :=
    (hasDerivAt_id u).const_add _ |>.hasDerivWithinAt
  have := (hd _ hmem).scomp u htr hmaps
  rw [one_smul] at this
  show HasDerivWithinAt (fun u => y (s + u)) (radField (shiftW W s) u (y (s + u)))
    (Icc 0 (r : ℝ)) u
  rw [radField_shift W s hu.1]
  exact this

/-- Trajectories concatenate. -/
theorem diskSol_concat {s r : ℝ≥0} {z : ℂ} {y₁ y₂ : ℝ → ℂ} (h₁ : DiskSol W s z y₁)
    (h₂ : DiskSol (shiftW W s) r (y₁ s) y₂) :
    DiskSol W (s + r) z (fun u => if u ≤ s then y₁ u else y₂ (u - s)) := by
  obtain ⟨h10, h1D, h1d⟩ := h₁
  obtain ⟨h20, h2D, h2d⟩ := h₂
  have hsr : ((s + r : ℝ≥0) : ℝ) = s + r := NNReal.coe_add s r
  refine ⟨by simp [h10], fun u hu => ?_, fun u hu => ?_⟩
  all_goals rw [hsr] at hu
  · by_cases hus : u ≤ s
    · simp only [if_pos hus]; exact h1D ⟨hu.1, hus⟩
    · simp only [if_neg hus]
      exact h2D ⟨by linarith [not_le.1 hus], by linarith [hu.2]⟩
  · rw [hsr]
    set y := fun u : ℝ => if u ≤ (s : ℝ) then y₁ u else y₂ (u - s)
    have hsmid : (0 : ℝ) ≤ s := s.coe_nonneg
    have hmb : (s : ℝ) ≤ s + r := by linarith [r.coe_nonneg]
    refine hasDerivWithinAt_glue hu hsmid hmb (fun hus => ?_) (fun hus => ?_) (by simp [h20])
    · have : y u = y₁ u := by simp only [y, if_pos hus]
      rw [this]; exact h1d u ⟨hu.1, hus⟩
    · have hmem : u - s ∈ Icc (0 : ℝ) r := ⟨by linarith, by linarith [hu.2]⟩
      have hmaps : MapsTo (fun v : ℝ => v - s) (Icc (s : ℝ) (s + r)) (Icc 0 (r : ℝ)) :=
        fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have htr : HasDerivWithinAt (fun v : ℝ => v - s) 1 (Icc (s : ℝ) (s + r)) u :=
        ((hasDerivAt_id u).sub_const _).hasDerivWithinAt
      have h : HasDerivWithinAt (fun v => y₂ (v - s))
          (radField (shiftW W s) (u - s) (y₂ (u - s))) (Icc (s : ℝ) (s + r)) u := by
        have := (h2d _ hmem).scomp u htr hmaps
        rwa [one_smul] at this
      rw [radField_shift W s hmem.1] at h
      have hval : y u = y₂ (u - s) := by
        rcases hus.lt_or_eq with hlt | heq
        · simp only [y, if_neg (not_le.2 hlt)]
        · simp only [y, ← heq, le_refl, if_true, sub_self, h20]
      rw [show (s : ℝ) + (u - s) = u by ring] at h
      rw [hval]
      exact h

theorem mem_radialDomain_add_iff {s r : ℝ≥0} {z : ℂ} :
    z ∈ radialDomain W (s + r) ↔
      z ∈ radialDomain W s ∧ radialMap W s z ∈ radialDomain (shiftW W s) r := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := diskSol_split hy
    refine ⟨⟨y, h1⟩, ?_⟩
    rw [radialMap_eq h1]
    exact ⟨_, h2⟩
  · rintro ⟨⟨y₁, h1⟩, ⟨y₂, h2⟩⟩
    rw [radialMap_eq h1] at h2
    exact ⟨_, diskSol_concat h1 h2⟩

theorem radialMap_add {s r : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain W (s + r)) :
    radialMap W (s + r) z = radialMap (shiftW W s) r (radialMap W s z) := by
  obtain ⟨y, hy⟩ := hz
  obtain ⟨h1, h2⟩ := diskSol_split hy
  rw [radialMap_eq hy, radialMap_eq h1, radialMap_eq h2]
  simp [NNReal.coe_add]

end IGBlueprint.Lib.RadSew
