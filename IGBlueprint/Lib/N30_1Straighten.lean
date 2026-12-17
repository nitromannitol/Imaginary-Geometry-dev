import IGBlueprint.Lib.N30_1Arc

/-! A Jordan face can be straightened at any point in the open arc of its boundary. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N30_1Straighten

private def reparametrize (t s : ℝ) : ℝ :=
  min (2 * t * s) t + max (2 * (1 - t) * (s - 1 / 2)) 0

private theorem reparametrize_left {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ≤ 1 / 2) :
    reparametrize t s = 2 * t * s := by
  have hmin : 2 * t * s ≤ t := by
    calc
      2 * t * s ≤ 2 * t * (1 / 2) := mul_le_mul_of_nonneg_left hs (by linarith [ht.1])
      _ = t := by ring
  have hmax : 2 * (1 - t) * (s - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (sub_nonpos.mpr hs)
  simp only [reparametrize, min_eq_left hmin, max_eq_right hmax, add_zero]

private theorem reparametrize_right {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : 1 / 2 ≤ s) :
    reparametrize t s = t + 2 * (1 - t) * (s - 1 / 2) := by
  have hmin : t ≤ 2 * t * s := by
    calc
      t = 2 * t * (1 / 2) := by ring
      _ ≤ 2 * t * s := mul_le_mul_of_nonneg_left hs (by linarith [ht.1])
  have hmax : 0 ≤ 2 * (1 - t) * (s - 1 / 2) :=
    mul_nonneg (by linarith [ht.2]) (sub_nonneg.mpr hs)
  simp only [reparametrize, min_eq_right hmin, max_eq_left hmax]

private theorem strictMono_reparametrize {t : ℝ} (ht : t ∈ Ioo 0 1) :
    StrictMono (reparametrize t) := by
  intro x y hxy
  have hleft : 0 < 2 * t := by linarith [ht.1]
  have hright : 0 < 2 * (1 - t) := by linarith [ht.2]
  by_cases hy : y ≤ 1 / 2
  · rw [reparametrize_left ht (hxy.le.trans hy), reparametrize_left ht hy]
    exact mul_lt_mul_of_pos_left hxy hleft
  by_cases hx : 1 / 2 ≤ x
  · rw [reparametrize_right ht hx, reparametrize_right ht (le_of_not_ge hy)]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hright) _
  · calc
      reparametrize t x < t := by
        rw [reparametrize_left ht (le_of_not_ge hx)]
        calc
          2 * t * x < 2 * t * (1 / 2) := mul_lt_mul_of_pos_left (lt_of_not_ge hx) hleft
          _ = t := by ring
      _ ≤ reparametrize t y := by
        rw [reparametrize_right ht (le_of_not_ge hy)]
        exact le_add_of_nonneg_right (mul_nonneg hright.le (sub_nonneg.mpr (le_of_not_ge hy)))

/-- Given two arcs bounding a Jordan face, the straightening homeomorphism may send the
origin to any prescribed point of the first open arc. -/
theorem exists_straighten_at {u v : ℝ → ℂ} {a b p : ℂ}
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (huv : arc u ∩ arc v ⊆ {a, b})
    (hp : p ∈ arcInt u) :
    ∃ F : ℂ ≃ₜ ℂ, F 0 = p ∧ F '' (Complex.ofReal '' Ioo (-1) 1) = arcInt u ∧
      F '' (IGBlueprint.H ∩ IGBlueprint.D) = jordanIn (arc u ∪ arc v) := by
  obtain ⟨t, ht, rfl⟩ := hp
  let R := reparametrize t
  have hR : Continuous R := by unfold R reparametrize; fun_prop
  have hmono : StrictMono R := strictMono_reparametrize ht
  have h0 : R 0 = 0 := by change reparametrize t 0 = 0; rw [reparametrize_left ht (by norm_num)]; ring
  have h1 : R 1 = 1 := by change reparametrize t 1 = 1; rw [reparametrize_right ht (by norm_num)]; ring
  have hmid : R (1 / 2) = t := by change reparametrize t (1 / 2) = t; rw [reparametrize_left ht le_rfl]; ring
  have hmap : MapsTo R (Icc 0 1) (Icc 0 1) := by
    intro x hx
    exact ⟨h0 ▸ hmono.monotone hx.1, h1 ▸ hmono.monotone hx.2⟩
  have hmap' : MapsTo R (Ioo 0 1) (Ioo 0 1) := by
    intro x hx
    exact ⟨h0 ▸ hmono hx.1, h1 ▸ hmono hx.2⟩
  have hIcc : R '' Icc 0 1 = Icc 0 1 := by
    refine (image_subset_iff.mpr hmap).antisymm ?_
    simpa only [h0, h1] using intermediate_value_Icc zero_le_one hR.continuousOn
  have hIoo : R '' Ioo 0 1 = Ioo 0 1 := by
    refine (image_subset_iff.mpr hmap').antisymm ?_
    simpa only [h0, h1] using intermediate_value_Ioo zero_le_one hR.continuousOn
  have huR : IsArcFrom (u ∘ R) a b :=
    ⟨hu.1.comp hR.continuousOn hmap, hu.2.1.comp hmono.injective.injOn hmap,
      by simpa only [Function.comp_apply, h0] using hu.2.2.1,
      by simpa only [Function.comp_apply, h1] using hu.2.2.2⟩
  have harc : arc (u ∘ R) = arc u := by
    change (u ∘ R) '' Icc 0 1 = u '' Icc 0 1
    calc
      (u ∘ R) '' Icc 0 1 = u '' (R '' Icc 0 1) := (image_image u R _).symm
      _ = u '' Icc 0 1 := congrArg (Set.image u) hIcc
  have hArcInt : arcInt (u ∘ R) = arcInt u := by
    change (u ∘ R) '' Ioo 0 1 = u '' Ioo 0 1
    calc
      (u ∘ R) '' Ioo 0 1 = u '' (R '' Ioo 0 1) := (image_image u R _).symm
      _ = u '' Ioo 0 1 := congrArg (Set.image u) hIoo
  obtain ⟨F, hF0, hFS, hFD⟩ := N30_1Arc.exists_straighten huR hv (harc.symm ▸ huv)
  exact ⟨F, hF0.trans (congrArg u hmid), hFS.trans hArcInt,
    hFD.trans (congrArg jordanIn (congrArg (· ∪ arc v) harc))⟩

end IGBlueprint.Lib.N30_1Straighten
