import IGBlueprint.Lib.N32_3FinCu
import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N30_1RawClock

/-!
# Node 34.5, step `LiftStep`: the clock of the future of a mark

`moves`: a contour in area time does not stand still. `solid`: the image of a time interval has an interior. `arm_clock`: the canonical
clock of the right side of the contour at `z`, as an increasing function of the time after the visit to `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N32_2Fin (Full)

local notation "I" => unitInterval

variable {c : Contour} {z : ℂ}

theorem moves (hA : c.areaTime) {t t' : ℝ} (h : t < t') : ∃ r ∈ Icc t t', c.η r ≠ c.η t := by
  by_contra hn
  push Not at hn
  have h1 := hA t t' h.le
  have h2 : volume (c.interval t t') = 0 := by
    refine measure_mono_null (t := {c.η t}) ?_ (measure_singleton _)
    rintro _ ⟨r, hr, rfl⟩
    exact hn r hr
  rw [h2, eq_comm, ENNReal.ofReal_eq_zero] at h1
  linarith

theorem solid {e e' : ℂ → PlaneRay} {S : Set ℂ} {T : ℂ → ℝ} (F : Full e e' S c T) {t t' : ℝ} (h : t < t') :
    (interior (c.η '' Icc t t')).Nonempty := by
  obtain ⟨_, h1, ⟨x, hx, rfl⟩⟩ := F.thru.dense.inter_open_nonempty (Ioo t t') isOpen_Ioo (nonempty_Ioo.2 h)
  obtain ⟨_, h2, ⟨y, hy, rfl⟩⟩ := F.thru.dense.inter_open_nonempty (Ioo (T x) t') isOpen_Ioo (nonempty_Ioo.2 h1.2)
  have h3 := (F.cell x hx y hy ((F.thru.lt x hx y hy).2 h2.1)).1
  have h4 : (c.η '' Icc (T x) (T y)).Nonempty := ⟨_, T x, ⟨le_rfl, h2.1.le⟩, rfl⟩
  rw [h3] at h4
  exact (closure_nonempty_iff.1 h4).mono (interior_mono (image_mono (Icc_subset_Icc h1.1.le h2.2.le)))

theorem raw_right (hc : c ∈ Gd) {r : ℝ} (hr : 0 ≤ r) : rawArm z .right c (ti r hr) = pt (c.η (c.through z + r)) := by
  rw [rawArm_apply, ite_eq_left hc, arm, ite_eq_left (ti_lt hr), mul_div_assoc, ti_ratio]
  congr 2
  simp only [Side.sign]; ring

theorem raw_moves (hA : c.atArea) (a b : I) (hab : a < b) :
    ∃ x ∈ Icc a b, rawArm z .right c x ≠ rawArm z .right c a := by
  have hc : c ∈ Gd := ⟨hA.1, hA.2.1⟩
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hm1 : (m : ℝ) < 1 := lt_of_lt_of_le (show (m : ℝ) < b from hmb) b.2.2
  obtain ⟨r, hr, rfl⟩ := ti_surj a ((show (a : ℝ) < m from ham).trans hm1)
  obtain ⟨r', hr', rfl⟩ := ti_surj m hm1
  have h1 : r < r' := not_le.1 fun h => ham.not_ge ((ti_le hr' hr).2 h)
  obtain ⟨s, hs, hne⟩ := moves hA.2.2 (show c.through z + r < c.through z + r' by linarith)
  have h2 : 0 ≤ s - c.through z := by linarith [hs.1]
  refine ⟨ti _ h2, ⟨(ti_le hr h2).2 (by linarith [hs.1]), ((ti_le h2 hr').2 (by linarith [hs.2])).trans hmb.le⟩, ?_⟩
  rw [raw_right hc h2, raw_right hc hr, add_sub_cancel]
  exact fun h => hne (OnePoint.coe_injective h)

/-- **The clock of the right side.** -/
theorem arm_clock (hA : c.atArea) (z : ℂ) : ∃ θ : ℝ → ℝ, ContinuousOn θ (Ici (c.through z)) ∧ StrictMonoOn θ (Ici (c.through z)) ∧
    θ (c.through z) = 0 ∧ (∀ t ∈ Ici (c.through z), θ t ∈ Ico (0 : ℝ) 1 ∧ (c.side z .right).run (θ t) = pt (c.η t)) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ici (c.through z), θ t = s) ∧
    ∀ s ∈ I, ∀ t ∈ I, s < t → ∃ r ∈ Icc s t, (c.side z .right).run r ≠ (c.side z .right).run s := by
  have hc : c ∈ Gd := ⟨hA.1, hA.2.1⟩
  have he : c.side z .right = Curve.ofRaw (rawArm z .right c) := side_eq hc z .right
  obtain ⟨E, hE, -, hE0, hE1, hr⟩ := N30_1RawClock.exists_raw_clock (raw_moves (z := z) hA)
  rw [← he] at hr
  have hmax : ∀ {t}, t ∈ Ici (c.through z) → max (t - c.through z) 0 = t - c.through z := fun ht =>
    max_eq_left (sub_nonneg.2 ht)
  let ψ : ℝ → I := fun t => ti (max (t - c.through z) 0) (le_max_right _ _)
  have hψ : ∀ {t r} (hr : 0 ≤ r), t = c.through z + r → ψ t = ti r hr := fun {t r} hr h => by
    refine Subtype.ext ?_
    show max (t - c.through z) 0 / (1 + max (t - c.through z) 0) = r / (1 + r)
    rw [h, add_sub_cancel_left, max_eq_left hr]
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) _
    have := le_max_right (t - c.through z) 0
    positivity
  have hψm : ∀ s ∈ Ici (c.through z), ∀ t ∈ Ici (c.through z), s < t → ψ s < ψ t := fun s hs t ht h =>
    not_le.1 fun h1 => by
      have := (ti_le _ _).1 h1
      rw [hmax hs, hmax ht] at this
      linarith
  refine ⟨fun t => E (ψ t), (continuous_subtype_val.comp (E.continuous.comp hψc)).continuousOn,
    fun s hs t ht h => hE (hψm s hs t ht h), ?_, fun t ht => ⟨⟨(E _).2.1, ?_⟩, ?_⟩, fun s hs => ?_, fun s hs t ht hst => ?_⟩
  · have h1 : ψ (c.through z) = 0 := (hψ le_rfl (add_zero _).symm).trans (Subtype.ext (by show (0 : ℝ) / (1 + 0) = 0; simp))
    show ((E (ψ _) : I) : ℝ) = 0
    rw [h1, hE0]; rfl
  · have h1 : ψ t < 1 := ti_lt _
    have h2 := hE h1
    rw [hE1] at h2
    exact h2
  · show (c.side z .right).run (E (ψ t)) = _
    rw [hr, hψ (sub_nonneg.2 ht) (add_sub_cancel _ _).symm, raw_right hc, add_sub_cancel]
  · obtain ⟨a, ha⟩ := E.surjective ⟨s, hs.1, hs.2.le⟩
    have h1 : (a : ℝ) < 1 := by
      refine lt_of_le_of_ne a.2.2 fun h => ?_
      rw [show a = 1 from Subtype.ext h, hE1] at ha
      exact hs.2.ne (congrArg Subtype.val ha).symm
    obtain ⟨r, hr0, rfl⟩ := ti_surj a h1
    refine ⟨c.through z + r, le_add_of_nonneg_right hr0, ?_⟩
    show ((E (ψ _) : I) : ℝ) = s
    rw [hψ hr0 rfl, ha]
  · obtain ⟨a, ha⟩ := E.surjective ⟨s, hs⟩
    obtain ⟨b, hb⟩ := E.surjective ⟨t, ht⟩
    have h1 : a < b := hE.lt_iff_lt.1 (by rw [ha, hb]; exact hst)
    obtain ⟨x, hx, hne⟩ := raw_moves (z := z) hA a b h1
    have h2 := hE.monotone hx.1
    have h3 := hE.monotone hx.2
    rw [ha] at h2
    rw [hb] at h3
    refine ⟨E x, ⟨h2, h3⟩, ?_⟩
    rw [hr, show s = ((E a : I) : ℝ) by rw [ha], hr]
    exact hne

end IGBlueprint.Lib.N34_5Fin
