import IGBlueprint.Lib.N72_8FinTtcDat
import IGBlueprint.Lib.N72_6FinCarClk
import IGBlueprint.Lib.N72_8FinSstOn
import IGBlueprint.Lib.N77_3FinFac

/-!
# Node 72.8, `TurnCone`: the clock of the walk of the lap on the base of the cap

`clock`: on `[-r₁, r₁]` (`r₁` below the radius of the cap) there is a strictly decreasing clock `n`, with `n 0 = v`, so that the point of the old side at `ν x` is the point `A (n x)` in the
chart of the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib

variable {D : Dat}

namespace Dat.Ok

theorem base_eq (h : D.Ok) : D.R.base = Ioo (-D.R.radius) D.R.radius := by
  show Ioo (D.R.center - D.R.radius) (D.R.center + D.R.radius) = _
  rw [h.st.ctr, zero_sub, zero_add]

theorem cap_eq (h : D.Ok) : points D.R.cap = halfDisk D.R.radius := by
  rw [Lst.cap_pts, h.st.ctr, Complex.ofReal_zero]; rfl

theorem anti (h : D.Ok) : StrictAntiOn D.ν D.R.base := fun a ha b hb hab => by
  have h1 := h.st.oldm b hb a ha
  rw [h.sl] at h1
  exact h1 (by show (-1 : ℝ) * b < -1 * a; linarith)

theorem hq1 (h : D.Ok) : D.q₀ < D.w₀ := h.hqv.trans h.hvw

/-- The points of the walk on the piece. -/
theorem walk_mem (h : D.Ok) {o : ℝ} (ho : o ∈ Ioo D.q₀ D.w₀) : D.A.run o ∈ closure half ∧ D.A.run o ∈ D.O ∧ D.A.run o ≠ pole := by
  have h1 : o ∈ Ico (0 : ℝ) 1 := ⟨h.hq₀.trans ho.1.le, ho.2.trans_le h.hw₀⟩
  refine ⟨h.tr ⟨o, ⟨h1.1, h1.2.le⟩, rfl⟩, h.trO ?_, h.fin o h1⟩
  rw [N15_1.trace_part D.A h.hq₀ h.hq1.le h.hw₀]; exact ⟨o, Ioo_subset_Icc_self ho, rfl⟩

theorem simA (h : D.Ok) : D.A.Simple := h.rest.simple

/-- **The clock from the walk to the old side.** -/
theorem clock_up (h : D.Ok) : ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc D.q₀ D.w₀) ∧ StrictMonoOn κ (Icc D.q₀ D.w₀) ∧ κ D.q₀ = D.lB ∧ κ D.w₀ = D.rB ∧
    ∀ v ∈ Icc D.q₀ D.w₀, D.B.run (κ v) = D.f (D.A.run v) := by
  have hsub : (D.A.part D.q₀ D.w₀).trace ⊆ closure half := by
    rw [N15_1.trace_part D.A h.hq₀ h.hq1.le h.hw₀]
    rintro _ ⟨o, ho, rfl⟩; exact h.tr ⟨o, ⟨h.hq₀.trans ho.1, ho.2.trans h.hw₀⟩, rfl⟩
  obtain ⟨-, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock h.simA h.simB h.hq₀ h.hq1.le h.hw₀ h.hlB.le h.hlr h.hrB.le (h.chart.1.2.mono hsub) h.map
  refine ⟨κ, k1, fun a ha b hb hab => lt_of_le_of_ne (k2 ha hb hab.le) fun e => ?_, k3, k4, k5⟩
  have hI : Icc a b ⊆ Icc D.q₀ D.w₀ := Icc_subset_Icc ha.1 hb.2
  have hJ : Icc a b ⊆ Icc (0 : ℝ) 1 := hI.trans (Icc_subset_Icc h.hq₀ h.hw₀)
  have h1 : ∀ o ∈ Icc a b, κ o = κ a := fun o ho => le_antisymm (by rw [e]; exact k2 (hI ho) hb ho.2) (k2 ha (hI ho) ho.1)
  have h2 := N77_3Fin.Sup.light' (C := D.A.run '' Icc a b) h.chart.1 (isPreconnected_Icc.image _ ((N17_2Window.continuous_run D.A).continuousOn)) (p := D.B.run (κ a)) (by
    rintro _ ⟨o, ho, rfl⟩
    exact ⟨h.tr ⟨o, hJ ho, rfl⟩, by rw [← k5 o (hI ho), h1 o ho]⟩)
  exact hab.ne (h.simA (hJ ⟨le_rfl, hab.le⟩) (hJ ⟨hab.le, le_rfl⟩) (h2 ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩))

/-- **The clock on the base.** -/
theorem clock (h : D.Ok) {r₁ : ℝ} (hr : 0 < r₁) (hr1 : r₁ < D.R.radius) : ∃ n : ℝ → ℝ, ContinuousOn n (Icc (-r₁) r₁) ∧ StrictAntiOn n (Icc (-r₁) r₁) ∧
    n 0 = D.v ∧ MapsTo n (Icc (-r₁) r₁) (Ioo D.q₀ D.w₀) ∧ ∀ x ∈ Icc (-r₁) r₁, D.f (D.A.run (n x)) = D.B.run (D.ν x) := by
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := h.clock_up
  obtain ⟨m, m1, m2, m3', m3'', m4⟩ := Sst.inv_mono h.hq1.le k1 k2
  have m3 : ∀ y ∈ Icc (κ D.q₀) (κ D.w₀), m y ∈ Icc D.q₀ D.w₀ ∧ κ (m y) = y := fun y hy => ⟨m3' hy, m3'' y hy⟩
  rw [k3, k4] at m1 m2 m3
  have hb : Icc (-r₁) r₁ ⊆ D.R.base := by
    rw [h.base_eq]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hν : ∀ x ∈ Icc (-r₁) r₁, D.ν x ∈ Ioo D.lB D.rB := fun x hx => h.base ⟨x, hb hx, rfl⟩
  have e1 : ∀ y ∈ Icc D.lB D.rB, D.B.run y = D.f (D.A.run (m y)) := fun y hy => by rw [← k5 _ (m3 y hy).1, (m3 y hy).2]
  have h0 : (0 : ℝ) ∈ Icc (-r₁) r₁ := ⟨by linarith, hr.le⟩
  refine ⟨fun x => m (D.ν x), m1.comp (h.st.oldc.mono hb) fun x hx => Ioo_subset_Icc_self (hν x hx),
    fun a ha b hb' hab => m2 (Ioo_subset_Icc_self (hν b hb')) (Ioo_subset_Icc_self (hν a ha)) (h.anti (hb ha) (hb hb') hab), ?_, fun x hx => ?_, fun x hx => (e1 _ (Ioo_subset_Icc_self (hν x hx))).symm⟩
  · have hv : D.v ∈ Icc D.q₀ D.w₀ := ⟨h.hqv.le, h.hvw.le⟩
    have h2 := k5 D.v hv
    rw [h.at_] at h2
    have h3 : ∀ y ∈ Icc D.lB D.rB, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨h.hlB.le.trans hy.1, hy.2.trans h.hrB.le⟩
    have h4 : κ D.v ∈ Icc D.lB D.rB := by
      rw [← k3, ← k4]; exact ⟨k2.monotoneOn ⟨le_rfl, h.hq1.le⟩ hv hv.1, k2.monotoneOn hv ⟨h.hq1.le, le_rfl⟩ hv.2⟩
    have h5 : κ D.v = D.ν 0 := h.simB (h3 _ h4) (h3 _ (Ioo_subset_Icc_self (hν 0 h0))) h2
    show m (D.ν 0) = D.v
    rw [← h5]; exact m4 D.v hv
  · have h1 := hν x hx
    have h2 := m3 _ (Ioo_subset_Icc_self h1)
    refine ⟨lt_of_le_of_ne h2.1.1 fun e => ?_, lt_of_le_of_ne h2.1.2 fun e => ?_⟩ <;> dsimp only at e
    · have := h2.2; rw [← e, k3] at this; exact h1.1.ne this
    · have := h2.2; rw [e, k4] at this; exact h1.2.ne this.symm

end Dat.Ok

end IGBlueprint.Lib.N72_8Fin.Ttc
