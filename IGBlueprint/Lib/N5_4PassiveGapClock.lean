import IGBlueprint.Lib.N5_4ActualGapClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The deterministic terminal gap estimate applies to a passive inner
real Loewner point in the actual outer-mark strip clock. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open InteractingSLE.Strip

namespace IGBlueprint.Lib.N5_4

/-- Bound the capacity-time energy uniformly on all finite strip-life
intervals, by the integrable error in the outer gap clock. -/
theorem passive_gap_clock_energy {w v u : ℝ → ℝ} {ell : ℝ} (hell : ell < 2)
    (hclock : ∀ t ≥ 0, ∃ S, IsSepMark w v S ∧ t < stripClock w v S)
    (hinner : ∀ S, IsSepMark w v S →
      ContinuousOn u (Icc 0 S) ∧
      (∀ s ∈ Icc 0 S, v s ≤ u s ∧ u s < w s) ∧
      (∀ s ∈ Ioo 0 S, HasDerivAt u (2/(u s-w s)) s))
    (hlog : Tendsto (fun t => Real.log (w (chordalTime w v t) - v (chordalTime w v t)) / t)
      atTop (𝓝 (-ell))) :
    ∃ C ≥ (0:ℝ), ∀ S, IsSepMark w v S →
      (∫ s in (0:ℝ)..S, ((w s-u s)⁻¹-(w s-v s)⁻¹)^2) ≤ C := by
  let T := chordalTime w v
  let X t := w (T t) - v (T t)
  let Y t := w (T t) - u (T t)
  let D t := u (T t) - v (T t)
  have hS (t : ℝ) (ht : 0 ≤ t) : ∃ S, IsSepMark w v S ∧ t < stripClock w v S := hclock t ht
  have hX (t : ℝ) (ht : 0 ≤ t) : 0 < X t := by
    obtain ⟨S,hS,hlt⟩ := hclock t ht
    exact sub_pos.2 (hS.lt _ (hS.chordalTime_mem ⟨ht,hlt.le⟩))
  have hY (t : ℝ) (ht : 0 ≤ t) : 0 < Y t := by
    obtain ⟨S,hS,hlt⟩ := hclock t ht
    exact sub_pos.2 ((hinner S hS).2.1 _ (hS.chordalTime_mem ⟨ht,hlt.le⟩)).2
  have hYX (t : ℝ) (ht : 0 ≤ t) : Y t ≤ X t := by
    obtain ⟨S,hS,hlt⟩ := hclock t ht
    exact sub_le_sub_left ((hinner S hS).2.1 _ (hS.chordalTime_mem ⟨ht,hlt.le⟩)).1 _
  have hsep (t : ℝ) (_ : 0 ≤ t) : D t = X t-Y t := by dsimp [D,X,Y]; ring
  have hXc : ContinuousOn X (Ici 0) := by
    intro t ht
    obtain ⟨S,hS,hlt⟩ := hclock t ht
    have hTc := hS.continuousOn_chordalTime
    have hc := (hS.continuousOn_w.sub hS.continuousOn_v).comp hTc hS.mapsTo_chordalTime
    have hmem : Icc 0 (stripClock w v S) ∈ 𝓝[Ici 0] t :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hlt))
    exact (hc t ⟨ht,hlt.le⟩).mono_of_mem_nhdsWithin hmem
  have hYc : ContinuousOn Y (Ici 0) := by
    intro t ht
    obtain ⟨S,hS,hlt⟩ := hclock t ht
    have hTc := hS.continuousOn_chordalTime
    have hc := (hS.continuousOn_w.sub (hinner S hS).1).comp hTc hS.mapsTo_chordalTime
    have hmem : Icc 0 (stripClock w v S) ∈ 𝓝[Ici 0] t :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hlt))
    exact (hc t ⟨ht,hlt.le⟩).mono_of_mem_nhdsWithin hmem
  have hDd (t : ℝ) (ht : 0 < t) : HasDerivAt D (-2 * D t * (X t/Y t)) t := by
    obtain ⟨S,hS,hlt⟩ := hclock t ht.le
    have hTm := hS.chordalTime_mem_Ioo ⟨ht,hlt⟩
    have hTder := hS.hasDerivAt_chordalTime ⟨ht,hlt⟩
    have hud := (hinner S hS).2.2 _ hTm
    have hvd := hS.hasDerivAt_v hTm
    refine ((hud.sub hvd).comp t hTder).congr_deriv ?_
    change (2/(u (T t)-w (T t)) - 2/(v (T t)-w (T t)))*X t^2 =
      -2*D t*(X t/Y t)
    rw [show u (T t)-w (T t) = -Y t by dsimp [Y]; ring,
      show v (T t)-w (T t) = -X t by dsimp [X]; ring,hsep t ht.le]
    field_simp [ (hX t ht.le).ne', (hY t ht.le).ne']
    <;> ring
  let E (s : ℝ) := ((w s-u s)⁻¹-(w s-v s)⁻¹)^2
  let R (t : ℝ) := (X t/Y t-1)^2
  have hR : IntegrableOn R (Ici 0) :=
    terminal_gap_energy hell hX hY hsep hYX hXc hYc hDd hlog
  have hR0 : ∀ t, 0 ≤ R t := fun t => sq_nonneg _
  let C := ∫ t in Ici 0, R t
  refine ⟨C,integral_nonneg hR0,fun S hS => ?_⟩
  let s₀ := stripClock w v S
  have hs₀ : 0 ≤ s₀ := hS.stripClock_nonneg ⟨hS.nonneg,le_rfl⟩
  have hTc : ContinuousOn T (Icc 0 s₀) := hS.continuousOn_chordalTime
  have hXc' : ContinuousOn (fun t => X t^2) (Icc 0 s₀) :=
    (hXc.mono Icc_subset_Ici_self).pow 2
  have hEd : ContinuousOn E (Icc 0 S) := by
    have hcu := (hS.continuousOn_w.sub (hinner S hS).1).inv₀ fun s hs =>
      sub_ne_zero.2 ((hinner S hS).2.1 s hs).2.ne'
    have hcv := (hS.continuousOn_w.sub hS.continuousOn_v).inv₀ fun s hs =>
      sub_ne_zero.2 (hS.lt s hs).ne'
    exact (hcu.sub hcv).pow 2
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (f := T) (f' := fun t => X t^2)
    (g := E) (by rwa [uIcc_of_le hs₀])
    (fun t ht => (hS.hasDerivAt_chordalTime (by simpa [min_eq_left hs₀,max_eq_right hs₀] using ht)).hasDerivWithinAt)
    (by rwa [uIcc_of_le hs₀])
    (hEd.mono (by rw [uIcc_of_le hs₀]; exact hS.mapsTo_chordalTime.image_subset))
  rw [show T 0 = 0 from hS.chordalTime_zero,
    show T s₀ = S from hS.chordalTime_stripClock ⟨hS.nonneg,le_rfl⟩] at hsub
  have hEq : (∫ s in (0:ℝ)..S, E s) = ∫ t in (0:ℝ)..s₀, R t := by
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := by rw [uIcc_of_le hs₀] at ht; exact ht.1
    change ((Y t)⁻¹-(X t)⁻¹)^2 * (X t)^2 = (X t/Y t-1)^2
    field_simp [(hX t ht0).ne', (hY t ht0).ne']
    <;> ring
  change (∫ s in (0:ℝ)..S, E s) ≤ C
  rw [hEq,intervalIntegral.integral_of_le hs₀]
  exact setIntegral_mono_set hR (ae_of_all _ hR0) (Filter.Eventually.of_forall fun t ht => ht.1.le)

end IGBlueprint.Lib.N5_4
