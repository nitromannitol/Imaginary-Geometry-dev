import IGBlueprint.Lib.N14_2Slit
import MoT.S15B2B
import MoT.S13OB
import MoT.S03A4E
import MoT.S13R1A

/-!
# 13.P1, part B: the area of a piece

`areaReadings_conf`: the readings of the area go through every conformal map of the half-plane into itself. `chart_ne_pole`, `ball_fin`: the chart of
a piece reaches the pole only at its closing point, so the initial areas of a piece are finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S03A2
open scoped ENNReal

namespace MoT.S13P1

open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S15B2 (On)

variable {γ : ℝ} {h : HField} {F : ℂ → ℂ} {W : Curve} {s : Side} {p : Piece}

theorem isOpen_pts : IsOpen (points hWin) := hWin.isOpen

/-- The area in the chart. -/
theorem area_conf (H : AreaReadings γ h) (hF : Conf F hWin hWin) {S : Set ℂ} (hS : MeasurableSet S) :
    qArea γ (chg γ hWin F h) S = qArea γ h (F '' (S ∩ points hWin)) := by
  rw [S13R1.qArea_inter]
  exact H.chart hWin F hF _ inter_subset_right (hS.inter isOpen_pts.measurableSet)

/-- **The readings of the area go through conformal maps.** -/
theorem areaReadings_conf (H : AreaReadings γ h) (hF : Conf F hWin hWin) : AreaReadings γ (chg γ hWin F h) := by
  have hI : Complex.I ∈ points hWin := show (0 : ℝ) < Complex.I.im by simp
  have hpos : ∀ B ⊆ points hWin, IsOpen B → B.Nonempty → 0 < qArea γ (chg γ hWin F h) B := fun B hB hO hn => by
    rw [H.chart hWin F hF B hB hO.measurableSet]
    exact H.diffuse.2 _ (hF.maps.mono_left hB).image_subset (S03A4.conf_opn hF B hB hO) (hn.image _)
  have hlim : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (chg γ hWin F h)) (qArea γ (chg γ hWin F h)) := by
    by_cases hex : ∃ μ, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (chg γ hWin F h)) μ
    · obtain ⟨μ, hμ⟩ := hex; exact qArea_eq hμ
    · have h0 : qArea γ (chg γ hWin F h) = 0 := dite_eq_right hex
      have h1 := hpos _ Subset.rfl isOpen_pts ⟨_, hI⟩
      rw [h0] at h1; exact absurd h1 (by simp)
  refine ⟨hlim, ⟨fun x => ?_, hpos⟩, fun u hu => ?_, fun V ψ hψ B hB hm => ?_⟩
  · rw [area_conf H hF (measurableSet_singleton x)]
    refine measure_mono_null (t := {F x}) ?_ (H.diffuse.1 _)
    rintro _ ⟨z, ⟨rfl, -⟩, rfl⟩; rfl
  · exact qArea_unique (Rep.weyl (areaS_fits γ hWin) (area_u hu) (area_rep γ _) (area_rep γ _) hlim)
  · have hBm : MeasurableSet (ψ '' B) := hm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB)
    rw [H.chart hWin F hF _ (hψ.maps.mono_left hB).image_subset hBm, image_image, chg_comp γ hF hψ]
    exact H.chart V _ (hF.comp hψ) B hB hm

/-! ## The chart of a piece at the boundary -/

theorem bounded_preimage {S : Set Sph} (hS : IsClosed S) (h : pole ∉ S) : Bornology.IsBounded (pt ⁻¹' S) := by
  have h1 := ((OnePoint.isOpen_iff_of_mem (show pole ∈ Sᶜ from h)).1 hS.isOpen_compl).2
  exact h1.isBounded.subset fun z hz h2 => h2 hz

theorem mem_cl {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  rcases hz.eq_or_lt with h | h
  · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.symm)
    rw [hz']; exact Lib.N9_8.realPt_mem_closure_half _
  · exact subset_closure ⟨z, h, rfl⟩

/-- The two walls are simple and end at the pole. -/
theorem wall_simple (hc : Good W) (s t : Side) : (walls (sideOf s) (fun _ : Fin 1 => W) t).Simple ∧
    (walls (sideOf s) (fun _ : Fin 1 => W) t).run 1 = pole := by
  have hst : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]
  rcases hst with rfl | rfl
  · rw [S12E1.wall_out]; exact ⟨S13C0.ray_simple _, S12E1.ray_one _⟩
  · rw [S12E1.wall_in]; exact ⟨hc.1, hc.2.2.1⟩

theorem chart_ne_pole (hc : Good W) (hp : On W s p) {z : ℂ} (hz : 0 ≤ z.im) : p.F (pt z) ≠ pole := by
  rcases hz.eq_or_lt with h0 | h0
  · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0.symm)
    -- a time before 1 on one of the walls
    have key : ∃ t : Side, ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ p.F (pt z) = (walls (sideOf s) (fun _ : Fin 1 => W) t).run v := by
      rcases eq_or_ne z.re 0 with h | h
      · obtain ⟨h1, h2, h3, -⟩ := S15B2.on_runs hp s
        refine ⟨s, p.a s, h1, h2.trans_le h3, ?_⟩
        rw [hz', h, Complex.ofReal_zero]; exact (hp.2 s).1.2.1
      · obtain ⟨t, x, hx, e⟩ : ∃ t : Side, ∃ x > 0, z.re = t.sign * x := by
          rcases lt_or_gt_of_ne h with h | h
          · exact ⟨.left, -z.re, neg_pos.2 h, by simp [Side.sign]⟩
          · exact ⟨.right, z.re, h, by simp [Side.sign]⟩
        obtain ⟨h1, -, h3, -⟩ := S15B2.on_runs hp t
        have h4 := S15B2.on_time hp t hx
        refine ⟨t, _, h1.trans h4.1.le, h4.2.trans_le h3, ?_⟩
        rw [hz', e]; exact (hp.2 t).2.2.2.2.2.2.2 x hx
    obtain ⟨t, v, h1, h2, e⟩ := key
    obtain ⟨h3, h4⟩ := wall_simple hc s t
    rw [e, ← h4]
    exact fun e' => h2.ne (h3 ⟨h1, h2.le⟩ ⟨zero_le_one, le_rfl⟩ e')
  · rw [(S13O.piece_fin (c := fun _ => W) hp).2 z h0]; exact OnePoint.coe_ne_infty _

/-- The chart takes bounded sets to bounded sets. -/
theorem chart_bounded (hc : Good W) (hp : On W s p) (x : ℝ) : ∃ R, localCoord p.F '' (Metric.ball 0 x ∩ points hWin) ⊆ Metric.ball 0 R := by
  let K : Set ℂ := Metric.closedBall 0 x ∩ {z | 0 ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKs : pt '' K ⊆ closure half := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_cl hz.2
  have h1 : IsCompact (p.F '' (pt '' K)) :=
    (hK.image OnePoint.continuous_coe).image_of_continuousOn ((hp.2 s).1.1.2.mono hKs)
  have h2 : pole ∉ p.F '' (pt '' K) := by
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact chart_ne_pole hc hp hz.2 e
  obtain ⟨R, hR⟩ := (bounded_preimage h1.isClosed h2).subset_ball 0
  refine ⟨R, ?_⟩
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  refine hR ?_
  show pt (localCoord p.F z) ∈ p.F '' (pt '' K)
  rw [← (S13O.piece_fin (c := fun _ => W) hp).2 z hz']
  exact ⟨_, ⟨z, ⟨Metric.ball_subset_closedBall hz, le_of_lt (show 0 < z.im from hz')⟩, rfl⟩, rfl⟩

/-- **The area of a piece** exists, follows all rules, and is finite on initial parts. -/
theorem ball_fin (hc : Good W) (hp : On W s p) (H : AreaReadings γ h) (hb : ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) :
    AreaReadings γ (chg γ hWin (localCoord p.F) h) ∧ ∀ x, qArea γ (chg γ hWin (localCoord p.F) h) (Metric.ball 0 x) < ⊤ := by
  have hF := (S13O.piece_fin (c := fun _ => W) hp).1
  refine ⟨areaReadings_conf H hF, fun x => ?_⟩
  obtain ⟨R, hR⟩ := chart_bounded hc hp x
  rw [area_conf H hF Metric.isOpen_ball.measurableSet]
  exact (measure_mono hR).trans_lt (hb R)

end MoT.S13P1
