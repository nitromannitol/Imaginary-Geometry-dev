import IGBlueprint.Lib.N30_4FinOwHDefs
import IGBlueprint.Lib.N30_4FinSMeA
import IGBlueprint.Lib.N28_3BankMean
import IGBlueprint.Lib.N24_1FinPlane
import IGBlueprint.Lib.N30_4FinIniTurn

/-!
# Node 30.4: the chart at the tip

`capMap` is conformal on the half disc, maps into the exterior of the past, and its limits at the diameter lie on the past.
It does not depend on the integer of the ray. `interval_eq`: the anchoring interval of a valid unforced opening only depends
on the radius and the anchor. `tipMean`: the step `TipMean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin PlaneTurn N30_4FinSMe
open IGBlueprint.Lib.N24_3Fin (F mem_punc hull_trace ray_trace ray_spec)

variable {e : PlaneRay} {p : Seed} {s R : ℝ}

theorem capMap_eq (hg : e.geometricTo s) : e.capMap p s R = F (e.trace s) ∘ (e.tipChart p s R).f := by
  unfold PlaneRay.capMap
  rw [(ray_trace hg le_rfl).1]
  rfl

theorem tip_im (e : PlaneRay) (p : Seed) (s R : ℝ) : 0 < (e.tipChart p s R).z.im := by
  show 0 < (tz e s).im
  rw [tz_im]; exact one_pos

theorem tip_chart (hR : 0 < R) (hR' : 8 * R < 1) : DifferentiableOn ℂ (e.tipChart p s R).f (halfDisk (2 * R)) ∧
    InjOn (e.tipChart p s R).f (halfDisk (2 * R)) ∧
    MapsTo (e.tipChart p s R).f (halfDisk (2 * R)) (N21_3.puncDisc : Set ℂ) := by
  have h := opening_chart (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R) hR (by rw [tz_im]; exact hR')
  rw [show points (hCap (2 * R)) = halfDisk (2 * R) from N25_5Fin.coe_hCap _, points_punctured] at h
  exact h

theorem capMap_conf (hg : e.geometricTo s) (hR : 0 < R) (hR' : 8 * R < 1) :
    DifferentiableOn ℂ (e.capMap p s R) (halfDisk (2 * R)) ∧ InjOn (e.capMap p s R) (halfDisk (2 * R)) ∧
    MapsTo (e.capMap p s R) (halfDisk (2 * R)) (e.exterior s) := by
  obtain ⟨h1, h2, h3⟩ := tip_chart (e := e) (p := p) (s := s) hR hR'
  have hH := hull_trace hg le_rfl
  rw [capMap_eq hg]
  refine ⟨hH.F_diff.comp h1 h3, fun a ha b hb h => h2 ha hb (hH.F_inj (h3 ha) (h3 hb) h), fun w hw => ?_⟩
  rw [(ray_trace hg le_rfl).2.1]
  exact hH.F_mem (h3 hw)

theorem jCoord_capMap (hg : e.geometricTo s) (hR : 0 < R) (hR' : 8 * R < 1) {w : ℂ} (hw : w ∈ halfDisk (2 * R)) :
    e.jCoord s (e.capMap p s R w) = (e.tipChart p s R).f w := by
  rw [capMap_eq hg, (ray_trace hg le_rfl).2.2]
  exact (hull_trace hg le_rfl).J_F ((tip_chart hR hR').2.2 hw)

/-- The limits at the diameter lie on the past. -/
theorem capMap_bank (hg : e.geometricTo s) (hR : 0 < R) (hR' : 8 * R < 1) {y : ℝ} (hy : y ∈ Ioo (-(2 * R)) (2 * R)) :
    ∃ v ∈ e.trace s, Tendsto (e.capMap p s R) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v) := by
  have hH := hull_trace hg le_rfl
  have hz := tip_im e p s R
  set o := e.tipChart p s R with ho
  have hn : ‖o.f (y : ℂ)‖ = 1 := N24_1Fin.norm_f_real hz y
  have h0 : o.f (y : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨F (e.trace s) (o.f y), hH.F_circle hn, ?_⟩
  rw [capMap_eq hg]
  have hden : (y : ℂ) - star o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact hz.ne' this
  have hf : ContinuousAt o.f (y : ℂ) := (hasDerivAt_f (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R) hden).continuousAt
  refine (hH.F_cont _ ⟨mem_closedBall_zero_iff.2 hn.le, h0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hf.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
  have hb : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), w ∈ ball (0 : ℂ) (2 * R) := by
    refine nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hy
  filter_upwards [hb, self_mem_nhdsWithin] with w h1 h2
  have h3 := mem_punc.1 ((tip_chart (e := e) (p := p) (s := s) hR hR').2.2 ⟨h2, h1⟩)
  exact ⟨mem_closedBall_zero_iff.2 h3.1.le, h3.2⟩

/-! ### The integer -/

theorem capMap_addIndex_one (e : PlaneRay) (p : Seed) (s R : ℝ) : (e.addIndex 1).capMap p s R = e.capMap p s R := by
  obtain ⟨w, v, z, x, h1, h2⟩ := tipChart_turn e p s R
  unfold PlaneRay.capMap
  rw [h1, h2, f_turn]
  rfl

theorem capMap_addIndex (e : PlaneRay) (p : Seed) (s R : ℝ) (N : ℤ) :
    (e.addIndex N).capMap p s R = e.capMap p s R := by
  have key : ∀ i : ℤ, (e.addIndex (i + 1)).capMap p s R = (e.addIndex i).capMap p s R := fun i => by
    rw [← N25_1Fin.addIndex_addIndex, capMap_addIndex_one]
  induction N using Int.induction_on with
  | zero => rw [N25_1Fin.addIndex_zero']
  | succ i ih => rw [key, ih]
  | pred i ih =>
    have h1 := key (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1
    rw [← h1, ih]

theorem capMap_past {a b : PlaneRay} {T : ℝ} (h : SamePast a b T) (hs : s ≤ T) (p : Seed) (R : ℝ) :
    a.capMap p s R = b.capMap p s R := by
  have hU : a.U s = b.U s := h.U (mem_Iic.2 hs)
  have hX : a.X s = b.X s := h.X (mem_Iic.2 hs)
  unfold PlaneRay.capMap PlaneRay.tipChart PlaneRay.lifted PlaneRay.V
  rw [h.inv hs, hU, hX]

theorem tipChart_past {a b : PlaneRay} {T : ℝ} (h : SamePast a b T) (hs : s ≤ T) (p : Seed) (R : ℝ) :
    a.tipChart p s R = b.tipChart p s R := by
  have hU : a.U s = b.U s := h.U (mem_Iic.2 hs)
  have hX : a.X s = b.X s := h.X (mem_Iic.2 hs)
  unfold PlaneRay.tipChart PlaneRay.lifted PlaneRay.V
  rw [hU, hX]

/-! ### The anchoring interval -/

/-- **The anchoring interval of an unforced opening.** The force lies on the other side. -/
theorem interval_eq {w v ρ : ℝ} {z : ℂ} {R x : ℝ} (hv : (before w v ρ z R x).valid) (hu : (before w v ρ z R x).unforced) :
    (before w v ρ z R x).interval = N29_2.unmarkedAnchorInterval R x := by
  set o := before w v ρ z R x with ho
  have hg := N24_1Fin.geo_of_valid hv
  have hsgn := N24_1Fin.location_sign (o := o) hg.z_pos hg.marks hg.ordered (0 : Fin 1)
  have hne := hg.gap_ne (0 : Fin 1)
  have hp : (fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks) =
      fun d : ℝ => 0 < d ∧ ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) := by
    funext d
    refine propext ⟨fun h => ⟨h.1, fun y hy => (h.2 y hy).1⟩, fun h => ⟨h.1, fun y hy => ⟨h.2 y hy, fun hm => ?_⟩⟩⟩
    have hR := hg.R_pos
    have h0 : (0 : ℝ) ∉ Icc (o.x - d) (o.x + d) := fun h0 => by
      have := (h.2 0 h0).1
      rw [abs_zero] at this; linarith
    have hy0 : y ≠ 0 := fun hy0 => h0 (hy0 ▸ hy)
    rcases N29_2.marks_subset_single w v ρ z R x hm with h1 | h1
    · exact hy0 h1
    have h1 : y = o.location (0 : Fin 1) := h1
    have hd := h.1
    have hy1 := hy.1
    have hy2 := hy.2
    rcases lt_or_gt_of_ne hne with hl | hr
    · have hx : o.x < 0 := (hu (0 : Fin 1)).1 hl
      have h2 : 0 ≤ y := h1 ▸ hsgn.1 hl
      exact h0 ⟨by linarith, by linarith⟩
    · have hx : 0 < o.x := (hu (0 : Fin 1)).2 hr
      have h2 : y ≤ 0 := h1 ▸ hsgn.2 (not_lt.2 (le_of_lt hr))
      exact h0 ⟨by linarith, by linarith⟩
  unfold Opening.interval N29_2.unmarkedAnchorInterval
  rw [hp]

theorem tip_interval (hv : (e.tipChart p s R).valid) (hu : (e.tipChart p s R).unforced) :
    (e.tipChart p s R).interval = N29_2.unmarkedAnchorInterval R (tx e p s R) := by
  rw [tipChart_eq] at hv hu ⊢
  exact interval_eq hv hu

theorem tx_cases (e : PlaneRay) (p : Seed) (s R : ℝ) : tx e p s R = -7*R/4 ∨ tx e p s R = 7*R/4 := by
  rw [tx_eq]; split_ifs <;> simp

/-! ### The averages of the mean -/

/-- **The averages of the individual mean at the tip.** -/
theorem tipMean (p : Seed) : TipMean p := by
  intro hp e s R hg o hv hu
  have hR : 0 < R := hv.2.1
  have hR' : 8 * R < 1 := by
    have h : 8 * R < (tz e s).im := hv.2.2.1
    rwa [tz_im] at h
  have hX : e.X s ∈ Icc 0 fullTurn := (hg.2.2.2 s le_rfl).1
  have ho : o = before (-e.U s) (-(e.U s + e.X s)) p.ρ (tz e s) R (tx e p s R) := rfl
  have h := N28_3.arbitrary_opening_bank_mean hp (e.U s) (e.X s) hX (tz e s) R (tx e p s R) (ho ▸ hv) (ho ▸ hu)
  rw [← ho] at h
  refine h.congr fun n => integral_congr_ae (ae_of_all _ fun w => ?_)
  show _ * bankTest (hCap (2 * R)) (bumpIn o.interval) n w = _
  by_cases hw : w ∈ halfDisk (2 * R)
  · refine congrArg (· * _) ?_
    have h1 : e.mean p s (e.capMap p s R w) = e.extMean p s (e.capMap p s R w) :=
      ite_eq_left ((capMap_conf hg hR hR').2.2 hw)
    show _ = e.mean p s (e.capMap p s R w) + _ - _
    rw [h1]
    unfold PlaneRay.extMean
    rw [jCoord_capMap hg hR hR' hw]
    show _ = o.a.harmonic p.q p.C (o.f w) + _ + _ - _
    ring
  · have h1 : (bankTest (hCap (2 * R)) (bumpIn o.interval) n : ℂ → ℝ) w = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hw ?_
      have := (bankTest (hCap (2 * R)) (bumpIn o.interval) n).tsupport_subset h
      rwa [N25_5Fin.coe_hCap] at this
    show _ = _ * bankTest (hCap (2 * R)) (bumpIn o.interval) n w
    rw [h1, mul_zero, mul_zero]

end IGBlueprint.Lib.N30_4Fin
