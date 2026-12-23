import IGBlueprint.Lib.N72_3FinNulPic
import IGBlueprint.Lib.N72_3FinNulItr
import IGBlueprint.Lib.N72_3FinNulSpl
import IGBlueprint.Lib.N72_2FinFpB
import IGBlueprint.Lib.N47_3FinFst

/-!
# Node 72.3, `RimStep`: the visited points of the circle are null, and `NullStep`

`one_point`: up to the collision a prefix of the path is, in one of countably many charts, a prefix of the chord of a legal word (`followStep` of 72.2).
A fixed boundary point of this chord is screened after a visit (`N60_1Fin.graph_screen`), so it is not a visited boundary point of the domain.
`bad_null`: Fubini. `rimStep`: the null set is moved to the uniformizing coordinate at the collision (`N61_2Fin.acc_null`).
**`nullStep : NullStep`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N60_1Fin (Screened)
open IGBlueprint.Lib.N61_2Fin (Bad)
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop)

variable {p : ConeProfile} {r : Radial}

/-- The arc up to `t` in the half-plane. -/
def cH (t : ℝ≥0) (r : Radial) : Curve := (r.arc t).map (diskToHalf Complex.I)

/-! ### The path -/

/-- What is used of the path. -/
structure Pth (r : Radial) : Prop where
  whole : Whole r
  gen : AllGen r.W
  tame : N51_1Fin.Tame r

theorem ae_pth (hp : Fit p) : ∀ᵐ r ∂rad p, Pth r := by
  have hsd := sound' p hp
  filter_upwards [hsd, ae_sol hp (hsd.mono fun r h => h.life)] with r hs hS
  have hw : Whole r := ⟨hs.life, hs.valid, hs.zero, hs.cont⟩
  exact ⟨hw, hs.gen, ⟨⟨hS.contW, hS.contV⟩, hs.life, hs.gen.gen0, hw.tip_cont⟩⟩

theorem aem_T (hp : Fit p) : AEMeasurable (T p) (rad p) := by
  have h0 := ae_all used72 hp
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (n : ℕ) r => visitStop (meets p) 0 0 n r) (fun n =>
    (recordStop_visitStop (obs_meets p) (h0.mono fun r h => h.1.meets_cont) 0 zero_le).1) ?_
  filter_upwards [h0] with r ⟨hs, hd⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (T p r)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hs.visit_eq hd.fuse (hn.trans (by exact_mod_cast hm))).symm

/-- **The image of the arc is a random curve.** (ADAPTED COPY of `N51_1Fin.Tre.Rd.arc`.) -/
theorem aem_cH {P : Measure Radial} (h : ∀ᵐ r ∂P, Pth r) (t : ℝ≥0) : AEMeasurable (cH t) P := by
  have hb : BorelSpace Sph := PathMeasurable.sph_borel
  have h1 : AEMeasurable (fun r : Radial => Curve.ofFun fun v => diskToHalf Complex.I (pt (r.tip ((t : ℝ) * v).toNNReal))) P := by
    refine N28_2P3.aemeas_curve (E := fun (v : ℝ) (r : Radial) => diskToHalf Complex.I (pt (r.tip ((t : ℝ) * v).toNNReal))) (fun u => ?_) ?_
    · have h3 := N28_2P3.aemeas_tip (P := P) (R := fun r : Radial => r) aemeasurable_id (t := fun _ => ((t : ℝ) * u).toNNReal) aemeasurable_const (by
        filter_upwards [h] with x hx
        exact ⟨hx.gen.cont, hx.whole.tip_cont.continuousOn, fun v _ => hx.gen.gen0 v⟩)
      exact (N59_2Fin.continuous_diskToHalf _ I_H).measurable.comp_aemeasurable (PathMeasurable.measurable_pt.comp_aemeasurable h3)
    · filter_upwards [h] with x hx
      exact (N49_3Fin.cut_cont hx.whole I_H t).comp_continuous continuous_subtype_val fun u => u.2
  refine h1.congr ?_
  filter_upwards [h] with x hx
  exact (N49_3Fin.cut_eq hx.whole I_H t).symm

/-! ### A fixed point -/

/-- The angles which are not used: the poles and the marks of the frames. -/
def Exc (d : N72_2Fin.Frame) : Set ℝ := {x | ∃ q ∈ insert pole (realPt '' d.word.marks), d.chart q = roundIn Complex.I (realPt x)}

theorem exc_countable (d : N72_2Fin.Frame) : (Exc d).Countable := by
  have h1 : d.word.marks.Countable := ((countable_range _).union (countable_range _)).insert _
  have h2 : (insert pole (realPt '' d.word.marks)).Countable := (h1.image _).insert _
  have e : Exc d = ⋃ q ∈ insert pole (realPt '' d.word.marks), {x | d.chart q = roundIn Complex.I (realPt x)} := by
    ext x; simp only [Exc, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e]
  refine h2.biUnion fun q _ => Set.Subsingleton.countable fun x hx y hy => ?_
  have h3 : roundIn Complex.I (realPt x) = roundIn Complex.I (realPt y) := hx.symm.trans hy
  have h4 := N47_2Fin.injOn_roundIn I_H (frontier_subset_closure (N17_2Far.pt_real_mem x)) (frontier_subset_closure (N17_2Far.pt_real_mem y)) h3
  exact Complex.ofReal_injective (OnePoint.coe_injective h4)

/-- The chord of a frame has no visited unscreened point at the place of `x`. -/
theorem frame_ae (hp : Fit p) {d : N72_2Fin.Frame} (hd : d.Good p) {x : ℝ} (hx : x ∉ Exc d) :
    ∀ᵐ z ∂markedLaw p, (d.path p.K z.2).trace ⊆ closure half ∧ ∃ y : ℝ, d.chart (realPt y) = roundIn Complex.I (realPt x) ∧
      Screened (d.path p.K z.2) y pole := by
  have hK : 4 < p.K := hp.1.1
  have hxc : realPt x ∈ closure half := frontier_subset_closure (N17_2Far.pt_real_mem x)
  -- the real point of the chart
  have h1 : closure disc ⊆ d.chart '' closure half := by
    refine closure_minimal (fun q hq => ?_) (half_cpt.image_of_continuousOn hd.cont).isClosed
    obtain ⟨v, hv, rfl⟩ := hd.chart.1.1.2.2.1.surjOn hq
    exact ⟨v, subset_closure hv, rfl⟩
  obtain ⟨q, hq, he⟩ := h1 (N47_2Fin.dth_roundIn I_H hxc).1
  have hqh : q ∉ half := fun h => by
    have h2 := hd.chart.1.1.2.2.1.mapsTo h
    rw [he, N61_2Fin.roundIn_real I_H] at h2
    obtain ⟨z, hz, h3⟩ := h2
    have h4 := OnePoint.coe_injective h3
    have h5 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [h4, N61_2Fin.norm_cis] at h5
    exact lt_irrefl _ h5
  have hqp : q ≠ pole := fun h => hx ⟨q, h ▸ mem_insert _ _, he⟩
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, realPt y = q := by
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hqp
    | coe v =>
      have h2 : 0 ≤ v.im := N27_4Fin.closure_half_im' hq
      have h3 : ¬ 0 < v.im := fun h => hqh ⟨v, h, rfl⟩
      refine ⟨v.re, congrArg OnePoint.some ?_⟩
      apply Complex.ext <;> (simp; try linarith)
  have hym : y ∉ d.word.marks := fun h => hx ⟨_, mem_insert_of_mem _ ⟨y, h, rfl⟩, he⟩
  have hy0 : y ≠ 0 := fun h => hym (h ▸ mem_insert _ _)
  have h2 : ∀ᵐ g ∂d.word.field p.K, (N47_2Fin.jointGraph ((p.K, d.word), g)).trace ⊆ closure half ∧
      Screened (N47_2Fin.jointGraph ((p.K, d.word), g)) y pole := by
    filter_upwards [N47_3Fin.graph_joint (hK0 hp) hd.legal.1, N49_3Fin.graph_side (hK0 hp) hd.legal,
      N60_1Fin.graph_screen hK hd.legal hy0 hym] with g a b c
    rw [← a]; exact ⟨b.2.2, c.2⟩
  filter_upwards [ae_of_ae_map hd.meas (hd.law.ae_le h2)] with z hz
  exact ⟨hz.1, y, he, hz.2⟩

/-- **A fixed point is not a visited boundary point of the domain.** -/
theorem one_point (hp : Fit p) (t : ℝ≥0) : ∀ᵐ x : ℝ, ∀ᵐ r ∂rad p, t < T p r → (x, cH t r) ∉ Bad Complex.I := by
  obtain ⟨E, hE, hg, hf⟩ := N72_2Fin.Fo.followStep p hp.1 (low hp)
  have hN : (⋃ d ∈ E, Exc d).Countable := hE.biUnion fun d _ => exc_countable d
  filter_upwards [hN.ae_notMem volume] with x hx
  have h1 : ∀ᵐ z ∂markedLaw p, ∀ d ∈ E, (d.path p.K z.2).trace ⊆ closure half ∧ ∃ y : ℝ, d.chart (realPt y) = roundIn Complex.I (realPt x) ∧
      Screened (d.path p.K z.2) y pole :=
    (ae_ball_iff hE).2 fun d hd => frame_ae hp (hg d hd) fun h => hx (mem_iUnion₂.2 ⟨d, hd, h⟩)
  have h2 : ∀ᵐ z ∂markedLaw p, Pth z.1 → z.1.untouched (markedWord p) t → (x, cH t z.1) ∉ Bad Complex.I := by
    filter_upwards [hf, h1] with z a b hz hu
    obtain ⟨d, hd, -, -, he, τ, hτ, harc⟩ := a t hu
    obtain ⟨hX, y, hy, hs⟩ := b d hd
    exact not_bad hz.whole hz.gen hz.tame (hg d hd).chart (hg d hd).inj hτ hX harc he hy hs
  filter_upwards [to_path hp (A := fun r => Pth r → r.untouched (markedWord p) t → (x, cH t r) ∉ Bad Complex.I) h2, ae_pth hp, sound' p hp,
    to_path hp (A := fun r => ∀ t, r.beforeFusion (markedWord p) t → r.untouched (markedWord p) t) (N72_2Fin.spanStep p hp.1 (low hp))] with r a b c d ht
  refine a b (d t (N72_2Fin.before_of_lt ?_))
  show (t : ℝ≥0∞) < fusionTime p r
  rw [← ENNReal.coe_toNNReal c.fuse.ne]
  exact ENNReal.coe_lt_coe.2 ht

/-! ### Fubini -/

theorem bad_null (hp : Fit p) (t : ℝ≥0) : ∀ᵐ r ∂rad p, t < T p r → volume {x : ℝ | (x, cH t r) ∈ Bad Complex.I} = 0 := by
  have hprob := prob_rad hp
  have hB := aem_cH (ae_pth hp) t
  have hS : NullMeasurableSet {r | t < T p r} (rad p) := nullMeasurableSet_lt aemeasurable_const (aem_T hp)
  set Q := ((rad p).restrict {r | t < T p r}).map (cH t) with hQ
  have hM := N61_2Fin.measurable_Bad I_H
  have h1 : ∀ᵐ x : ℝ, ∀ᵐ c ∂Q, (x, c) ∈ (Bad Complex.I)ᶜ := by
    filter_upwards [one_point hp t] with x hx
    refine (ae_map_iff hB.restrict (measurable_prodMk_left hM.compl)).2 ?_
    exact (ae_restrict_iff'₀ hS).2 hx
  have h2 := (Measure.ae_ae_comm hM.compl).1 h1
  have h3 := (ae_restrict_iff'₀ hS).1 (ae_of_ae_map hB.restrict h2)
  filter_upwards [h3] with r hr ht
  exact measure_eq_zero_iff_ae_notMem.2 (hr ht)

/-! ### The collision -/

theorem dom_anti (h : N51_1Fin.Tame r) {s t : ℝ≥0} (hst : s ≤ t) : r.dom t ⊆ r.dom s := by
  rw [h.dom_eq, h.dom_eq]
  exact connectedComponentIn_mono _ fun z hz => ⟨hz.1, fun ⟨u, hu, e⟩ => hz.2 ⟨u, ⟨hu.1, hu.2.trans hst⟩, e⟩⟩

/-- A point of the circle in the half-plane. -/
theorem toH_circle {z : ℂ} (hz : ‖z‖ = 1) : toH Complex.I z ∈ frontier half := by
  have h1 : diskToHalf Complex.I (pt z) ∈ closure half := N47_2Fin.dth_mem I_H hz.le
  rw [IsOpen.frontier_eq N60_1Fin.half_open]
  refine ⟨h1, fun h => ?_⟩
  have h2 := (N47_2Fin.bijOn_roundIn I_H).mapsTo h
  rw [show toH Complex.I z = diskToHalf Complex.I (pt z) from rfl,
    N47_2Fin.roundIn_dth I_H (by rw [N76.closure_disc]; exact ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩)] at h2
  obtain ⟨w, hw, e⟩ := h2
  rw [OnePoint.coe_injective e] at hw
  exact absurd (mem_ball_zero_iff.1 hw) (by rw [hz]; exact lt_irrefl _)

/-- **The split points on the circle are null.** -/
theorem rimStep : RimStep := by
  intro p hp
  filter_upwards [ae_pth hp, ae_all_iff.2 fun q : ℚ => bad_null hp (rn q)] with r hP hb _
  set T₀ := T p r
  have hdom : ∀ t, ((cH t r).atPoint Complex.I) = toH Complex.I '' r.dom t := N51_1Fin.cell_eq hP.tame hP.gen hP.whole I_H
  have hsing : ∀ s : Sph, volume {x : ℝ | realPt x = s} = 0 := fun s =>
    Set.Subsingleton.measure_zero (fun x hx y hy => Complex.ofReal_injective (OnePoint.coe_injective (hx.trans hy.symm))) _
  have hnull : volume {x : ℝ | realPt x ∈ closure (toH Complex.I '' r.dom T₀) ∧ realPt x ∈ ((r.arc T₀).map (diskToHalf Complex.I)).trace} = 0 := by
    have h0 : volume (⋃ q : ℚ, ({x : ℝ | rn q < T₀ ∧ (x, cH (rn q) r) ∈ Bad Complex.I} ∪ {x : ℝ | realPt x = (cH (rn q) r).finish})) = 0 := by
      refine measure_iUnion_null fun q => measure_union_null ?_ (hsing _)
      by_cases h : rn q < T₀
      · exact measure_mono_null (fun x hx => hx.2) (hb q h)
      · exact measure_mono_null (fun x hx => h hx.1) measure_empty
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 (hsing (toH Complex.I (r.tip T₀))))
    obtain ⟨h1, h2⟩ := hx
    rw [N61_2Fin.half_trace hP.whole I_H] at h2
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h2
    rcases hs.2.eq_or_lt with h3 | h3
    · exact Or.inr (by rw [mem_ofPred_eq, ← he, h3])
    obtain ⟨q, hq1, hq2⟩ := rn_btwn h3
    refine Or.inl (mem_iUnion.2 ⟨q, ?_⟩)
    by_cases hf : realPt x = (cH (rn q) r).finish
    · exact Or.inr hf
    refine Or.inl ⟨hq2, ?_, ?_, hf⟩
    · show realPt x ∈ closure ((cH (rn q) r).atPoint Complex.I)
      rw [hdom]; exact closure_mono (image_mono (dom_anti hP.tame hq2.le)) h1
    · show realPt x ∈ (cH (rn q) r).trace
      unfold cH
      rw [N61_2Fin.half_trace hP.whole I_H]; exact ⟨_, ⟨s, ⟨zero_le, hq1.le⟩, rfl⟩, he⟩
  have hacc := N61_2Fin.acc_null hP.whole I_H T₀ hnull
  have hpre : volume ((fun y : ℝ => 2 * π * y) ⁻¹' ((fun y : ℝ => r.W T₀ + y) ⁻¹' {θ : ℝ | cpt θ ∈ N61_2Fin.Acc Complex.I r T₀})) = 0 := by
    rw [Real.volume_preimage_mul_left (by positivity), measure_preimage_add]
    rw [show volume {θ : ℝ | cpt θ ∈ N61_2Fin.Acc Complex.I r T₀} = 0 from hacc, mul_zero]
  refine measure_mono_null (fun y hy => ?_) hpre
  obtain ⟨-, ⟨q, s, τ, -, hst, htT, hsz, -⟩, hc⟩ := hy
  refine ⟨r.W T₀ + 2 * π * y, rfl, Or.inr ⟨?_, ?_⟩⟩
  · exact toH_circle (mem_sphere_zero_iff_norm.1 hc)
  · rw [N61_2Fin.half_trace hP.whole I_H]
    exact ⟨_, ⟨s, ⟨zero_le, (hst.trans htT).le⟩, rfl⟩, congrArg _ hsz⟩

/-- **`NullStep`.** -/
theorem nullStep : NullStep := nullStep_of splitStep inStep rimStep

end IGBlueprint.Lib.N72_3Fin
