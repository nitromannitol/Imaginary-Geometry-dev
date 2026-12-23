import IGBlueprint.Lib.N27_5FinLRImg
import IGBlueprint.Lib.N27_5FinLRChart
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N26_1FinBank

/-!
# Node 27.5: the conformal rule for the local reading

`kz_conf`: for a conformal map `f` of a bounded simply connected domain `D` and almost every field `u` of
`f D` restricted to `f O`, the conditional law from `f B` at `u` is the image of the conditional law from `B`
at the field `u ∘ f - χ arg f'`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5Fin (img Obs cst)
open N21_2Fin (GivenL)
open N25_1Fin (mem_around)

variable {p : Seed} {U V B D O : Window} {m : ℂ → ℝ} {f : ℂ → ℂ} {α : ℂ → ℝ} {z : ℂ}

/-- The conditional law of the exit path from `B` lives on the curves in the closed window. -/
theorem ker_trace (hp : p.good) (hU : properData U m) (hB : exitWindow B U) (hOU : insideCompactly O U)
    (hBO : insideCompactly B O) :
    ∀ᵐ M ∂gffLaw U m, ∀ᵐ c ∂ker hp B O (rd p.r O M), c.trace ⊆ pt '' closure (points B) := by
  have hE := (joint_spec (oneExit hp) hU hB).1
  have hJ := exit_given hp hU hB hOU hBO
  set J := exitJoint p m B U
  have : IsProbabilityMeasure J := hE.1.1
  have hA : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hS : MeasurableSet {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ :=
    (N17_2Chart.isClosed_traceIn (isCompact_pt hB.2.2.1).isClosed).measurableSet.compl
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  have hm : Measurable fun M : Fld U => ker hp B O (rd p.r O M) {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ :=
    (Kernel.measurable_coe _ hS).comp (measurable_rd hOU')
  have h1 := hJ.test (fun y => {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ.indicator 1 y.2)
    ((measurable_one.indicator hS).comp measurable_snd)
  have h2 : ∫⁻ x, {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ.indicator 1 (exitCurve B x.1) ∂J = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hA] with x hx
    exact indicator_of_notMem (s := {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ)
      (not_not.2 (trace_exitCurve hx hB.1)) _
  have h3 : ∫⁻ x, ker hp B O (rd p.r O x.2) {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ ∂J = 0 := by
    rw [← h2, h1]
    exact lintegral_congr fun x => (lintegral_indicator_one hS).symm
  have h4 := (lintegral_eq_zero_iff (hm.comp measurable_snd)).1 h3
  have h5 : ∀ᵐ M ∂J.map Prod.snd, ker hp B O (rd p.r O M) {c : Curve | c.trace ⊆ pt '' closure (points B)}ᶜ = 0 :=
    (ae_map_iff measurable_snd.aemeasurable (hm (measurableSet_singleton 0))).2 h4
  rw [gff_map_eq hU hE.1] at h5
  exact h5

theorem rd_move_zero (r : ℝ) (hO : O ≤ U) (z : ℂ) (g : Fld U) :
    rd r (around O z) (moveField (around U z) z 0 g) = rdAt r z O (restrictField O g) := by
  rw [rd_move r hO]
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  show restrictField O g φ + cst O 0 φ = _
  rw [cst_apply, zero_mul, add_zero]

/-- A point of the image domain is a point of a proper window. -/
theorem data_img (hsc : IsSimplyConnected (points D)) (hb : Bornology.IsBounded (f '' points D))
    (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D)) (hz : z ∈ points D) :
    Greenian (img f D) ∧ properData (around (img f D) (f z)) fun w => (0 : ℂ → ℝ) (w + f z) + 0 := by
  have hpt : points (img f D) = f '' points D := points_img hfd hfi le_rfl
  have hG : Greenian (img f D) := by
    refine ⟨by rw [hpt]; exact ⟨_, z, hz, rfl⟩, LQGMetric.zbAdmissible_of_isBounded ?_⟩
    show Bornology.IsBounded (points (img f D))
    rwa [hpt]
  refine ⟨hG, N30_2Around.properData_around 0 hG (fun h => ?_) ?_ (fun w _ => ?_) (by rw [hpt]; exact ⟨z, hz, rfl⟩)⟩
  · refine NormedSpace.unbounded_univ ℝ ℂ (?_ : Bornology.IsBounded (univ : Set ℂ))
    have h1 : points (img f D) = univ := by rw [h]; rfl
    rw [← h1, hpt]; exact hb
  · rw [hpt]; exact hsc.isPathConnected.isConnected.image _ hfd.continuousOn
  · exact InnerProductSpace.harmonicAt_const (0 : ℝ)

theorem img_mono {O : Window} (hO : O ≤ D) : img f O ≤ img f D := interior_mono (image_mono hO)

theorem win_seen (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D)) (hO : O ≤ D) :
    win (seen f z '' points (around O z)) = around (img f O) (f z) := by
  rw [(seen_bij hfd hfi hO).image_eq]
  exact TopologicalSpace.Opens.ext (around (img f O) (f z)).isOpen.interior_eq

/-- Moving after the map seen from `z` is the map after moving. -/
theorem curve_seen {K : Set ℂ} (hK : IsCompact K) (hfK : ∀ w ∈ K, ContinuousAt (seen f z) w)
    (hfK' : ∀ w ∈ K, ContinuousAt f (w + z)) {c : Curve} (hc : c.trace ⊆ pt '' K) :
    (c.map (atInfinity (seen f z))).map (translate (f z)) = (c.map (translate z)).map (atInfinity f) := by
  have hKs := isCompact_pt hK
  have ht : ∀ w : ℂ, Continuous (translate w) := N5_2.continuous_translate
  have hL : IsCompact (translate z '' (pt '' K)) := hKs.image (ht z)
  have hfL : ContinuousOn (atInfinity f) (translate z '' (pt '' K)) := by
    have e : translate z '' (pt '' K) = pt '' ((· + z) '' K) := by
      rw [image_image, image_image]; rfl
    rw [e]
    refine continuousOn_atInfinity ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hfK' w hw
  rw [N17_2Chart.map_map hKs isCompact_univ hc (continuousOn_atInfinity hfK) (mapsTo_univ _ _)
    (ht (f z)).continuousOn, N17_2Chart.map_map hKs hL hc (ht z).continuousOn (mapsTo_image _ _) hfL]
  refine N17_2Chart.map_congr hc ?_
  rintro _ ⟨w, -, rfl⟩
  show pt (f (w + z) - f z + f z) = pt (f (w + z))
  rw [sub_add_cancel]

/-- **The conformal rule for the conditional law of the exit path.** -/
theorem kz_conf {k : ℝ} (hk : flowing k) (hsc : IsSimplyConnected (points D))
    (hb : Bornology.IsBounded (points D)) (hb' : Bornology.IsBounded (f '' points D))
    (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D)) (hα : Lift (points D) f α)
    (hBO : Obs z B O) (hOD : insideCompactly O D) :
    ∀ᵐ u ∂(gffLaw (img f D) 0).map (restrictField (img f O)),
      kz (N26_1Fin.flow_good k hk) (f z) (img f B) (img f O) u =
        (kz (N26_1Fin.flow_good k hk) z B O (coordField O f α (chi k) u)).map fun c => c.map (atInfinity f) := by
  have hp := N26_1Fin.flow_good k hk
  have hF := flat_flow hk.1
  have hOle : O ≤ D := le_of_inside hOD
  have hBle : B ≤ O := le_of_inside hBO.inside
  have hBO_D : B ≤ D := hBle.trans hOle
  have hz : z ∈ points D := hOle (hBle hBO.mem)
  obtain ⟨hG, hU₀⟩ := data_img hsc hb' hfd hfi hz
  have c := chart_at hsc hb hfd hfi hα hz
  have hV₀ := img_data c hU₀ (Seed.flow k 0 0).σ
  have hB₀ : exitWindow (around B z) (around D z) := obs_exit hBO hOle
  have hO₀ : exitWindow (around O z) (around D z) := by
    refine ⟨mem_around.2 (by rw [zero_add]; exact hBle hBO.mem), ?_, inside_around hOD z⟩
    rw [points_around_eq]
    exact (Homeomorph.addRight z).isConnected_preimage.2 hBO.connO
  have hBO₀ := inside_around hBO.inside z
  obtain ⟨C, O', h, C', O'', h', S, h1, h2⟩ := exists_setup c.symm hB₀.2.2.1 hB₀.2.2.2
  have X : Ctx (around D z) (around (img f D) (f z)) (seen f z) (unseen D f z) _ C O' h C' O'' h'
    (around B z) := ⟨S, hB₀, h1, h2⟩
  have e1 := ker_img X hp hF hV₀ hO₀ hBO₀
  have hmean : meanI (unseen D f z) (fun w => -α (unseen D f z w + z)) (Seed.flow k 0 0).σ
      (meanI (seen f z) (fun w => α (w + z)) (Seed.flow k 0 0).σ fun w => (0 : ℂ → ℝ) (w + f z) + 0) =
        fun w => (0 : ℂ → ℝ) (w + f z) + 0 := by
    funext w
    show (0 : ℝ) + 0 - _ * α (unseen D f z w + z) - _ * -α (unseen D f z w + z) = 0 + 0
    ring
  rw [hmean, win_seen hfd hfi hBO_D, win_seen hfd hfi hOle] at e1
  have hgff := fldI_gff c hU₀.1.2 hU₀.2.2.2.2 (Seed.flow k 0 0).σ
    (N25_2.gff_gffLaw hU₀.1.2 (locallyIntegrableOn_of_proper hU₀))
  have e2 := ker_trace hp hV₀ hB₀ hO₀.2.2 hBO₀
  rw [← gff_map_eq hV₀ hgff] at e2
  have e3 := ae_of_ae_map (fldI_meas c (Seed.flow k 0 0).σ).aemeasurable e2
  have hlaw := moveField_law (z := f z) (c := 0) hG (m := 0) continuousOn_const
  rw [← hlaw] at e1 e3
  have hmv : Measurable (moveField (around (img f D) (f z)) (f z) 0 : Fld (img f D) → _) :=
    measurable_moveField around_maps
  have e1' := ae_of_ae_map hmv.aemeasurable e1
  have e3' := ae_of_ae_map hmv.aemeasurable e3
  have := N25_2.isProbabilityMeasure_gffLaw hG.2 (m := 0) (continuousOn_const.locallyIntegrableOn
    (img f D).isOpen.measurableSet)
  refine ae_map_of_ae' (N25_2.measurable_restrictField (img_mono hOle)) (N26_1Fin.stdAe_std _)
    (N26_1Fin.stdAe_std _) ?_
  filter_upwards [e1', e3'] with g h3 h4
  have hcg : ∀ M : Fld (around (img f D) (f z)),
      fldI (around D z) (seen f z) (fun w => -(-α (unseen D f z (seen f z w) + z))) (Seed.flow k 0 0).σ M =
        fldI (around D z) (seen f z) (fun w => α (w + z)) (Seed.flow k 0 0).σ M := fun M =>
    N21_2Fin.pullAdd_congr_window M (fun w _ => rfl) fun w hw => by
      show _ * -(-α (unseen D f z (seen f z w) + z)) = _ * α (w + z)
      rw [c.fg hw, neg_neg]
  have hO₁ : around (img f O) (f z) ≤ around (img f D) (f z) := fun w hw =>
    mem_around.2 (img_mono hOle (mem_around.1 hw))
  have key : rd (Seed.flow k 0 0).r (around O z) (fldI (around D z) (seen f z) (fun w => α (w + z))
      (Seed.flow k 0 0).σ (moveField (around (img f D) (f z)) (f z) 0 g)) =
        rdAt (Seed.flow k 0 0).r z O (coordField O f α (chi k) (restrictField (img f O) g)) := by
    show reduceField _ (restrictField (around O z) _) = reduceField _ _
    rw [← fldI_restrict c hO₁ (le_of_inside hO₀.2.2) (seen_bij hfd hfi hOle), move_restrict (img_mono hOle)]
    have e0 : restrictField (img f O) g + cst (img f O) 0 = restrictField (img f O) g := by
      refine N25_2.fld_ext fun φ => ?_
      show restrictField (img f O) g φ + cst (img f O) 0 φ = _
      rw [cst_apply, zero_mul, add_zero]
    rw [e0]
    exact congrArg _ (pull_move hfd hfi hα hOle _ _)
  rw [hcg, key, rd_move_zero _ (img_mono hOle)] at h3
  rw [key] at h4
  rw [kz_apply, kz_apply, h3]
  set κ := ker hp (around B z) (around O z)
    (rdAt (Seed.flow k 0 0).r z O (coordField O f α (chi k) (restrictField (img f O) g)))
  have hKs := isCompact_pt hB₀.2.2.1
  have hfK : ∀ w ∈ closure (points (around B z)), ContinuousAt (seen f z) w := fun w hw =>
    c.gd.continuousOn.continuousAt (c.oV.mem_nhds (hB₀.2.2.2 hw))
  have hfK' : ∀ w ∈ closure (points (around B z)), ContinuousAt f (w + z) := fun w hw =>
    hfd.continuousOn.continuousAt (D.isOpen.mem_nhds (mem_around.1 (hB₀.2.2.2 hw)))
  have ht := measurable_map_translate
  have htr : ∀ᵐ c ∂κ.map fun c => c.map (translate z), c.trace ⊆ pt '' ((· + z) '' closure (points (around B z))) := by
    refine (ae_map_iff (ht z).aemeasurable (N17_2Chart.isClosed_traceIn (isCompact_pt
      (hB₀.2.2.1.image (continuous_id.add continuous_const))).isClosed).measurableSet).2 ?_
    filter_upwards [h4] with c hc
    refine N17_2Comp.trace_map_subset hKs hc (N5_2.continuous_translate z).continuousOn ?_
      (isCompact_pt (hB₀.2.2.1.image (continuous_id.add continuous_const))).isClosed
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w + z, ⟨w, hw, rfl⟩, rfl⟩
  have hfm : AEMeasurable (fun c : Curve => c.map (atInfinity f)) (κ.map fun c => c.map (translate z)) := by
    refine N17_2Chart.aemeasurable_map (isCompact_pt (hB₀.2.2.1.image (continuous_id.add continuous_const)))
      (continuousOn_atInfinity ?_) htr
    rintro _ ⟨w, hw, rfl⟩
    exact hfK' w hw
  rw [AEMeasurable.map_map_of_aemeasurable hfm (ht z).aemeasurable,
    Measure.map_map (ht (f z)) (measurable_mapOn hKs (continuousOn_atInfinity hfK))]
  refine Measure.map_congr ?_
  filter_upwards [h4] with c hc
  show (mapOn (atInfinity (seen f z)) _ c).map (translate (f z)) = (c.map (translate z)).map (atInfinity f)
  rw [mapOn_eq hc]
  exact curve_seen hB₀.2.2.1 hfK hfK' hc

end IGBlueprint.Lib.N27_5FinLR
