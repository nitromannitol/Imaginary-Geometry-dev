import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N38_6FinFresh

/-! The clause `readsTip` of a marked cut (the driver is the height at which the ray's own driver
reads the tip) holds when the tip of the stub is visited once: then `cis (e.w time)` is the only
preimage of the tip under the exterior map (`N38_6Fin.accessStep`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Member
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.OuterObservation IGBlueprint.AnnularCut

lemma prefix_finish {e : PlaneRay} (he : e.generated) (T : ℝ) :
    (e.prefixTo T).finish = pt (e.η T) := by
  obtain ⟨p, h1, h2⟩ := N23_1.prefix_raw_values he T
  rw [h1, N4_3Rep.finish_ofRaw, h2]
  congr 1
  simp [N24_5Ray.arcFun]

/-- If the tip has only one preimage, `cis (e.w time)`, then the disk coordinate of the ray at
time `I.time`, read along the strip towards the inner edge at height `I.driver`, tends to
`cis (e.w I.time)`. This is the clause `readsTip I e`. -/
theorem tendsto_tip_of_unique (I : AnnularCut) {e : PlaneRay} (he : e.generated)
    (hs : I.stub = e.prefixTo I.time) (hm : 0 < I.modulus)
    (hmap : Extended I.map (pt '' ring I.modulus) I.region)
    (htip : I.logPoint (I.driver * Complex.I) = I.stub.finish)
    (huniq : ∀ z : ℂ, ‖z‖ = 1 → e.inv I.time (pt z) = pt (e.η I.time) →
      z = cis (e.w I.time)) :
    Tendsto (fun w => value (e.j I.time (I.logPoint w)))
      (𝓝[I.openStrip] (I.driver * Complex.I)) (𝓝 (cis (e.w I.time))) := by
  set x0 : ℂ := I.driver * Complex.I with hx0
  set l : Filter ℂ := 𝓝[I.openStrip] x0 with hl
  set f := e.inv I.time with hf
  set ex : ℂ → ℂ := fun w => Complex.exp (w - (I.modulus : ℂ)) with hex
  have hexc : Continuous ex := by rw [hex]; fun_prop
  have hstrip : ∀ w ∈ I.openStrip, pt (ex w) ∈ pt '' ring I.modulus := fun w hw =>
    mem_image_of_mem _ (exp_sub_mem_ring I hw)
  -- the inner point is in the closure of the strip
  have hcl : x0 ∈ closure I.openStrip := by
    have h1 : Tendsto (fun r : ℝ => x0 + (r : ℂ)) (𝓝[>] 0) (𝓝 x0) := by
      have : Tendsto (fun r : ℝ => x0 + (r : ℂ)) (𝓝 0) (𝓝 (x0 + ((0:ℝ) : ℂ))) :=
        (continuous_const.add Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with r hr
    show (x0 + (r : ℂ)).re ∈ Ioo 0 I.modulus
    simpa [hx0] using hr
  have hne : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  -- the points of the cut tend to the tip
  have hlim : Tendsto (fun w => I.logPoint w) l (𝓝 (pt (e.η I.time))) := by
    have hin : pt (ex x0) ∈ closure (pt '' ring I.modulus) := by
      have : Tendsto (fun w => pt (ex w)) l (𝓝 (pt (ex x0))) :=
        ((OnePoint.continuous_coe.comp hexc).tendsto x0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto this ?_
      exact eventually_nhdsWithin_of_forall hstrip
    have h1 := hmap.2 _ hin
    have h2 : Tendsto (fun w => pt (ex w)) l (𝓝[closure (pt '' ring I.modulus)] pt (ex x0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((OnePoint.continuous_coe.comp hexc).tendsto x0).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun w hw => subset_closure (hstrip w hw)
    have h3 : I.map (pt (ex x0)) = pt (e.η I.time) := by
      change I.logPoint x0 = _
      rw [htip, hs, prefix_finish he]
    have h4 := h1.tendsto.comp h2
    rw [h3] at h4
    exact h4
  -- the exterior map of the ray
  have hat : e.atTip I.time := ((he I.time).2.2.2 I.time le_rfl).2.1
  have hext : Extended f disc (unboundedComp (e.trace I.time)) := hat.1.1
  have hbij : BijOn f disc (unboundedComp (e.trace I.time)) := hext.1.2.2.1
  have htr : I.stub.trace = pt '' e.trace I.time := by
    rw [hs]; exact N23_1.prefix_trace_eq he I.time
  have hmem : ∀ w ∈ I.openStrip, I.logPoint w ∈ unboundedComp (e.trace I.time) := by
    intro w hw
    have h1 : I.logPoint w ∈ I.region := hmap.1.2.2.1.mapsTo (hstrip w hw)
    have h2 : I.logPoint w ∈ I.fillᶜ := h1.2
    rw [AnnularCut.fill, compl_compl, htr] at h2
    exact h2
  set v : ℂ → ℂ := fun w => value (e.j I.time (I.logPoint w)) with hv
  have hj : ∀ w ∈ I.openStrip, v w ∈ ball (0:ℂ) 1 ∧ f (pt (v w)) = I.logPoint w := by
    intro w hw
    have hex' : ∃ z, z ∈ disc ∧ f z = I.logPoint w := hbij.surjOn (hmem w hw)
    have h := Classical.epsilon_spec hex'
    have hjz : e.j I.time (I.logPoint w) = Classical.epsilon
        (fun z => z ∈ disc ∧ f z = I.logPoint w) := rfl
    obtain ⟨z, hz, ez⟩ := h.1
    have hvz : v w = z := by
      show value (e.j I.time (I.logPoint w)) = z
      rw [hjz, ← ez]
      rfl
    refine ⟨hvz ▸ hz, ?_⟩
    have h2 := h.2
    rw [hvz]
    exact (congrArg f ez).trans h2
  have hcD : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  have hdisc : ∀ z ∈ closedBall (0:ℂ) 1, pt z ∈ closure disc := fun z hz =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      (mem_image_of_mem _ (hcD ▸ hz))
  refine (isCompact_closedBall (0:ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun w hw => ball_subset_closedBall (hj w hw).1
  intro a ha hcluster
  obtain ⟨U, hUl, hUa⟩ := mapClusterPt_iff_ultrafilter.1 hcluster
  have hUs : ∀ᶠ w in (U : Filter ℂ), w ∈ I.openStrip := hUl self_mem_nhdsWithin
  have hfa : f (pt a) = pt (e.η I.time) := by
    have h1 : Tendsto (fun w => pt (v w)) U (𝓝[closure disc] pt a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto a).comp hUa, ?_⟩
      filter_upwards [hUs] with w hw
      exact hdisc _ (ball_subset_closedBall (hj w hw).1)
    have h2 := (hext.2 _ (hdisc a ha)).tendsto.comp h1
    have h3 : Tendsto (fun w => I.logPoint w) U (𝓝 (f (pt a))) := by
      refine h2.congr' ?_
      filter_upwards [hUs] with w hw
      exact (hj w hw).2
    exact tendsto_nhds_unique h3 (hlim.mono_left hUl)
  refine huniq a ?_ hfa
  refine le_antisymm (mem_closedBall_zero_iff.1 ha) (not_lt.1 fun hlt => ?_)
  have h1 : f (pt a) ∈ unboundedComp (e.trace I.time) :=
    hbij.mapsTo (mem_image_of_mem _ (mem_ball_zero_iff.2 hlt))
  rw [hfa] at h1
  exact connectedComponentIn_subset _ _ h1
    (mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ self_mem_Iic)))

/-- **A tip which is visited once gives `readsTip I e`.** The other hypotheses are three clauses
of `marked`: positive modulus, the extension of `map`, and `logPoint (driver * I) = stub.finish`.
"Visited once" includes the start `0` of the trace. -/
theorem readsTip_of_once (I : AnnularCut) {e : PlaneRay} (he : e.generated)
    (hs : I.stub = e.prefixTo I.time) (hm : 0 < I.modulus)
    (hmap : Extended I.map (pt '' ring I.modulus) I.region)
    (htip : I.logPoint (I.driver * Complex.I) = I.stub.finish)
    (h0 : e.η I.time ≠ 0) (h1 : e.η I.time ∉ e.η '' Iio I.time) :
    Tendsto (fun w => value (e.j I.time (I.logPoint w)))
      (𝓝[I.openStrip] (I.driver * Complex.I)) (𝓝 (cis (e.w I.time))) := by
  refine tendsto_tip_of_unique I he hs hm hmap htip fun z hz hzt => ?_
  have hmem : pt z ∈ accesses (e.inv I.time) (pt (e.η I.time)) :=
    ⟨mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz), hzt⟩
  rw [N38_6Fin.accessStep e he I.time h0 h1] at hmem
  exact OnePoint.coe_injective hmem

/-- The member `cut` satisfies `readsTip` for the straight ray. -/
theorem cut_readsTip :
    Tendsto (fun w => value (N78Ray.ray.j cut.time (cut.logPoint w)))
      (𝓝[cut.openStrip] (cut.driver * Complex.I)) (𝓝 (cis (N78Ray.ray.w cut.time))) := by
  have h := cut_marked
  refine readsTip_of_once cut ray_generated rfl h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 ?_ ?_
  · change ((N78Ray.pos 0 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (N78Ray.pos_pos 0).ne'
  · rintro ⟨u, hu, e⟩
    change ((N78Ray.pos u : ℝ) : ℂ) = ((N78Ray.pos 0 : ℝ) : ℂ) at e
    have e1 := Complex.ofReal_injective e
    have hlt : N78Ray.pos u < N78Ray.pos 0 :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hu) (by norm_num)
    exact hlt.ne e1

end IGBlueprint.Lib.N78_Member
