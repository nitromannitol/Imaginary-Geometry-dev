/-
First visits: for a generated plane ray whose radial windows are good at all rational cuts, the
reciprocal of the trace is covered by countably many compact sets with finite shadow sums.
-/
import IGBlueprint.Lib.SeamRays
import IGBlueprint.Lib.N76_5Seam
import IGBlueprint.Lib.WinDet

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N28_1Fin WinDet RadSew GapPath QuantumZipper.JS
  IGBlueprint.SeamCharts

/-- The reciprocal of the exterior map, in the coordinate of the disk. -/
def recipMap (a : PlaneRay) (σ : ℝ) : ℂ → ℂ := localCoord (invert ∘ a.inv σ)

theorem recipMap_of_ne {F : SphereMap} {v y : ℂ} (h : F (pt v) = pt y) (hy : y ≠ 0) :
    localCoord (invert ∘ F) v = y⁻¹ := by
  change value (invert (F (pt v))) = _
  rw [h]
  change value (if y = 0 then pole else pt y⁻¹) = _
  rw [if_neg hy]
  rfl

section Disk
variable {K : Set ℂ} {t : ℝ} {F : SphereMap}

theorem disk_finite (h : reciprocalDisk K t F) (h0 : (0 : ℂ) ∈ K) {v : ℂ}
    (hv : v ∈ Metric.ball (0 : ℂ) 1) (hv0 : v ≠ 0) :
    ∃ y : ℂ, F (pt v) = pt y ∧ y ≠ 0 ∧ F (pt v) ≠ pole := by
  obtain ⟨⟨⟨-, -, hbij, -, -⟩, -⟩, hF0, -⟩ := h
  have hm : pt v ∈ disc := ⟨v, hv, rfl⟩
  have h0m : pt (0 : ℂ) ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  have hp : F (pt v) ≠ pole := fun he => by
    have := hbij.injOn hm h0m (he.trans hF0.symm)
    exact hv0 (OnePoint.coe_injective this)
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hp
  refine ⟨y, hy.symm, fun hy0 => ?_, hp⟩
  have h1 := connectedComponentIn_subset _ _ (hbij.mapsTo hm)
  exact h1 ⟨0, h0, by rw [← hy, hy0]; rfl⟩

theorem recipMap_zero (h : reciprocalDisk K t F) : localCoord (invert ∘ F) 0 = 0 := by
  change value (invert (F (pt 0))) = 0
  rw [h.2.1]
  rfl

theorem differentiableOn_recip (h : reciprocalDisk K t F) (h0 : (0 : ℂ) ∈ K) :
    DifferentiableOn ℂ (localCoord (invert ∘ F)) (Metric.ball 0 1) := by
  intro v hv
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hv0 : v = 0
  · subst hv0
    refine differentiableAt_of_deriv_ne_zero ?_
    rw [h.2.2]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  obtain ⟨y, hy, hy0, hp⟩ := disk_finite h h0 hv hv0
  have hd : DifferentiableAt ℂ (localCoord F) v := h.1.1.2.2.2.2 v ⟨v, hv, rfl⟩ hp
  have e : localCoord F v = y := by
    change value (F (pt v)) = y
    rw [hy]; rfl
  have hev : localCoord (invert ∘ F) =ᶠ[𝓝 v] fun x => (localCoord F x)⁻¹ := by
    have ho : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {x | x ≠ 0}) := Metric.isOpen_ball.inter isOpen_ne
    filter_upwards [ho.mem_nhds ⟨hv, hv0⟩] with x hx
    obtain ⟨z, hz, hz0, -⟩ := disk_finite h h0 hx.1 hx.2
    have e' : localCoord F x = z := by
      change value (F (pt x)) = z
      rw [hz]; rfl
    rw [e', recipMap_of_ne hz hz0]
  exact (hd.inv (e ▸ hy0)).congr_of_eventuallyEq hev

theorem injOn_recip (h : reciprocalDisk K t F) (h0 : (0 : ℂ) ∈ K) :
    InjOn (localCoord (invert ∘ F)) (Metric.ball 0 1) := by
  intro v hv w hw e
  have key : ∀ x ∈ Metric.ball (0 : ℂ) 1, x ≠ 0 → localCoord (invert ∘ F) x ≠ 0 := by
    intro x hx hx0
    obtain ⟨y, hy, hy0, -⟩ := disk_finite h h0 hx hx0
    rw [recipMap_of_ne hy hy0]
    exact inv_ne_zero hy0
  by_cases hv0 : v = 0
  · by_contra hne
    have hw0 : w ≠ 0 := fun hw0 => hne (hv0.trans hw0.symm)
    rw [hv0, recipMap_zero h] at e
    exact key w hw hw0 e.symm
  by_cases hw0 : w = 0
  · rw [hw0, recipMap_zero h] at e
    exact absurd e (key v hv hv0)
  obtain ⟨y, hy, hy0, -⟩ := disk_finite h h0 hv hv0
  obtain ⟨z, hz, hz0, -⟩ := disk_finite h h0 hw hw0
  rw [recipMap_of_ne hy hy0, recipMap_of_ne hz hz0, inv_inj] at e
  have : F (pt v) = F (pt w) := by rw [hy, hz, e]
  exact OnePoint.coe_injective (h.1.1.2.2.1.injOn ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ this)

/-- A point of the closed disk whose image lies off the hull is inside the disk. -/
theorem mem_ball_of_image (h : reciprocalDisk K t F) (h0 : (0 : ℂ) ∈ K) {v z : ℂ}
    (hv : v ∈ closure (Metric.ball (0 : ℂ) 1)) (hz : F (pt v) = pt z) (hzK : z ∉ K) :
    v ∈ Metric.ball (0 : ℂ) 1 := by
  have hz0 : z ≠ 0 := fun e => hzK (e ▸ h0)
  have hbij := h.1.1.2.2.1
  have hcont := h.1.2
  have hpt : MapsTo pt (closure (Metric.ball (0 : ℂ) 1)) (closure disc) := fun x hx =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, hx, rfl⟩
  -- the image point is in the unbounded component
  have hV : pt z ∈ unboundedComp K := by
    have h1 : pt z ∈ closure (unboundedComp K) := by
      have h2 := hcont.image_closure (s := disc) ⟨pt v, hpt hv, hz⟩
      rwa [hbij.image_eq] at h2
    have hsub : unboundedComp K ⊆ (pt '' K)ᶜ := connectedComponentIn_subset _ _
    have hpole : pole ∈ (pt '' K)ᶜ := by
      rintro ⟨x, -, hx⟩
      exact OnePoint.coe_ne_infty x hx
    have hpz : pt z ∈ (pt '' K)ᶜ := by
      rintro ⟨x, hx, e⟩
      exact hzK (OnePoint.coe_injective e ▸ hx)
    have hpre : IsPreconnected (insert (pt z) (unboundedComp K)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset h1 subset_closure)
    exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hpole))
      (insert_subset hpz hsub) (mem_insert _ _)
  obtain ⟨w, ⟨w0, hw0, rfl⟩, hw⟩ := hbij.surjOn hV
  set G := localCoord (invert ∘ F) with hG
  have hGd := differentiableOn_recip h h0
  have hGi := injOn_recip h h0
  have hGw : G w0 = z⁻¹ := recipMap_of_ne hw hz0
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ‖w0‖ + r < 1 := by
    have : ‖w0‖ < 1 := mem_ball_zero_iff.1 hw0
    exact ⟨(1 - ‖w0‖) / 2, by linarith, by linarith⟩
  have hsubB : Metric.ball w0 r ⊆ Metric.ball (0 : ℂ) 1 := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x - w0‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have h2 := norm_le_norm_add_norm_sub' x w0
    linarith
  have hnhds : G '' Metric.ball w0 r ∈ 𝓝 (z⁻¹) := by
    have ha : AnalyticAt ℂ G w0 := hGd.analyticAt (Metric.isOpen_ball.mem_nhds hw0)
    rcases ha.eventually_constant_or_nhds_le_map_nhds with hc | ho
    · exfalso
      have h1 : ∀ᶠ x in 𝓝[≠] w0, x ∈ Metric.ball (0 : ℂ) 1 ∧ G x = G w0 := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [hc, Metric.isOpen_ball.mem_nhds hw0] with x h2 h3
        exact ⟨h3, h2⟩
      obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact hx3 (hGi hx1 hw0 hx2)
    · rw [← hGw]
      exact ho (image_mem_map (Metric.ball_mem_nhds w0 hr))
  -- approach `v` from inside
  have hne : (𝓝[Metric.ball (0 : ℂ) 1] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have hT : Tendsto (fun x => F (pt x)) (𝓝[Metric.ball (0 : ℂ) 1] v) (𝓝 (pt z)) := by
    have h1 : ContinuousWithinAt (F ∘ pt) (closure (Metric.ball (0 : ℂ) 1)) v :=
      (hcont (pt v) (hpt hv)).comp OnePoint.continuous_coe.continuousWithinAt hpt
    have h2 := (h1.mono subset_closure).tendsto
    rwa [Function.comp_apply, hz] at h2
  have hc : ContinuousAt (value ∘ invert) (pt z) := by
    refine OnePoint.continuousAt_coe.2 ?_
    refine (continuousAt_inv₀ hz0).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with x hx
    change x⁻¹ = value (if x = 0 then pole else pt x⁻¹)
    rw [if_neg hx]
    rfl
  have hT2 : Tendsto G (𝓝[Metric.ball (0 : ℂ) 1] v) (𝓝 (z⁻¹)) := by
    have h1 := hc.tendsto.comp hT
    have e : (value ∘ invert) (pt z) = z⁻¹ := by
      change value (if z = 0 then pole else pt z⁻¹) = _
      rw [if_neg hz0]
      rfl
    rw [e] at h1
    exact h1
  have hev : ∀ᶠ x in 𝓝[Metric.ball (0 : ℂ) 1] v, x ∈ Metric.ball w0 r := by
    filter_upwards [hT2.eventually_mem hnhds, self_mem_nhdsWithin] with x ⟨y, hy, hyx⟩ hx
    exact hGi (hsubB hy) hx hyx ▸ hy
  have hcl : v ∈ Metric.closedBall w0 r := by
    refine Metric.isClosed_closedBall.mem_of_tendsto
      (tendsto_id'.2 (nhdsWithin_le_nhds (a := v) (s := Metric.ball (0 : ℂ) 1))) ?_
    exact hev.mono fun x hx => Metric.ball_subset_closedBall hx
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖v - w0‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hcl
  have h2 := norm_le_norm_add_norm_sub' v w0
  linarith

end Disk

theorem tip_mem_closure {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) :
    radialTip W t ∈ closure (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨hc, -, hbij, -, -, hU⟩ := h
  have hcis : cis (W t) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    have : ‖cis (W t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    exact this.le
  have hm : MapsTo (radialInv W t) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro x hx
    have h1 := hbij.mapsTo hx
    rw [hU] at h1
    exact (connectedComponentIn_subset _ _ h1).1
  exact hm.closure_of_continuousOn hc hcis

theorem shadowCovered_empty : ShadowCovered ∅ :=
  ⟨isCompact_empty, 0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, empty_subset _⟩

/-- The flow of the pole stays near its start for a short time. -/
theorem abs_Yp_sub_le {ε y0 : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π)
    {a : ℝ} (ha : 0 ≤ a) :
    |Yp ε y0 w a - y0| ≤ |w a - w 0| + Real.cot (ε / 2) * a := by
  have h := pathSol_eq (x := y0) (admissible_gDrift (a := 1) (m := 0) zero_le_one hε hεπ)
    (w := fun r => -(w r - w 0)) (hw.sub continuous_const).neg ha
  change Yp ε y0 w a = _ at h
  have hI : ‖∫ s in (0 : ℝ)..a, gDrift 1 0 ε
      (pathSol (gDrift 1 0 ε) y0 (fun r => -(w r - w 0)) s)‖ ≤ Real.cot (ε / 2) * |a - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
      have := abs_gDrift_le (a := 1) (m := 0) zero_le_one hε hεπ
        (pathSol (gDrift 1 0 ε) y0 (fun r => -(w r - w 0)) s)
      simpa using this
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ha] at hI
  have h1 := abs_le.1 hI
  have h2 := abs_le.1 (le_refl |w a - w 0|)
  rw [h, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **First visits.** -/
theorem seamShadow_of_windows {a : PlaneRay} (hg : a.generated) (hX : Continuous a.X)
    (hcoll : ∀ t, a.X t = 0 ∨ a.X t = 2 * π → ∃ u < t, a.η u = a.η t)
    (hwin : ∀ σ : ℚ, WindowGood (inn a (σ : ℝ)).W ((inn a (σ : ℝ)).V 0))
    {E : Set ℂ} (hE : E \ {0} ⊆ (fun t => (a.η t)⁻¹) '' {t | a.η t ≠ 0}) :
    N76_5Tail.SeamShadow E := by
  classical
  have hη : Continuous a.η := continuous_iff_continuousAt.2 fun t =>
    (hg (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (lt_add_one t))
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
    (hg (t + 1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one t))
  have hbot : Tendsto a.η atBot (𝓝 0) := (hg 0).1
  have hdisk : ∀ σ : ℝ, reciprocalDisk (a.trace σ) σ (a.inv σ) := fun σ =>
    (((hg σ).2.2.2 σ le_rfl).2.1).1
  let I := ℚ × ℚ × ℚ × ℚ × ℕ
  let ρ : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 1)
  let Cond : I → Prop := fun i =>
    AvoidsMod (i.2.1 : ℝ) ((inn a (i.1 : ℝ)).V 0 0) ∧ 0 < (i.2.2.1 : ℝ) ∧ (i.2.2.1 : ℝ) < 1 ∧
    (∀ r ∈ Icc 0 (i.2.2.1 : ℝ), Yp (1/(((0 : ℕ) : ℝ)+1)/4)
        ((i.2.1 : ℝ) - wOf (inn a (i.1 : ℝ)).W 0 0 - 2*π*((0 : ℤ) : ℝ))
        (wOf (inn a (i.1 : ℝ)).W 0) r ∈ Icc (1/(((0 : ℕ) : ℝ)+1)) (2*π-1/(((0 : ℕ) : ℝ)+1))) ∧
    (∀ r ∈ Icc 0 (i.2.2.1 : ℝ), (inn a (i.1 : ℝ)).V 0 r.toNNReal
        - (inn a (i.1 : ℝ)).W r.toNNReal ∈ Ioo 0 (2*π)) ∧
    0 < (i.2.2.2.1 : ℝ).toNNReal ∧ ((i.2.2.2.1 : ℝ).toNNReal : ℝ) ≤ (i.2.2.1 : ℝ)
  let K : I → Set ℂ := fun i =>
    if Cond i then recipMap a (i.1 : ℝ) '' (radialTip (inn a (i.1 : ℝ)).W ''
      Icc (i.2.2.2.1 : ℝ).toNNReal (i.2.2.1 : ℝ).toNNReal ∩ Metric.closedBall 0 (ρ i.2.2.2.2))
    else ∅
  have hK : ∀ i, ShadowCovered (K i) := fun i => by
    simp only [K]
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have h0 : (0 : ℂ) ∈ a.trace (i.1 : ℝ) := mem_insert _ _
      refine hwin i.1 i.2.1 0 0 h1 _ h2 h3 h4 h5 _ h6 h7 (recipMap a (i.1 : ℝ))
        (differentiableOn_recip (hdisk _) h0) (injOn_recip (hdisk _) h0) _ ?_
      have : (0 : ℝ) < 1 / ((i.2.2.2.2 : ℝ) + 1) := by positivity
      simp only [ρ]; linarith
    · exact shadowCovered_empty
  have : Nonempty I := ⟨(0, 0, 0, 0, 0)⟩
  have : Countable I := by simp only [I]; infer_instance
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  refine ⟨fun n => K (f n), fun n => hK (f n), fun z hz => ?_⟩
  suffices h : ∃ i, z ∈ K i by
    obtain ⟨i, hi⟩ := h
    obtain ⟨n, rfl⟩ := hf i
    exact mem_iUnion.2 ⟨n, hi⟩
  obtain ⟨t, ht, rfl⟩ := hE hz
  change a.η t ≠ 0 at ht
  -- the first visit
  set y := a.η t with hy
  set S : Set ℝ := {u | a.η u = y} with hS
  have hSne : S.Nonempty := ⟨t, rfl⟩
  have hSc : IsClosed S := isClosed_eq hη continuous_const
  have hSb : BddBelow S := by
    have h1 : ∀ᶠ u in atBot, a.η u ≠ y := hbot.eventually_ne (Ne.symm ht)
    obtain ⟨c, hc⟩ := eventually_atBot.1 h1
    exact ⟨c, fun u hu => le_of_lt (not_le.1 fun h => hc u h hu)⟩
  set T := sInf S with hTdef
  have hT : a.η T = y := hSc.csInf_mem hSne hSb
  have hfirst : ∀ u < T, a.η u ≠ y := fun u hu h => (csInf_le hSb h).not_gt hu
  have hXT : a.X T ∈ Ioo 0 (2 * π) := by
    have h1 := (((hg T).2.2.2 T le_rfl).1 : a.X T ∈ Icc 0 fullTurn)
    unfold fullTurn at h1
    have h2 : ¬ (a.X T = 0 ∨ a.X T = 2 * π) := fun h => by
      obtain ⟨u, hu, e⟩ := hcoll T h
      exact hfirst u hu (e.trans hT)
    rw [not_or] at h2
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩
  -- a short window before the visit
  set M : ℝ := Real.cot ((1/(((0 : ℕ) : ℝ)+1)/4) / 2) with hM
  have hε : (0 : ℝ) < 1/(((0 : ℕ) : ℝ)+1)/4 := by norm_num
  have hεπ : (1/(((0 : ℕ) : ℝ)+1)/4 : ℝ) < π := by
    have := Real.pi_gt_three
    norm_num; linarith
  have hM0 : 0 ≤ M := by
    have h1 := abs_gDrift_le (a := 1) (m := 0) zero_le_one hε hεπ 0
    have h2 := (abs_nonneg _).trans h1
    rw [one_mul, abs_zero, add_zero] at h2
    exact h2
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > (0 : ℝ), ∀ u, |u - T| < δ →
      |a.U u - a.U T| < 1/4 ∧ a.X u ∈ Ioo 0 (2 * π) := by
    have h1 : ∀ᶠ u in 𝓝 T, |a.U u - a.U T| < 1/4 ∧ a.X u ∈ Ioo 0 (2 * π) := by
      have h2 : ∀ᶠ u in 𝓝 T, |a.U u - a.U T| < 1/4 := by
        have := hU.continuousAt.eventually (Metric.ball_mem_nhds (a.U T) (by norm_num : (0:ℝ) < 1/4))
        simpa [Real.dist_eq] using this
      exact h2.and (hX.continuousAt.eventually (isOpen_Ioo.mem_nhds hXT))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun u hu => h (by rwa [Real.dist_eq])⟩
  set d : ℝ := min δ (min (1 / (4 * (M + 1))) (1/2)) with hd
  have hM1 : 0 < 4 * (M + 1) := by linarith
  have hd0 : 0 < d := lt_min hδ (lt_min (div_pos one_pos hM1) (by norm_num))
  have hdδ : d ≤ δ := min_le_left _ _
  have hdM : d ≤ 1 / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨σ, hσ1, hσ2⟩ := exists_rat_btwn (show T - d/2 < T by linarith)
  obtain ⟨T', hT1, hT2⟩ := exists_rat_btwn (show T - σ < d/2 by linarith)
  obtain ⟨t0, ht1, ht2⟩ := exists_rat_btwn (show (0:ℝ) < T - σ by linarith)
  have hwin_near : ∀ r ∈ Icc 0 (T' : ℝ), |(σ : ℝ) + r - T| < δ := fun r hr => by
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
  set W := (inn a (σ : ℝ)).W with hW
  have hWval : ∀ r : ℝ≥0, W r = a.w σ - (a.U (σ + r) - a.U σ) := fun r => rfl
  have hgap : ∀ r : ℝ≥0, (inn a (σ : ℝ)).V 0 r - W r = 2 * π - a.X (σ + r) := fun r =>
    inn_V a σ r
  have hwo : ∀ r : ℝ, wOf W 0 r = W r.toNNReal := fun r => by simp [wOf, shiftW]
  have hW0 : wOf W 0 0 = W 0 := by rw [hwo, Real.toNNReal_zero]
  obtain ⟨p, hp1, hp2, hpa⟩ := exists_rat_avoids (a := W 0 + π - 1/10) (b := W 0 + π + 1/10)
    (by linarith) (by linarith [Real.pi_gt_three]) ((inn a (σ : ℝ)).V 0 0)
  set v := radialTip W (T - σ).toNNReal with hv
  -- the tip at the visit
  have hsum : (σ : ℝ) + ((T - σ).toNNReal : ℝ) = T := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have hstep := ((hg T).2.2.2 (σ : ℝ) hσ2.le).2.2.2 (T - σ).toNNReal hsum.le
  obtain ⟨hgen, htip, -⟩ := hstep
  change diskGenerated W (T - σ).toNNReal at hgen
  change a.inv σ (pt v) = pt (a.η (σ + ((T - σ).toNNReal : ℝ))) at htip
  rw [hsum, hT] at htip
  have h0 : (0 : ℂ) ∈ a.trace (σ : ℝ) := mem_insert _ _
  have hyK : y ∉ a.trace (σ : ℝ) := by
    rintro (h | ⟨u, hu, e⟩)
    · exact ht h
    · exact hfirst u (lt_of_le_of_lt hu hσ2) e
  have hvD := mem_ball_of_image (hdisk σ) h0 (tip_mem_closure hgen) htip hyK
  have hGv : recipMap a σ v = y⁻¹ := recipMap_of_ne htip ht
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < 1 - ‖v‖ by
    have : ‖v‖ < 1 := mem_ball_zero_iff.1 hvD
    linarith)
  refine ⟨(σ, p, T', t0, m), ?_⟩
  have ht0c : ((t0 : ℝ).toNNReal : ℝ) = t0 := Real.coe_toNNReal _ ht1.le
  have hcond : Cond (σ, p, T', t0, m) := by
    refine ⟨hpa, ?_, ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
    · change (0:ℝ) < T'; linarith
    · change (T' : ℝ) < 1; linarith
    · change r ∈ Icc 0 (T' : ℝ) at hr
      have hwc : Continuous (wOf W 0) := by
        rw [funext hwo]
        exact (continuous_inn hg hX (σ : ℝ)).1.comp continuous_real_toNNReal
      have hY := abs_Yp_sub_le (y0 := (p : ℝ) - wOf W 0 0 - 2*π*((0 : ℤ) : ℝ)) hwc hε hεπ hr.1
      have h1 : |wOf W 0 r - wOf W 0 0| ≤ 1/2 := by
        rw [hwo, hW0, hWval, hWval, Real.coe_toNNReal _ hr.1, NNReal.coe_zero, add_zero]
        have h2 := (hnear _ (hwin_near r hr)).1
        have h3 := (hnear (σ : ℝ) (by
          have := hwin_near 0 ⟨le_rfl, by linarith⟩
          rwa [add_zero] at this)).1
        rw [abs_lt] at h2 h3
        rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      have h4 : M * r ≤ 1/4 := by
        have h5 : r ≤ 1 / (4 * (M + 1)) := by linarith [hr.2]
        rw [le_div_iff₀ hM1] at h5
        nlinarith [hr.1, h5]
      have h6 := hY.trans (add_le_add h1 h4)
      rw [abs_le] at h6
      have h7 : (p : ℝ) - wOf W 0 0 - 2*π*((0 : ℤ) : ℝ) = p - W 0 := by
        rw [hW0]; push_cast; ring
      have hpi := Real.pi_gt_three
      have h8 : (1 : ℝ)/(((0 : ℕ) : ℝ)+1) = 1 := by norm_num
      change Yp (1/(((0 : ℕ) : ℝ)+1)/4) ((p : ℝ) - wOf W 0 0 - 2*π*((0 : ℤ) : ℝ)) (wOf W 0) r
        ∈ Icc (1/(((0 : ℕ) : ℝ)+1)) (2*π-1/(((0 : ℕ) : ℝ)+1))
      generalize Yp (1/(((0 : ℕ) : ℝ)+1)/4) ((p : ℝ) - wOf W 0 0 - 2*π*((0 : ℤ) : ℝ)) (wOf W 0) r
        = Y at h6 ⊢
      rw [h7] at h6
      rw [h8]
      exact ⟨by linarith [h6.1, h6.2], by linarith [h6.1, h6.2]⟩
    · change r ∈ Icc 0 (T' : ℝ) at hr
      change (inn a (σ : ℝ)).V 0 r.toNNReal - W r.toNNReal ∈ Ioo 0 (2*π)
      rw [hgap, Real.coe_toNNReal _ hr.1]
      have h1 := (hnear _ (hwin_near r hr)).2
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · change 0 < (t0 : ℝ).toNNReal
      exact Real.toNNReal_pos.2 ht1
    · change ((t0 : ℝ).toNNReal : ℝ) ≤ T'
      rw [ht0c]; linarith
  simp only [K, if_pos hcond]
  refine ⟨v, ⟨⟨(T - σ).toNNReal, ⟨?_, ?_⟩, rfl⟩, ?_⟩, hGv⟩
  · exact Real.toNNReal_le_toNNReal ht2.le
  · exact Real.toNNReal_le_toNNReal hT1.le
  · rw [Metric.mem_closedBall, dist_zero_right]
    simp only [ρ]; linarith

end IGBlueprint.Lib.N23_1
