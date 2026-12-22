import IGBlueprint.Lib.N49_3FinDefs
import IGBlueprint.Lib.N20_1J
import IGBlueprint.Lib.N34_5FinColA
import IGBlueprint.Lib.GapContraction

/-!
# Node 49.3: the boundary flow on the line

`Flow w x T`: `x` solves the boundary equation of the driver `w` on `[0, T]` in the integral form, so it may touch the driver.
`no_meet`: two such lines cannot meet for the first time off the driver. `back`: going backward, two lines which are apart do not come
closer. `between`: between two lines which are apart at `T` there is a line which keeps off the driver on `[0, T]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint.Lib.GapPath

structure Flow (w x : ℝ → ℝ) (T : ℝ) : Prop where
  cont : ContinuousOn x (Icc 0 T)
  int : IntervalIntegrable (fun r => Real.cot ((x r - w r) / 2)) volume 0 T
  eq : ∀ s ∈ Icc 0 T, x s = x 0 + ∫ r in (0 : ℝ)..s, Real.cot ((x r - w r) / 2)
  off : ∀ᵐ r ∂volume, r ∈ Icc 0 T → x r - w r ∈ Ioo 0 (2 * π)

variable {w x y : ℝ → ℝ} {T : ℝ}

theorem Flow.mono (h : Flow w x T) {S : ℝ} (hS : S ∈ Icc 0 T) : Flow w x S :=
  ⟨h.cont.mono (Icc_subset_Icc_right hS.2), h.int.mono_set (by
    rw [uIcc_of_le hS.1, uIcc_of_le (hS.1.trans hS.2)]; exact Icc_subset_Icc_right hS.2),
    fun s hs => h.eq s ⟨hs.1, hs.2.trans hS.2⟩, h.off.mono fun r hr h1 => hr ⟨h1.1, h1.2.trans hS.2⟩⟩

theorem Flow.sub (h : Flow w x T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    x b - x a = ∫ r in a..b, Real.cot ((x r - w r) / 2) := by
  have h1 := (h.mono ⟨ha, hab.trans hb⟩).int
  have h2 := (h.mono ⟨ha.trans hab, hb⟩).int
  rw [h.eq b ⟨ha.trans hab, hb⟩, h.eq a ⟨ha, hab.trans hb⟩, ← intervalIntegral.integral_interval_sub_left h2 h1]
  ring

/-- Off the driver the integral form is the equation. -/
theorem Flow.deriv (h : Flow w x T) (hw : ContinuousOn w (Icc 0 T)) {a α β : ℝ} (ha : a ∈ Icc 0 T) (hα : 0 < α) (hβ : β < 2 * π)
    (hb : ∀ r ∈ Icc a T, x r - w r ∈ Icc α β) {r : ℝ} (hr : r ∈ Icc a T) :
    HasDerivWithinAt x (Real.cot ((x r - w r) / 2)) (Icc a T) r := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hc : ContinuousOn (fun r => Real.cot ((x r - w r) / 2)) (Icc a T) :=
    (N20_1W.continuousOn_cot_half hα hβ).comp ((h.cont.mono hsub).sub (hw.mono hsub)) hb
  have : Fact (r ∈ Icc a T) := ⟨hr⟩
  have h1 : HasDerivWithinAt (fun u => ∫ v in a..u, Real.cot ((x v - w v) / 2)) (Real.cot ((x r - w r) / 2)) (Icc a T) r :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)
  refine (h1.const_add (x a)).congr_of_mem (fun u hu => ?_) hr
  have := h.sub ha.1 hu.1 hu.2
  show x u = x a + _
  linarith

/-- **Two lines do not meet for the first time off the driver.** -/
theorem no_meet (hw : ContinuousOn w (Icc 0 T)) (hx : Flow w x T) (hy : Flow w y T) (hT : 0 < T) (hne : ∀ r ∈ Ico 0 T, x r ≠ y r)
    (he : x T = y T) : x T - w T ∉ Ioo 0 (2 * π) := by
  intro hg
  set α := (x T - w T) / 2 with hα
  set β := (x T - w T + 2 * π) / 2 with hβ
  have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hα0 : 0 < α := half_pos hg.1
  have hβ2 : β < 2 * π := by rw [hβ]; linarith [hg.2]
  have hαβ : α ≤ β := by rw [hα, hβ]; linarith [Real.pi_pos]
  have key : ∀ {z : ℝ → ℝ}, ContinuousOn z (Icc 0 T) → z T = x T → ∀ᶠ r in 𝓝[Icc 0 T] T, z r - w r ∈ Icc α β := fun hz h1 =>
    (hz.sub hw T hTm).eventually (Icc_mem_nhds (by show α < _; rw [Pi.sub_apply, h1]; rw [hα]; linarith [hg.1])
      (by show _ < β; rw [Pi.sub_apply, h1]; rw [hβ]; linarith [hg.2]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((key hx.cont rfl).and (key hy.cont he.symm))
  set a := max 0 (T - δ / 2) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hT (by linarith)
  have hin : ∀ r ∈ Icc a T, x r - w r ∈ Icc α β ∧ y r - w r ∈ Icc α β := fun r hr => by
    refine hball ⟨?_, ha0.trans hr.1, hr.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have := (le_max_right 0 (T - δ / 2)).trans hr.1
    constructor <;> linarith [hr.2]
  set L := 1 / (2 * min (Real.sin (α / 2)) (Real.sin (β / 2)) ^ 2) with hL
  have hL0 : 0 ≤ L := by positivity
  have hu := ODE_solution_unique_of_mem_Icc_left (v := fun t z => Real.cot ((z - w t) / 2)) (K := L.toNNReal)
    (s := fun t => {z | z - w t ∈ Icc α β}) (f := x) (g := y) (a := a) (b := T) (fun t _ => by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
      have := N20_1W.cot_half_lipschitz hα0 hαβ hβ2 _ hu _ hv
      rwa [sub_sub_sub_cancel_right] at this)
    (hx.cont.mono (Icc_subset_Icc_left ha0))
    (fun t ht => (hx.deriv hw ⟨ha0, haT.le⟩ hα0 hβ2 (fun r hr => (hin r hr).1) (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht))
    (fun t ht => (hin t (Ioc_subset_Icc_self ht)).1)
    (hy.cont.mono (Icc_subset_Icc_left ha0))
    (fun t ht => (hy.deriv hw ⟨ha0, haT.le⟩ hα0 hβ2 (fun r hr => (hin r hr).2) (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht))
    (fun t ht => (hin t (Ioc_subset_Icc_self ht)).2) he
  exact hne a ⟨ha0, haT⟩ (hu ⟨le_rfl, haT.le⟩)

/-- **Going backward, two lines which are apart do not come closer.** -/
theorem back {F G : ℝ → ℝ} (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hF : IntervalIntegrable F volume 0 T) (hG : IntervalIntegrable G volume 0 T)
    (ex : ∀ a ∈ Icc 0 T, x T - x a = ∫ r in a..T, F r) (ey : ∀ a ∈ Icc 0 T, y T - y a = ∫ r in a..T, G r)
    (h : ∀ᵐ r ∂volume, r ∈ Icc 0 T → x r < y r → G r ≤ F r) (hlt : x T < y T) :
    ∀ a ∈ Icc 0 T, y T - x T ≤ y a - x a := by
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn (fun s => -(y (T - s) - x (T - s))) (Icc 0 T) :=
    ((hy.comp (by fun_prop) hmaps).sub (hx.comp (by fun_prop) hmaps)).neg
  have key := N20_1J.stay (M' := -(y T - x T)) (M := 0) hc (by linarith) fun t ht hbelow => by
    have hat : T - t ∈ Icc 0 T := hmaps ht
    have hsub : uIcc (T - t) T ⊆ uIcc 0 T := by
      rw [uIcc_of_le hat.2, uIcc_of_le hT]; exact Icc_subset_Icc_left hat.1
    have h1 : ∫ r in (T - t)..T, G r ≤ ∫ r in (T - t)..T, F r := by
      refine intervalIntegral.integral_mono_ae_restrict hat.2 (hG.mono_set hsub) (hF.mono_set hsub) ?_
      have h0 : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ T - t := compl_mem_ae_iff.2 (measure_singleton _)
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [h, h0] with r h2 h3 hr
      refine h2 ⟨hat.1.trans hr.1, hr.2⟩ ?_
      have h4 : T - t < r := lt_of_le_of_ne hr.1 h3.symm
      have h5 := hbelow (T - r) ⟨by linarith [hr.2], by linarith⟩
      simp only [sub_sub_cancel] at h5
      linarith
    have h2 := ex _ hat
    have h3 := ey _ hat
    show -(y (T - t) - x (T - t)) ≤ -(y T - x T)
    linarith
  intro a ha
  have := key (T - a) (hmaps ha)
  simp only [sub_sub_cancel] at this
  linarith

/-- **A line between two lines**, which keeps off the driver. -/
theorem between {p q : ℝ → ℝ} (hT : 0 ≤ T) (hw : Continuous w) (hp : Flow w p T) (hq : Flow w q T) (hlow : ∀ r ∈ Icc 0 T, w r ≤ p r)
    (hhigh : ∀ r ∈ Icc 0 T, q r ≤ w r + 2 * π) (hlt : p T < q T) :
    ∃ θ : ℝ → ℝ, ∃ ε ∈ Ioo 0 π, (∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - w r) / 2)) (Icc 0 T) r) ∧
      ∀ r ∈ Icc 0 T, θ r - w r ∈ Icc ε (2 * π - ε) := by
  have hpi := Real.pi_gt_three
  set c := (q T - p T) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set ε := min c 1 with hε
  have hε0 : 0 < ε := lt_min hc0 one_pos
  have hεc : ε ≤ c := min_le_left _ _
  have hεπ : ε < π := (min_le_right _ _).trans_lt (by linarith)
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hpq := back hT hp.cont hq.cont hp.int hq.int (fun a ha => hp.sub ha.1 ha.2 le_rfl) (fun a ha => hq.sub ha.1 ha.2 le_rfl)
    (by filter_upwards [hp.off, hq.off] with r h1 h2 hr h3
        exact N34_5Fin.cot_anti (by linarith [(h1 hr).1]) (by linarith) (by linarith [(h2 hr).2])) hlt
  have hb0 : Admissible (gDrift 1 0 ε) := admissible_gDrift zero_le_one hε0 hεπ
  have hb : Admissible (fun z => -gDrift 1 0 ε z) := by
    obtain ⟨⟨K, hK⟩, M, hM⟩ := hb0
    exact ⟨⟨K, hK.neg⟩, M, fun z => by rw [abs_neg]; exact hM z⟩
  have hrev : Continuous fun s : ℝ => -w (T - s) := (hw.comp (continuous_const.sub continuous_id)).neg
  set ξ := (p T + q T) / 2 with hξ
  set V := uncSol (fun z => -gDrift 1 0 ε z) ξ (fun s => -w (T - s)) with hV
  have hV0 : V 0 = ξ := uncSol_zero hb hrev
  have hVd := uncSol_hasDerivWithinAt (x := ξ) hb hrev hT
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set θ : ℝ → ℝ := fun r => V (T - r) with hθ
  have hθd : ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (gDrift 1 0 ε (θ r - w r)) (Icc 0 T) r := fun r hr => by
    have h1 := (hVd (T - r) (hmaps hr)).scomp r (((hasDerivAt_id r).const_sub T).hasDerivWithinAt) hmaps
    refine h1.congr_deriv ?_
    show (-1 : ℝ) • -gDrift 1 0 ε (V (T - r) + -w (T - (T - r))) = _
    rw [sub_sub_cancel, neg_smul_neg, one_smul]; rfl
  have hθc : ContinuousOn θ (Icc 0 T) := fun r hr => (hθd r hr).continuousWithinAt
  have hGc : ContinuousOn (fun r => gDrift 1 0 ε (θ r - w r)) (Icc 0 T) :=
    (continuous_gDrift zero_le_one hε0 hεπ).comp_continuousOn (hθc.sub hw.continuousOn)
  have hGi : IntervalIntegrable (fun r => gDrift 1 0 ε (θ r - w r)) volume 0 T := hGc.intervalIntegrable_of_Icc hT
  have hθi : ∀ a ∈ Icc 0 T, θ T - θ a = ∫ r in a..T, gDrift 1 0 ε (θ r - w r) := fun a ha => by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha.2 (hθc.mono (Icc_subset_Icc_left ha.1)) (fun r hr => ?_)
      ((hGc.mono (Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2)).symm
    exact ((hθd r ⟨ha.1.trans hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds (ha.1.trans_lt hr.1) hr.2)).hasDerivWithinAt
  have hθT : θ T = ξ := by show V (T - T) = ξ; rw [sub_self, hV0]
  have hdr : ∀ z, gDrift 1 0 ε z = Real.cot (clampE ε z / 2) := fun z => by unfold gDrift; ring
  have hcl := fun z => clampE_mem hεπ.le z
  have h1 := back hT hp.cont hθc hp.int hGi (fun a ha => hp.sub ha.1 ha.2 le_rfl) hθi (by
    filter_upwards [hp.off] with r h1 hr h3
    rw [hdr]
    refine N34_5Fin.cot_anti (by linarith [(h1 hr).1]) ?_ (by linarith [(hcl (θ r - w r)).2])
    have h4 := hpq r hr
    have h5 := hhigh r hr
    have : p r - w r ≤ clampE ε (θ r - w r) := le_max_of_le_right (le_min (by linarith) (by linarith))
    linarith) (by rw [hθT, hξ]; linarith)
  have h2 := back hT hθc hq.cont hGi hq.int hθi (fun a ha => hq.sub ha.1 ha.2 le_rfl) (by
    filter_upwards [hq.off] with r h1 hr h3
    rw [hdr]
    refine N34_5Fin.cot_anti (by linarith [(hcl (θ r - w r)).1]) ?_ (by linarith [(h1 hr).2])
    have h4 := hpq r hr
    have h5 := hlow r hr
    have : clampE ε (θ r - w r) ≤ q r - w r := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith) (by rw [hθT, hξ]; linarith)
  have hgap : ∀ r ∈ Icc 0 T, θ r - w r ∈ Icc ε (2 * π - ε) := fun r hr => by
    have k1 := h1 r hr
    have k2 := h2 r hr
    rw [hθT] at k1 k2
    have k3 := hlow r hr
    have k4 := hhigh r hr
    constructor <;> linarith
  refine ⟨θ, ε, ⟨hε0, hεπ⟩, fun r hr => ?_, hgap⟩
  have := hθd r hr
  rwa [hdr, clampE_of_mem (hgap r hr)] at this

/-- A solution off the driver is a line. -/
theorem flow_of_deriv (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T))
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt x (Real.cot ((x r - w r) / 2)) (Icc 0 T) r)
    (hg : ∀ r ∈ Icc 0 T, x r - w r ∈ Ioo 0 (2 * π)) : Flow w x T := by
  have hc : ContinuousOn x (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hF : ContinuousOn (fun r => Real.cot ((x r - w r) / 2)) (Icc 0 T) := fun r hr => by
    have h1 : ContinuousOn (fun z : ℝ => Real.cot (z / 2)) (Icc ((x r - w r) / 2) ((x r - w r + 2 * π) / 2)) :=
      N20_1W.continuousOn_cot_half (half_pos (hg r hr).1) (by linarith [(hg r hr).2])
    have h2 : ContinuousAt (fun z : ℝ => Real.cot (z / 2)) (x r - w r) := h1.continuousAt
      (Icc_mem_nhds (by linarith [(hg r hr).1]) (by linarith [(hg r hr).2]))
    exact h2.comp_continuousWithinAt (f := fun r => x r - w r) ((hc.sub hw) r hr)
  refine ⟨hc, hF.intervalIntegrable_of_Icc hT, fun s hs => ?_, Eventually.of_forall fun r hr => hg r hr⟩
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 (hc.mono (Icc_subset_Icc_right hs.2)) (fun r hr =>
    ((hd r ⟨hr.1.le, hr.2.le.trans hs.2⟩).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).hasDerivWithinAt)
    ((hF.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
  rw [this]; ring

end IGBlueprint.Lib.N49_3Fin
