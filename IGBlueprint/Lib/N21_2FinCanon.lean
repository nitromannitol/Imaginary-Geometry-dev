import IGBlueprint.Lib.N21_2FinBase
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N21_2FinKnown

/-! # Node 21.2: the entrance ray is canonical

The separator of the entrance ray solves the passive equation from every cut. Hence it keeps the
sides of all old points, and after it is swallowed it follows the end of the surviving interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 N21_3Fin GapPath

/-- The separator solves the passive equation on all windows. -/
structure Pas (e : PlaneRay) : Prop where
  contU : Continuous e.U
  contX : Continuous e.X
  mem : ∀ t, e.X t ∈ Icc 0 (2 * π)
  wp : ∀ s t, s ≤ t → WP e.U e.X s t

variable {e : PlaneRay}

theorem cut_def (t : ℝ) : e.cut t = 2 * π - e.X t := by unfold PlaneRay.cut; rw [fullTurn_eq]

theorem Pas.refl (h : Pas e) : Pas (refl e) where
  contU := h.contU.neg
  contX := continuous_const.sub h.contX
  mem t := by
    have := h.mem t
    show fullTurn - e.X t ∈ _
    rw [fullTurn_eq]; constructor <;> linarith [this.1, this.2]
  wp s t hst := by
    have := (h.wp s t hst).reflect
    show WP (fun u => -e.U u) (fun u => fullTurn - e.X u) s t
    rw [fullTurn_eq]; exact this

/-- An old point above the cut stays above it, with contraction. -/
theorem above {s t x y : ℝ} (h : Pas e) (hst : s ≤ t) (ho : e.oldPoint s t x y) (hx : e.cut s ≤ x) :
    e.cut t ≤ y ∧ y - e.cut t ≤ x - e.cut s := by
  obtain ⟨Z, hZ, hZc, hZs, hZt, -, -⟩ := WP_of_old h.contU hst ho
  have h1 := WP.le hst hZ (h.wp s t hst) hZc h.contX.continuousOn
  have h2 := WP.le hst (h.wp s t hst) hZ h.contX.continuousOn hZc
  rw [hZs, hZt] at h1 h2
  rw [cut_def] at hx ⊢
  rw [cut_def] at *
  have p1 := Real.exp_pos (t / 2)
  have p2 := Real.exp_pos (s / 2)
  have p3 : Real.exp (s / 2) ≤ Real.exp (t / 2) := Real.exp_le_exp.2 (by linarith)
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos p2.le (by linarith))] at h1
  have h3 := nonpos_of_mul_nonpos_right h1 p1
  refine ⟨by linarith, ?_⟩
  rw [max_eq_right (mul_nonneg p2.le (by linarith))] at h2
  have h4 : Real.exp (s / 2) * (e.X s - (2 * π - x)) ≤ Real.exp (t / 2) * (e.X s - (2 * π - x)) :=
    mul_le_mul_of_nonneg_right p3 (by linarith)
  have h5 := le_of_mul_le_mul_left (h2.trans h4) p1
  linarith

theorem below {s t x y : ℝ} (h : Pas e) (hst : s ≤ t) (ho : e.oldPoint s t x y) (hx : x ≤ e.cut s) :
    y ≤ e.cut t := by
  have h1 := above h.refl hst (oldPoint_refl.2 (show e.oldPoint s t (fullTurn - (fullTurn - x)) (fullTurn - (fullTurn - y)) by
    simpa using ho)) (by rw [cut_refl]; linarith)
  rw [cut_refl] at h1
  linarith [h1.1]

/-- Away from collisions the cut is a smooth old point. -/
theorem cut_deriv (h : Pas e) {t : ℝ} (ht : e.X t ∈ Ioo 0 (2 * π)) :
    HasDerivAt (fun u => e.cut u - e.U u) (Real.cot (e.cut t / 2)) t := by
  have hw := h.wp (t - 1) (t + 1) (by linarith)
  have hO : IsOpen {u | e.X u ∈ Ioo 0 (2 * π)} := isOpen_Ioo.preimage h.contX
  have hcot : ContinuousOn (fun u => Real.cot (e.X u / 2)) {u | e.X u ∈ Ioo 0 (2 * π)} := by
    simp only [Real.cot_eq_cos_div_sin]
    refine ContinuousOn.div (Real.continuous_cos.comp (h.contX.div_const 2)).continuousOn
      (Real.continuous_sin.comp (h.contX.div_const 2)).continuousOn fun u hu => ?_
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])).ne'
  have h1 : HasDerivAt (fun u => ∫ v in (t - 1)..u, Real.cot (e.X v / 2)) (Real.cot (e.X t / 2)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hw.1.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)))
      (hcot.stronglyMeasurableAtFilter hO t ht) (hcot.continuousAt (hO.mem_nhds ht))
  have h2 := h1.const_sub (2 * π - e.X (t - 1) - e.U (t - 1))
  have h3 : -Real.cot (e.X t / 2) = Real.cot (e.cut t / 2) := by rw [cut_def, cot_two_pi_sub]
  rw [h3] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with u hu
  have h4 := hw.2.2 u hu
  rw [cut_def, h4]; ring

/-- An old point strictly below the cut stays strictly below. -/
theorem below_strict {s t x y : ℝ} (h : Pas e) (hst : s ≤ t) (ho : e.oldPoint s t x y) (hx : x < e.cut s) :
    y < e.cut t := by
  obtain ⟨g, h1, h2, h3⟩ := ho
  have hgc : ContinuousOn g (Icc s t) := fun u hu => (h3 u hu).2.continuousWithinAt
  have hyc : ContinuousOn (fun u => g u + e.U u) (Icc s t) := hgc.add h.contU.continuousOn
  have hcc : Continuous e.cut := continuous_const.sub h.contX
  by_contra hlt
  push Not at hlt
  have hcl : IsClosed (Icc s t ∩ (fun u => e.cut u - (g u + e.U u)) ⁻¹' Iic 0) :=
    (hcc.continuousOn.sub hyc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hK : IsCompact (Icc s t ∩ (fun u => e.cut u - (g u + e.U u)) ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨v, hv, hmin⟩ := hK.exists_isLeast ⟨t, ⟨hst, le_rfl⟩, by
    show e.cut t - (g t + e.U t) ≤ 0
    rw [h2]; linarith⟩
  have hv0 : e.cut v - (g v + e.U v) ≤ 0 := hv.2
  have hsv : s < v := lt_of_le_of_ne hv.1.1 fun hh => by
    rw [← hh, h1] at hv0; linarith
  have hbefore : ∀ u ∈ Ico s v, g u + e.U u < e.cut u := fun u hu => by
    by_contra hc
    push Not at hc
    exact absurd (hmin ⟨⟨hu.1, hu.2.le.trans hv.1.2⟩, show e.cut u - (g u + e.U u) ≤ 0 by linarith⟩) (not_le.2 hu.2)
  have hv1 : e.cut v = g v + e.U v := by
    refine le_antisymm (by linarith) ?_
    have hc : ContinuousWithinAt (fun u => e.cut u - (g u + e.U u)) (Ico s v) v :=
      ((hcc.continuousOn.sub hyc) v hv.1).mono fun u hu => ⟨hu.1, hu.2.le.trans hv.1.2⟩
    have hne : (𝓝[Ico s v] v).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hsv.ne]; exact ⟨hsv.le, le_rfl⟩
    have := ge_of_tendsto hc (eventually_nhdsWithin_of_forall (s := Ico s v) fun u hu =>
      (show (0 : ℝ) ≤ e.cut u - (g u + e.U u) by linarith [hbefore u hu]))
    linarith
  have hyv := (h3 v hv.1).1
  rw [fullTurn_eq] at hyv
  obtain ⟨ε, hε, hεπ, hεv⟩ : ∃ ε, 0 < ε ∧ ε < π ∧ g v + e.U v ∈ Ioo ε (2 * π - ε) := by
    refine ⟨min (g v + e.U v) (2 * π - (g v + e.U v)) / 2, ?_, ?_, ?_, ?_⟩
    · have := lt_min hyv.1 (sub_pos.2 hyv.2); positivity
    · linarith [min_le_left (g v + e.U v) (2 * π - (g v + e.U v)), min_le_right (g v + e.U v) (2 * π - (g v + e.U v)), Real.pi_pos]
    · linarith [min_le_left (g v + e.U v) (2 * π - (g v + e.U v)), hyv.1]
    · linarith [min_le_right (g v + e.U v) (2 * π - (g v + e.U v)), hyv.2]
  have hN1 : ∀ᶠ u in 𝓝[Icc s v] v, g u + e.U u ∈ Ioo ε (2 * π - ε) :=
    ((hyc v hv.1).mono (Icc_subset_Icc le_rfl hv.1.2)).eventually (isOpen_Ioo.mem_nhds hεv)
  have hN2 : ∀ᶠ u in 𝓝[Icc s v] v, e.cut u ∈ Ioo ε (2 * π - ε) :=
    (hcc.continuousWithinAt (s := Icc s v) (x := v)).eventually (isOpen_Ioo.mem_nhds (by rw [hv1]; exact hεv))
  obtain ⟨δ, hδ, hN⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hN1.and hN2))
  set a := max s (v - δ / 2) with ha
  have hav : a < v := max_lt hsv (by linarith)
  have hin : ∀ u ∈ Icc a v, g u + e.U u ∈ Icc ε (2 * π - ε) ∧ e.cut u ∈ Icc ε (2 * π - ε) := fun u hu => by
    have h5 := le_max_right s (v - δ / 2)
    have h6 : u ∈ Icc s v := ⟨(le_max_left _ _).trans hu.1, hu.2⟩
    have := hN (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]) h6
    exact ⟨Ioo_subset_Icc_self this.1, Ioo_subset_Icc_self this.2⟩
  have hsub : ∀ u ∈ Ioc a v, u ∈ Icc s t := fun u hu =>
    ⟨(le_max_left _ _).trans hu.1.le, hu.2.trans hv.1.2⟩
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K (gDrift 1 0 ε) := ⟨_, lipschitzWith_gDrift zero_le_one hε hεπ⟩
  have hEq := ODE_solution_unique_of_mem_Icc_left (v := fun u q => gDrift 1 0 ε (q + e.U u)) (s := fun _ => univ)
    (K := K) (f := fun u => e.cut u - e.U u) (g := g) (a := a) (b := v)
    (fun u _ => (LipschitzWith.of_dist_le_mul fun q q' => by
      simpa using hK.dist_le_mul (q + e.U u) (q' + e.U u)).lipschitzOnWith)
    (hcc.sub h.contU).continuousOn
    (fun u hu => by
      have h7 := (hin u ⟨hu.1.le, hu.2⟩).2
      have h8 := cut_deriv h (t := u) (by
        rw [cut_def] at h7; constructor <;> linarith [h7.1, h7.2])
      show HasDerivWithinAt _ (gDrift 1 0 ε (e.cut u - e.U u + e.U u)) _ _
      rw [sub_add_cancel, gDrift_of_mem h7, one_mul, sub_zero]
      exact h8.hasDerivWithinAt)
    (fun _ _ => trivial)
    (fun u hu => ((h3 u ⟨(le_max_left _ _).trans hu.1, hu.2.trans hv.1.2⟩).2.continuousWithinAt).mono
      (Icc_subset_Icc (le_max_left _ _) hv.1.2))
    (fun u hu => by
      have h7 := (hin u ⟨hu.1.le, hu.2⟩).1
      show HasDerivWithinAt _ (gDrift 1 0 ε (g u + e.U u)) _ _
      rw [gDrift_of_mem h7, one_mul, sub_zero]
      refine (h3 u (hsub u hu)).2.mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsLE hu.1) fun w hw => ?_)
      exact ⟨(le_max_left _ _).trans hw.1.le, hw.2.trans (hsub u hu).2⟩)
    (fun _ _ => trivial) (by show e.cut v - e.U v = g v; linarith)
  have h9 : e.cut a - e.U a = g a := hEq ⟨le_rfl, hav.le⟩
  linarith [hbefore a ⟨le_max_left _ _, hav⟩]

theorem above_strict {s t x y : ℝ} (h : Pas e) (hst : s ≤ t) (ho : e.oldPoint s t x y) (hx : e.cut s < x) :
    e.cut t < y := by
  have h1 := below_strict h.refl hst (oldPoint_refl.2 (show e.oldPoint s t (fullTurn - (fullTurn - x)) (fullTurn - (fullTurn - y)) by
    simpa using ho)) (by rw [cut_refl]; linarith)
  rw [cut_refl] at h1
  linarith

/-- A flow line inside the clamp gives old points between all its times. -/
theorem flow_old (hU : Continuous e.U) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) {s t x : ℝ}
    (hin : ∀ u ∈ Icc s t, flowAt e.U ε s x u ∈ Icc ε (2 * π - ε)) {u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    e.oldPoint u v (flowAt e.U ε s x u) (flowAt e.U ε s x v) := by
  refine ⟨fun v => flowAt e.U ε s x v - e.U v, by simp, by simp, fun w hw => ?_⟩
  have hw' : w ∈ Icc s t := ⟨hsu.trans hw.1, hw.2.trans hvt⟩
  refine ⟨?_, ?_⟩
  · show flowAt e.U ε s x w - e.U w + e.U w ∈ Ioo 0 fullTurn
    rw [sub_add_cancel, fullTurn_eq]
    exact ⟨hε.trans_le (hin w hw').1, by linarith [(hin w hw').2]⟩
  · show HasDerivWithinAt _ (Real.cot ((flowAt e.U ε s x w - e.U w + e.U w) / 2)) _ _
    rw [sub_add_cancel]
    have h := hasDerivWithinAt_flowAt hU hε hεπ s x (hsu.trans (huv.trans hvt)) hw'
    rw [gDrift_of_mem (hin w hw'), one_mul, sub_zero] at h
    exact h.mono (Icc_subset_Icc hsu hvt)

/-- Old points follow the flow. -/
theorem flow_unique (hU : Continuous e.U) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) {s t : ℝ} {g : ℝ → ℝ}
    (hg : ∀ u ∈ Icc s t, g u + e.U u ∈ Icc ε (2 * π - ε) ∧
      HasDerivWithinAt g (Real.cot ((g u + e.U u) / 2)) (Icc s t) u) {u : ℝ} (hu : u ∈ Icc s t) :
    flowAt e.U ε s (g s + e.U s) u = g u + e.U u := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K (gDrift 1 0 ε) := ⟨_, lipschitzWith_gDrift zero_le_one hε hεπ⟩
  have hst : s ≤ t := hu.1.trans hu.2
  have hfd := fun w (hw : w ∈ Icc s t) => hasDerivWithinAt_flowAt hU hε hεπ s (g s + e.U s) hst hw
  have hmn : ∀ w ∈ Ico s t, Icc s t ∈ 𝓝[Ici w] w := fun w hw =>
    mem_of_superset (Ico_mem_nhdsGE hw.2) fun x hx => ⟨hw.1.trans hx.1, hx.2.le⟩
  have hEq := ODE_solution_unique_of_mem_Icc_right (v := fun u q => gDrift 1 0 ε (q + e.U u)) (s := fun _ => univ)
    (K := K) (f := fun u => flowAt e.U ε s (g s + e.U s) u - e.U u) (g := g) (a := s) (b := t)
    (fun u _ => (LipschitzWith.of_dist_le_mul fun q q' => by
      simpa using hK.dist_le_mul (q + e.U u) (q' + e.U u)).lipschitzOnWith)
    (fun w hw => (hfd w hw).continuousWithinAt)
    (fun w hw => by
      show HasDerivWithinAt _ (gDrift 1 0 ε (flowAt e.U ε s (g s + e.U s) w - e.U w + e.U w)) _ _
      rw [sub_add_cancel]
      exact (hfd w ⟨hw.1, hw.2.le⟩).mono_of_mem_nhdsWithin (hmn w hw))
    (fun _ _ => trivial) (fun w hw => (hg w hw).2.continuousWithinAt)
    (fun w hw => by
      have h7 := hg w ⟨hw.1, hw.2.le⟩
      show HasDerivWithinAt _ (gDrift 1 0 ε (g w + e.U w)) _ _
      rw [gDrift_of_mem h7.1, one_mul, sub_zero]
      exact h7.2.mono_of_mem_nhdsWithin (hmn w hw))
    (fun _ _ => trivial) (by
      show flowAt e.U ε s (g s + e.U s) s - e.U s = g s
      rw [flowAt_self hU hε hεπ]; ring)
  have h9 : flowAt e.U ε s (g s + e.U s) u - e.U u = g u := hEq hu
  linarith

/-- **After it is swallowed from below, the cut follows the lower end of the survivors.** -/
theorem cut_closure (h : Pas e) {s t x₀ y₀ : ℝ} (hst : s ≤ t) (ho : e.oldPoint s t x₀ y₀) (hx : e.cut s ≤ x₀) :
    e.cut t ∈ closure {y | ∃ x, e.oldPoint s t x y} := by
  obtain ⟨g, h1, h2, h3⟩ := ho
  have hgc : ContinuousOn g (Icc s t) := fun u hu => (h3 u hu).2.continuousWithinAt
  have hyc : ContinuousOn (fun u => g u + e.U u) (Icc s t) := hgc.add h.contU.continuousOn
  obtain ⟨ε₀, hε₀, hin₀⟩ : ∃ ε₀ > 0, ∀ u ∈ Icc s t, g u + e.U u ∈ Icc ε₀ (2 * π - ε₀) := by
    have hK : IsCompact (Icc s t) := isCompact_Icc
    obtain ⟨u₁, hu₁, hm₁⟩ := hK.exists_isMinOn ⟨s, le_rfl, hst⟩ hyc
    obtain ⟨u₂, hu₂, hm₂⟩ := hK.exists_isMaxOn ⟨s, le_rfl, hst⟩ hyc
    have a₁ := (h3 u₁ hu₁).1.1
    have a₂ := (h3 u₂ hu₂).1.2
    rw [fullTurn_eq] at a₂
    refine ⟨min (g u₁ + e.U u₁) (2 * π - (g u₂ + e.U u₂)), lt_min a₁ (by linarith), fun u hu => ⟨?_, ?_⟩⟩
    · exact (min_le_left _ _).trans (hm₁ hu)
    · have b₁ : g u + e.U u ≤ g u₂ + e.U u₂ := hm₂ hu
      linarith [min_le_right (g u₁ + e.U u₁) (2 * π - (g u₂ + e.U u₂))]
  by_contra hcl
  rw [Metric.mem_closure_iff] at hcl
  push Not at hcl
  obtain ⟨δ, hδ, hfar⟩ := hcl
  obtain ⟨ε, hε, hεδ, hεε₀⟩ : ∃ ε, 0 < ε ∧ 2 * ε ≤ δ ∧ 2 * ε ≤ ε₀ :=
    ⟨min δ ε₀ / 2, by have := lt_min hδ hε₀; positivity, by linarith [min_le_left δ ε₀], by linarith [min_le_right δ ε₀]⟩
  have hεπ : ε < π := by
    have := hin₀ s ⟨le_rfl, hst⟩
    linarith [this.1, this.2, Real.pi_pos]
  have hbase : ∀ u ∈ Icc s t, flowAt e.U ε s x₀ u = g u + e.U u := fun u hu => by
    rw [← h1]
    exact flow_unique h.contU hε hεπ (fun w hw => ⟨⟨by linarith [(hin₀ w hw).1], by linarith [(hin₀ w hw).2]⟩, (h3 w hw).2⟩) hu
  have hstep : ∀ x x', e.cut s ≤ x → x ≤ x₀ → |x' - x| ≤ ε →
      (∀ u ∈ Icc s t, flowAt e.U ε s x u ∈ Icc ε (2 * π - ε)) →
      ∀ u ∈ Icc s t, flowAt e.U ε s x' u ∈ Icc ε (2 * π - ε) := fun x x' hcx hxx hd hE u hu => by
    have hs0 := flowAt_self h.contU hε hεπ s x
    have o1 := flow_old h.contU hε hεπ hE le_rfl hu.1 hu.2
    have o2 := flow_old h.contU hε hεπ hE hu.1 hu.2 le_rfl
    have o3 := flow_old h.contU hε hεπ hE le_rfl hst le_rfl
    rw [hs0] at o1 o3
    have b1 := above h hu.1 o1 hcx
    have b2 := above h hu.2 o2 b1.1
    have b3 := hfar _ ⟨x, o3⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [b2.1])] at b3
    have b4 : 0 ≤ e.cut u := by rw [cut_def]; linarith [(h.mem u).2]
    have b5 : flowAt e.U ε s x u ≤ g u + e.U u := by
      have ho' : e.oldPoint s u x₀ (g u + e.U u) := ⟨g, h1, rfl, fun w hw =>
        ⟨(h3 w ⟨hw.1, hw.2.trans hu.2⟩).1, (h3 w ⟨hw.1, hw.2.trans hu.2⟩).2.mono (Icc_subset_Icc le_rfl hu.2)⟩⟩
      have b6 := N21_2FinK.old_contract h.contU hu.1 ho' o1
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))] at b6
      linarith [nonpos_of_mul_nonpos_right b6 (Real.exp_pos _)]
    have b7 := abs_le.1 ((abs_flowAt_sub_flowAt_le h.contU hε hεπ s x' x hu.1).trans hd)
    have b8 := (hin₀ u hu).2
    constructor <;> linarith [b7.1, b7.2, b2.2]
  have hall : ∀ k : ℕ, ∀ u ∈ Icc s t, flowAt e.U ε s (max (e.cut s) (x₀ - k * ε)) u ∈ Icc ε (2 * π - ε) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hx, hbase u hu]
      exact ⟨by linarith [(hin₀ u hu).1], by linarith [(hin₀ u hu).2]⟩
    | succ k ih =>
      refine hstep _ _ (le_max_left _ _) (max_le hx (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) ?_ ih
      rw [max_comm (e.cut s), max_comm (e.cut s)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      push_cast
      rw [show x₀ - (k + 1) * ε - (x₀ - k * ε) = -ε by ring, abs_neg, abs_of_pos hε]
  obtain ⟨k, hk⟩ := exists_nat_ge ((x₀ - e.cut s) / ε)
  have hk' : x₀ - k * ε ≤ e.cut s := by
    rw [div_le_iff₀ hε] at hk; linarith
  have hc := hall k
  rw [max_eq_left hk'] at hc
  have o3 := flow_old h.contU hε hεπ hc le_rfl hst le_rfl
  rw [flowAt_self h.contU hε hεπ] at o3
  have b1 := above h hst o3 le_rfl
  have b2 := hfar _ ⟨_, o3⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [b1.1])] at b2
  linarith [b1.2]

theorem Pas.passiveTo (h : Pas e) (T : ℝ) : e.passiveTo T := by
  refine ⟨fun s t hst _ x y ho => ⟨below_strict h hst.le ho, above_strict h hst.le ho⟩, fun s t hst _ => ?_⟩
  intro S hS
  refine ⟨?_, fun y ho => ?_⟩
  · obtain ⟨y₀, x₀, ho⟩ := hS
    rcases le_total (e.cut s) x₀ with hx | hx
    · exact cut_closure h hst.le ho hx
    · have ho' : (N21_3Fin.refl e).oldPoint s t (fullTurn - x₀) (fullTurn - y₀) := oldPoint_refl.2 (by simpa using ho)
      have h1 := cut_closure h.refl hst.le ho' (by rw [cut_refl]; linarith)
      rw [cut_refl] at h1
      have h2 : Continuous fun y : ℝ => fullTurn - y := continuous_const.sub continuous_id
      have h3 := h2.continuousWithinAt.mem_closure_image h1
      simp only [sub_sub_cancel] at h3
      refine closure_mono ?_ h3
      rintro _ ⟨y, ⟨x, hy⟩, rfl⟩
      exact ⟨_, oldPoint_refl.1 hy⟩
  · have h1 := above h hst.le ho le_rfl
    linarith [h1.1, h1.2]

variable {p : Seed} [hg : Fact p.good]

theorem ae_pas : ∀ᵐ e ∂p.rayLaw, Pas e := by
  filter_upwards [ae_fine hg.out, N21_3.ae_passive p hg.out] with e he hp
  exact ⟨hp.1, he.2.1, fun t => passive_mem (hp.2 t), fun s t hst => WP_of_passive hst (hp.2 s)⟩

/-- **The entrance ray is canonical.** -/
theorem ae_canonical : ∀ᵐ e ∂p.rayLaw, e.canonical ∧ e.admissible := by
  filter_upwards [ae_fine hg.out, ae_pas] with e he hp
  exact ⟨⟨he.2.2, fun T => ⟨he.1 T, hp.passiveTo T⟩⟩, ⟨he.2.2, fun T => ⟨he.1 T, (hp.passiveTo T).1⟩⟩⟩

end IGBlueprint.Lib.N21_2Fin
