import IGBlueprint.Lib.N27_3K11Seg
import IGBlueprint.Lib.N9_4FinLnd
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N23_1Chordal

/-!
# Node 27.3: the code of a chordal line, read through its segment

`far_segment`: the segment of a chord to infinity in a nest ends on the inner edge. By the comparison 4.1
with one far mark without weight, the same holds for the lines of the word `w` in the nest of a tip chart
(`ae_segment`). `line_code` puts this together with the pointwise statement `line_code_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K11

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin (phys kcap inest lch Logs Clear hat back karc S0 CapChart CapRegion)

/-- The launch of one far mark without weight. -/
def farL (c : ℝ) : Launch := ⟨farWord c, id, fun _ => 0⟩

/-- **The launch of the line matches the launch of a far mark.** -/
theorem launch_far {G k₀ : ℂ → ℂ} {δ : ℝ} {g k : ℂ → ℂ} {δ' a D : ℝ}
    (n : Nst G k₀ δ g k δ' a D) {ℓ₃ : ℂ → ℂ} (d3 : DifferentiableOn ℂ ℓ₃ (S0 δ))
    (e3 : ∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) (n3 : (ℓ₃ 0).im = 0)
    {w : Word} (hw : Clear w D) {c : ℝ} (hc : ∀ z ∈ ball (0 : ℂ) D, ‖k₀ z‖ < c) (q : ℝ) :
    (farL c).matchesOn (inest g k a D) q (lch w G k₀ δ ℓ₃) := by
  intro x hx
  have ho := far_clear c
  obtain ⟨y, h1, hyD, h2⟩ := n.outer_flat (Ioo_subset_Icc_self hx)
  have hyb : (y : ℂ) ∈ S0 δ := Or.inr (n.h.real_mem (abs_lt.1 h1))
  have hyDb : (y : ℂ) ∈ ball (0 : ℂ) D := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hxc : |x| < c := by
    have := hc y hyDb
    rwa [← n.h.hat_ball (n.h.real_mem (abs_lt.1 h1)), ← h2, Complex.norm_real, Real.norm_eq_abs] at this
  have hA : (farL c).wall x = x := rfl
  have hB : (lch w G k₀ δ ℓ₃).wall x = y := by
    show (back G k₀ δ x).re = y
    rw [h2, n.h.back_hat hyb, Complex.ofReal_re]
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [n.h.pos], n.h.pos⟩
  have e0 : (hat G k₀ ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, n.h.hat_zero]; rfl
  have ex : (hat G k₀ (y : ℂ)).re = x := by rw [← h2, Complex.ofReal_re]
  have hneg : x < 0 ↔ y < 0 := by
    have := n.h.hat_mono.lt_iff_lt (abs_lt.1 h1) h0
    simp only [e0, ex] at this
    exact this
  have hz : x = 0 ↔ y = 0 := by
    have := n.h.hat_mono.injOn.eq_iff (abs_lt.1 h1) h0
    simp only [e0, ex] at this
    exact this
  rw [hA, hB]
  refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, fun _ => ?_⟩
  · show x ∈ (farWord c).marks ↔ y ∈ w.marks
    rw [ho.marks hxc, hw.marks hyD, hz]
  · have h3 : ContinuousAt (back G k₀ δ) x := by rw [h2]; exact n.h.cont_back hyb
    have h4 : ContinuousAt ℓ₃ (back G k₀ δ x) := by
      rw [h2, n.h.back_hat hyb]; exact N27_1Fin.contAt_S0 d3 hyb
    have h5 : ContinuousAt (fun p => -(ℓ₃ (back G k₀ δ p)).im) x :=
      (Complex.continuous_im.continuousAt.comp (h4.comp h3)).neg
    have h6 : -(ℓ₃ (back G k₀ δ x)).im = 0 := by
      rw [h2, n.h.back_hat hyb, im3_zero n.h d3 e3 n3 (abs_lt.1 h1), neg_zero]
    have h7 := h5.tendsto
    simp only [h6] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  · show (farWord c).heights q x = w.heights q y
    rw [ho.heights q hxc, hw.heights q hyD]
    simp only [hneg]

/-- **A chord to infinity crosses the inner edge**, and its segment ends there. -/
theorem far_segment {N : Nest} (hN : N.valid) {c' : ℝ} (hA : (farL c').valid N) {c : Curve}
    (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) (hfin : c.finish = pole) :
    ((farL c').segment N c).finish ∈ N.inner.edge.trace := by
  have himg : (farL c').embed '' N.inner.edge.trace = N.inner.edge.trace := image_id _
  set A := (farL c').embed '' N.inner.edge.trace with hAd
  have h1 : (c.through A).trace ⊆ (id : SphereMap) '' closure (onSphere N.inner.inside) :=
    N4_1.segment_trace_subset hN hA h0 hc
  rw [image_id] at h1
  have hsub := N4_1.closure_inner_subset hN
  have h2 : (farL c').segment N c = c.through A := by
    show Curve.ofFun (InverseOn (id : SphereMap) (closure (onSphere N.outer.inside)) ∘ (c.through A).run) = _
    have e : Curve.ofFun (c.through A).run = c.through A := by
      rw [N17_2Chart.ofFun_eq (p := (c.through A).rep) fun u => (N17_2Chart.run_coe _ u).symm]
      exact N17_2Chart.ofRaw_rep _
    refine Eq.trans (N23_1Fin.ofFun_congr fun u => ?_) e
    have h3 : (c.through A).run u ∈ closure (onSphere N.outer.inside) := hsub (h1 ⟨u, u.2, rfl⟩)
    exact (Classical.epsilon_spec (p := fun x => x ∈ closure (onSphere N.outer.inside) ∧
      (id : SphereMap) x = (c.through A).run u) ⟨_, h3, rfl⟩).2
  have h3 : (c.through A).finish = c.run (c.firstTime A) := by
    show (c.part 0 (c.firstTime A)).finish = _
    rw [N4_5B.part_eq, N4_3Rep.finish_ofRaw]
    show c.run (0 + (c.firstTime A - 0) * ((1 : unitInterval) : ℝ)) = _
    congr 1; simp
  rw [h2, h3]
  have hE : IsClosed A := N4_1.isClosed_E hN hA
  obtain ⟨t, ht, htA⟩ := (N37_3.firstTime_le_iff hE c (c.firstTime A)).1 le_rfl |>.resolve_left fun h4 => by
    have h5 : c.firstTime A = 1 := le_antisymm (N4_1.firstTime_mem c A).2 h4
    have h6 : pole ∈ (c.through A).trace := by
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [show (c.through A).run 1 = _ from h3, h5]; exact hfin
    exact hN.1.2.2.2.2.2.2.2 (h1 h6)
  have h4 : c.firstTime A ≤ t := N4_1.firstTime_le t.2 (by rw [N17_2Chart.run_coe]; exact htA)
  rw [le_antisymm h4 ht, N17_2Chart.run_coe, ← himg]
  exact htA

/-- **The segments of the lines** meet the real line at the origin only and end on the inner edge. -/
theorem ae_segment {k : ℝ} (hk : flowing k) {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}
    (C : Tip K o G k₀ δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hdδ : d < δ) {w : Word} (hw : w.ordered) (hcl : Clear w d) :
    ∀ᵐ x ∂paired k w, Up ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) x.1) ∧
      ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) x.1).finish ∈ (inest G k₀ a d).inner.edge.trace := by
  have n := nst_self C.chart ha hd hdδ
  set N := inest G k₀ a d with hNd
  have hN : N.valid := n.valid
  have hc0 : 0 < o.z.im := C.hz
  have hordF : (farWord o.z.im).ordered := N2_4.ordered_one hc0.le
  have hv1 : (farL o.z.im).valid N :=
    N5_2L.launch_valid_id hN (N27_1Fin.Clear.ready hordF hc0 (far_clear _))
  have hv2 : (lch w G k₀ δ ℓ₃).valid N := n.launch_valid L.d3 L.e3 (N27_1Fin.Clear.ready hw hd hcl)
  have hm : (farL o.z.im).matchesOn N k (lch w G k₀ δ ℓ₃) :=
    launch_far n L.d3 L.e3 L.n3 hcl (fun z hz => C.small z (ball_subset_ball hdδ.le hz)) k
  obtain ⟨heq, -⟩ := (N4_1Final.n4_1 k hk.1).1 N _ _ hN hv1 hv2 hm
  suffices h : ∀ᵐ y ∂(farL o.z.im).experiment N k, Up y.1 ∧ y.1.finish ∈ N.inner.edge.trace from
    ae_of_ae_map (N4_1.experiment_aemeasurable hN hv2 hk.1) (heq.2.ae_le h)
  have hpr : IsProbabilityMeasure (paired k (farWord o.z.im)) := by
    have : IsProbabilityMeasure (coupled k (farWord o.z.im)) := by
      obtain ⟨e, X, h, ⟨_, ⟨F, B, hP, -⟩, -⟩, hm, hlaw⟩ := N37_3.coupled_spec hk.1 hordF
      rw [← hlaw]
      exact (Measure.isProbabilityMeasure_map_iff hm).2 hP
    exact (Measure.isProbabilityMeasure_map_iff (N37_3.aemeasurable_pathPair hk.1 hordF)).2 inferInstance
  have : IsProbabilityMeasure (paired k (farL o.z.im).word) := hpr
  refine ae_map_ae (N4_1.experiment_aemeasurable hN hv1 hk.1) ?_
  have h3 := ((N23_1Fin.n23_1 ⟨k, 0, 0⟩ ⟨hk.1, by norm_num⟩ (hk.2.trans_le (by norm_num))).2.2.1 .right o.z.im
    (Or.inr (by show 0 < (1 : ℝ) * o.z.im; linarith))).1
  have h4 : ∀ᵐ x ∂paired k (farWord o.z.im), x.1.realTrace = {0} := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => c.realTrace = {0}) ?_
    rw [N15_6.paired_fst hk.1 hordF]
    exact h3.mono fun c hc => hc.2 (by show k / 2 - 2 ≤ 0; have := hk.2; linarith)
  have h5 : ∀ᵐ x ∂paired k (farWord o.z.im), x.1.finish = pole := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => c.finish = pole) ?_
    rw [N15_6.paired_fst hk.1 hordF]
    exact N6_3.ae_finish_legal hk.1 (N23_1.legal_one_of_side
      (Or.inr (by show 0 < (1 : ℝ) * o.z.im; linarith)) (by norm_num))
  filter_upwards [h4, h5, N4_1.ae_paired_geom hk.1 hordF] with x h6 h7 h8
  exact ⟨up_segment hN hv1 h8.1 h8.2 h6, far_segment hN hv1 h8.1 h8.2 h7⟩

/-- **The code of a chordal line, read through its segment.** -/
theorem line_code {k : ℝ} (hk : flowing k) {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
    {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {w : Word}
    (hw : w.ordered) (hcl : Clear w d) {D : Set ℂ} (hD : IsOpen D)
    (hcov : closure D \ K ⊆ (fun u => phys K o (G u)) '' kcap a (d / 4)) {p₀ : ℂ}
    (hp₀ : Tendsto (fun u => phys K o (G u)) (𝓝[H] 0) (𝓝 p₀)) (hp₀D : p₀ ∈ D) :
    ∀ᵐ x ∂paired k w, ∃ S ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Ioc 0 S, value (x.1.run t) ∈ H) ∧
      phys K o (G (value (x.1.run S))) ∉ closure D ∧
      ccod (phys K o) p₀ D ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) x.1) =
        cod (fun u => if u ≤ 0 then p₀ else phys K o (G (value (x.1.run u)))) 0 D := by
  have _ := hp₀D
  have hr : w.ready := N27_1Fin.Clear.ready hw hd hcl
  have h1 : ∀ᵐ x ∂paired k w, InjOn x.1.run (Ico 0 1) := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => InjOn c.run (Ico 0 1)) ?_
    rw [N15_6.paired_fst hk.1 hw]
    exact N9_4Fin.ae_inj ⟨hk.1, hk.2.le⟩ hr
  filter_upwards [h1, N4_1.ae_paired_geom hk.1 hw, ae_segment hk C L ha hd hdδ hw hcl] with x h2 h3 h4
  exact line_code_of C L ha hd hdδ hr hD hcov hp₀ h3.1 h3.2 h2 h4.1 h4.2

end IGBlueprint.Lib.N27_3K11
