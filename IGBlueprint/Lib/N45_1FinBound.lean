import IGBlueprint.Lib.N45_1FinCuts
import IGBlueprint.Lib.N45_1FinOpen

/-! # Node 45.1: the separator of a bounded tail

The tested cuts extend to a continuous function. Off the driver it is a line of the boundary flow, and at a collision node 34.1 applies:
the image of the arc next to the cut stays on the circle, because it would enter only at the other end of the turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

/-- A function on a dense set which moves little over short times extends continuously. -/
theorem extend_dense {T : Set ℝ} (hT : Dense T) {f : ℝ → ℝ}
    (h : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ T, ∀ t ∈ T, s ≤ t → |s - a| < δ → |t - a| < δ → |f t - f s| ≤ ε) :
    ∃ v : ℝ → ℝ, Continuous v ∧ EqOn v f T := by
  have hl : ∀ a, ∃ y, Tendsto f (𝓝[T] a) (𝓝 y) := fun a => by
    have hn : (𝓝[T] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hT a)
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨δ, hδ, h1⟩ := h a (ε / 2) (half_pos hε)
    refine ⟨f '' (T ∩ ball a δ), image_mem_map (inter_mem_nhdsWithin T (ball_mem_nhds a hδ)), ?_⟩
    rintro _ ⟨s, ⟨hs, hsa⟩, rfl⟩ _ ⟨t, ⟨ht, hta⟩, rfl⟩
    rw [mem_ball, Real.dist_eq] at hsa hta
    rw [Real.dist_eq]
    rcases le_total s t with h2 | h2
    · rw [abs_sub_comm]; linarith [h1 s hs t ht h2 hsa hta]
    · linarith [h1 t ht s hs h2 hta hsa]
  refine ⟨extendFrom T f, continuous_extendFrom hT hl, fun a ha => ?_⟩
  obtain ⟨y, hy⟩ := hl a
  have h1 : y = f a := tendsto_nhds_unique (hy.mono_left (pure_le_nhdsWithin ha)) (tendsto_pure_nhds f a)
  rw [extendFrom_eq (hT a) hy, h1]

/-- On the disk the two normalized logarithms of the inverse map agree. -/
theorem logRatio_cover {W : Angle} (hA : AllGen W) (T : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    logRatio D (radialInv W T) (-(T : ℝ)) z = radialCoverLog W T z := by
  obtain ⟨a1, a2, a3⟩ := logRatio_radialInv (RadSew.contW hA.cont T)
  obtain ⟨c1, c2, c3⟩ := radialCoverLog_spec hA.cont (hA.gen0 T)
  refine eq_of_exp_eq_on_D a1.continuousOn (c1.mono subset_closure) (fun y hy => ?_) ?_ z hz
  · rw [a3 y hy, c3 y (subset_closure hy)]
  · rw [a2, c2]; push_cast; rfl

/-- An arc which stays on the circle and on its side of the cut is a backward arc of node 34.1. -/
theorem arc_of_real {d : InwardLift} {w v : ℝ → ℝ} (hp : Pre d w) {s t : ℝ} (hst : s < t) (e : Side)
    (him : ∀ x : ℝ, e.sign * (x - v t) ∈ Ioo 0 1 → (st w s t (x : ℂ)).im = 0 ∧ 0 ≤ e.sign * ((st w s t (x : ℂ)).re - v s)) :
    backwardArc w v s t e := by
  have hA := hp.allGen s
  have hg := hA.gen0 (t - s).toNNReal
  have hcis : ∀ x : ℝ, e.sign * (x - v t) ∈ Ioo 0 1 → cis (st w s t (x : ℂ)).re = radialInv (drv w s) (t - s).toNNReal (cis x) := fun x hx => by
    have h1 : Complex.exp (Complex.I * st w s t (x : ℂ)) = _ := (radialCoverInv_spec hA.cont hg).2.2.2.2.2.1 (x : ℂ) (by simp)
    rw [cis_eq] at h1
    rw [← h1, ← cis_eq]
    congr 2
    exact Complex.ext (by simp) (by simpa using (him x hx).1.symm)
  refine ⟨1, one_pos, hg.1.mono (union_subset subset_closure ?_), ?_, fun x => (st w s t (x : ℂ)).re,
    (Complex.continuous_re.comp (st_cont hp s t)).continuousOn, fun x hx => ⟨hcis x hx, ?_, (him x hx).2⟩⟩
  · rintro _ ⟨x, -, rfl⟩; exact mem_closure_D_cis x
  · rintro _ ⟨x, hx, rfl⟩
    show radialInv (drv w s) _ _ ∈ circle
    rw [← hcis x hx]
    exact mem_sphere_zero_iff_norm.2 (norm_cis _)
  · have h1 : Tendsto (radialCoverLog (drv w s) (t - s).toNNReal) (𝓝[D] (cis x)) (𝓝 (radialCoverLog (drv w s) (t - s).toNNReal (cis x))) :=
      ((radialCoverLog_spec hA.cont hg).1 _ (mem_closure_D_cis x)).mono_left (nhdsWithin_mono _ subset_closure)
    have h2 : (st w s t (x : ℂ)).re = x + (radialCoverLog (drv w s) (t - s).toNNReal (cis x)).im := by
      rw [st, radialCoverInv, cis_eq]; simp
    show Tendsto _ _ (𝓝 (st w s t (x : ℂ)).re)
    rw [h2]
    refine Tendsto.const_add x (((Complex.continuous_im.tendsto _).comp h1).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h3 : s - t = -(((t - s).toNNReal : ℝ≥0) : ℝ) := by rw [Real.coe_toNNReal _ (by linarith)]; ring
    show (radialCoverLog _ _ z).im = (logRatio D (radialInv (drv w s) (t - s).toNNReal) (s - t) z).im
    rw [h3, logRatio_cover hA _ hz]

/-- **The separator of a bounded tail.** -/
theorem boundStep : BoundStep := by
  intro d w hd hw hB
  have hc := hw.1
  have hb := hB.1
  have hT := hB.2
  have hp := drives_pre hw
  have hpi := Real.pi_gt_three
  choose! f hf using fun s (hs : s ∈ {s | ∃ v, d.test s (w s) v}) => hs
  obtain ⟨v, hvc, hvf⟩ := extend_dense hT (f := f) fun a ε hε => by
    obtain ⟨δ, hδ, h1⟩ := cuts_close hd hc hb hw a (ε := min (ε / 10) (1 / 2)) (by positivity) (min_le_right _ _)
    refine ⟨δ, hδ, fun s hs t ht hst hsa hta => (h1 s t _ _ hst hsa hta (hf s hs) (hf t ht)).trans ?_⟩
    linarith [min_le_left (ε / 10) (1 / 2)]
  have hv : ∀ s ∈ {s | ∃ v, d.test s (w s) v}, d.test s (w s) (v s) := fun s hs => by rw [hvf hs]; exact hf s hs
  have hgap : ∀ s, w s - v s ∈ Icc 0 (2 * π) := fun s => by
    have h1 := map_mem_closure (f := fun s => w s - v s) (hp.cont.sub hvc) (hT s) (t := Icc 0 (2 * π)) fun r hr => (hv r hr).1
    rwa [isClosed_Icc.closure_eq] at h1
  have hder : ∀ r, w r - v r ∈ Ioo 0 (2 * π) → HasDerivAt v (-Real.cot ((w r - v r) / 2)) r := by
    intro r hr
    obtain ⟨ε, hε, h1, h2⟩ : ∃ ε > 0, 4 * ε < w r - v r ∧ w r - v r < 2 * π - 4 * ε := by
      refine ⟨min (w r - v r) (2 * π - (w r - v r)) / 5, ?_, ?_, ?_⟩
      · have := lt_min hr.1 (sub_pos.2 hr.2); linarith
      · linarith [min_le_left (w r - v r) (2 * π - (w r - v r)), hr.1]
      · linarith [min_le_right (w r - v r) (2 * π - (w r - v r)), hr.2]
    obtain ⟨δ, hδ, h3⟩ := cut_flow hd hc hb hw r hε
    have h4 : ∀ᶠ t in 𝓝 r, w t - v t ∈ Ioo (4 * ε) (2 * π - 4 * ε) :=
      (hp.cont.sub hvc).continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨h1, h2⟩)
    obtain ⟨ρ, hρ, h5⟩ := Metric.eventually_nhds_iff.1 h4
    set η := min δ ρ with hη
    have hη0 : 0 < η := lt_min hδ hρ
    have h6 : ∀ {t}, |t - r| < η → |t - r| < δ ∧ w t - v t ∈ Ioo (4 * ε) (2 * π - 4 * ε) := fun {t} ht =>
      ⟨ht.trans_le (min_le_left _ _), h5 (by rw [Real.dist_eq]; exact ht.trans_le (min_le_right _ _))⟩
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hT.inter_open_nonempty _ isOpen_Ioo ⟨r + η / 2, (⟨by linarith, by linarith⟩ : _ ∈ Ioo r (r + η))⟩
    obtain ⟨g1, g2⟩ := h6 (t := t) (abs_lt.2 ⟨by linarith, by linarith⟩)
    set a := r - η / 2 with ha
    have hat : (((t - a).toNNReal : ℝ≥0) : ℝ) = t - a := Real.coe_toNNReal _ (by linarith)
    have hflow : ∀ u ∈ Icc (0 : ℝ) (t - a).toNNReal, coverStep (drv w a) u.toNNReal (t - a).toNNReal (v t : ℂ) = (v (a + u) : ℂ) := by
      have hc1 : ContinuousOn (fun u : ℝ => coverStep (drv w a) u.toNNReal (t - a).toNNReal (v t : ℂ)) (Icc 0 (t - a)) :=
        (continuousOn_coverStep (hp.allGen a) _ (z := (v t : ℂ)) (by simp)).comp continuous_real_toNNReal.continuousOn
          fun u hu => Real.toNNReal_le_toNNReal hu.2
      have hc2 : ContinuousOn (fun u : ℝ => (v (a + u) : ℂ)) (Icc 0 (t - a)) := by fun_prop
      have hden : Icc 0 (t - a) ⊆ closure (Ioo 0 (t - a) ∩ {u | a + u ∈ {s | ∃ v, d.test s (w s) v}}) := by
        have h7 : Dense {u | a + u ∈ {s | ∃ v, d.test s (w s) v}} := hT.preimage (Homeomorph.addLeft a).isOpenMap
        rw [← closure_Ioo (by linarith : (0 : ℝ) ≠ t - a)]
        exact closure_minimal (h7.open_subset_closure_inter isOpen_Ioo) isClosed_closure
      have hE : EqOn (fun u : ℝ => coverStep (drv w a) u.toNNReal (t - a).toNNReal (v t : ℂ)) (fun u : ℝ => (v (a + u) : ℂ))
          (Ioo 0 (t - a) ∩ {u | a + u ∈ {s | ∃ v, d.test s (w s) v}}) := fun u hu => by
        show coverStep (drv w a) u.toNNReal (t - a).toNNReal (v t : ℂ) = _
        rw [st_step w a hu.1.1.le hu.1.2.le, add_sub_cancel]
        have hu1 := hu.1.1
        have hu2 := hu.1.2
        exact h3 (a + u) t _ _ (by linarith) (h6 (t := a + u) (abs_lt.2 ⟨by linarith, by linarith⟩)).1 g1 (hv _ hu.2) (hv t ht) g2.1 g2.2
      intro u hu
      rw [hat] at hu
      exact hE.of_subset_closure hc1 hc2 (inter_subset_left.trans Ioo_subset_Icc_self) hden hu
    refine flow_deriv (hp.allGen a) hflow (fun u hu => ?_) (by rw [hat]; constructor <;> linarith)
    rw [hat] at hu
    have h8 := (h6 (t := a + u) (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)).2
    exact ⟨by linarith [h8.1], by linarith [h8.2]⟩
  have hode : separatorODE univ w v :=
    ⟨hp.cont.continuousOn, hvc.continuousOn, fun r _ => ⟨hgap r, fun hr => (hder r hr).hasDerivWithinAt⟩⟩
  refine ⟨v, hode, lbv_of_arcs hode hT fun u e he => ?_, Or.inr ⟨hB, fun s x hx => cut_unique (hv s ⟨x, hx⟩) hx⟩⟩
  obtain ⟨δ, hδ, h1⟩ := real_near hd hc hb hw u (ε := 1 / 10) (by norm_num)
  obtain ⟨ρ, hρ, h2⟩ := Metric.continuousAt_iff.1 ((hp.cont.sub hvc).continuousAt (x := u)) (1 / 10) (by norm_num)
  refine ⟨ball u (min δ ρ), ball_mem_nhds u (lt_min hδ hρ), fun s hs t ht hst => arc_of_real hp hst e ?_⟩
  have hsu : |s - u| < δ := by have := hs.2; rw [mem_ball, Real.dist_eq] at this; exact this.trans_le (min_le_left _ _)
  have htu : |t - u| < δ := by have := ht.2; rw [mem_ball, Real.dist_eq] at this; exact this.trans_le (min_le_left _ _)
  obtain ⟨-, h3⟩ := h1 s t hst.le hsu htu
  have h4 := h2 (x := t) (ht.2.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h4
  obtain ⟨h5, h6⟩ := abs_lt.1 h4
  have hvs := hv s hs.1
  have hvt := hv t ht.1
  have g := hgap t
  cases e
  · have he' : w u - v u = 0 := he
    simp only [Pi.sub_apply] at h5 h6
    have hO : Ioo (v t - 1) (v t) ⊆ turnIcc (v t) (-1) := fun x hx => by
      constructor <;> rw [ft] <;> push_cast <;> linarith [hx.1, hx.2]
    have hre : ∀ x ∈ Ioo (v t - 1) (v t), (st w s t (x : ℝ)).im = 0 := fun x hx =>
      h3 x (-1) (test_copy (w := w) hvt (hO hx)) (by rw [abs_of_pos] <;> push_cast <;> linarith [hx.1])
    have hix := index hd hc hb hw hst.le hvs hvt (-1) hO hre
    intro x hx
    have hx' : x ∈ Ioo (v t - 1) (v t) := by
      have h7 : Side.left.sign = (-1 : ℝ) := rfl
      rw [h7] at hx; constructor <;> linarith [hx.1, hx.2]
    refine ⟨hre x hx', ?_⟩
    have h8 := (hix x hx').2
    simp only [Int.cast_neg, Int.cast_one] at h8
    show 0 ≤ (-1 : ℝ) * _
    linarith
  · have he' : w u - v u = 2 * π := he
    simp only [Pi.sub_apply] at h5 h6
    have hO : Ioo (v t) (v t + 1) ⊆ turnIcc (v t) 0 := fun x hx => by
      constructor <;> rw [ft] <;> push_cast <;> linarith [hx.1, hx.2]
    have hre : ∀ x ∈ Ioo (v t) (v t + 1), (st w s t (x : ℝ)).im = 0 := fun x hx =>
      h3 x 0 (test_copy (w := w) hvt (hO hx)) (by rw [abs_of_neg] <;> push_cast <;> linarith [hx.2])
    have hix := index hd hc hb hw hst.le hvs hvt 0 hO hre
    intro x hx
    have hx' : x ∈ Ioo (v t) (v t + 1) := by
      have h7 : Side.right.sign = (1 : ℝ) := rfl
      rw [h7] at hx; constructor <;> linarith [hx.1, hx.2]
    refine ⟨hre x hx', ?_⟩
    have h8 := (hix x hx').1
    simp only [Int.cast_zero] at h8
    show 0 ≤ (1 : ℝ) * _
    linarith

end IGBlueprint.Lib.N45_1Fin
