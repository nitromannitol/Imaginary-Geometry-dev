import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N5_3FinOrder
import IGBlueprint.Lib.N6_4FinSpec
import IGBlueprint.Lib.N27_1FinFlat
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N3_2FullBranch

/-!
# Node 60.1: a boundary chart runs along the walk

`runs_along`: let `M` be conformal from the half-disc at the real point `x` into a pocket `p` of the simple chord `c`, continuous up to the
real segment, with boundary values in the half-plane off the pocket. Then near `x` the segment runs along `c`, forward from
`x + s ε` to `x - s ε` (`s` the side of the pocket). In the chart of the pocket `M` has real boundary values; by reflection it is
increasing there, and the chart of the pocket runs along the bank away from its entry (`N5_3Fin.arc_real_lt`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good arc_real_lt chart_inj)

/-- A monotone clock carries one curve along a part of another. -/
theorem subarc_of_clock {c : Curve} {F : ℝ → Sph} {τ : ℝ → ℝ} (h01 : ∀ t ∈ unitInterval, τ t ∈ unitInterval)
    (hc : ContinuousOn τ unitInterval) (hm : MonotoneOn τ unitInterval) (hF : ∀ t ∈ unitInterval, F t = c.run (τ t)) :
    (Curve.ofFun F).subarc c := by
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨τ 0, h01 _ m0, τ 1, ⟨hm m0 m1 zero_le_one, (h01 _ m1).2⟩, ?_⟩
  rcases (hm m0 m1 zero_le_one).eq_or_lt with h | h
  · refine N1_2.ofFun_congr fun u hu => ?_
    show c.run _ = _
    rw [hF u hu, ← h, le_antisymm (h ▸ hm hu m1 hu.2) (hm m0 hu hu.1)]
    simp
  have hd := sub_pos.2 h
  set G : ℝ → Sph := fun s => c.run (τ 0 + (τ 1 - τ 0) * s) with hG
  have hGc : ContinuousOn G unitInterval :=
    ((N17_2Window.continuous_run c).comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have h1 := N5_2.ofFun_comp hGc (φ := fun t => (τ t - τ 0) / (τ 1 - τ 0))
    (fun u hu => ⟨div_nonneg (sub_nonneg.2 (hm m0 hu hu.1)) hd.le,
      (div_le_one hd).2 (sub_le_sub_right (hm hu m1 hu.2) _)⟩)
    ((hc.sub continuousOn_const).div_const _)
    (fun u hu v hv huv => div_le_div_of_nonneg_right (sub_le_sub_right (hm hu hv huv) _) hd.le)
    (by simp) (div_self hd.ne')
  show Curve.ofFun G = Curve.ofFun F
  rw [← h1]
  refine N1_2.ofFun_congr fun u hu => ?_
  show c.run _ = _
  rw [hF u hu]
  congr 1
  field_simp
  ring

/-- The image of a part is a part of the image. -/
theorem subarc_map {a c : Curve} {f : SphereMap} (h : a.subarc c) (hf : ContinuousOn f c.trace) : (a.map f).subarc (c.map f) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  have hq1 : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  have hrc := (N17_2Window.continuous_run c).continuousOn (s := unitInterval)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := f ∘ c.run) (hf.comp hrc fun u hu => mem_image_of_mem _ hu)
  have ha : ∀ s ∈ unitInterval, p + (q - p) * s ∈ unitInterval := fun s hs =>
    ⟨add_nonneg hp.1 (mul_nonneg (sub_nonneg.2 hq.1) hs.1), by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 hq.1), hq.2]⟩
  have hac : Continuous fun s : ℝ => p + (q - p) * s := by fun_prop
  have e : (c.part p q).map f = Curve.ofFun fun s => f (c.run (p + (q - p) * s)) :=
    N62_7Fin.map_ofFun ((N17_2Window.continuous_run c).comp hac).continuousOn
      (hf.comp ((N17_2Window.continuous_run c).comp hac).continuousOn fun s hs => mem_image_of_mem _ (ha s hs))
  rw [e]
  refine subarc_of_clock (τ := fun s => φ (p + (q - p) * s)) (fun t ht => hφ.maps (ha t ht)) (hφ.cont.comp hac.continuousOn ha)
    (fun u hu v hv huv => hφ.mono (ha u hu) (ha v hv) ?_) fun t ht => (hφ.run _ (ha t ht)).symm
  linarith [mul_le_mul_of_nonneg_left huv (sub_nonneg.2 hq.1)]

/-- The time on a simple curve of a continuous family of its points is continuous. -/
theorem time_cont {c : Curve} (hs : c.Simple) {S : Set ℝ} {f : ℝ → Sph} (hf : ContinuousOn f S) {τ : ℝ → ℝ}
    (hτ : ∀ t ∈ S, τ t ∈ unitInterval ∧ c.run (τ t) = f t) : ContinuousOn τ S := by
  have hi : InjOn c.run unitInterval := hs
  have hemb : IsClosedEmbedding (fun u : unitInterval => c.run u) :=
    (((N17_2Window.continuous_run c).comp continuous_subtype_val)).isClosedEmbedding fun u v h => Subtype.ext (hi u.2 v.2 h)
  rw [continuousOn_iff_continuous_restrict] at hf ⊢
  have h1 : Continuous fun t : S => (⟨τ t, (hτ t t.2).1⟩ : unitInterval) := by
    rw [hemb.isInducing.continuous_iff]
    refine hf.congr fun t => ?_
    exact (hτ t t.2).2.symm
  exact continuous_subtype_val.comp h1

theorem real_mem_half (y : ℝ) : (y : ℂ) ∈ closure H := N27_1Fin.real_closure_H y

/-- **A boundary chart runs along the walk.** -/
theorem runs_along {c : Curve} (hc : Good c) {p : Pocket} (hp : p.ofChord c) {M : SphereMap} {x δ : ℝ} (hδ : 0 < δ)
    (hM : ContinuousOn (fun z : ℂ => M (pt z)) (closure H ∩ ball (x : ℂ) δ)) (hi : InjOn (fun z : ℂ => M (pt z)) (H ∩ ball (x : ℂ) δ))
    (hd : DifferentiableOn ℂ (localCoord M) (H ∩ ball (x : ℂ) δ)) (hin : ∀ z ∈ H ∩ ball (x : ℂ) δ, M (pt z) ∈ onSphere p.dom)
    (hbd : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → M (realPt y) ∈ half ∧ M (realPt y) ∉ onSphere p.dom) :
    InjOn M (pt '' (closure H ∩ ball (x : ℂ) δ)) ∧
      ∀ ε ∈ Ioo 0 δ, ((linePiece (x + p.side.sign * ε) (x - p.side.sign * ε)).map M).subarc c := by
  set B := ball (x : ℂ) δ with hB
  have hst : StripChart p.chart (onSphere p.dom) (c.run p.first) (c.run p.last) := hp.2.2.2.2.1
  have hφc : ContinuousOn p.chart (closure half) := hst.1.1.2
  have hφi : InjOn p.chart (closure half) := hst.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set J := InverseOn p.chart (closure half) with hJ
  have hJc : ContinuousOn J (p.chart '' closure half) := N14_1.continuousOn_inverseOn hK hφc hφi
  have himg := N6_6Branch.closed_image hp
  -- the closed values
  have hcl : ∀ z ∈ closure H ∩ B, M (pt z) ∈ p.chart '' closure half := by
    intro z hz
    rw [himg]
    have h1 : z ∈ closure (H ∩ B) := by
      rw [inter_comm]; exact isOpen_ball.inter_closure ⟨hz.2, hz.1⟩
    have h2 : ContinuousWithinAt (fun z : ℂ => M (pt z)) (H ∩ B) z :=
      (hM z hz).mono (inter_subset_inter_left _ subset_closure)
    exact h2.mem_closure h1 hin
  have hJs : ∀ z ∈ closure H ∩ B, J (M (pt z)) ∈ closure half ∧ p.chart (J (M (pt z))) = M (pt z) := fun z hz =>
    N14_1.inverseOn_spec (hcl z hz)
  have hhalf : ∀ z ∈ H ∩ B, J (M (pt z)) ∈ half := by
    intro z hz
    have h1 := hin z hz
    rw [← N9_8.image_half hp] at h1
    obtain ⟨q, hq, e⟩ := h1
    rw [← e, hJ, N6_4Fin.inverseOn_eq hφi (subset_closure hq)]
    exact hq
  -- the boundary values
  have hray : ∀ y : ℝ, (y : ℂ) ∈ B → ∃ r ∈ p.side.opp.ray, J (M (realPt y)) = realPt r ∧
      ∃ t ∈ Ioo p.first p.last, c.run t = M (realPt y) := by
    intro y hy
    have hy' : (y : ℂ) ∈ closure H ∩ B := ⟨real_mem_half y, hy⟩
    obtain ⟨h1, h2⟩ := hbd y hy
    have h3 : M (realPt y) ∈ closure (onSphere p.dom) := himg ▸ hcl _ hy'
    rcases N6_6Region.closed_cases hp h3 with h | h | ⟨t, ht, h⟩
    · exact absurd h h2
    · obtain ⟨t, -, e⟩ := hp.2.2.2.2.2.1 h
      rw [← e] at h1
      exact absurd h1 (N4_5B.realPt_mem_frontier t).2
    · have hnr : ∀ t' : ℝ, M (realPt y) ≠ realPt t' := fun t' e => (N4_5B.realPt_mem_frontier t').2 (e ▸ h1)
      have h01 : t ∈ Ioo p.first p.last := by
        have hends : ∀ q ∈ ({pt 0, pole} : Set Sph), p.chart q ∉ half := by
          intro q hq hqh
          have hbc : p.chart q ∈ closure p.base := by
            have hqc : q ∈ closure p.side.physicalRay := by rcases hq with rfl | rfl; exacts [N5_2Fin.pt_zero_closure _, N5_2Fin.pole_closure _]
            have hsub : p.side.physicalRay ⊆ closure half := by
              rintro _ ⟨u, -, rfl⟩; exact N9_8.realPt_mem_closure_half u
            exact (hφc q (by rcases hq with rfl | rfl; exacts [N5_3Fin.zero_half, N17_2Chart.pole_mem])).mono hsub |>.mem_closure_image hqc
          have h4 : p.chart q ∈ frontier half := by
            refine isClosed_frontier.closure_subset_iff.2 ?_ hbc
            exact hp.2.2.2.2.2.1.trans (by rintro _ ⟨u, -, rfl⟩; exact N17_2Far.pt_real_mem u)
          rw [N1_2.isRegion_half.1.frontier_eq] at h4
          exact h4.2 hqh
        refine ⟨lt_of_le_of_ne ht.1 fun e => hends (pt 0) (Or.inl rfl) ?_, lt_of_le_of_ne ht.2 fun e => hends pole (Or.inr rfl) ?_⟩
        · rw [hst.1.2.1, e, h]; exact h1
        · rw [hst.1.2.2, ← e, h]; exact h1
      obtain ⟨r, hr, e, -, -⟩ := N5_3Fin.arc_real hc hp h01
      refine ⟨r, hr, ?_, t, h01, h⟩
      rw [← h, ← e, hJ, N6_4Fin.inverseOn_eq hφi (N9_8.realPt_mem_closure_half r)]
  -- the map in the chart of the pocket
  set f : ℂ → ℂ := fun z => value (J (M (pt z))) with hf
  have hfH : ∀ z ∈ H ∩ B, f z ∈ H ∧ pt (f z) = J (M (pt z)) := fun z hz => by
    obtain ⟨v, hv, e⟩ := hhalf z hz
    have e1 : f z = v := by rw [hf]; show value (J (M (pt z))) = v; rw [← e]; rfl
    exact ⟨e1 ▸ hv, by rw [e1]; exact e⟩
  have hfR : ∀ y : ℝ, (y : ℂ) ∈ B → ∃ r ∈ p.side.opp.ray, f y = (r : ℂ) ∧ J (M (realPt y)) = realPt r := fun y hy => by
    obtain ⟨r, hr, e, -⟩ := hray y hy
    exact ⟨r, hr, by show value (J (M (realPt y))) = _; rw [e]; rfl, e⟩
  have hJM : ContinuousOn (fun z : ℂ => J (M (pt z))) (closure H ∩ B) := hJc.comp hM hcl
  have hfc : ContinuousOn f (closure H ∩ B) := by
    intro z hz
    have h1 := hJM z hz
    have hv : ∀ v : ℂ, ContinuousAt value (pt v) := fun v => by
      refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
      exact continuousAt_id
    have h2 : ∃ v : ℂ, J (M (pt z)) = pt v := by
      by_cases hz0 : z ∈ H
      · exact ⟨_, (hfH z ⟨hz0, hz.2⟩).2.symm⟩
      · have h3 : z = ((z.re : ℝ) : ℂ) := by
          have h4 : 0 ≤ z.im := by
            have h5 := hz.1
            rwa [show closure H = QuantumZipper.Hbar from InteractingSLE.closure_H] at h5
          have h5 : z.im = 0 := le_antisymm (not_lt.1 hz0) h4
          exact Complex.ext rfl (by simp [h5])
        obtain ⟨r, -, -, e⟩ := hfR z.re (h3 ▸ hz.2)
        exact ⟨r, by rw [h3]; exact e⟩
    obtain ⟨v, e⟩ := h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => J (M (pt z))) (by rw [e]; exact hv v) h1
  have hfd : DifferentiableOn ℂ f (H ∩ B) := by
    have hcf := N17_2Chart.conformal (N6_4Fin.pole_dom hp) hst
    have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hcf
    have hmap : ∀ z ∈ H ∩ B, pt (localCoord M z) = M (pt z) ∧ localCoord M z ∈ pt ⁻¹' onSphere p.dom := fun z hz => by
      have h1 := hin z hz
      obtain ⟨v, hv, e⟩ := h1
      have e1 : localCoord M z = v := by show value (M (pt z)) = v; rw [← e]; rfl
      exact ⟨by rw [e1]; exact e, by rw [e1]; exact ⟨v, hv, rfl⟩⟩
    refine (hinv.1.comp hd fun z hz => (hmap z hz).2).congr fun z hz => ?_
    have hz' : localCoord M z ∈ localCoord p.chart '' H := hcf.2.surjOn (hmap z hz).2
    have h1 := Function.invFunOn_mem hz'
    have h2 := Function.invFunOn_eq hz'
    have h3 := N17_2Chart.chart_pt (N6_4Fin.pole_dom hp) hst (z := Function.invFunOn (localCoord p.chart) H (localCoord M z)) h1
    rw [h2, (hmap z hz).1] at h3
    show value (J (M (pt z))) = _
    rw [← h3, hJ, N6_4Fin.inverseOn_eq hφi (subset_closure ⟨_, h1, rfl⟩)]
    rfl
  have hfi : InjOn f (H ∩ B) := fun z hz w hw e => by
    have h1 : J (M (pt z)) = J (M (pt w)) := by rw [← (hfH z hz).2, ← (hfH w hw).2, e]
    refine hi hz hw ?_
    show M (pt z) = M (pt w)
    rw [← (hJs z ⟨subset_closure hz.1, hz.2⟩).2, ← (hJs w ⟨subset_closure hw.1, hw.2⟩).2, h1]
  obtain ⟨G, hG, hGe⟩ := N27_1Fin.exists_flat_ext (φ := f) hδ hfd hfi (fun z hz => (hfH z hz).1) fun t ht => by
    rw [inter_comm]
    obtain ⟨r, -, e, -⟩ := hfR t ht
    have h1 := (Complex.continuous_im.tendsto _).comp ((hfc t ⟨real_mem_half t, ht⟩).mono_left
      (nhdsWithin_mono _ (inter_subset_inter_left _ subset_closure)))
    rwa [e, Complex.ofReal_im] at h1
  have hGe' : EqOn G f (closure H ∩ B) := by
    intro z hz
    have h1 : Tendsto G (𝓝[H ∩ B] z) (𝓝 (G z)) :=
      (hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz.2)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : (𝓝[H ∩ B] z).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [inter_comm]; exact isOpen_ball.inter_closure ⟨hz.2, hz.1⟩
    refine tendsto_nhds_unique h1 (((hfc z hz).mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ subset_closure))).congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun z hz => (hGe hz).symm
  have hder : ∀ y : ℝ, (y : ℂ) ∈ B → HasDerivAt (fun y : ℝ => (G y).re) (deriv G y).re y := fun y hy =>
    ((hG.diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt).real_of_complex
  have hball : ∀ y : ℝ, (y : ℂ) ∈ B ↔ y ∈ Ioo (x - δ) (x + δ) := fun y => by
    rw [hB, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmono : StrictMonoOn (fun y : ℝ => (G y).re) (Ioo (x - δ) (x + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun y hy => (hder y ((hball y).2 hy)).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hder y ((hball y).2 hy)).deriv]
    exact (hG.pos y ((hball y).2 hy)).2
  constructor
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    have h1 : G z = G w := by rw [hGe' hz, hGe' hw]; show value (J (M (pt z))) = value (J (M (pt w))); rw [e]
    rw [hG.inj hz.2 hw.2 h1]
  intro ε hε
  set s := p.side.sign with hs
  have hss : s = 1 ∨ s = -1 := by rw [hs]; cases p.side <;> simp [Side.sign]
  set a : ℝ → ℝ := fun t => x + s * ε + t * ((x - s * ε) - (x + s * ε)) with ha
  have hat : ∀ t ∈ unitInterval, (a t : ℂ) ∈ B := fun t ht => by
    rw [hball]
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨h3, h4⟩ := hε
    rcases hss with h | h <;> rw [ha] <;> simp only [h] <;> constructor <;> nlinarith
  have hac : Continuous a := by rw [ha]; fun_prop
  choose! rr hrr1 hrr2 tt htt1 htt2 using hray
  have hrG : ∀ y : ℝ, (y : ℂ) ∈ B → (G y).re = rr y := fun y hy => by
    rw [hGe' ⟨real_mem_half y, hy⟩]
    show (value (J (M (realPt y)))).re = _
    rw [hrr2 y hy]; rfl
  have hFc : ContinuousOn (fun t => M (realPt (a t))) unitInterval :=
    hM.comp (Complex.continuous_ofReal.comp hac).continuousOn fun t ht => ⟨real_mem_half _, hat t ht⟩
  have hline : (linePiece (x + s * ε) (x - s * ε)).map M = Curve.ofFun fun t => M (realPt (a t)) :=
    N62_7Fin.map_ofFun (F := fun t => realPt (a t))
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp hac)).continuousOn hFc
  rw [hline]
  have hT : ∀ t ∈ unitInterval, tt (a t) ∈ unitInterval := fun t ht =>
    ⟨hp.1.trans (htt1 _ (hat t ht)).1.le, (htt1 _ (hat t ht)).2.le.trans hp.2.2.1⟩
  refine subarc_of_clock (τ := fun t => tt (a t)) hT (time_cont hc.1 hFc fun t ht => ⟨hT t ht, htt2 _ (hat t ht)⟩) ?_
    fun t ht => (htt2 _ (hat t ht)).symm
  refine StrictMonoOn.monotoneOn ?_
  intro t ht t' ht' htt'
  have h1 := hat t ht
  have h2 := hat t' ht'
  have hchart : ∀ y : ℝ, (y : ℂ) ∈ B → p.chart (realPt (rr y)) = c.run (tt y) := fun y hy => by
    rw [← hrr2 y hy, htt2 y hy]; exact (hJs y ⟨real_mem_half y, hy⟩).2
  have hlt : |rr (a t)| < |rr (a t')| := by
    have m1 := hrr1 _ h1
    have m2 := hrr1 _ h2
    have hop : p.side.opp.sign = -s := by rw [hs, N6_6.opp_sign]
    have m1' : 0 < p.side.opp.sign * rr (a t) := m1
    have m2' : 0 < p.side.opp.sign * rr (a t') := m2
    rw [hop] at m1' m2'
    rcases hss with h | h
    · have h3 : a t' < a t := by rw [ha]; simp only [h]; nlinarith [hε.1]
      have h4 := hmono ((hball _).1 h2) ((hball _).1 h1) h3
      simp only [hrG _ h1, hrG _ h2] at h4
      rw [h] at m1' m2'
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · have h3 : a t < a t' := by rw [ha]; simp only [h]; nlinarith [hε.1]
      have h4 := hmono ((hball _).1 h1) ((hball _).1 h2) h3
      simp only [hrG _ h1, hrG _ h2] at h4
      rw [h] at m1' m2'
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact h4
  show tt (a t) < tt (a t')
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h | h
  · exact absurd (arc_real_lt hc hp (htt1 _ h2) (htt1 _ h1) h (hrr1 _ h2) (hrr1 _ h1) (hchart _ h2) (hchart _ h1)) (not_lt.2 hlt.le)
  · have h3 : p.chart (realPt (rr (a t))) = p.chart (realPt (rr (a t'))) := by rw [hchart _ h1, hchart _ h2, h]
    have h4 := N4_5D.realPt_inj (hφi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h3)
    rw [h4] at hlt
    exact lt_irrefl _ hlt

end IGBlueprint.Lib.N60_1Fin
