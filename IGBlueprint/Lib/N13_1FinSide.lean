import IGBlueprint.Lib.N9_4FinRatio

/-!
# Node 13.1: the side derivative and the side ratio are continuous in the middle path

`nrm_of_middle`: every middle path has normalized shore charts. `sideD_lim`, `ratio_lim`: `sideD c x` and
`sideRatio c x y` are jointly continuous in the middle path `c` and in the points of the shore.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_2Fin (Nrm gS pk)
open QuantumZipper (Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {c : Curve} {s : Side}

/-- **Every middle path has normalized shore charts.** -/
theorem nrm_of_middle (hM : Middle c) (s : Side) : Nrm c s := by
  have h := middle_opp hM s
  have hsp : N9_8.ispec c s.sign (incident c s.sign) := N9_8.incident_spec
    (N6_6Pocket.exists_ispec hM.2.1 hM.1.1 hM.1.2.1 hM.1.2.2
      (ray_not_middle hM s ⟨s.sign, by show 0 < s.sign * s.sign; rw [sign_sq]; exact one_pos, rfl⟩))
  have hbank : bank (incident c s.sign).chart s = s.physicalRay := by
    have := h.base
    rwa [Pocket.base, h.side, opp_opp'] at this
  have hi : InjOn (incident c s.sign).chart (closure half) := h.emb.inj
  have hinv : ∀ x ∈ s.ray, gS c s x ∈ s.ray ∧ (pk c s).chart (realPt (gS c s x)) = realPt x := by
    intro x hx
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hbank.ge ⟨x, hx, rfl⟩
    have h1 : gS c s x = u := by
      show (value (InverseOn (incident c s.sign).chart (closure half) (realPt x))).re = u
      rw [← e, N6_4Fin.inverseOn_eq hi (realPt_mem u)]
      rfl
    rw [h1]
    exact ⟨hu, e⟩
  refine ⟨hsp, hinv, ?_, h.ends.1, h.emb.inf⟩
  have hder : ∀ x ∈ s.ray, ∃ d : ℝ, 0 < d ∧ HasDerivAt (gS c s) d x := fun x hx => by
    obtain ⟨h1, h2⟩ := hinv x hx
    have hside : (pk c s).side = s := by
      have := h.side
      rw [opp_opp'] at this
      exact this
    obtain ⟨d, hd, -, h3⟩ := N6_6.realDerivatives hsp.1 (u := gS c s x) (by
      rw [show (incident c s.sign).side = s from hside]; exact h1) h2
    exact ⟨d⁻¹, inv_pos.2 hd, h3⟩
  have hconv : Convex ℝ s.ray := by
    have : s.ray = (fun x : ℝ => s.sign * x) ⁻¹' Ioi 0 := rfl
    rw [this]
    exact (convex_Ioi 0).is_linear_preimage (IsLinearMap.isLinearMap_smul s.sign)
  have hmono : StrictMonoOn (gS c s) s.ray := by
    refine strictMonoOn_of_deriv_pos hconv
      (fun x hx => (hder x hx).choose_spec.2.continuousAt.continuousWithinAt) fun x hx => ?_
    obtain ⟨d, hd, h1⟩ := hder x (interior_subset hx)
    rwa [h1.deriv]
  intro x hx y hy hxy
  have hx' := (hinv x hx).1
  have hy' := (hinv y hy).1
  rw [N7_2Fin.abs_ray hx, N7_2Fin.abs_ray hy] at hxy
  rw [N7_2Fin.abs_ray hx', N7_2Fin.abs_ray hy']
  cases s <;> simp only [Side.sign] at hxy ⊢
  · have := hmono hy hx (by linarith)
    linarith
  · have := hmono hx hy (by linarith)
    linarith

section Lim

variable {c : ℕ → Curve} {c' : Curve} (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n))
  (hM' : Middle c') {x : ℕ → ℝ} {x' : ℝ} (hx : ∀ n, x n ∈ s.ray) (hx' : x' ∈ s.ray)
  (hl : Tendsto x atTop (𝓝 x'))
include hc hM hM' hx hx' hl

/-- The readings converge. -/
theorem gS_lim : Tendsto (fun n => gS (c n) s (x n)) atTop (𝓝 (gS c' s x')) := by
  refine N8_1Fin.tendsto_realPt ((pocket_lim hc hM hM' s).inv (middle_opp hM' s).emb.inj
    (fun n => realPt_mem _) (realPt_mem _) ?_)
  have h1 : (incident c' s.sign).chart (realPt (gS c' s x')) = realPt x' :=
    ((nrm_of_middle hM' s).inv x' hx').2
  rw [h1]
  refine ((N8_1Fin.continuous_realPt.tendsto x').comp hl).congr fun n => ?_
  exact ((nrm_of_middle (hM n) s).inv (x n) (hx n)).2.symm

/-- The derivatives of the readings converge. -/
theorem der_lim : Tendsto (fun n => deriv (gS (c n) s) (x n)) atTop (𝓝 (deriv (gS c' s) x')) := by
  have hN := fun n => nrm_of_middle (hM n) s
  have hN' := nrm_of_middle hM' s
  set u : ℕ → ℝ := fun n => gS (c n) s (x n) with hu
  set u' : ℝ := gS c' s x' with hu'
  have hul : Tendsto u atTop (𝓝 u') := gS_lim hc hM hM' hx hx' hl
  have hur : u' ∈ s.ray := (hN'.inv x' hx').1
  set δ : ℝ := |u'| with hδ
  have hδ0 : 0 < δ := abs_pos.2 (N7_2Fin.ray_ne hur)
  have hnear : ∀ y : ℝ, |y - u'| < δ → y ∈ s.ray := fun y hy => by
    have h1 : δ = s.sign * u' := N7_2Fin.abs_ray hur
    show 0 < s.sign * y
    have h2 : |s.sign * y - s.sign * u'| < s.sign * u' := by
      rw [← mul_sub, abs_mul, N6_5Fin.abs_sign, one_mul, ← h1]; exact hy
    linarith [(abs_lt.1 h2).1]
  set B : Set ℂ := ball (u' : ℂ) δ with hB
  have hBr : ∀ z ∈ B, z.im = 0 → z = ((z.re : ℝ) : ℂ) ∧ z.re ∈ s.ray := fun z hz h0 => by
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨e, hnear _ ?_⟩
    rw [hB, mem_ball, e, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
    exact hz
  -- the reflected charts
  have hrefl : ∀ {d : Curve}, Middle d → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G B ∧
      EqOn G (localCoord (incident d s.sign).chart) (Hbar ∩ B) ∧ ∀ z ∈ B, G (conj z) = conj (G z) := by
    intro d hd
    have hE := (middle_opp hd s).emb
    have hNd := nrm_of_middle hd s
    refine QuantumZipper.CA.exists_reflection_extension (hE.diff.mono inter_subset_left) ?_ ?_
    · intro z hz
      have h1 : pt z ∈ closure half := pt_cl hz.1
      have h2 : (incident d s.sign).chart (pt z) ≠ pole := fun e =>
        OnePoint.coe_ne_infty z (hE.inj h1 pole_cl (e.trans hE.inf.symm))
      refine (N4_5.continuousAt_value h2).tendsto.comp ?_
      refine (hE.cont _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using pt_cl hw.1
    · intro z hz h0
      obtain ⟨e, hr⟩ := hBr z hz h0
      have h1 : (incident d s.sign).chart (realPt z.re) ∈ s.physicalRay := by
        have h := (middle_opp hd s).base
        rw [Pocket.base, (middle_opp hd s).side, opp_opp'] at h
        rw [← h]
        exact ⟨_, ⟨z.re, hr, rfl⟩, rfl⟩
      obtain ⟨y, -, hy⟩ := h1
      rw [e]
      show (value ((incident d s.sign).chart (realPt z.re))).im = 0
      rw [← hy]
      simp [realPt, value, pt]
  choose G hGd hGe hGc using fun n => hrefl (hM n)
  obtain ⟨G', hGd', hGe', hGc'⟩ := hrefl hM'
  have hCC := pocket_lim hc hM hM' s
  have hE' := (middle_opp hM' s).emb
  -- convergence on the closed upper half of the ball
  have hup : ∀ z ∈ Hbar ∩ B, Tendsto (fun y : ℕ × ℂ => G y.1 y.2) (atTop ×ˢ 𝓝[Hbar ∩ B] z) (𝓝 (G' z)) := by
    intro z hz
    have h1 : pt z ∈ closure half := pt_cl hz.1
    have h2 : (incident c' s.sign).chart (pt z) ≠ pole := fun e =>
      OnePoint.coe_ne_infty z (hE'.inj h1 pole_cl (e.trans hE'.inf.symm))
    have h3 : Tendsto (fun y : ℕ × ℂ => (y.1, pt y.2)) (atTop ×ˢ 𝓝[Hbar ∩ B] z)
        (atTop ×ˢ 𝓝[closure half] (pt z)) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds).comp tendsto_snd
      · exact tendsto_snd.eventually (p := fun w => pt w ∈ closure half)
          (by filter_upwards [self_mem_nhdsWithin] with w hw using pt_cl hw.1)
    have h4 := (N4_5.continuousAt_value h2).tendsto.comp ((hCC _ h1).comp h3)
    rw [hGe' hz]
    refine h4.congr' ?_
    filter_upwards [tendsto_snd.eventually (p := fun w => w ∈ Hbar ∩ B) self_mem_nhdsWithin] with y hy
    exact (hGe y.1 hy).symm
  have hcj : ∀ z ∈ B, conj z ∈ B := fun z hz => QuantumZipper.CA.conj_mem_ball_ofReal hz
  have hloc : TendstoLocallyUniformlyOn G G' atTop B := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hzB : B ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hsuf : Tendsto (fun y : ℕ × ℂ => G y.1 y.2) (atTop ×ˢ 𝓝 z) (𝓝 (G' z)) := by
      have hT : (univ : Set ℂ) = {w | 0 ≤ w.im} ∪ {w | w.im ≤ 0} := by
        ext w; simp [le_total]
      have hsplit : 𝓝 z = 𝓝[{w : ℂ | 0 ≤ w.im}] z ⊔ 𝓝[{w : ℂ | w.im ≤ 0}] z := by
        rw [← nhdsWithin_union, ← hT, nhdsWithin_univ]
      rw [hsplit, prod_sup, tendsto_sup]
      constructor
      · by_cases h0 : 0 ≤ z.im
        · refine (hup z ⟨h0, hz⟩).mono_left (prod_mono_right _ ?_)
          exact le_of_eq (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hzB)).symm
        · have h1 : 𝓝[{w : ℂ | 0 ≤ w.im}] z = ⊥ := by
            rw [← notMem_closure_iff_nhdsWithin_eq_bot,
              (isClosed_le continuous_const Complex.continuous_im).closure_eq]
            exact h0
          rw [h1, prod_bot]; exact tendsto_bot
      · by_cases h0 : z.im ≤ 0
        · have hz' : conj z ∈ Hbar ∩ B := ⟨by simpa [Hbar] using h0, hcj z hz⟩
          have h1 : Tendsto (fun y : ℕ × ℂ => (y.1, conj y.2)) (atTop ×ˢ 𝓝[{w : ℂ | w.im ≤ 0}] z)
              (atTop ×ˢ 𝓝[Hbar ∩ B] (conj z)) := by
            refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
            · exact ((Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds).comp tendsto_snd
            · refine tendsto_snd.eventually (p := fun w => conj w ∈ Hbar ∩ B) ?_
              filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hzB] with w hw hwB
              exact ⟨by simpa [Hbar] using hw, hcj w hwB⟩
          have h2 := (Complex.continuous_conj.tendsto _).comp ((hup _ hz').comp h1)
          have e : conj (G' (conj z)) = G' z := by rw [hGc' z hz, Complex.conj_conj]
          rw [e] at h2
          refine h2.congr' ?_
          filter_upwards [tendsto_snd.eventually (p := fun w => w ∈ B)
            (mem_nhdsWithin_of_mem_nhds hzB)] with y hy
          show conj (G y.1 (conj y.2)) = _
          rw [hGc y.1 y.2 hy, Complex.conj_conj]
        · have h1 : 𝓝[{w : ℂ | w.im ≤ 0}] z = ⊥ := by
            rw [← notMem_closure_iff_nhdsWithin_eq_bot,
              (isClosed_le Complex.continuous_im continuous_const).closure_eq]
            exact h0
          rw [h1, prod_bot]; exact tendsto_bot
    rw [nhdsWithin_eq_nhds.2 hzB]
    refine tendsto_uniformity_iff_dist_tendsto_zero.2 ?_
    have hcont : Tendsto (fun y : ℕ × ℂ => G' y.2) (atTop ×ˢ 𝓝 z) (𝓝 (G' z)) :=
      ((hGd'.continuousOn.continuousAt hzB).tendsto).comp tendsto_snd
    simpa using hcont.dist hsuf
  have hder := hloc.deriv (.of_forall hGd) isOpen_ball
  -- the derivative of a reading
  have hread : ∀ {d : Curve} (hd : Middle d) {Γ : ℂ → ℂ} (_ : DifferentiableOn ℂ Γ B)
      (_ : EqOn Γ (localCoord (incident d s.sign).chart) (Hbar ∩ B)) {v : ℝ} (_ : v ∈ s.ray)
      (_ : (gS d s v : ℂ) ∈ B), 0 < (deriv Γ (gS d s v)).re ∧ deriv (gS d s) v = ((deriv Γ (gS d s v)).re)⁻¹ := by
    intro d hd Γ hΓd hΓe v hv hvB
    have hNd := nrm_of_middle hd s
    obtain ⟨h1, h2⟩ := hNd.inv v hv
    obtain ⟨e, he, h3, h4⟩ := N6_6.realDerivatives hNd.of (u := gS d s v)
      (by rw [hNd.side]; exact h1) h2
    have h5 : HasDerivAt (fun y : ℝ => (Γ y).re) (deriv Γ (gS d s v)).re (gS d s v) :=
      ((hΓd.differentiableAt (isOpen_ball.mem_nhds hvB)).hasDerivAt).real_of_complex
    have h6 : (fun y : ℝ => (Γ y).re) =ᶠ[𝓝 (gS d s v)] (pk d s).atReal := by
      have h7 : ∀ᶠ y : ℝ in 𝓝 (gS d s v), (y : ℂ) ∈ B :=
        Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hvB)
      filter_upwards [h7] with y hy
      rw [hΓe ⟨by simp [Hbar], hy⟩]
      rfl
    have h8 := (h5.congr_of_eventuallyEq h6.symm).unique h3
    rw [h8]
    exact ⟨he, h4.deriv⟩
  have huB : ((u' : ℝ) : ℂ) ∈ B := mem_ball_self hδ0
  obtain ⟨p1, p2⟩ := hread hM' hGd' hGe' hx' huB
  rw [p2]
  have huc : Tendsto (fun n => ((u n : ℝ) : ℂ)) atTop (𝓝 (u' : ℂ)) :=
    (Complex.continuous_ofReal.tendsto u').comp hul
  have huev : ∀ᶠ n in atTop, ((u n : ℝ) : ℂ) ∈ B := huc.eventually (isOpen_ball.mem_nhds huB)
  have h1 : Tendsto (fun n => deriv (G n) (u n)) atTop (𝓝 (deriv G' u')) := by
    refine hder.tendsto_comp ?_ huB (tendsto_nhdsWithin_iff.2 ⟨huc, huev⟩)
    exact ((hGd'.deriv isOpen_ball).continuousOn _ huB)
  have h2 := ((Complex.continuous_re.tendsto _).comp h1).inv₀ p1.ne'
  refine h2.congr' ?_
  filter_upwards [huev] with n hn
  exact (hread (hM n) (hGd n) (hGe n) (hx n) hn).2.symm

/-- **The side derivative is continuous.** -/
theorem sideD_lim : Tendsto (fun n => sideD (c n) (x n)) atTop (𝓝 (sideD c' x')) := by
  have h1 := gS_lim hc hM hM' hx hx' hl
  have h2 := der_lim hc hM hM' hx hx' hl
  have hN' := nrm_of_middle hM' s
  rw [hN'.dEq hx']
  refine ((hl.abs.mul h2).div h1.abs (abs_ne_zero.2 (N7_2Fin.ray_ne (hN'.inv x' hx').1))).congr fun n => ?_
  exact ((nrm_of_middle (hM n) s).dEq (hx n)).symm

/-- **The side ratio is continuous.** -/
theorem ratio_lim {y : ℕ → ℝ} {y' : ℝ} (hy : ∀ n, y n ∈ s.ray) (hy' : y' ∈ s.ray)
    (hm : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => sideRatio (c n) (x n) (y n)) atTop (𝓝 (sideRatio c' x' y')) := by
  have h1 := gS_lim hc hM hM' hx hx' hl
  have h2 := gS_lim hc hM hM' hy hy' hm
  have hN' := nrm_of_middle hM' s
  rw [hN'.rEq hx' hy']
  refine (h1.abs.div h2.abs (abs_ne_zero.2 (N7_2Fin.ray_ne (hN'.inv y' hy').1))).congr fun n => ?_
  exact ((nrm_of_middle (hM n) s).rEq (hx n) (hy n)).symm

end Lim

end IGBlueprint.Lib.N13_1Fin
