import IGBlueprint.Lib.N38_6FinOccB
import IGBlueprint.Lib.N38_3FinWin
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 47.2: the inverse map near a free arc of the circle

If the inverse radial map sends an arc of the circle injectively into the circle, it extends by reflection to an injective
holomorphic map near every point of the arc (`disk_ext`), and the domain contains the disk side of a neighbourhood of the
image. Hence the image is not on the trace (`off_trace`): the tip would stay on the circle during an interval of times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin

variable {W : Angle} {t : ℝ≥0} {x ρ : ℝ}

theorem norm_exp_I (z : ℂ) : ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

theorem lift_ext (hW : Continuous W) (hg : diskGenerated W t)
    (hI : ∀ y ∈ Ioo (x - ρ) (x + ρ), radialInv W t (cis y) ∈ circle)
    (hinj : InjOn (radialInv W t ∘ cis) (Ioo (x - ρ) (x + ρ))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) ρ) ∧ InjOn G (ball (x : ℂ) ρ) ∧
      (∀ z ∈ ball (x : ℂ) ρ, 0 ≤ z.im → Complex.exp (Complex.I * G z) = radialInv W t (Complex.exp (Complex.I * z))) ∧
      (∀ z ∈ ball (x : ℂ) ρ, z.im < 0 → (G z).im < 0) ∧ (∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (G z).im = 0) := by
  obtain ⟨h1, h2, -, h4, h5, h6, -⟩ := radialCoverInv_spec hW hg
  set L := radialCoverInv W t
  have hre : ∀ z ∈ ball (x : ℂ) ρ, z.re ∈ Ioo (x - ρ) (x + ρ) := fun z hz => by
    have h := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.ofReal_re] at h
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    exact ⟨by linarith, by linarith⟩
  have hrl : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext (by simp) (by simpa using hz)
  have hval : ∀ z : ℂ, z.im = 0 → Complex.exp (Complex.I * L z) = radialInv W t (cis z.re) := fun z hz => by
    rw [h6 z hz.ge, N23_1Fin.cis_eq_exp]; conv_lhs => rw [hrl z hz]
  have hreal : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (L z).im = 0 := fun z hz hz0 => by
    have h := congrArg norm (hval z hz0)
    rw [norm_exp_I, mem_sphere_zero_iff_norm.1 (hI _ (hre z hz)), Real.exp_eq_one_iff] at h
    linarith
  obtain ⟨G, g1, g2, g3⟩ := QuantumZipper.CA.exists_reflection_extension (g := L) (x := x) (r := ρ)
    (h2.mono inter_subset_left) (h1.mono inter_subset_left) hreal
  have hup : ∀ z ∈ ball (x : ℂ) ρ, 0 ≤ z.im → G z = L z := fun z hz h => g2 ⟨h, hz⟩
  have hposG : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → 0 < (G z).im := fun z hz h => by
    rw [hup z hz h.le]; exact h4 h
  have hzero : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (G z).im = 0 := fun z hz h => by
    rw [hup z hz h.ge]; exact hreal z hz h
  have hneg : ∀ z ∈ ball (x : ℂ) ρ, z.im < 0 → (G z).im < 0 := fun z hz h => by
    have := hposG _ (QuantumZipper.CA.conj_mem_ball_ofReal hz) (by rw [Complex.conj_im]; linarith)
    rw [g3 z hz, Complex.conj_im] at this; linarith
  have hposI : ∀ z ∈ ball (x : ℂ) ρ, ∀ w ∈ ball (x : ℂ) ρ, 0 < z.im → G z = G w → z = w := fun z hz w hw h he => by
    have hw0 : 0 < w.im := by
      by_contra! h0
      have hz' := hposG z hz h
      rcases h0.lt_or_eq with h0 | h0
      · have := hneg w hw h0; rw [he] at hz'; linarith
      · have := hzero w hw h0; rw [he] at hz'; linarith
    rw [hup z hz h.le, hup w hw hw0.le] at he
    exact h5 h hw0 he
  refine ⟨G, g1, fun z hz w hw he => ?_, fun z hz h => by rw [hup z hz h, h6 z h], hneg, hzero⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h' := hposI _ (QuantumZipper.CA.conj_mem_ball_ofReal hz) _ (QuantumZipper.CA.conj_mem_ball_ofReal hw)
      (by rw [Complex.conj_im]; linarith) (by rw [g3 z hz, g3 w hw, he])
    exact (starRingEnd ℂ).injective h'
  · have hw0 : w.im = 0 := by
      have hz' := hzero z hz h
      rcases lt_trichotomy w.im 0 with h0 | h0 | h0
      · have := hneg w hw h0; rw [← he, hz'] at this; exact (lt_irrefl _ this).elim
      · exact h0
      · have := hposG w hw h0; rw [← he, hz'] at this; exact (lt_irrefl _ this).elim
    rw [hup z hz h.ge, hup w hw hw0.ge] at he
    have h' := hinj (hre z hz) (hre w hw) (by
      show radialInv W t (cis z.re) = radialInv W t (cis w.re)
      rw [← hval z h, ← hval w hw0, he])
    rw [hrl z h, hrl w hw0, h']
  · exact hposI z hz w hw h he

/-- **The inverse map extends across a free arc.** -/
theorem disk_ext (hW : Continuous W) (hg : diskGenerated W t) (hρ : 0 < ρ)
    (hI : ∀ y ∈ Ioo (x - ρ) (x + ρ), radialInv W t (cis y) ∈ circle)
    (hinj : InjOn (radialInv W t ∘ cis) (Ioo (x - ρ) (x + ρ))) :
    (∃ A ∈ 𝓝 (cis x), ∃ f : ℂ → ℂ, DifferentiableOn ℂ f A ∧ InjOn f A ∧ EqOn f (radialInv W t) (A ∩ closure D)) ∧
      ∃ N ∈ 𝓝 (radialInv W t (cis x)), N ∩ D ⊆ radialDomain W t := by
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := lift_ext hW hg hI hinj
  have hc0 : cis x ≠ 0 := Complex.exp_ne_zero _
  have hcn : ‖cis x‖ = 1 := mem_sphere_zero_iff_norm.1 (N28_1Fin.cis_mem_circle x)
  let l : ℂ → ℂ := fun z => x - Complex.I * Complex.log (z / cis x)
  have hl0 : l (cis x) = x := by simp [l, div_self hc0]
  have hle : ∀ z ≠ 0, Complex.exp (Complex.I * l z) = z := fun z hz => by
    have : Complex.I * l z = Complex.I * x + Complex.log (z / cis x) := by
      simp only [l]; ring_nf; simp [Complex.I_sq]
    rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz hc0), ← N23_1Fin.cis_eq_exp, mul_div_cancel₀ _ hc0]
  have hld : ∀ z, z / cis x ∈ Complex.slitPlane → DifferentiableAt ℂ l z := fun z hz =>
    (differentiableAt_const _).sub ((differentiableAt_const _).mul ((differentiableAt_id.div_const _).clog hz))
  have hx0 : cis x / cis x ∈ Complex.slitPlane := by rw [div_self hc0]; exact Complex.one_mem_slitPlane
  have hlc : ContinuousAt l (cis x) := (hld _ hx0).continuousAt
  have hbx : (x : ℂ) ∈ ball (x : ℂ) ρ := mem_ball_self hρ
  have hGc : ContinuousAt G x := (g1.differentiableAt (ball_mem_nhds _ hρ)).continuousAt
  let A : Set ℂ := {z | z / cis x ∈ Complex.slitPlane ∧ z ≠ 0 ∧ l z ∈ ball (x : ℂ) ρ ∧ G (l z) ∈ ball (G x) 1}
  have hA : A ∈ 𝓝 (cis x) := by
    have e1 : ∀ᶠ z in 𝓝 (cis x), z / cis x ∈ Complex.slitPlane :=
      (continuous_id.div_const (cis x)).continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hx0)
    have e2 : ∀ᶠ z in 𝓝 (cis x), z ≠ 0 := isOpen_ne.mem_nhds hc0
    have e3 : ∀ᶠ z in 𝓝 (cis x), l z ∈ ball (x : ℂ) ρ := hlc.eventually_mem (by rw [hl0]; exact ball_mem_nhds _ hρ)
    have e4 : ∀ᶠ z in 𝓝 (cis x), G (l z) ∈ ball (G x) 1 := by
      have : ContinuousAt (fun z => G (l z)) (cis x) := ContinuousAt.comp (by rw [hl0]; exact hGc) hlc
      exact this.eventually_mem (by rw [hl0]; exact ball_mem_nhds _ one_pos)
    filter_upwards [e1, e2, e3, e4] with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  let f : ℂ → ℂ := fun z => Complex.exp (Complex.I * G (l z))
  have hfd : ∀ z ∈ A, DifferentiableAt ℂ f z := fun z hz =>
    ((differentiableAt_const _).mul (DifferentiableAt.comp z (g1.differentiableAt (isOpen_ball.mem_nhds hz.2.2.1))
      (hld z hz.1))).cexp
  have hfi : InjOn f A := by
    intro z hz w hw he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h1 : G (l z) = G (l w) + 2 * π * n := by
      refine mul_left_cancel₀ Complex.I_ne_zero (hn.trans ?_); ring
    have h2 : ‖G (l z) - G (l w)‖ < 2 := by
      have := dist_triangle_right (G (l z)) (G (l w)) (G x)
      rw [← dist_eq_norm]
      linarith [mem_ball.1 hz.2.2.2, mem_ball.1 hw.2.2.2]
    rw [h1, add_sub_cancel_left, show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs] at h2
    have h3 : n = 0 := by
      obtain ⟨h4, h5⟩ := abs_lt.1 h2
      have h6 : (n : ℝ) < 1 := by by_contra! h; nlinarith [Real.pi_gt_three]
      have h7 : (-1 : ℝ) < n := by by_contra! h; nlinarith [Real.pi_gt_three]
      have h6' : n < 1 := by exact_mod_cast h6
      have h7' : -1 < n := by exact_mod_cast h7
      omega
    rw [h3] at h1
    have h4 := g2 hz.2.2.1 hw.2.2.1 (by simpa using h1)
    rw [← hle z hz.2.1, ← hle w hw.2.1, h4]
  have him : ∀ z ≠ 0, ‖z‖ = Real.exp (-(l z).im) := fun z hz => by rw [← norm_exp_I, hle z hz]
  have hfe : ∀ z ∈ A, 0 ≤ (l z).im → f z = radialInv W t z := fun z hz h => by
    show Complex.exp _ = _
    rw [g3 _ hz.2.2.1 h, hle z hz.2.1]
  have hfx : f (cis x) = radialInv W t (cis x) := hfe _ (mem_of_mem_nhds hA) (by rw [hl0]; simp)
  refine ⟨⟨A, hA, f, fun z hz => (hfd z hz).differentiableWithinAt, hfi, fun z hz => ?_⟩, f '' A, ?_, ?_⟩
  · refine hfe z hz.1 ?_
    have h1 := hz.2
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, him z hz.1.2.1, Real.exp_le_one_iff] at h1
    linarith
  · obtain ⟨B, hBA, hBo, hB⟩ := _root_.mem_nhds_iff.1 hA
    have han : AnalyticAt ℂ f (cis x) := DifferentiableOn.analyticAt
      (fun z hz => (hfd z (hBA hz)).differentiableWithinAt : DifferentiableOn ℂ f B) (hBo.mem_nhds hB)
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h1 : ∀ᶠ z in 𝓝 (cis x), z = cis x := by
        filter_upwards [h, hA] with z hz hzA using hfi hzA (mem_of_mem_nhds hA) hz
      have h2 : ({cis x} : Set ℂ) ∈ 𝓝 (cis x) := h1
      have h3 := mem_interior_iff_mem_nhds.2 h2
      rw [interior_singleton] at h3
      exact h3
    · rw [← hfx]
      exact h (image_mem_map hA)
  · rintro _ ⟨⟨z, hz, rfl⟩, hD⟩
    have h1 : 0 < (G (l z)).im := by
      have h2 := mem_ball_zero_iff.1 hD
      change ‖Complex.exp (Complex.I * G (l z))‖ < 1 at h2
      rw [norm_exp_I, Real.exp_lt_one_iff] at h2; linarith
    have h3 : 0 < (l z).im := by
      by_contra! h
      rcases h.lt_or_eq with h | h
      · linarith [g4 _ hz.2.2.1 h]
      · linarith [g5 _ hz.2.2.1 h]
    rw [hfe z hz h3.le]
    refine hg.2.2.1.mapsTo (mem_ball_zero_iff.2 ?_)
    rw [him z hz.2.1, Real.exp_lt_one_iff]; linarith

/-- **The image of a free arc is off the trace.** -/
theorem off_trace (hA : AllGen W) {p : ℂ} (h0 : p ≠ cis (W 0)) {N : Set ℂ} (hN : N ∈ 𝓝 p) (hND : N ∩ D ⊆ radialDomain W t) :
    p ∉ radialTip W '' Icc 0 t := by
  rintro ⟨s, hs, rfl⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact h0 (N38_3Fin.tip_zero hA)
  have hc : ContinuousAt (fun u : ℝ => radialTip W u.toNNReal) s := (hA.tip0.comp continuous_real_toNNReal).continuousAt
  have h1 : ∀ᶠ u in 𝓝 (s : ℝ), radialTip W u.toNNReal ∈ N := hc.eventually_mem (by simpa using hN)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  have h3 : Ioo ((s : ℝ) - min ε s) s ⊆ {t : ℝ | 0 ≤ t ∧ radialTip W t.toNNReal ∈ circle} := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1, min_le_right ε (s : ℝ)]
    have h4 := h2 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left ε (s : ℝ)])
    refine ⟨hu0, ?_⟩
    have hut : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hu.2.le).trans hs.2
    have hcl := closure_mono (fun _ h => RadSew.radialDomain_subset_D h) (N20_2.radialTip_mem_closure (hA.gen0 u.toNNReal))
    refine (N28_1Fin.closure_D_cases hcl).resolve_left fun h => ?_
    exact traceSet_disjoint (hA.gen0 t) (Or.inr ⟨_, ⟨bot_le, hut⟩, rfl⟩) (hND ⟨h4, h⟩)
  have h5 := measure_mono_null h3 (N38_6Fin.occStep W hA)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h5
  linarith [lt_min hε hspos]

end IGBlueprint.Lib.N47_2Fin
