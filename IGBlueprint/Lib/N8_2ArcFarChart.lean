import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N42_1RawRecords
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-! Node 8.2, card 34: the chart of the pocket of a far curve is close to the identity near the
launch point, and it reads the two real rays monotonically. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H Hbar)
open QuantumZipper.CA.Koebe (koebeGrowthConst koebeGrowthConst_pos norm_sub_le_growth
  koebeCovConst koebeCovConst_mul_le_infDist)

/-! ## A distortion bound on a large disc -/

/-- A univalent function on a disc of radius `R` is linear up to a term of order `‖w‖² / R`. -/
theorem koebe_near {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball 0 R))
    (hinj : InjOn f (ball 0 R)) (h0 : f 0 = 0) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    ‖f w - deriv f 0 * w‖ ≤ (2 * koebeGrowthConst + 2) * ‖deriv f 0‖ * ‖w‖ ^ 2 / R := by
  have hK := koebeGrowthConst_pos
  set a := deriv f 0 with ha
  set ρ : ℝ := 3 / 4 * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 R := ball_subset_ball (by rw [hρ]; linarith)
  have hmaps : MapsTo f (ball 0 ρ) (closedBall (f 0) (koebeGrowthConst * R * ‖a‖)) := by
    intro z hz
    have h := norm_sub_le_growth hd hinj hR (w := z) (by rw [← hρ]; exact (mem_ball.1 hz).le)
    rw [mem_closedBall, dist_eq_norm]
    exact h
  set ψ := dslope f 0 with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 ρ) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hρ0))).2 (hd.mono hsub)
  have hψ0 : ψ 0 = a := by rw [hψ, dslope_same]
  set M : ℝ := koebeGrowthConst * R * ‖a‖ / ρ with hM
  have hψb : ∀ z ∈ ball (0 : ℂ) ρ, ‖ψ z‖ ≤ M := fun z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball (hd.mono hsub) hmaps hz
  have hmaps2 : MapsTo ψ (ball 0 ρ) (closedBall (ψ 0) (M + ‖a‖)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, hψ0]
    exact (norm_sub_le _ _).trans (by linarith [hψb z hz])
  have hwρ : w ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρ]; linarith
  have h2 := Complex.norm_dslope_le_div_of_mapsTo_ball hψd hmaps2 hwρ
  have hψw : ψ w - a = w * dslope ψ 0 w := by
    have := sub_smul_dslope ψ 0 w
    rw [sub_zero, smul_eq_mul, hψ0] at this
    exact this.symm
  have hfw : f w - a * w = w * (ψ w - a) := by
    have := sub_smul_dslope f 0 w
    rw [sub_zero, smul_eq_mul, h0, sub_zero, ← hψ] at this
    rw [← this]; ring
  rw [hfw, hψw, norm_mul, norm_mul]
  have hMa : (M + ‖a‖) / ρ ≤ (2 * koebeGrowthConst + 2) * ‖a‖ / R := by
    have e : (M + ‖a‖) / ρ = (16 / 9 * koebeGrowthConst + 4 / 3) * ‖a‖ / R := by
      rw [hM, hρ]; field_simp; ring
    rw [e]
    gcongr ?_ * _ / _
    linarith
  calc ‖w‖ * (‖w‖ * ‖dslope ψ 0 w‖) ≤ ‖w‖ * (‖w‖ * ((2 * koebeGrowthConst + 2) * ‖a‖ / R)) := by
        gcongr; exact h2.trans hMa
    _ = (2 * koebeGrowthConst + 2) * ‖a‖ * ‖w‖ ^ 2 / R := by ring

/-! ## Elementary facts -/

theorem arcsin_le_pi_div_two_mul {t : ℝ} (ht : 0 ≤ t) : Real.arcsin t ≤ Real.pi / 2 * t := by
  have hpi := Real.pi_pos
  rcases le_or_gt t 1 with h1 | h1
  · have hθ0 : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 ht
    have h := Real.mul_le_sin hθ0 (Real.arcsin_le_pi_div_two t)
    rw [Real.sin_arcsin (by linarith) h1] at h
    have e : Real.arcsin t = Real.pi / 2 * (2 / Real.pi * Real.arcsin t) := by field_simp
    rw [e]; gcongr
  · exact (Real.arcsin_le_pi_div_two t).trans (by nlinarith)

theorem sdist_pt_le (z w : ℂ) :
    sdist (pt z) (pt w) ≤ 4 * (‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))) := by
  have e : sdist (pt z) (pt w) = 2 * Real.arcsin
      (‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))) := rfl
  have ht : 0 ≤ ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := by positivity
  have h := arcsin_le_pi_div_two_mul ht
  have hpi := Real.pi_le_four
  rw [e]
  nlinarith

/-- A continuous injective function on a ray whose value at the origin is smallest increases. -/
theorem strictMonoOn_Ici_of_injOn {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) (hi : InjOn h (Ici 0))
    (h0 : ∀ x, 0 ≤ x → h 0 ≤ h x) : StrictMonoOn h (Ici 0) := by
  intro a ha b hb hab
  have hsub : Icc (0 : ℝ) b ⊆ Ici 0 := fun x hx => hx.1
  have := ContinuousOn.strictMonoOn_of_injOn_Icc (le_trans ha hab.le) (h0 b hb) (hc.mono hsub)
    (hi.mono hsub)
  exact this ⟨ha, hab.le⟩ ⟨le_trans ha hab.le, le_rfl⟩ hab

theorem continuousAt_value (z : ℂ) : ContinuousAt value (pt z) :=
  OnePoint.continuousAt_coe.2 continuousAt_id

/-- The chordal factor between a point and an image which is close to it near the origin and far
out together with it. -/
theorem chord_le {R B : ℝ} (hR0 : 0 < R) (hB4 : 4 ≤ B) (hRB : 48 * B ≤ R) (z w : ℂ)
    (hsmall' : ‖z‖ ≤ R / (4 * B) → ‖w - z‖ ≤ B * ‖z‖ * (1 + ‖z‖) / R)
    (hlarge' : R / (4 * B) < ‖z‖ → R / (2 * (4 * B)) < ‖w‖) :
    ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) ≤ 12 * B / R := by
  set sz := Real.sqrt (1 + ‖z‖ ^ 2) with hsz
  set sw := Real.sqrt (1 + ‖w‖ ^ 2) with hsw
  have hsqrt : ∀ t : ℝ, 0 ≤ t → (1 + t) / 2 ≤ Real.sqrt (1 + t ^ 2) ∧ t ≤ Real.sqrt (1 + t ^ 2) := by
    intro t ht
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      nlinarith only [sq_nonneg (t - 1)]
    · exact Real.le_sqrt_of_sq_le (by linarith)
  have h1' := hsqrt ‖z‖ (norm_nonneg _)
  have h2' := hsqrt ‖w‖ (norm_nonneg _)
  rw [← hsz] at h1'
  rw [← hsw] at h2'
  have hsz0 : 0 < sz := lt_of_lt_of_le (by positivity) h1'.1
  have hsw0 : 0 < sw := lt_of_lt_of_le (by positivity) h2'.1
  have hB0 : 0 < 4 * B := by linarith
  rcases le_or_gt ‖z‖ (R / (4 * B)) with hsmall | hlarge
  · have h := hsmall' hsmall
    have hBR : B / R ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hR0 (by norm_num)]; linarith
    have hBz : B * ‖z‖ / R ≤ 1 / 4 := by
      rw [div_le_iff₀ hR0]
      have h1 := (le_div_iff₀ hB0).1 hsmall
      linarith
    have hhalf : B * ‖z‖ * (1 + ‖z‖) / R ≤ ‖z‖ / 2 := by
      have e : B * ‖z‖ * (1 + ‖z‖) / R = ‖z‖ * (B / R + B * ‖z‖ / R) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (show B / R + B * ‖z‖ / R ≤ 1 / 2 by linarith)
        (norm_nonneg z)
      linarith
    have hwz : ‖z‖ / 2 ≤ ‖w‖ := by
      have h1 := norm_le_norm_add_norm_sub' z w
      rw [norm_sub_rev] at h1
      linarith
    have h2 : (1 + ‖z‖) / 4 ≤ sw := by
      refine le_trans ?_ h2'.1
      linarith
    have h3 : (1 + ‖z‖) ^ 2 / 8 ≤ sz * sw := by
      have := mul_le_mul h1'.1 h2 (by positivity) hsz0.le
      calc (1 + ‖z‖) ^ 2 / 8 = (1 + ‖z‖) / 2 * ((1 + ‖z‖) / 4) := by ring
        _ ≤ sz * sw := this
    rw [div_le_iff₀ (mul_pos hsz0 hsw0), norm_sub_rev]
    refine h.trans ?_
    have h4 : B * ‖z‖ * (1 + ‖z‖) / R ≤ 12 * B / R * ((1 + ‖z‖) ^ 2 / 8) := by
      rw [show 12 * B / R * ((1 + ‖z‖) ^ 2 / 8) = B * (3 / 2 * (1 + ‖z‖) ^ 2) / R by ring,
        mul_assoc]
      gcongr B * ?_ / R
      have e : 3 / 2 * (1 + ‖z‖) ^ 2 = ‖z‖ * (1 + ‖z‖) + (1 + ‖z‖) * (3 + ‖z‖) / 2 := by ring
      rw [e]
      have : 0 ≤ (1 + ‖z‖) * (3 + ‖z‖) / 2 := by positivity
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) hR0.le))
  · have hwl := hlarge' hlarge
    have h1 : ‖z‖ ≤ sz := h1'.2
    have h2 : ‖w‖ ≤ sw := h2'.2
    have h3 : ‖z - w‖ / (sz * sw) ≤ 1 / sw + 1 / sz := by
      rw [div_add_div _ _ hsw0.ne' hsz0.ne', mul_comm sw sz]
      gcongr
      calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 * sz + sw * 1 := by linarith
    have h4 : 1 / sw ≤ 2 * (4 * B) / R := by
      rw [div_le_div_iff₀ hsw0 hR0, one_mul]
      have h6 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (4 * B))).1 hwl
      have h7 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 2 * (4 * B))
      linarith
    have h5 : 1 / sz ≤ 4 * B / R := by
      rw [div_le_div_iff₀ hsz0 hR0, one_mul]
      have h6 := (div_lt_iff₀ hB0).1 hlarge
      have h7 := mul_le_mul_of_nonneg_right h1 hB0.le
      linarith
    refine h3.trans ((add_le_add h4 h5).trans (le_of_eq ?_))
    ring

/-! ## The chart of the pocket of a far curve -/

set_option maxHeartbeats 1600000 in
/-- The chart of the pocket of a far curve is close to the identity (card 34). -/
theorem far_chart : ∃ C : ℝ, 1 ≤ C ∧ ∀ (R ξ : ℝ) (q : Curve), C ≤ R → FarCurve R ξ q →
    MapsTo (incident q 1).chart (closure half) (closure half) ∧
    (∀ z ∈ closure half, sdist ((incident q 1).chart z) z ≤ C / R) ∧
    (∀ x : ℝ, (incident q 1).chart (realPt x) ≠ pole) ∧
    (∃ h : ℝ → ℝ, StrictMonoOn h (Ici 0) ∧ ContinuousOn h (Ici 0) ∧
      (∀ x, 0 ≤ x → (incident q 1).chart (realPt x) = realPt (h x)) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ R / C → |h x - x| ≤ C * x * (1 + x) / R) ∧
    ∃ (φ : ℝ → ℝ) (r₁ : ℝ), R / C ≤ r₁ ∧ StrictMonoOn φ (Icc 0 r₁) ∧ ContinuousOn φ (Icc 0 r₁) ∧
      φ 0 = 0 ∧ φ r₁ = -ξ ∧
      (∀ x ∈ Icc 0 r₁, (incident q 1).chart (realPt (-x)) = realPt (-(φ x))) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ R / C → |φ x - x| ≤ C * x * (1 + x) / R) ∧
      ∀ᵐ x ∂volume.restrict (Ioi r₁), ¬ ∀ᶠ y in 𝓝 x,
        (incident q 1).chart (realPt (-y)) ∈ range realPt := by
  classical
  have hK := koebeGrowthConst_pos
  set M : ℝ := 2 * koebeGrowthConst + 2 with hMdef
  have hM2 : 2 ≤ M := by rw [hMdef]; linarith
  set A : ℝ := 2 * M with hAdef
  set B : ℝ := 18818 * M with hBdef
  set C₁ : ℝ := 4 * B with hC1def
  set C : ℝ := 48 * B + 1000 with hCdef
  have hA4 : 4 ≤ A := by rw [hAdef]; linarith
  have hBA : A ≤ B := by rw [hAdef, hBdef]; linarith
  have hB4 : 4 ≤ B := hA4.trans hBA
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  refine ⟨C, hC1, fun R ξ q hCR hq => ?_⟩
  have hR1000 : 1000 ≤ R := le_trans (by rw [hCdef]; linarith) hCR
  have hR0 : 0 < R := by linarith
  have hRB : 48 * B ≤ R := le_trans (by rw [hCdef]; linarith) hCR
  have hR2M : 4 * M ≤ R := le_trans (by rw [hBdef] at hRB; linarith) le_rfl
  obtain ⟨hξR, p, hqp, hps, hpf, hpsimple, hpH, hpfar, hpray, hplast⟩ := hq
  have hξ0 : ξ < 0 := by linarith
  have hξne : (0 : ℝ) ≠ ξ := hξ0.ne'
  set a := linePiece 0 ξ with hadef
  have has : a.Simple := N7_4.linePiece_simple hξne
  have haf : a.finish = p.start := by rw [hadef, N7_4.linePiece_finish, hps]
  have htr_a : a.trace = realPt '' uIcc 0 ξ := by rw [hadef]; exact N42_1RawRecords.line_trace ξ
  have hcross : ∀ z ∈ a.trace ∩ p.trace, z = a.finish := by
    rintro z ⟨hza, hzp⟩
    rw [htr_a] at hza
    obtain ⟨x, hx, rfl⟩ := hza
    rw [uIcc_of_ge hξ0.le] at hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [hadef, N7_4.linePiece_finish, h]
    · exact (Set.disjoint_left.1 hpray hzp ⟨x, h, rfl⟩).elim
  have hqs : q.Simple := by rw [hqp]; exact N42_1JoinGeometry.simple_join has hpsimple haf hcross
  have hq0 : q.start = pt 0 := by
    rw [hqp, N31_6.start_join haf, hadef, N7_4.linePiece_start]
    simp [realPt]
  have hq1 : q.finish = pole := by rw [hqp, N31_6.finish_join haf, hpf]
  have htr : q.trace = a.trace ∪ p.trace := by rw [hqp]; exact N42_1JoinGeometry.trace_join haf
  have hacl : a.trace ⊆ closure half := by
    rw [hadef]; exact N7_4.linePiece_trace_sub_closure_half 0 ξ
  have hqcl : q.trace ⊆ closure half := by rw [htr]; exact union_subset hacl hpH
  have hchord : halfChord q := ⟨hq0, hq1, hqcl⟩
  have hdisj : Disjoint q.trace Side.right.physicalRay := by
    rw [htr, disjoint_union_left]
    constructor
    · rw [htr_a, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      rw [uIcc_of_ge hξ0.le] at hx
      have hyx : y = x := by
        have := congrArg value hxy
        exact Complex.ofReal_injective this
      have : 0 < y := by simpa [Side.ray, Side.sign] using hy
      linarith [hx.2]
    · refine hpray.mono_right ?_
      rintro _ ⟨y, hy, rfl⟩
      have : 0 < y := by simpa [Side.ray, Side.sign] using hy
      exact ⟨y, by simp only [mem_Ioi]; linarith, rfl⟩
  obtain ⟨hisp, hof, hside, hbase, hfirst, hlast, -, -⟩ :=
    N7_3ActiveStep.full_ray_pocket_ext (c := q) (s := .right) hqs hchord hdisj
  have hsign : Side.right.sign = 1 := rfl
  rw [hsign] at hisp hof hside hbase hfirst hlast
  set Q := incident q 1 with hQ
  set G := Q.chart with hG
  have hchart : StripChart G (onSphere Q.dom) (q.run Q.first) (q.run Q.last) := hof.2.2.2.2.1
  have hpoleU : pole ∉ onSphere Q.dom := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hconf := N17_2Chart.conformal hpoleU hchart
  have hcont : ContinuousOn G (closure half) := hchart.1.1.2
  have hinj : InjOn G (closure half) := hchart.2
  have hG0 : G (pt 0) = pt 0 := by
    have h := hchart.1.2.1
    rw [hfirst] at h
    exact h.trans hq0
  have hGpole : G pole = pole := by
    have h := hchart.1.2.2
    rw [hlast] at h
    exact h.trans hq1
  have hG1 : G (realPt 1) = realPt 1 := by
    have h := hisp.2.2.1
    rwa [hside, hsign] at h
  have hmemK : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := by
    intro z hz
    have hcl : z ∈ closure QuantumZipper.H := by
      rw [show QuantumZipper.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]
      exact hz
    exact map_mem_closure OnePoint.continuous_coe hcl fun w hw => N4_5.pt_mem_half hw
  have hpoleK : pole ∈ closure half := by
    have h : pole ∈ q.trace := by rw [← hq1]; exact ⟨1, by simp, rfl⟩
    exact hqcl h
  have hKim : ∀ s ∈ closure half, s ≠ pole → ∃ z : ℂ, 0 ≤ z.im ∧ s = pt z := by
    intro s hs hsp
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hsp
    refine ⟨z, ?_, rfl⟩
    have hcl : IsClosed (insert pole (pt '' {w : ℂ | 0 ≤ w.im}) : Set Sph) := by
      have hc : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
      refine isOpen_compl_iff.1 ?_
      have e : (insert pole (pt '' {w : ℂ | 0 ≤ w.im}) : Set Sph)ᶜ = pt '' {w : ℂ | 0 ≤ w.im}ᶜ := by
        ext y
        rcases y with _ | y
        · constructor
          · intro h; exact (h (Or.inl rfl)).elim
          · rintro ⟨w, -, hw⟩; exact (OnePoint.coe_ne_infty w hw).elim
        · constructor
          · intro h
            exact ⟨y, fun hy => h (Or.inr ⟨y, hy, rfl⟩), rfl⟩
          · rintro ⟨w, hw, hwy⟩ (h | ⟨v, hv, hvy⟩)
            · exact OnePoint.coe_ne_infty y h
            · have h1 : w = y := OnePoint.coe_injective hwy
              have h2 : v = y := OnePoint.coe_injective hvy
              exact hw (show 0 ≤ w.im by rw [h1, ← h2]; exact hv)
      rw [e]
      exact OnePoint.isOpenMap_coe _ hc.isOpen_compl
    have hsub : half ⊆ insert pole (pt '' {w : ℂ | 0 ≤ w.im}) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact Or.inr ⟨w, (show 0 < w.im from hw).le, rfl⟩
    rcases closure_minimal hsub hcl hs with h | ⟨w, hw, hwz⟩
    · exact (hsp h).elim
    · rw [show z = w from (OnePoint.coe_injective hwz).symm]; exact hw
  have hGne : ∀ s ∈ closure half, s ≠ pole → G s ≠ pole := by
    intro s hs hsp h
    exact hsp (hinj hs hpoleK (h.trans hGpole.symm))
  have hGcl : MapsTo G (closure half) (closure half) := fun s hs =>
    N7_4.pocket_image_sub_closure hof ⟨s, hs, rfl⟩
  set g : ℂ → ℂ := localCoord G with hgdef
  have hGg : ∀ z : ℂ, 0 ≤ z.im → G (pt z) = pt (g z) := by
    intro z hz
    have hne := hGne _ (hmemK z hz) (OnePoint.coe_ne_infty z)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
    show G (pt z) = pt (value (G (pt z)))
    rw [← hw]; rfl
  have hgim : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (g z).im := by
    intro z hz
    obtain ⟨w, hw, h⟩ := hKim _ (hGcl (hmemK z hz))
      (hGne _ (hmemK z hz) (OnePoint.coe_ne_infty z))
    rw [hGg z hz] at h
    rw [show g z = w from OnePoint.coe_injective h]; exact hw
  have hginj : InjOn g Hbar := by
    intro z hz w hw h
    have h' : G (pt z) = G (pt w) := by rw [hGg z hz, hGg w hw, h]
    exact OnePoint.coe_injective (hinj (hmemK z hz) (hmemK w hw) h')
  have hg0 : g 0 = 0 := by
    show value (G (pt 0)) = 0
    rw [hG0]; rfl
  have hg1 : g 1 = 1 := by
    have h : G (pt 1) = pt 1 := by
      have := hG1
      simpa [realPt] using this
    show value (G (pt 1)) = 1
    rw [h]; rfl
  have hHb : ∀ z : ℂ, z ∈ QuantumZipper.H → z ∈ Hbar := fun z hz => (show 0 < z.im from hz).le
  -- the pocket domain contains the half disc of radius `R`
  have hfar : ∀ z : ℂ, z ∈ QuantumZipper.H → pt z ∈ q.trace → R ≤ ‖z‖ := by
    intro z hz h
    rw [htr] at h
    rcases h with h | h
    · rw [htr_a] at h
      obtain ⟨x, -, hx⟩ := h
      have : (x : ℂ) = z := OnePoint.coe_injective hx
      have hz' : 0 < z.im := hz
      rw [← this] at hz'
      simp at hz'
    · exact hpfar z h
  have hDsub : ∀ z : ℂ, z ∈ QuantumZipper.H → ‖z‖ < R → pt z ∈ onSphere Q.dom := by
    have hcomp : IsComp (IGBlueprint.H \ q.finiteTrace) (points Q.dom) := hof.2.2.2.1
    obtain ⟨z₀, -, hD⟩ := hcomp
    set S : Set ℂ := ball 0 R ∩ QuantumZipper.H with hS
    have hSA : S ⊆ IGBlueprint.H \ q.finiteTrace := by
      rintro z ⟨hzR, hzH⟩
      exact ⟨hzH, fun h => (not_lt.2 (hfar z hzH h)) (mem_ball_zero_iff.1 hzR)⟩
    have hSc : IsPreconnected S :=
      ((convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
    -- a point of the domain near `1`
    have hgc : ContinuousWithinAt g Hbar 1 := by
      have h1 : (1 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (1 : ℂ).im; simp
      have hGc : ContinuousWithinAt (fun z : ℂ => G (pt z)) Hbar 1 :=
        (hcont _ (hmemK 1 h1)).comp OnePoint.continuous_coe.continuousWithinAt
          (fun z hz => hmemK z hz)
      have hv : ContinuousAt value (G (pt 1)) := by
        rw [hGg 1 h1]; exact continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => G (pt z)) hv hGc
    have hgc' : ContinuousWithinAt g QuantumZipper.H 1 := hgc.mono hHb
    have hne : (𝓝[QuantumZipper.H] (1 : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [show QuantumZipper.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]
      simp
    have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (1 : ℂ), g z ∈ ball (0 : ℂ) R := by
      refine hgc'.eventually (isOpen_ball.mem_nhds ?_)
      rw [hg1, mem_ball_zero_iff, norm_one]; linarith
    obtain ⟨z, hzR, hzH⟩ := (hev.and self_mem_nhdsWithin).exists
    have hzD : g z ∈ points Q.dom := by
      obtain ⟨v, hv, he⟩ := (show pt (g z) ∈ onSphere Q.dom from hconf.2.mapsTo hzH)
      exact (OnePoint.coe_injective he) ▸ hv
    have hzD' : g z ∈ QuantumZipper.H := by
      rw [hD] at hzD
      exact ((connectedComponentIn_subset _ _) hzD).1
    have hzS : g z ∈ S := ⟨hzR, hzD'⟩
    have hsubD : S ⊆ points Q.dom := by
      rw [hD] at hzD ⊢
      rw [connectedComponentIn_eq hzD]
      exact hSc.subset_connectedComponentIn hzS hSA
    intro w hwH hwR
    exact ⟨w, hsubD ⟨mem_ball_zero_iff.2 hwR, hwH⟩, rfl⟩
  -- the inverse of the chart near the origin
  have hclosed : IsClosed (G '' closure half) :=
    (isClosed_closure.isCompact.image_of_continuousOn hcont).isClosed
  have hsurj : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < R → ∃ z : ℂ, 0 ≤ z.im ∧ g z = w := by
    intro w hw hwR
    have hw1 : w ∈ closure (ball (0 : ℂ) R ∩ QuantumZipper.H) := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hwR : w ∈ ball (0 : ℂ) R)))
      set v : ℂ := w + (ε / 2 : ℝ) * Complex.I with hv
      have hvw : v ∈ ball w ε := by
        rw [mem_ball, dist_eq_norm, hv]
        simp [abs_of_pos hε]; linarith
      have hvH : v ∈ QuantumZipper.H := by
        show 0 < v.im
        rw [hv]; simp; linarith
      exact ⟨v, (hεU hvw).1, (hεU hvw).2, hvH⟩
    have hw2 : pt w ∈ closure (G '' closure half) := by
      refine map_mem_closure OnePoint.continuous_coe hw1 fun v hv => ?_
      have hvD := hDsub v hv.2 (mem_ball_zero_iff.1 hv.1)
      have hbij := hchart.1.1.1.2.2.1
      obtain ⟨s, hs, hsv⟩ := hbij.surjOn hvD
      exact ⟨s, subset_closure hs, hsv⟩
    rw [hclosed.closure_eq] at hw2
    obtain ⟨s, hs, hsw⟩ := hw2
    have hsp : s ≠ pole := by
      rintro rfl
      exact OnePoint.coe_ne_infty w (hGpole.symm.trans hsw).symm
    obtain ⟨z, hz, rfl⟩ := hKim s hs hsp
    exact ⟨z, hz, OnePoint.coe_injective ((hGg z hz).symm.trans hsw)⟩
  set J : ℂ → ℂ := Function.invFunOn g Hbar with hJdef
  set S : Set ℂ := Hbar ∩ ball 0 R with hSdef
  have hJ : ∀ w ∈ S, J w ∈ Hbar ∧ g (J w) = w := by
    intro w hw
    have h : ∃ z ∈ Hbar, g z = w := hsurj w hw.1 (mem_ball_zero_iff.1 hw.2)
    exact Function.invFunOn_pos h
  have hJg : ∀ z : ℂ, 0 ≤ z.im → J (g z) = z := fun z hz => hginj.leftInvOn_invFunOn hz
  have hJc : ContinuousOn J S := by
    have : CompactSpace (closure half : Set Sph) :=
      isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    let F : closure half → Sph := fun s => G s.1
    have hF : Topology.IsClosedEmbedding F :=
      (continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
        (fun s t h => Subtype.ext (hinj s.2 t.2 h))
    have hmem : ∀ w : S, pt (J w) ∈ closure half := fun w => hmemK _ (hJ w w.2).1
    let T : S → closure half := fun w => ⟨pt (J w), hmem w⟩
    have hT : Continuous T := by
      refine hF.isEmbedding.continuous_iff.2 ?_
      have e : F ∘ T = fun w : S => pt (w : ℂ) := by
        funext w
        show G (pt (J w)) = pt (w : ℂ)
        rw [hGg _ (hJ w w.2).1, (hJ w w.2).2]
      rw [e]
      exact OnePoint.continuous_coe.comp continuous_subtype_val
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun w => ?_)
    exact ContinuousAt.comp (g := value) (f := fun w : S => (T w).1) (continuousAt_value _)
      (continuous_subtype_val.comp hT).continuousAt
  have hSH : QuantumZipper.H ∩ ball (0 : ℂ) R ⊆ S := fun z hz => ⟨hHb z hz.1, hz.2⟩
  have hDH : ∀ w ∈ QuantumZipper.H ∩ ball (0 : ℂ) R, w ∈ {v : ℂ | pt v ∈ onSphere Q.dom} :=
    fun w hw => hDsub w hw.1 (mem_ball_zero_iff.1 hw.2)
  have hinv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hconf
  have hJinv : ∀ w ∈ QuantumZipper.H ∩ ball (0 : ℂ) R, J w = Function.invFunOn g QuantumZipper.H w := by
    intro w hw
    have h1 : Function.invFunOn g QuantumZipper.H w ∈ QuantumZipper.H ∧
        g (Function.invFunOn g QuantumZipper.H w) = w :=
      Function.invFunOn_pos (hconf.2.surjOn (hDH w hw))
    have h2 := hJg _ (hHb _ h1.1)
    rwa [h1.2] at h2
  have hJH : MapsTo J (QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) R) QuantumZipper.H := by
    intro w hw
    rw [Complex.ofReal_zero] at hw
    rw [hJinv w hw]
    exact hinv.2.mapsTo (hDH w hw)
  have hJd : DifferentiableOn ℂ J (QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) R) := by
    rw [Complex.ofReal_zero]
    exact (hinv.1.mono hDH).congr hJinv
  have hJreal : ∀ w ∈ ball ((0 : ℝ) : ℂ) R, w.im = 0 → (J w).im = 0 ∨ w.im < 0 := by
    intro w hw hw0
    left
    rw [Complex.ofReal_zero] at hw
    have hwS : w ∈ S := ⟨show (0 : ℝ) ≤ w.im by rw [hw0], hw⟩
    obtain ⟨h1, h2⟩ := hJ w hwS
    refine le_antisymm (not_lt.1 fun h => ?_) h1
    have h3 := hconf.2.mapsTo (show J w ∈ QuantumZipper.H from h)
    have h4 : g (J w) ∈ points Q.dom := by
      obtain ⟨v, hv, he⟩ := (show pt (g (J w)) ∈ onSphere Q.dom from h3)
      exact (OnePoint.coe_injective he) ▸ hv
    rw [h2] at h4
    have h5 : w ∈ IGBlueprint.H := by
      obtain ⟨z₀, -, hD⟩ := (hof.2.2.2.1 : IsComp (IGBlueprint.H \ q.finiteTrace) (points Q.dom))
      rw [hD] at h4
      exact ((connectedComponentIn_subset _ _) h4).1
    have h6 : 0 < w.im := h5
    rw [hw0] at h6
    exact lt_irrefl 0 h6
  have hJreal' : ∀ w ∈ ball ((0 : ℝ) : ℂ) R, w.im = 0 → (J w).im = 0 := fun w hw hw0 =>
    (hJreal w hw hw0).resolve_right (by rw [hw0]; exact lt_irrefl 0)
  obtain ⟨F, hFd, hFJ, hFconj⟩ := QuantumZipper.CA.exists_reflection_extension (g := J) (x := 0)
    (r := R) hJd (by rw [Complex.ofReal_zero]; exact hJc) hJreal'
  have hJinjS : InjOn J S := fun v hv w hw h => by
    rw [← (hJ v hv).2, ← (hJ w hw).2, h]
  have hSc0 : Hbar ∩ ball ((0 : ℝ) : ℂ) R = S := by rw [Complex.ofReal_zero]
  have hFinj : InjOn F (ball 0 R) := by
    have h := N9_2Koebe.injOn_reflect (f := J) (G := F) (a := 0) (r := R) hFJ hFconj hJreal' hJH
      (hJinjS.mono (by rw [Complex.ofReal_zero]; exact hSH))
      (hJinjS.mono (by
        rintro w ⟨hw, hw0⟩
        rw [Complex.ofReal_zero] at hw
        exact ⟨show (0 : ℝ) ≤ w.im by rw [hw0], hw⟩))
    rwa [Complex.ofReal_zero] at h
  have hFd0 : DifferentiableOn ℂ F (ball 0 R) := by rwa [Complex.ofReal_zero] at hFd
  have hFS : EqOn F J S := by rwa [hSc0] at hFJ
  have h0S : (0 : ℂ) ∈ S := ⟨show (0 : ℝ) ≤ (0 : ℂ).im by simp, mem_ball_self hR0⟩
  have h1S : (1 : ℂ) ∈ S :=
    ⟨show (0 : ℝ) ≤ (1 : ℂ).im by simp, by rw [mem_ball_zero_iff, norm_one]; linarith⟩
  have hF0 : F 0 = 0 := by
    rw [hFS h0S]
    have h := hJg 0 (by simp)
    rwa [hg0] at h
  have hF1 : F 1 = 1 := by
    rw [hFS h1S]
    have h := hJg 1 (by simp)
    rwa [hg1] at h
  have hM0 : 0 < M := by linarith
  set d := deriv F 0 with hd
  have hlin : ∀ w : ℂ, ‖w‖ ≤ R / 2 → ‖F w - d * w‖ ≤ M * ‖d‖ * ‖w‖ ^ 2 / R := fun w hw =>
    koebe_near hR0 hFd0 hFinj hF0 hw
  have h1d : ‖1 - d‖ ≤ M * ‖d‖ / R := by
    have h := hlin 1 (by rw [norm_one]; linarith)
    rwa [hF1, mul_one, norm_one, one_pow, mul_one] at h
  have hMR : M * ‖d‖ / R ≤ ‖d‖ / 4 := by
    rw [div_le_div_iff₀ hR0 (by norm_num)]
    nlinarith [norm_nonneg d]
  have hd2 : ‖d‖ ≤ 2 := by
    have h := norm_le_norm_add_norm_sub' d 1
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hdh : 1 / 2 ≤ ‖d‖ := by
    have h := norm_le_norm_add_norm_sub' (1 : ℂ) d
    rw [norm_one] at h
    have h2 : M * ‖d‖ / R ≤ 1 / 2 := hMR.trans (by linarith)
    have h3 : M * ‖d‖ / R ≤ ‖d‖ := hMR.trans (by linarith [norm_nonneg d])
    linarith
  have hnear : ∀ w : ℂ, ‖w‖ ≤ R / 2 → ‖F w - w‖ ≤ A * ‖w‖ * (1 + ‖w‖) / R := by
    intro w hw
    have e : F w - w = (F w - d * w) + (d - 1) * w := by ring
    have h2 : ‖d - 1‖ ≤ 2 * M / R := by
      rw [norm_sub_rev]
      refine h1d.trans ?_
      gcongr ?_ / _
      nlinarith
    have h3 : M * ‖d‖ * ‖w‖ ^ 2 / R ≤ 2 * M * ‖w‖ ^ 2 / R := by
      gcongr ?_ * _ / _
      nlinarith
    calc ‖F w - w‖ ≤ ‖F w - d * w‖ + ‖d - 1‖ * ‖w‖ := by
          rw [e, ← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * M * ‖w‖ ^ 2 / R + 2 * M / R * ‖w‖ :=
          add_le_add ((hlin w hw).trans h3) (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
      _ = A * ‖w‖ * (1 + ‖w‖) / R := by rw [hAdef]; ring
  have him := fun z (hz : z ∈ ball ((0 : ℝ) : ℂ) R) =>
    N9_2Koebe.im_reflect (f := J) (G := F) (a := 0) (r := R) hFJ hFconj hJreal' hJH hz
  have hchartnear : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ R / 200 → ‖g z - z‖ ≤ B * ‖z‖ * (1 + ‖z‖) / R := by
    intro z hz hzR
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hg0, sub_zero, norm_zero]; simp
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    set r : ℝ := 97 * ‖z‖ with hr
    have hr0 : 0 < r := by positivity
    have hrR : r ≤ R / 2 := by rw [hr]; linarith
    have hsub : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (by linarith)
    have hcov := koebeCovConst_mul_le_infDist hr0 (hFd0.mono hsub) (hFinj.mono hsub)
    rw [hF0, ← hd] at hcov
    have hmemF : z ∈ F '' ball (0 : ℂ) r := by
      by_contra hc
      have h1 : infDist (0 : ℂ) (F '' ball 0 r)ᶜ ≤ ‖z‖ := by
        have := infDist_le_dist_of_mem (x := (0 : ℂ)) (show z ∈ (F '' ball 0 r)ᶜ from hc)
        rwa [dist_zero_left] at this
      have h2 : ‖z‖ < koebeCovConst * r * ‖d‖ := by
        have h3 : koebeCovConst * r * (1 / 2) ≤ koebeCovConst * r * ‖d‖ := by
          refine mul_le_mul_of_nonneg_left hdh (mul_nonneg ?_ hr0.le)
          norm_num [koebeCovConst]
        refine lt_of_lt_of_le ?_ h3
        rw [hr]; norm_num [koebeCovConst]; linarith
      linarith
    obtain ⟨w, hwr, hwz⟩ := hmemF
    rw [mem_ball_zero_iff] at hwr
    have hwR : ‖w‖ ≤ R / 2 := by linarith
    have hwb : w ∈ ball ((0 : ℝ) : ℂ) R := by
      rw [Complex.ofReal_zero, mem_ball_zero_iff]; linarith
    have hwim : 0 ≤ w.im := by
      by_contra h
      have h1 := (him w hwb).2.2 (not_le.1 h)
      rw [hwz] at h1
      exact absurd hz (not_le.2 h1)
    have hwS : w ∈ S := ⟨hwim, by rw [mem_ball_zero_iff]; linarith⟩
    have hgz : g z = w := by
      rw [← hwz, hFS hwS]; exact (hJ w hwS).2
    rw [hgz]
    have h := hnear w hwR
    rw [hwz, norm_sub_rev] at h
    refine h.trans ?_
    gcongr ?_ / _
    have h1 : ‖w‖ ≤ 97 * ‖z‖ := by rw [← hr]; exact hwr.le
    have h2 : 1 + ‖w‖ ≤ 97 * (1 + ‖z‖) := by linarith
    calc A * ‖w‖ * (1 + ‖w‖) ≤ A * (97 * ‖z‖) * (97 * (1 + ‖z‖)) := by
          have hA0 : 0 ≤ A := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA0) h2
            (by linarith [norm_nonneg w]) (mul_nonneg hA0 (by positivity))
      _ = B * ‖z‖ * (1 + ‖z‖) := by rw [hAdef, hBdef]; ring
  have hRC : R / C ≤ R / 200 := by
    apply div_le_div_of_nonneg_left hR0.le (by norm_num)
    rw [hCdef]; linarith
  have hBC : ∀ t : ℝ, 0 ≤ t → B * t * (1 + t) / R ≤ C * t * (1 + t) / R := by
    intro t ht
    have : B ≤ C := by rw [hCdef]; linarith
    gcongr
  -- spherical closeness
  have hsph : ∀ s ∈ closure half, sdist (G s) s ≤ C / R := by
    intro s hs
    rcases eq_or_ne s pole with rfl | hsp
    · rw [hGpole, N1_2.sdist_self]; positivity
    obtain ⟨z, hz, rfl⟩ := hKim s hs hsp
    rw [hGg z hz, N1_2.sdist_comm]
    refine (sdist_pt_le z (g z)).trans ?_
    have h48 : 4 * (12 * B / R) ≤ C / R := by
      rw [show 4 * (12 * B / R) = 48 * B / R by ring]
      gcongr ?_ / _
      rw [hCdef]; linarith
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h48
    refine chord_le hR0 hB4 hRB z (g z) (fun hsmall => ?_) (fun hlarge => ?_)
    · refine hchartnear z hz (hsmall.trans ?_)
      apply div_le_div_of_nonneg_left hR0.le (by norm_num)
      rw [hBdef]; linarith
    · have hC10 : 0 < C₁ := by rw [hC1def]; linarith
      have hlarge : R / C₁ < ‖z‖ := by rw [hC1def]; exact hlarge
      show R / (2 * C₁) < ‖g z‖
      by_contra hle
      rw [not_lt] at hle
      have hle2 : ‖g z‖ ≤ R / 2 := by
        refine hle.trans ?_
        apply div_le_div_of_nonneg_left hR0.le (by norm_num)
        rw [hC1def]; linarith
      have hgS : g z ∈ S := ⟨hgim z hz, by rw [mem_ball_zero_iff]; linarith⟩
      have h := hnear (g z) hle2
      rw [hFS hgS, hJg z hz] at h
      have hAC : A ≤ C₁ := by rw [hC1def]; linarith
      have h1 : A * (1 + ‖g z‖) ≤ R := by
        have h2 : A * ‖g z‖ ≤ R / 2 := by
          have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * C₁)).1 hle
          have h4 := mul_le_mul_of_nonneg_right hAC (norm_nonneg (g z))
          linarith
        have h5 : A ≤ R / 2 := by linarith
        linarith
      have h6 : A * ‖g z‖ * (1 + ‖g z‖) / R ≤ ‖g z‖ := by
        rw [div_le_iff₀ hR0]
        have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (g z))
        linarith
      have h7 := norm_le_norm_add_norm_sub' z (g z)
      have h8 : ‖z‖ ≤ R / C₁ := by
        have e : R / C₁ = 2 * (R / (2 * C₁)) := by field_simp
        rw [e]; linarith
      linarith
  have hreal_ne : ∀ x : ℝ, G (realPt x) ≠ pole := fun x =>
    hGne _ (N4_5J.realPt_mem_closure x) (OnePoint.coe_ne_infty _)
  -- the right ray
  have hbase' : G '' Side.right.physicalRay = Side.right.physicalRay := by
    have h : Q.base = G '' Q.side.physicalRay := rfl
    rw [hside] at h
    exact h.symm.trans hbase
  set h : ℝ → ℝ := fun x => (g x).re with hhdef
  have hxim : ∀ x : ℝ, 0 ≤ (x : ℂ).im := fun x => by simp
  have hGh : ∀ x, 0 ≤ x → G (realPt x) = realPt (h x) ∧ g x = (h x : ℂ) ∧ 0 ≤ h x := by
    intro x hx
    have key : G (realPt x) ∈ realPt '' Ici 0 := by
      rcases eq_or_lt_of_le hx with rfl | hx
      · exact ⟨0, self_mem_Ici, by rw [show realPt 0 = pt 0 by simp [realPt], hG0]⟩
      · have hm : G (realPt x) ∈ G '' Side.right.physicalRay :=
          mem_image_of_mem _ ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩
        rw [hbase'] at hm
        obtain ⟨y, hy, he⟩ := hm
        have : 0 < y := by simpa [Side.ray, Side.sign] using hy
        exact ⟨y, this.le, he⟩
    obtain ⟨y, hy, he⟩ := key
    have hgx : g x = (y : ℂ) := by
      have h1 : realPt y = pt (g x) := he.trans (hGg x (hxim x))
      exact (OnePoint.coe_injective h1).symm
    have hhx : h x = y := by rw [hhdef]; simp [hgx]
    rw [hhx]
    exact ⟨he.symm, hgx, hy⟩
  have hhc : ContinuousOn h (Ici 0) := by
    have hgc : ContinuousOn (fun x : ℝ => value (G (realPt x))) (Ici 0) := by
      intro x hx
      have h1 : ContinuousWithinAt (fun x : ℝ => G (realPt x)) (Ici 0) x :=
        (hcont _ (N4_5J.realPt_mem_closure x)).comp
          (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
          (fun y _ => N4_5J.realPt_mem_closure y)
      have h2 : ContinuousAt value (G (realPt x)) := by
        rw [(hGh x hx).1]; exact continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => G (realPt x)) h2 h1
    exact Complex.continuous_re.comp_continuousOn hgc
  have hhi : InjOn h (Ici 0) := by
    intro x hx y hy hxy
    have h1 : g x = g y := by rw [(hGh x hx).2.1, (hGh y hy).2.1, hxy]
    exact Complex.ofReal_injective (hginj (hxim x) (hxim y) h1)
  have hh0 : h 0 = 0 := by rw [hhdef]; simp [hg0]
  have hhm : StrictMonoOn h (Ici 0) :=
    strictMonoOn_Ici_of_injOn hhc hhi fun x hx => by rw [hh0]; exact (hGh x hx).2.2
  have hclose : ∀ x : ℝ, |x| ≤ R / C → ‖g x - x‖ ≤ C * |x| * (1 + |x|) / R := by
    intro x hx
    have h1 := hchartnear x (hxim x) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans hRC)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (hBC _ (abs_nonneg x))
  have hhclose : ∀ x : ℝ, 0 ≤ x → x ≤ R / C → |h x - x| ≤ C * x * (1 + x) / R := by
    intro x hx hxR
    have h1 := hclose x (by rwa [abs_of_nonneg hx])
    rw [abs_of_nonneg hx, (hGh x hx).2.1, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h1
    exact h1
  refine ⟨hGcl, hsph, hreal_ne, ⟨h, hhm, hhc, fun x hx => (hGh x hx).1, hhclose⟩, ?_⟩
  -- the left side of the pocket is the curve itself
  have hbank : G '' Side.left.physicalRay = q.openTrace := by
    have h1 : bank G Q.side.opp = (Q.arc q).openTrace := hof.2.2.2.2.2.2.2.1
    rw [hside] at h1
    have h2 : (Q.arc q).openTrace = q.openTrace := by
      show (q.part Q.first Q.last).openTrace = q.openTrace
      rw [hfirst, hlast, N15_1.openTrace_part' hqs le_rfl zero_lt_one le_rfl]
      rfl
    exact h1.trans h2
  have hleft_mem : ∀ x : ℝ, 0 < x → G (realPt (-x)) ∈ q.openTrace := by
    intro x hx
    rw [← hbank]
    exact mem_image_of_mem _ ⟨-x, by simp [Side.ray, Side.sign, hx], rfl⟩
  have hopen_sub : q.openTrace ⊆ q.trace := image_mono Ioo_subset_Icc_self
  have hmemq : ∀ x : ℝ, 0 ≤ x → G (realPt (-x)) ∈ q.trace := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · rw [neg_zero, show realPt 0 = pt 0 by simp [realPt], hG0, ← hq0]
      exact ⟨0, by simp, rfl⟩
    · exact hopen_sub (hleft_mem x hx)
  set e : unitInterval ≃ₜ q.trace := N7_4.homeo_of_simple hqs with he
  have he_run : ∀ u : unitInterval, (e u : Sph) = q.run u := fun u =>
    (N17_2Chart.run_coe q u).symm
  have hrun_symm : ∀ (s : Sph) (hs : s ∈ q.trace), q.run (e.symm ⟨s, hs⟩) = s := by
    intro s hs
    rw [← he_run, e.apply_symm_apply]
  have hsymm_run : ∀ (u : unitInterval) (hs : q.run u ∈ q.trace), e.symm ⟨q.run u, hs⟩ = u := by
    intro u hs
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (he_run u).symm
  set τ : ℝ → ℝ := fun x => if hx : G (realPt (-x)) ∈ q.trace then
    ((e.symm ⟨_, hx⟩ : unitInterval) : ℝ) else 0 with hτ
  have hτ_eq : ∀ x (hx : 0 ≤ x), τ x = ((e.symm ⟨_, hmemq x hx⟩ : unitInterval) : ℝ) :=
    fun x hx => dif_pos (hmemq x hx)
  have hτ_mem : ∀ x, 0 ≤ x → τ x ∈ unitInterval := fun x hx => by
    rw [hτ_eq x hx]; exact (e.symm _).2
  have hτ_run : ∀ x, 0 ≤ x → q.run (τ x) = G (realPt (-x)) := fun x hx => by
    rw [hτ_eq x hx]; exact hrun_symm _ (hmemq x hx)
  have hGleft : ContinuousOn (fun x : ℝ => G (realPt (-x))) (Ici 0) :=
    fun x _ => ContinuousWithinAt.comp (g := G) (f := fun y : ℝ => realPt (-y))
      (hcont _ (N4_5J.realPt_mem_closure (-x)))
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_neg)).continuousWithinAt
      (fun y _ => N4_5J.realPt_mem_closure (-y))
  have hτc : ContinuousOn τ (Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : Ici (0 : ℝ) =>
        (⟨G (realPt (-x.1)), hmemq x.1 x.2⟩ : q.trace) :=
      (continuousOn_iff_continuous_domRestrict.1 hGleft).subtype_mk _
    have h2 : (Ici (0 : ℝ)).domRestrict τ = fun x : Ici (0 : ℝ) =>
        ((e.symm ⟨G (realPt (-x.1)), hmemq x.1 x.2⟩ : unitInterval) : ℝ) := by
      funext x
      exact hτ_eq x.1 x.2
    rw [h2]
    exact continuous_subtype_val.comp (e.symm.continuous.comp h1)
  have hτi : InjOn τ (Ici 0) := by
    intro x hx y hy hxy
    have h1 : G (realPt (-x)) = G (realPt (-y)) := by
      rw [← hτ_run x hx, ← hτ_run y hy, hxy]
    have h2 := hinj (N4_5J.realPt_mem_closure (-x)) (N4_5J.realPt_mem_closure (-y)) h1
    have h3 : ((-x : ℝ) : ℂ) = ((-y : ℝ) : ℂ) := OnePoint.coe_injective h2
    exact neg_injective (Complex.ofReal_injective h3)
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  have hτ0 : τ 0 = 0 := by
    have h1 : q.run (τ 0) = q.run 0 := by
      rw [hτ_run 0 le_rfl, neg_zero, show realPt 0 = pt 0 by simp [realPt], hG0, ← hq0]
      rfl
    exact hqs (hτ_mem 0 le_rfl) h0I h1
  have hτm : StrictMonoOn τ (Ici 0) :=
    strictMonoOn_Ici_of_injOn hτc hτi fun x hx => by rw [hτ0]; exact (hτ_mem x hx).1
  -- the time of the junction
  have hξa : realPt ξ ∈ a.trace := by
    rw [htr_a]; exact ⟨ξ, right_mem_uIcc, rfl⟩
  have hξq : realPt ξ ∈ q.trace := by rw [htr]; exact Or.inl hξa
  have hξopen : realPt ξ ∈ q.openTrace := by
    obtain ⟨t, ht, htξ⟩ := hξq
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, htξ⟩
    · rintro rfl
      have h1 : realPt ξ = pt 0 := htξ.symm.trans hq0
      exact hξ0.ne (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h1))
    · rintro rfl
      have h1 : realPt ξ = pole := htξ.symm.trans hq1
      exact OnePoint.coe_ne_infty _ h1
  obtain ⟨r₁, hr₁, hr₁ξ⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ G (realPt (-r₁)) = realPt ξ := by
    rw [← hbank] at hξopen
    obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hξopen
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
    exact ⟨-x, by linarith, by rwa [neg_neg]⟩
  set tξ : ℝ := τ r₁ with htξ
  have htξI : tξ ∈ unitInterval := hτ_mem r₁ hr₁.le
  have htξrun : q.run tξ = realPt ξ := (hτ_run r₁ hr₁.le).trans hr₁ξ
  -- the segment is the initial piece of the curve
  set E : Set unitInterval := {u | q.run u ∈ a.trace} with hE
  have hsegE : ∀ u : unitInterval, (u : ℝ) ≤ tξ → q.run u ∈ a.trace := by
    have hat : a.trace ⊆ q.trace := by rw [htr]; exact subset_union_left
    have hEimg : E = (fun s : a.trace => e.symm ⟨s.1, hat s.2⟩) '' univ := by
      ext u
      constructor
      · intro hu
        refine ⟨⟨q.run u, hu⟩, mem_univ _, ?_⟩
        exact hsymm_run u _
      · rintro ⟨s, -, rfl⟩
        show q.run (e.symm ⟨s.1, _⟩) ∈ a.trace
        rw [hrun_symm]; exact s.2
    have hac : IsPreconnected a.trace := by
      rw [htr_a]
      exact isPreconnected_uIcc.image _
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    have hEc : IsPreconnected E := by
      rw [hEimg]
      have : PreconnectedSpace a.trace := Subtype.preconnectedSpace hac
      refine isPreconnected_univ.image _ (Continuous.continuousOn ?_)
      exact e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    intro u hu
    have h0E : (⟨0, h0I⟩ : unitInterval) ∈ E := by
      show q.run 0 ∈ a.trace
      rw [htr_a]
      exact ⟨0, left_mem_uIcc, by rw [show realPt 0 = pt 0 by simp [realPt]]; exact hq0.symm⟩
    have hξE : (⟨tξ, htξI⟩ : unitInterval) ∈ E := by
      show q.run tξ ∈ a.trace
      rw [htξrun]; exact hξa
    have h1 := (hEc.image _ continuous_subtype_val.continuousOn).ordConnected
    have h2 := h1.out (mem_image_of_mem _ h0E) (mem_image_of_mem _ hξE)
      (show (u : ℝ) ∈ Icc (0 : ℝ) tξ from ⟨u.2.1, hu⟩)
    obtain ⟨v, hv, hvu⟩ := h2
    rw [Subtype.ext hvu] at hv
    exact hv
  set φ : ℝ → ℝ := fun x => -(g ((-x : ℝ) : ℂ)).re with hφdef
  have hseg : ∀ x ∈ Icc (0 : ℝ) r₁, G (realPt (-x)) = realPt (-(φ x)) ∧
      g ((-x : ℝ) : ℂ) = ((-(φ x) : ℝ) : ℂ) := by
    intro x hx
    have h1 : τ x ≤ tξ := hτm.monotoneOn hx.1 hr₁.le hx.2
    have h2 := hsegE ⟨τ x, hτ_mem x hx.1⟩ h1
    rw [show q.run ((⟨τ x, hτ_mem x hx.1⟩ : unitInterval) : ℝ) = G (realPt (-x)) from
      hτ_run x hx.1, htr_a] at h2
    obtain ⟨y, -, hy⟩ := h2
    have h3 : g ((-x : ℝ) : ℂ) = (y : ℂ) := by
      have h4 : realPt y = pt (g ((-x : ℝ) : ℂ)) := hy.trans (hGg _ (hxim (-x)))
      exact (OnePoint.coe_injective h4).symm
    have h5 : -(φ x) = y := by
      show - -(g ((-x : ℝ) : ℂ)).re = y
      rw [neg_neg, h3, Complex.ofReal_re]
    rw [h5]
    exact ⟨hy.symm, h3⟩
  have hφ0 : φ 0 = 0 := by
    show -(g ((-0 : ℝ) : ℂ)).re = 0
    rw [neg_zero, Complex.ofReal_zero, hg0, Complex.zero_re, neg_zero]
  have hφr : φ r₁ = -ξ := by
    have h1 := (hseg r₁ ⟨hr₁.le, le_rfl⟩).1.symm.trans hr₁ξ
    have h2 := Complex.ofReal_injective (OnePoint.coe_injective h1)
    linarith
  have hφc : ContinuousOn φ (Icc 0 r₁) := by
    have h1 : ContinuousOn (fun x : ℝ => value (G (realPt (-x)))) (Icc 0 r₁) := by
      intro x hx
      have h2 : ContinuousAt value (G (realPt (-x))) := by
        rw [(hseg x hx).1]; exact continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => G (realPt (-x))) h2
        ((hGleft x hx.1).mono fun y hy => hy.1)
    exact (Complex.continuous_re.comp_continuousOn h1).neg
  have hφi : InjOn φ (Icc 0 r₁) := by
    intro x hx y hy hxy
    have h1 : g ((-x : ℝ) : ℂ) = g ((-y : ℝ) : ℂ) := by
      rw [(hseg x hx).2, (hseg y hy).2, hxy]
    exact neg_injective (Complex.ofReal_injective (hginj (hxim (-x)) (hxim (-y)) h1))
  have hφm : StrictMonoOn φ (Icc 0 r₁) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hr₁.le (by rw [hφ0, hφr]; linarith) hφc hφi
  have hCR1 : R / C + 1 + R / C < R := by
    have h1 : R / C ≤ R / 1000 := by
      apply div_le_div_of_nonneg_left hR0.le (by norm_num)
      rw [hCdef]; linarith
    linarith
  have hRr : R / C ≤ r₁ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hclose (-r₁) (by rw [abs_neg, abs_of_pos hr₁]; exact hlt.le)
    have h2 : g ((-r₁ : ℝ) : ℂ) = (ξ : ℂ) := by
      rw [(hseg r₁ ⟨hr₁.le, le_rfl⟩).2, hφr, neg_neg]
    rw [abs_neg, abs_of_pos hr₁, h2, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have h3 : C * r₁ * (1 + r₁) / R ≤ 1 + R / C := by
      rw [div_le_iff₀ hR0]
      have hC0 : 0 < C := by linarith
      have h4 : C * r₁ ≤ R := by
        have := (lt_div_iff₀ hC0).1 hlt
        linarith
      calc C * r₁ * (1 + r₁) ≤ R * (1 + R / C) :=
            mul_le_mul h4 (by linarith) (by linarith) hR0.le
        _ = (1 + R / C) * R := by ring
    have h5 := neg_le_abs (ξ - -r₁)
    linarith
  have hφclose : ∀ x : ℝ, 0 ≤ x → x ≤ R / C → |φ x - x| ≤ C * x * (1 + x) / R := by
    intro x hx hxR
    have h1 := hclose (-x) (by rwa [abs_neg, abs_of_nonneg hx])
    rw [abs_neg, abs_of_nonneg hx, (hseg x ⟨hx, hxR.trans hRr⟩).2, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h1
    rw [show φ x - x = -(-(φ x) - -x) by ring, abs_neg]
    exact h1
  refine ⟨φ, r₁, hRr, hφm, hφc, hφ0, hφr, fun x hx => (hseg x hx).1, hφclose, ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : r₁ < x) hev => ?_
  have hx0 : 0 < x := hr₁.trans hx
  -- the point of the chart lies on the far part of the curve
  have hτx : tξ < τ x := hτm hr₁.le hx0.le hx
  have hpq : p.trace ⊆ q.trace := by rw [htr]; exact subset_union_right
  have hτx1 : τ x < 1 := by
    refine lt_of_le_of_ne (hτ_mem x hx0.le).2 fun h1 => ?_
    have h2 := hτ_run x hx0.le
    rw [h1] at h2
    exact hreal_ne (-x) (h2.symm.trans hq1)
  have hσmem : ∀ u : unitInterval, p.run u ∈ q.trace := fun u => hpq ⟨u, u.2, rfl⟩
  set σ : unitInterval → ℝ := fun u => ((e.symm ⟨p.run u, hσmem u⟩ : unitInterval) : ℝ) with hσ
  have hσrun : ∀ u : unitInterval, q.run (σ u) = p.run u := fun u => hrun_symm _ (hσmem u)
  have hσc : Continuous σ := by
    have h1 : Continuous fun u : unitInterval => (⟨p.run u, hσmem u⟩ : q.trace) := by
      refine Continuous.subtype_mk ?_ _
      have : (fun u : unitInterval => p.run u) = fun u => p.rep u := by
        funext u; exact N17_2Chart.run_coe p u
      rw [this]; exact p.rep.continuous
    exact continuous_subtype_val.comp (e.symm.continuous.comp h1)
  have h1I : (1 : ℝ) ∈ unitInterval := by simp
  have hσ0 : σ ⟨0, h0I⟩ = tξ := by
    have h1 : q.run (σ ⟨0, h0I⟩) = q.run tξ := by
      rw [hσrun, htξrun]; exact hps
    exact hqs (e.symm _).2 htξI h1
  have hσ1 : σ ⟨1, h1I⟩ = 1 := by
    have h1 : q.run (σ ⟨1, h1I⟩) = q.run 1 := by
      rw [hσrun]; exact hpf.trans hq1.symm
    exact hqs (e.symm _).2 h1I h1
  obtain ⟨u₀, hu₀⟩ : τ x ∈ range σ := by
    have := intermediate_value_univ (⟨0, h0I⟩ : unitInterval) ⟨1, h1I⟩ hσc
    rw [hσ0, hσ1] at this
    exact this ⟨hτx.le, hτx1.le⟩
  have hu₀0 : (0 : ℝ) < u₀ := by
    refine lt_of_le_of_ne u₀.2.1 fun h1 => ?_
    have h2 : u₀ = ⟨0, h0I⟩ := Subtype.ext h1.symm
    rw [h2, hσ0] at hu₀
    exact hτx.ne hu₀
  have hu₀1 : (u₀ : ℝ) < 1 := by
    refine lt_of_le_of_ne u₀.2.2 fun h1 => ?_
    have h2 : u₀ = ⟨1, h1I⟩ := Subtype.ext h1
    rw [h2, hσ1] at hu₀
    exact hτx1.ne' hu₀
  -- read the parameter of the far curve through the chart
  have hρmem : ∀ x : ℝ, 0 ≤ x → τ x ∈ Icc (0 : ℝ) 1 := fun x hx => hτ_mem x hx
  have hnear_u : ∀ᶠ u : unitInterval in 𝓝 u₀, p.run u ∈ range realPt := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set δ' : ℝ := min (δ / 2) ((x - r₁) / 2) with hδ'
    have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
    have hlo : 0 ≤ x - δ' := by
      have := min_le_right (δ / 2) ((x - r₁) / 2); linarith
    have h1 : τ (x - δ') < τ x := hτm hlo hx0.le (by linarith)
    have h2 : τ x < τ (x + δ') := hτm hx0.le (show 0 ≤ x + δ' by linarith) (by linarith)
    have hopen : ∀ᶠ u : unitInterval in 𝓝 u₀, σ u ∈ Ioo (τ (x - δ')) (τ (x + δ')) := by
      refine hσc.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
      rw [hu₀]; exact ⟨h1, h2⟩
    filter_upwards [hopen] with u hu
    have h3 := intermediate_value_Icc (show x - δ' ≤ x + δ' by linarith)
      (hτc.mono fun y (hy : y ∈ Icc (x - δ') (x + δ')) => hlo.trans hy.1)
    obtain ⟨y, hy, hyu⟩ := h3 ⟨hu.1.le, hu.2.le⟩
    have hy0 : 0 ≤ y := hlo.trans hy.1
    have hyx : dist y x < δ := by
      have := min_le_left (δ / 2) ((x - r₁) / 2)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have h4 := hball hyx
    rw [← hσrun u, ← hyu, hτ_run y hy0]
    exact h4
  -- contradiction with the last clause of `FarCurve`
  refine hplast u₀ ⟨hu₀0, hu₀1⟩ ?_
  have h1 : ∀ᶠ u : unitInterval in 𝓝 u₀, p.run u ∈ Side.left.physicalRay := by
    filter_upwards [hnear_u] with u hu
    obtain ⟨v, hv⟩ := hu
    have hvp : realPt v ∈ p.trace := by rw [hv]; exact ⟨u, u.2, rfl⟩
    have hvξ : v ≤ ξ := not_lt.1 fun h => Set.disjoint_left.1 hpray hvp ⟨v, h, rfl⟩
    refine ⟨v, ?_, hv⟩
    simpa [Side.ray, Side.sign] using lt_of_le_of_lt hvξ hξ0
  have h2 : 𝓝 u₀ = comap ((↑) : unitInterval → ℝ) (𝓝 (u₀ : ℝ)) := nhds_subtype _ _
  have h3 : unitInterval ∈ 𝓝 (u₀ : ℝ) := Icc_mem_nhds hu₀0 hu₀1
  rw [h2, eventually_comap] at h1
  filter_upwards [h1, h3] with r hr hrI
  exact hr ⟨r, hrI⟩ rfl

end IGBlueprint.Lib.N8_2Arc
