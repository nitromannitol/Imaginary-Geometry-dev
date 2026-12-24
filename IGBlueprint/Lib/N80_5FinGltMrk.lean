import IGBlueprint.Lib.N80_5FinGltStp
import IGBlueprint.Lib.N80_5FinBnkTxt
import IGBlueprint.Lib.N64_4FinGap

/-!
# Node 80.5, lift along a growth step: the second mark of the ray

`setup`: along a marked cut a ray given up to its time has a chart of the strip with the driver at height `-U`, and an integer.
`withX e X`: the ray with the constant gap `X`. `mark_exists`: on a separated cut one constant gap reads the force mark.
`mark_free`: near one side of the driver the prescriptions of `e` and of `withX e X` have the same limit, so the integer which `SameLift` sees does not
depend on the gap of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinGlt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinFix
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

/-- The ray with the constant gap `X`. -/
def withX (e : PlaneRay) (X : ℝ) : PlaneRay := ⟨e.U, fun _ => X, e.η⟩

theorem withX_geo {e : PlaneRay} {T X : ℝ} (h : e.geometricTo T) (hX : X ∈ Icc 0 fullTurn) : (withX e X).geometricTo T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, fun s hs => ⟨hX, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩

theorem j_congr {e e' : PlaneRay} {T : ℝ} (h : ∀ t ≤ T, e.η t = e'.η t) : e.j T = e'.j T := by
  have h1 : e.trace T = e'.trace T := by
    unfold PlaneRay.trace
    rw [show e.η '' Iic T = e'.η '' Iic T from image_congr fun t ht => h t ht]
  unfold PlaneRay.j PlaneRay.inv; rw [h1]

/-- The chart of the strip and the integer, for a ray given up to the time of the cut. -/
theorem setup {J : AnnularCut} (hJ : J.marked) {e : PlaneRay} (he : e.geometricTo J.time) (h2 : J.stub = e.prefixTo J.time) :
    ∃ (g : PlaneRay) (Θ : ℂ → ℂ) (θ : ℝ → ℝ) (k : ℤ), (∀ t ≤ J.time, g.η t = e.η t) ∧ StripC J g Θ θ ∧
      θ J.driver = -e.U J.time ∧ OnLift J e k := by
  obtain ⟨g, hgg, hgs⟩ := N80_5FinStb.marked_ray hJ
  obtain ⟨h3, n, h4⟩ := geo_match hgg he (hgs.symm.trans h2)
  have tip : J.readsTip g := by
    obtain ⟨f, hf, hs', htip⟩ := hJ.2.2.2.2.2.2.2.1
    obtain ⟨-, i2, i3⟩ := same_end hf hgg (hs'.symm.trans hgs)
    unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip
  have hc : cis (-e.U J.time) = cis (g.w J.time) := by
    rw [cis_w, h4 _ le_rfl, show -(e.U J.time + n * fullTurn) = -e.U J.time + ((-n : ℤ) : ℝ) * (2 * π) by unfold fullTurn; push_cast; ring,
      N79_Arms.cis_turns]
  obtain ⟨Θ, θ, S, hθ⟩ := strip_chart_at hJ hgg hgs tip hc
  obtain ⟨m, hm⟩ := height_spec hJ hgg hgs S
  have h5 : OnLift J g (n - m) := by
    unfold OnLift
    convert height_lim hJ S hm J.driver using 2
    rw [hθ, h4 _ le_rfl]; unfold fullTurn; push_cast; ring
  exact ⟨g, Θ, θ, _, h3, S, hθ, onLift_congr (e := e) (e' := g) (n := -n) (fun t h => (h3 t h).symm)
    (by rw [h4 _ le_rfl]; push_cast; ring) h5⟩

/-- **The force mark is read by one constant gap**, strictly between the two sides of the driver. -/
theorem mark_exists {J : AnnularCut} (hs : J.separated) {e g : PlaneRay} (h3 : ∀ t ≤ J.time, g.η t = e.η t)
    {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (S : StripC J g Θ θ) (hθ : θ J.driver = -e.U J.time) :
    ∃ X ∈ Ioo 0 fullTurn, N80_5FinBnk.ReadsForce J (withX e X) := by
  have h1 : θ J.force < θ J.driver := S.anti (by linarith [hs.1])
  have h2 : θ (J.driver + 2 * π) < θ J.force := S.anti (by have := hs.2; unfold fullTurn at this; linarith)
  rw [S.perθ] at h2
  refine ⟨θ J.driver - θ J.force, ⟨by linarith, by unfold fullTurn; linarith⟩, ?_, fun h => ?_, fun h => ?_⟩
  · have h5 := S.lim J.force
    rw [j_congr h3] at h5
    have h6 : cis ((withX e (θ J.driver - θ J.force)).v J.time) = cis (θ J.force) := by
      show cis (e.w J.time - (θ J.driver - θ J.force)) = _
      rw [sub_eq_add_neg, cis_add_congr (cis_w e J.time), ← hθ]
      congr 1; ring
    rw [h6]; exact h5
  · have := hs.1; rw [h, sub_self] at this; exact absurd this (lt_irrefl _)
  · have := hs.2; rw [h, add_sub_cancel_left] at this; exact absurd this (lt_irrefl _)

/-- The harmonic part for one second mark. -/
theorem harm_one (w v ρ q C : ℝ) (z : ℂ) : (CircleWord.reciprocal w v ρ).harmonic q C z =
    C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  unfold CircleWord.harmonic
  show C - (w + (∑ i : Fin 1, _) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg - ∑ i : Fin 1, _ = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

theorem arg_lim {x v : ℝ} (h : x - v ∈ Ioo 0 (2 * π)) :
    Tendsto (fun z : ℂ => (1 - z * cis (-v)).arg) (𝓝 (cis x)) (𝓝 ((x - v) / 2 - π / 2)) := by
  have h1 : cis x * cis (-v) = Complex.exp (((x - v : ℝ) : ℂ) * Complex.I) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 := N64_4Fin.arg_one_sub h
  rw [← h1] at h2
  have hm : 1 - cis x * cis (-v) ∈ Complex.slitPlane := by
    left
    rw [h1, Complex.exp_ofReal_mul_I]
    have h4 : Real.cos (x - v) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h5 => ?_
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, Real.pi_pos]) h.2).1 h5
      linarith [h.1]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, add_zero]
    linarith
  rw [← h2]
  exact (Complex.continuousAt_arg hm).tendsto.comp
    ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto (cis x))

/-- The prescriptions for two gaps have the same limit at an angle on one side of both second marks. -/
theorem harm_diff {w v v' ρ q C x : ℝ} (h : x - v ∈ Ioo 0 (2 * π)) (h' : x - v' ∈ Ioo 0 (2 * π)) :
    Tendsto (fun z => (CircleWord.reciprocal w v ρ).harmonic q C z - (CircleWord.reciprocal w v' ρ).harmonic q C z) (𝓝 (cis x)) (𝓝 0) := by
  have h1 := (((arg_lim h).sub (arg_lim h')).const_mul (-(ρ / Real.sqrt q))).const_add (-(ρ * (v - v') / 2) / Real.sqrt q)
  convert h1 using 2
  · rw [harm_one, harm_one]; ring
  · ring

/-- **Near one side of the driver the gap of the ray is not seen.** -/
theorem mark_free (p : Seed) {J : AnnularCut} (hJ : J.marked) (hs : J.separated) {e g : PlaneRay} (h3 : ∀ t ≤ J.time, g.η t = e.η t)
    {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (S : StripC J g Θ θ) (hθ : θ J.driver = -e.U J.time) (hXe : e.X J.time ∈ Icc 0 fullTurn) {X : ℝ}
    (hX : X ∈ Ioo 0 fullTurn) :
    ∃ y : ℝ, (∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j) ∧
      Tendsto (fun w : ℂ => e.extMean p J.time (value (J.logPoint w)) - (withX e X).extMean p J.time (value (J.logPoint w)))
        (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 0) := by
  have hF : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hF' : fullTurn = 2 * π := rfl
  -- a height with good angles is enough
  suffices h : ∃ y : ℝ, (∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j) ∧ ∃ n : ℤ,
      θ y + n * (2 * π) - -(e.U J.time + e.X J.time) ∈ Ioo 0 (2 * π) ∧ θ y + n * (2 * π) - -(e.U J.time + X) ∈ Ioo 0 (2 * π) by
    obtain ⟨y, hy, n, ha, hb⟩ := h
    refine ⟨y, hy, ?_⟩
    have h5 := S.lim y
    rw [j_congr h3, ← N79_Arms.cis_turns (θ y) n] at h5
    refine ((harm_diff (w := -e.U J.time) (ρ := p.ρ) (q := p.q) (C := p.C) ha hb).comp h5).congr' ?_
    refine eventually_nhdsWithin_of_forall fun w hw => ?_
    have h6 := jCoord_read (e := e) hJ hw
    show (CircleWord.reciprocal _ _ _).harmonic _ _ (value (e.j J.time (J.logPoint w))) -
      (CircleWord.reciprocal _ _ _).harmonic _ _ (value (e.j J.time (J.logPoint w))) = _
    rw [← h6]
    show _ = ((e.lifted p.ρ J.time).harmonic p.q p.C (e.jCoord J.time (value (J.logPoint w))) + e.chartTerm p J.time (value (J.logPoint w))) -
      (((withX e X).lifted p.ρ J.time).harmonic p.q p.C (e.jCoord J.time (value (J.logPoint w))) + e.chartTerm p J.time (value (J.logPoint w)))
    rw [add_sub_add_right_eq_sub]
    rfl
  have hc : Tendsto (fun y => θ y + e.U J.time) (𝓝 J.driver) (𝓝 0) := by
    have := (S.contθ.tendsto J.driver).add_const (e.U J.time)
    rwa [hθ, neg_add_cancel] at this
  have h1 := hs.1
  have h2 := hs.2
  have off : ∀ y : ℝ, ∀ m : ℤ, (m * fullTurn < y - J.driver ∧ y - J.driver < (m + 1) * fullTurn) →
      (∃ l : ℤ, l * fullTurn < y - J.force ∧ y - J.force < (l + 1) * fullTurn) → ∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j := by
    have key : ∀ (m j : ℤ) (u : ℝ), m * fullTurn < u → u < (m + 1) * fullTurn → u ≠ fullTurn * j := by
      rintro m j u a b rfl
      have a' : (m : ℝ) < j := by nlinarith
      have b' : (j : ℝ) < m + 1 := by nlinarith
      have a'' : m < j := by exact_mod_cast a'
      have b'' : j < m + 1 := by exact_mod_cast b'
      omega
    rintro y m ⟨a, b⟩ ⟨l, a', b'⟩ j
    exact ⟨fun h => key m j _ a b (by linarith), fun h => key l j _ a' b' (by linarith)⟩
  rcases hXe.2.lt_or_eq with hlt | heq
  · -- below the driver
    have e1 : ∀ᶠ y in 𝓝[<] J.driver, θ y + e.U J.time < fullTurn - max (e.X J.time) X :=
      (hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (sub_pos.2 (max_lt hlt hX.2)))
    have e2 : ∀ᶠ y in 𝓝[<] J.driver, J.force - fullTurn < y := nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
    obtain ⟨y, ⟨h4, h5⟩, h6⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    have h6 : y < J.driver := h6
    have h7 := S.anti h6
    rw [hθ] at h7
    have h8 := le_max_left (e.X J.time) X
    have h9 := le_max_right (e.X J.time) X
    refine ⟨y, off y (-1) ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨-1, by push_cast; linarith, by push_cast; linarith⟩, 0, ?_, ?_⟩
    · rw [Int.cast_zero, zero_mul]; exact ⟨by linarith [hXe.1], by linarith⟩
    · rw [Int.cast_zero, zero_mul]; exact ⟨by linarith [hX.1], by linarith⟩
  · -- above the driver
    have e1 : ∀ᶠ y in 𝓝[>] J.driver, -X < θ y + e.U J.time :=
      (hc.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (neg_lt_zero.2 hX.1))
    have e2 : ∀ᶠ y in 𝓝[>] J.driver, y < J.force := nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    obtain ⟨y, ⟨h4, h5⟩, h6⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    have h6 : J.driver < y := h6
    have h7 := S.anti h6
    rw [hθ] at h7
    refine ⟨y, off y 0 ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨-1, by push_cast; linarith, by push_cast; linarith⟩, 0, ?_, ?_⟩
    · rw [Int.cast_zero, zero_mul, heq]; exact ⟨by linarith [hX.2], by linarith⟩
    · rw [Int.cast_zero, zero_mul]; exact ⟨by linarith, by linarith [hX.2]⟩

end IGBlueprint.Lib.N80_5FinGlt
