import IGBlueprint.Lib.N79_1FedTim
import IGBlueprint.Lib.N24_3FinWin

/-!
# `follows_edge` of node 79.1: all charts of a cap

`IsCht.shrink`: a chart on a smaller disc. `cap_contact`: almost surely, at each contact of the path of a cap with the real line at which there is a
chart and which is not read into the earlier path, the path runs along an edge line, in the clock of the cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {o : Opening} {Υ : ℂ → ℂ} {x₀ δ x₁ δ' : ℝ} {r : Radial} {s : ℝ≥0}

theorem ball_sub (h : |x₁ - x₀| + δ' ≤ δ) : ball (x₁ : ℂ) δ' ⊆ ball (x₀ : ℂ) δ := by
  refine ball_subset_ball' ?_
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith

/-- A chart on a smaller disc. -/
theorem IsCht.shrink (h : IsCht p I r s o Υ x₀ δ) (h0 : 0 < δ') (hd : |x₁ - x₀| + δ' ≤ δ) : IsCht p I r s o Υ x₁ δ' where
  cht := ⟨h0, h.cht.diff.mono (ball_sub hd), h.cht.inj.mono (ball_sub hd),
    fun x hx => h.cht.real x (by have := abs_sub_le x x₁ x₀; linarith), fun z hz => h.cht.up z (ball_sub hd hz)⟩
  sub z hz := h.sub z (ball_sub hd hz)
  read z hz := h.read z (ball_sub hd hz)
  field c ε h1 h2 h3 := by
    obtain ⟨Φ, a, hB, hf⟩ := h.field c ε h1 h2 fun ζ hζ => image_mono (ball_sub hd) (h3 ζ hζ)
    exact ⟨Φ, a, ⟨h1, h3, fun z hz => hB.left z (ball_sub hd hz), hB.lift, hB.zero⟩, hf⟩

/-- The path of the cap in its own clock. -/
def capP (o : Opening) (r : Radial) (t : ℝ) : ℂ := o.inv (r.tip ((o.time r : ℝ) * t).toNNReal)

/-- The path of a cap is a curve from 0 to the circle. -/
theorem capP_facts (hv : o.valid) (h : N24_1Fin.Reg o r) :
    ContinuousOn (capP o r) (Icc 0 1) ∧ capP o r 0 = 0 ∧ ‖capP o r 1‖ = o.R := by
  have g := N24_1Fin.geo_of_valid hv
  have hs := h.exit_spec g.z_big g.R_pos
  have e : ∀ t : ℝ, capP o r t = o.inv (radialTip r.W ((o.time r : ℝ) * t).toNNReal) := fun t => rfl
  have hc := N24_1Fin.continuous_open h g
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 hc)
  · rw [e, mul_zero, Real.toNNReal_zero, h.tip_zero]
    unfold Opening.inv Opening.poleImage
    have : o.z ≠ 0 := fun h0 => by have := g.z_big; rw [h0] at this; have := g.R_pos; simp at *; linarith
    field_simp
    simp
  · rw [e, mul_one, Real.toNNReal_coe]; exact hs.2.2.1

/-- One of the charts at `x₀` with the radius `δ`. -/
def upsAt (p : PairParameters) (I : AnnularCut) (r : Radial) (s : ℝ≥0) (o : Opening) (x₀ δ : ℝ) : ℂ → ℂ :=
  Classical.epsilon fun Υ => IsCht p I r s o Υ x₀ δ

/-- The data of a chart and a half disc of the edge, on which the data of the word and the data of the edge are one constant. -/
structure Fit (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (r : Radial) (s : ℝ≥0) (o : Opening) (Υ : ℂ → ℂ) (x₀ δ : ℝ) (c ε : ℚ) : Prop where
  cht : IsCht p I r s o Υ x₀ δ
  pos : 0 < ε
  small : 2 * (ε : ℝ) < min π I.modulus
  lt : (ε : ℝ) < r₁
  cov : ∀ ζ : ℂ, ‖ζ + (c : ℝ)‖ < 2 * (ε : ℝ) → ζ ∈ Υ '' ball (x₀ : ℂ) δ
  flat : ∃ v : ℝ, (∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v) ∧
    ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x = v

/-- **Rational charts.** At a point with a chart and with constant data there is a chart of the countable family, with a fitting half disc. -/
theorem exists_fit (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hr : Rn p I r) (hv : o.valid)
    (ha : o.a = r.atCut (refWord p I) s) (hr₁ : 0 < r₁) (hc : IsCht p I r s o Υ x₁ δ) (hx0 : x₁ ≠ 0) (hV1 : (o.lift x₁).im ≠ r.V 0 s)
    (hV2 : (o.lift x₁).im ≠ r.V 0 s + 2 * π) (hoff : OffT r s (radialCoverInv r.W s (capT o x₁))) :
    ∃ x0 d0 x' d' c ε : ℚ, Fit p I r₁ r s o (upsAt p I r s o x0 d0) x' d' c ε ∧ |x₁ - x'| < d' ∧
      ‖upsAt p I r s o x0 d0 x₁ + (c : ℝ)‖ < ε := by
  have hδ := hc.cht.pos
  -- the rational chart
  obtain ⟨d0, a1, a2⟩ := exists_rat_btwn (show (0:ℝ) < δ / 2 by linarith)
  obtain ⟨x0, a3, a4⟩ := exists_rat_btwn (show x₁ - d0 / 2 < x₁ by linarith)
  have a5 : |(x0 : ℝ) - x₁| < d0 / 2 := by rw [abs_lt]; constructor <;> linarith
  set Υ' := upsAt p I r s o x0 d0 with hΥ
  have h0 : IsCht p I r s o Υ' x0 d0 := Classical.epsilon_spec (p := fun Υ => IsCht p I r s o Υ x0 d0) ⟨Υ, hc.shrink a1 (by linarith)⟩
  have h1 : IsCht p I r s o Υ' x₁ (d0 / 2) := h0.shrink (by linarith) (by rw [abs_sub_comm]; linarith)
  obtain ⟨δ', ⟨b1, b2⟩, η, hη, v, hw, hb⟩ := const_near hp hI hs ht hr hv ha h1 hx0 hV1 hV2 hoff
  -- the rational disc
  obtain ⟨d', c1, c2⟩ := exists_rat_btwn (show (0:ℝ) < δ' / 2 by linarith)
  obtain ⟨x', c3, c4⟩ := exists_rat_btwn (show x₁ - d' / 2 < x₁ by linarith)
  have c5 : |(x' : ℝ) - x₁| < d' / 2 := by rw [abs_lt]; constructor <;> linarith
  have h2 : IsCht p I r s o Υ' x' d' := h1.shrink c1 (by linarith)
  have hmem : (x₁ : ℂ) ∈ ball ((x' : ℝ) : ℂ) (d' : ℝ) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; linarith
  have hop : IsOpen (Υ' '' ball ((x' : ℝ) : ℂ) (d' : ℝ)) := N24_3Fin.isOpen_image isOpen_ball h2.cht.diff h2.cht.inj
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 hop _ (mem_image_of_mem Υ' hmem)
  have hreal : Υ' x₁ = (((Υ' x₁).re : ℝ) : ℂ) := Complex.ext rfl (by simp [h1.cht.real x₁ (by simpa using h1.cht.pos)])
  -- the rational half disc
  have hmod : 0 < min π I.modulus := lt_min Real.pi_pos hI.2.2.2.1
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn (show (0:ℝ) < min (min (ρ / 4) (η / 4)) (min r₁ (min π I.modulus / 2)) from
    lt_min (lt_min (by linarith) (by linarith)) (lt_min hr₁ (by linarith)))
  have e3 : (ε : ℝ) < ρ / 4 := e2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e4 : (ε : ℝ) < η / 4 := e2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e5 : (ε : ℝ) < r₁ := e2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : (ε : ℝ) < min π I.modulus / 2 := e2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, f1, f2⟩ := exists_rat_btwn (show -(Υ' x₁).re - ε < -(Υ' x₁).re by linarith)
  have f3 : ‖Υ' x₁ + (c : ℝ)‖ < ε := by
    rw [hreal, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  refine ⟨x0, d0, x', d', c, ε, ⟨h2, by exact_mod_cast e1, by linarith, e5, fun ζ hζ => hρ' ?_, v, fun x hx => hw x ?_, fun x hx => ?_⟩,
    by rw [abs_sub_comm]; linarith, f3⟩
  · rw [mem_ball, dist_eq_norm, show ζ - Υ' x₁ = (ζ + (c : ℝ)) - (Υ' x₁ + (c : ℝ)) by ring]
    have := norm_sub_le (ζ + ((c : ℝ) : ℂ)) (Υ' x₁ + ((c : ℝ) : ℂ))
    linarith
  · have := abs_sub_le x (x' : ℝ) x₁; linarith
  · rw [(N79_1PosSta.edgeSteps_spec p I c ε).2 x hx]
    refine hb _ ?_
    have g1 : max ((c:ℝ) - 2 * ε) (min (c + 2 * ε) (-x)) ∈ Icc ((c:ℝ) - 2 * ε) (c + 2 * ε) :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    rw [abs_lt]; constructor <;> linarith [g1.1, g1.2]

/-- The path of a cap misses a given real point. -/
theorem cut_avoid {q b C : ℝ} {J : Measure DiskPair} (hq : flowing q) (hv : o.valid) (hg : o.graph q b C J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) J) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ y ∂J, pt (x : ℂ) ∉ (o.cut y.1).trace := by
  have hleg := N24_1.opening_word_legal hv
  refine cap_transfer (Z := fun z => pt (x : ℂ) ∉ z.1.trace) hq hv hg hm ?_
  have h2 := N65_1Fin.ArmS.avoid_ae hq hleg hx
  rw [← N15_6.paired_fst hq.1 hleg.1] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2, N37_4Fin.path_offl hq (N5_2.ready_of_legal hleg),
    N4_1.ae_paired_geom hq.1 hleg.1] with k k1 k2 k3
  exact fun h => k1 (sub_trace (through_piece k2.1 k3.1 hv.2.1).2 h)

theorem reg_ae {q C : ℝ} {L : CircleWord → Measure DiskPair} (hq : 0 < q) (hL : DiskKernels q 0 C L) (hv : o.valid) :
    ∀ᵐ x ∂L o.a, N24_1Fin.Reg o x.1 := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hv.1
  refine ae_of_ae_map (f := Prod.fst) (p := fun r => N24_1Fin.Reg o r) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ hv.1.1).1.1]
  exact (N24_2Fin.ae_rg (μ := 0/Real.sqrt q) hq hε hcl).mono fun r hr => hr.reg rfl

/-- The path of the cap runs near the time `t` along an edge line of the disk field `φ`. -/
def CapRun (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (r : Radial) (s : ℝ≥0) (o : Opening) (φ : DiskField) (r' : Radial) (t m₁ m₂ : ℝ) : Prop :=
  ∃ (Υ : ℂ → ℂ) (x' δ' : ℝ), IsCht p I r s o Υ x' δ' ∧ ∃ c ε y : ℚ, OkT p I r₁ c ε y ∧ ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ m₁ < t₁ ∧ t₁ < t ∧ t < t₂ ∧
    t₂ < m₂ ∧ t₂ ≤ 1 ∧ (∀ u ∈ Icc t₁ t₂, capP o r' u ∈ ball (x' : ℂ) δ' ∧ 0 ≤ (capP o r' u).im) ∧
    (Curve.ofFun fun u => pt (Υ (capP o r' (t₁ + (t₂ - t₁) * u)))).subarc (rdr p I c ε y (readHalf p I c ε φ))

/-- **The contacts of the path of a cap.** -/
theorem cap_contact (h1 : ContactStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels p.q 0 (refC p) L) (hr : Rn p I r) (hv : o.valid) (ha : o.a = r.atCut (refWord p I) s) (hr₁ : 0 < r₁) :
    ∀ᵐ y ∂L o.a, N24_1Fin.Reg o y.1 ∧ ∀ φ : DiskField, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ = y.2 →
      ∀ (x₁ δ : ℝ) (Υ : ℂ → ℂ), IsCht p I r s o Υ x₁ δ → x₁ ≠ 0 → OffT r s (radialCoverInv r.W s (capT o x₁)) →
        ∀ t ∈ Ioo (0:ℝ) 1, capP o y.1 t = x₁ → ∀ m₁ m₂ : ℝ, m₁ < t → t < m₂ → CapRun p I r₁ r s o φ y.1 t m₁ m₂ := by
  have hg := N24_1.diskGraph_of_diskSurvival hp.1.1 hv (N24_1.diskSurvival_of_diskKernels hp.1.1 hL hv.1)
  have hm := read_meas hp.1.1 hL hv
  have hall : ∀ᵐ y ∂L o.a, ∀ x0 d0 x' d' c ε : ℚ, Fit p I r₁ r s o (upsAt p I r s o x0 d0) x' d' c ε →
      ∀ φ : DiskField, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ = y.2 →
        Hitf p I r₁ (upsAt p I r s o x0 d0) x' d' c ε (readHalf p I c ε φ) (o.cut y.1) := by
    refine ae_all_iff.2 fun x0 => ae_all_iff.2 fun d0 => ae_all_iff.2 fun x' => ae_all_iff.2 fun d' => ae_all_iff.2 fun c =>
      ae_all_iff.2 fun ε => ?_
    by_cases h : Fit p I r₁ r s o (upsAt p I r s o x0 d0) x' d' c ε
    · obtain ⟨v, hw, hb⟩ := h.flat
      exact (hits_ae h1 hp hv hg hm h.cht h.pos h.small h.lt h.cov hw hb).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' h
  set m : ℝ := (o.inv (cis (r.V 0 s))).re with hmd
  have hmiss : ∀ᵐ y ∂L o.a, m ≠ 0 → pt (m : ℂ) ∉ (o.cut y.1).trace := by
    by_cases h : m = 0
    · exact Eventually.of_forall fun y h' => absurd h h'
    · exact (cut_avoid hp.1 hv hg hm h).mono fun y hy _ => hy
  filter_upwards [hall, hmiss, reg_ae hp.1.1 hL hv] with y y1 y2 y3
  refine ⟨y3, fun φ hφ x₁ δ Υ hc hx0 hoff t ht' hcap m₁ m₂ hm₁ hm₂ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := capP_facts hv y3
  have hR := hv.2.1
  have hxR : |x₁| < o.R := by
    have := hc.sub x₁ (mem_ball_self hc.cht.pos)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hz : 0 < o.z.im := by linarith [hv.2.2.1]
  -- the contact is not at the mark
  have hcut : o.cut y.1 = Curve.ofFun fun t => pt (capP o y.1 t) := rfl
  have hF : ContinuousOn (fun t => pt (capP o y.1 t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn g1
  have hin : pt (x₁ : ℂ) ∈ (o.cut y.1).trace := by
    obtain ⟨ψ, -, -, k3, -, -, -, k6⟩ := N11_1FinFin.clock_exists hF
    have mt := Ioo_subset_Icc_self ht'
    exact ⟨ψ t, k3 mt, by rw [hcut, k6 t mt, hcap]⟩
  have hmark : ∀ n : ℤ, (o.lift x₁).im ≠ r.V 0 s + n * (2 * π) := fun n e => by
    have h3 : (x₁ : ℂ) ∈ ball (0 : ℂ) (3 * o.R) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h4 := capT_exp hv h3
    rw [capT_real hv (by linarith), e] at h4
    have h5 : o.f x₁ = cis (r.V 0 s) := by
      rw [← h4]; unfold cis
      rw [show Complex.I * ((r.V 0 s + n * (2 * π) : ℝ) : ℂ) = ((r.V 0 s : ℝ) : ℂ) * Complex.I + n * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h6 : m = x₁ := by
      rw [hmd, ← h5, (N29_1.opening_inv_f_real o hz x₁).2]
      simp
    exact y2 (h6 ▸ hx0) (h6 ▸ hin)
  obtain ⟨x0, d0, x', d', c, ε, hfit, h3, h4⟩ := exists_fit hp hI hs ht hr hv ha hr₁ hc hx0 (by simpa using hmark 0) (by simpa using hmark 1) hoff
  obtain ⟨z, hz', t₁, t₂, k⟩ := param_hit g1 hfit.cht.cht (y1 x0 d0 x' d' c ε hfit φ hφ) ht' hcap (by rw [g2]; exact_mod_cast hx0.symm)
    (fun e => by rw [e, Complex.norm_real, Real.norm_eq_abs] at g3; linarith) h3 h4 hm₁ hm₂
  exact ⟨_, _, _, hfit.cht, c, ε, z, hz', t₁, t₂, k⟩

end IGBlueprint.Lib.N79_1Fed
