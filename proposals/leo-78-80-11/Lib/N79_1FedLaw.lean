import IGBlueprint.Lib.N79_1FedRdr
import IGBlueprint.Lib.N79_1FedConFld
import IGBlueprint.Lib.N79_1FedNea
import IGBlueprint.Lib.N79_1CloPts
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N65_1FinArmAvo
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N65_4FinT8
import IGBlueprint.Lib.N35_3FinZerCut
import IGBlueprint.Lib.N24_1MeasurableCut

/-!
# `follows_edge` of node 79.1: the contacts of the path of a cap

`cap_transfer`: almost sure properties of the stopped chordal pair hold for the path and the field of a cap. `hits_ae`: from `ContactStep`, the
contacts of the path of a cap in one chart, for the disk field read in one half disc of the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {c ε : ℚ} {o : Opening} {Υ : ℂ → ℂ} {x₀ δ : ℝ} {r : Radial} {s : ℝ≥0}

/-- The curve `C` runs, in the coordinate `Υ`, near each contact in the half disc along an edge line of the field `f`. -/
def Hitf (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (Υ : ℂ → ℂ) (x₀ δ : ℝ) (c ε : ℚ) (f : Fld (halfDisc c ε)) (C : Curve) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, C.run τ = pt x₁ → |x₁ - x₀| < δ → ‖Υ x₁ + (c : ℝ)‖ < ε →
    ∃ y : ℚ, OkT p I r₁ c ε y ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ 1 ∧ Runs Υ x₀ δ C (rdr p I c ε y f) u v

theorem sub_trace {a b : Curve} (h : a.subarc b) : a.trace ⊆ b.trace := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  rw [N15_1.trace_part b hu.1 hv.1 hv.2]
  exact image_mono (Icc_subset_Icc hu.1 hv.2)

theorem circle_closed (R : ℝ) : IsClosed (outerCircle R) := by
  unfold outerCircle
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

/-- A simple curve from 0, stopped at a circle, is a piece of positive length. -/
theorem through_piece {C : Curve} {R : ℝ} (hC : C.Simple) (h0 : C.run 0 = pt 0) (hR : 0 < R) :
    (C.through (outerCircle R)).Simple ∧ (C.through (outerCircle R)).subarc C := by
  have h1 : 0 < C.firstTime (outerCircle R) := N27_4.firstTime_pos (circle_closed R) (by
    rw [h0]; exact fun h => h ⟨0, mem_ball_self hR, rfl⟩)
  have h2 := N37_3.firstTime_mem C (outerCircle R)
  have h3 : C.through (outerCircle R) = C.part 0 (C.firstTime (outerCircle R)) := by
    have h4 := N65_4Fin.through_part C (outerCircle R) (t := 1) ⟨zero_le_one, le_rfl⟩
    rwa [N1_1.part_zero_one, mul_one] at h4
  rw [h3]
  exact ⟨N4_5B.simple_part hC le_rfl h1 h2.2, 0, ⟨le_rfl, zero_le_one⟩, _, ⟨h2.1, h2.2⟩, rfl⟩

theorem hits_sub {K N : Curve} {f : Fld (halfDisc c ε)} (hK : K.Simple) (hN : N.Simple) (hKN : K.subarc N) (hC : Cht Υ x₀ δ)
    (h : Hitf p I r₁ Υ x₀ δ c ε f N) : Hitf p I r₁ Υ x₀ δ c ε f K := by
  intro τ hτ x₁ h1 h2 h3
  obtain ⟨σ, hσ, hrun, hback⟩ := N79_1Pos.time_in hK hN le_rfl hτ.1 hτ.2 le_rfl (by rwa [N1_1.part_zero_one])
  obtain ⟨y, hy, u, v, u0, u1, v1, v2, hin, hsub⟩ := h σ hσ x₁ (by rw [hrun, h1]) h2 h3
  obtain ⟨a, b, a0, a1, b1, b2, hab⟩ := hback u v u0 u1 v1 v2
  have huv := u1.trans v1
  have hKin : ∀ t ∈ Icc a b, ∃ z ∈ ball (x₀ : ℂ) δ, 0 ≤ z.im ∧ K.run t = pt z := fun t ht => by
    have h4 : K.run t ∈ (K.part a b).trace := by rw [N15_1.trace_part K a0 (a1.trans b1).le b2]; exact ⟨t, ht, rfl⟩
    have h5 := sub_trace hab h4
    rw [N15_1.trace_part N u0 huv.le v2] at h5
    obtain ⟨t', ht', e⟩ := h5
    rw [← e]; exact hin t' ht'
  refine ⟨y, hy, a, b, a0, a1, b1, b2, hKin, N63_1Fin.subarc_trans (N60_1Fin.subarc_map hab ?_) hsub⟩
  rw [N15_1.trace_part N u0 huv.le v2]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz, -, e⟩ := hin t ht
  rw [e]
  refine ContinuousAt.continuousWithinAt ?_
  have h6 : ContinuousAt Υ z := hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
  exact OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp h6)

/-- The path and the field of a cap are read measurably. -/
theorem read_meas {q C : ℝ} {L : CircleWord → Measure DiskPair} (hq : 0 < q) (hL : DiskKernels q 0 C L) (hv : o.valid) :
    AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q 0 C x.2)) (L o.a) := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hv.1
  have h1 : ∀ᵐ x ∂L o.a, N24_1Fin.Reg o x.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => N24_1Fin.Reg o r) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ hv.1.1).1.1]
    exact (N24_2Fin.ae_rg (μ := 0/Real.sqrt q) hq hε hcl).mono fun r hr => hr.reg rfl
  refine ⟨fun x => (N24_1.cutM o x.1, o.localField q 0 C x.2),
    ((N24_1.measurable_cutM o).comp measurable_fst).prodMk ((N35_3Zer.measurable_localField hv q C).comp measurable_snd), ?_⟩
  filter_upwards [h1] with x hx
  exact Prod.ext (N24_1.cutM_eq hv.2.1 hv.2.2.1 hx.valid hx.life hx.cont hx.zero) rfl

/-- **The transfer** from the stopped chordal pair to the cap. -/
theorem cap_transfer {q b C : ℝ} {J : Measure DiskPair} (hq : flowing q) (hv : o.valid) (hg : o.graph q b C J)
    (h2 : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) J) {Z : Curve × Fld (hCap (2*o.R)) → Prop} (hZ : ∀ᵐ k ∂paired q o.word, Z (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2)) :
    ∀ᵐ y ∂J, Z (o.cut y.1, o.localField q b C y.2) := by
  have hleg := N24_1.opening_word_legal hv
  have : IsProbabilityMeasure (paired q o.word) := N4_1.isProbabilityMeasure_paired hq.1 hleg.1
  have hm : Measurable fun x : Curve × HField => (x.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) x.2) :=
    ((N2_9.measurable_through (circle_closed _)).comp measurable_fst).prodMk ((N79Transfer.measurable_restrict (fun z hz => (N24_1Fin.mem_hCap.1 hz).1)).comp measurable_snd)
  have h1 : ∀ᵐ z ∂o.reference q, Z z := by
    unfold Opening.reference
    exact N22_1Fin.ae_map_of_ae' hm (N37_4Fin.stdAe_std _) (N37_4Fin.stdAe_std _) hZ
  exact ae_of_ae_map h2 (hg.2.1.1.ae_le h1)

/-- The path of a cap is simple and misses the marks. -/
theorem cut_facts {q b C : ℝ} {J : Measure DiskPair} (hq : flowing q) (hv : o.valid) (hg : o.graph q b C J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) J) :
    ∀ᵐ y ∂J, (o.cut y.1).Simple ∧ ∀ m ∈ o.word.marks, m ≠ 0 → pt (m : ℂ) ∉ (o.cut y.1).trace := by
  have hleg := N24_1.opening_word_legal hv
  refine cap_transfer (Z := fun z => z.1.Simple ∧ ∀ m ∈ o.word.marks, m ≠ 0 → pt (m : ℂ) ∉ z.1.trace) hq hv hg hm ?_
  have h1 : ∀ᵐ k ∂paired q o.word, ∀ m ∈ o.word.marks, m ≠ 0 → pt (m : ℂ) ∉ k.1.trace := by
    refine (ae_ball_iff (N7_1H.finite_marks o.word).countable).2 fun m _ => ?_
    by_cases hm : m = 0
    · exact Eventually.of_forall fun _ h => absurd hm h
    · have h2 := N65_1Fin.ArmS.avoid_ae hq hleg hm
      rw [← N15_6.paired_fst hq.1 hleg.1] at h2
      exact (ae_of_ae_map measurable_fst.aemeasurable h2).mono fun k hk _ => hk
  filter_upwards [h1, N37_4Fin.path_offl hq (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hq.1 hleg.1] with k k1 k2 k3
  obtain ⟨h6, h7⟩ := through_piece k2.1 k3.1 hv.2.1
  exact ⟨h6, fun m hm h0 h => k1 m hm h0 (sub_trace h7 h)⟩

/-- **The contacts of the path of a cap** in one chart. -/
theorem hits_ae (h1 : ContactStep) (hp : p.good) {J : Measure DiskPair} (hv : o.valid) (hg : o.graph p.q 0 (refC p) J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField p.q 0 (refC p) x.2)) J)
    (hc : IsCht p I r s o Υ x₀ δ) (hε : 0 < ε) (hε2 : 2 * (ε : ℝ) < min π I.modulus) (hεr : (ε : ℝ) < r₁)
    (hcov : ∀ ζ : ℂ, ‖ζ + (c : ℝ)‖ < 2 * (ε : ℝ) → ζ ∈ Υ '' ball (x₀ : ℂ) δ) {v : ℝ}
    (hw : ∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v)
    (hb : ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x = v) :
    ∀ᵐ y ∂J, ∀ φ : DiskField, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ = y.2 →
      Hitf p I r₁ Υ x₀ δ c ε (readHalf p I c ε φ) (o.cut y.1) := by
  obtain ⟨Φ, a, hB, hf⟩ := hc.field c ε (by exact_mod_cast hε) hε2 hcov
  have hleg := N24_1.opening_word_legal hv
  have hk := h1 p.q hp.1 o.word hleg (I.edgeSteps p c ε) (N79_1PosSta.edgeSteps_spec p I c ε).1 v hb Υ Φ a x₀ δ c ε hc.cht hB hw
    (fun y => rdr p I c ε y) fun y h2 h3 => rdr_reads (r₁ := r₁) hp ⟨hε, hε2, hεr, h2, h3⟩
  have hs := N37_4Fin.path_offl hp.1 (N5_2.ready_of_legal hleg)
  -- the inverse of the chart
  obtain ⟨g1, g2, g3⟩ := N79_1FedCon.back_conf hc.cht hB
  have hsub : ∀ ζ ∈ points (halfDisc (c : ℝ) ε), ‖ζ + (c : ℝ)‖ < 2 * (ε : ℝ) ∧ 0 < ζ.im := fun ζ hζ => by
    have := N79_1FedCon.mem_disc.1 hζ
    have hε' : (0:ℝ) < ε := by exact_mod_cast hε
    exact ⟨by linarith [this.2], this.1⟩
  have hR := hv.2.1
  have hmap : MapsTo Φ (points (halfDisc (c : ℝ) ε)) (points (hCap (2*o.R))) := fun ζ hζ => by
    obtain ⟨z, hz, e⟩ := hB.cov ζ (hsub ζ hζ).1
    have h4 : Φ ζ = z := by rw [← e]; exact hB.left z hz
    have h5 := hc.sub z hz
    refine N24_1Fin.mem_hCap.2 ⟨g3 ζ (hsub ζ hζ).1 (hsub ζ hζ).2, ?_⟩
    rw [h4]; linarith
  have hac : ContinuousOn (fun ζ => -chi p.q * a ζ) (points (halfDisc (c : ℝ) ε)) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => N79_1FedCon.mem_disc.2 ⟨(hsub ζ hζ).2, (hsub ζ hζ).1⟩)
  have hrest : ∀ g : HField, coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) (restrictField (hCap (2*o.R)) g) =
      coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) g := fun g =>
    N27_1.pullAdd_restrict_input (fun z hz => (N24_1Fin.mem_hCap.1 hz).1) (g1.mono fun ζ hζ => (hsub ζ hζ).1)
      (g2.mono fun ζ hζ => (hsub ζ hζ).1) hmap hac g
  have h5 : ∀ᵐ k ∂paired p.q o.word, (fun z : Curve × Fld (hCap (2*o.R)) =>
      Hitf p I r₁ Υ x₀ δ c ε (coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) z.2) z.1)
        (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2) := by
    filter_upwards [hk, hs, N4_1.ae_paired_geom hp.1.1 hleg.1] with k k1 k2 k3
    show Hitf p I r₁ Υ x₀ δ c ε (coordField _ Φ a (chi p.q) (restrictField _ k.2)) (k.1.through _)
    rw [hrest]
    obtain ⟨h6, h7⟩ := through_piece k2.1 k3.1 hR
    refine hits_sub h6 k2.1 h7 hc.cht fun τ hτ x₁ h8 h9 h10 => ?_
    obtain ⟨y, y1, y2, u, v, rest⟩ := k1 τ hτ x₁ h8 h9 h10
    exact ⟨y, ⟨hε, hε2, hεr, y1, y2⟩, u, v, rest⟩
  filter_upwards [cap_transfer (Z := fun z => Hitf p I r₁ Υ x₀ δ c ε (coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) z.2) z.1) hp.1 hv hg hm h5] with y hy φ hφ
  rw [hf φ, hφ]; exact hy

end IGBlueprint.Lib.N79_1Fed
