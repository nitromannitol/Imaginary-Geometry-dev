import IGBlueprint.Lib.N79_1FedZst

/-!
# `follows_edge` of node 79.1: the path of the first cap at its start

`begin_cap`: from `BeginStep`, the path of the first cap starts along the edge line of the disk field. `param_begin`, `piece_zero`: the same in the
clock of the cap, and the piece of the reference line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {r₁ x x₀ δ ε : ℝ} {r : Radial} {s τ : ℝ≥0} {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} {A L : Curve}
  {Pt : ℝ≥0 → ℂ}

/-- The field in the coordinate of the edge is read in the cap. -/
theorem coord_rest (hv : o.valid) (hc : IsCht p I r s o Υ x₀ δ) {c σ : ℝ} (hB : Back Υ Φ a x₀ δ c ε) (g : HField) :
    coordField (halfDisc c ε) Φ a σ (restrictField (hCap (2*o.R)) g) = coordField (halfDisc c ε) Φ a σ g := by
  obtain ⟨g1, g2, g3⟩ := N79_1FedCon.back_conf hc.cht hB
  have hsub : ∀ ζ ∈ points (halfDisc c ε), ‖ζ + c‖ < 2 * ε ∧ 0 < ζ.im := fun ζ hζ => by
    have := N79_1FedCon.mem_disc.1 hζ
    exact ⟨by linarith [this.2, hB.pos], this.1⟩
  have hR := hv.2.1
  have hmap : MapsTo Φ (points (halfDisc c ε)) (points (hCap (2*o.R))) := fun ζ hζ => by
    obtain ⟨z, hz, e⟩ := hB.cov ζ (hsub ζ hζ).1
    have h4 : Φ ζ = z := by rw [← e]; exact hB.left z hz
    have h5 := hc.sub z hz
    refine N24_1Fin.mem_hCap.2 ⟨g3 ζ (hsub ζ hζ).1 (hsub ζ hζ).2, ?_⟩
    rw [h4]; linarith
  have hac : ContinuousOn (fun ζ => -σ * a ζ) (points (halfDisc c ε)) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => N79_1FedCon.mem_disc.2 ⟨(hsub ζ hζ).2, (hsub ζ hζ).1⟩)
  exact N27_1.pullAdd_restrict_input (fun z hz => (N24_1Fin.mem_hCap.1 hz).1) (g1.mono fun ζ hζ => (hsub ζ hζ).1)
      (g2.mono fun ζ hζ => (hsub ζ hζ).1) hmap hac g

/-- **The start of the path of the first cap.** -/
theorem begin_cap (h1 : BeginStep) (hp : p.good) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p) L) (hv : o.valid)
    {c ε : ℚ} (hf : FitZ p I r₁ r o Υ δ c ε) :
    ∀ᵐ y ∂L o.a, N24_1Fin.Reg o y.1 ∧ ∀ φ : DiskField, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 0 φ = y.2 →
      ∃ v ∈ Ioc (0:ℝ) 1, Runs Υ 0 δ (o.cut y.1) (rdR p I c ε I.driver (readHalf p I c ε φ)) 0 v := by
  have hg := N24_1.diskGraph_of_diskSurvival hp.1.1 hv (N24_1.diskSurvival_of_diskKernels hp.1.1 hL hv.1)
  have hm := read_meas hp.1.1 hL hv
  have hleg := N24_1.opening_word_legal hv
  have hε : (0:ℝ) < ε := by exact_mod_cast hf.ok.pos
  obtain ⟨Φ, a, hB, hfl⟩ := hf.cht.field c ε hε hf.ok.small hf.cov
  have hk := h1 p.q hp.1 o.word hleg (I.edgeSteps p c ε) (N79_1PosSta.edgeSteps_spec p I c ε).1 (-lam p.q) (lam p.q) I.driver hf.edge
    Υ Φ a δ c ε hf.cht.cht hB (by have := hf.zero; rwa [Complex.ofReal_zero] at this) hf.ok.near hf.word hf.ok.ready _ (rdR_reads hp hf.ok)
  have h5 : ∀ᵐ k ∂paired p.q o.word, (fun z : Curve × Fld (hCap (2*o.R)) =>
      ∃ v ∈ Ioc (0:ℝ) 1, Runs Υ 0 δ z.1 (rdR p I c ε I.driver (coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) z.2)) 0 v)
        (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2) := by
    filter_upwards [hk, N37_4Fin.path_offl hp.1 (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hp.1.1 hleg.1] with k k1 k2 k3
    show ∃ v ∈ Ioc (0:ℝ) 1, Runs Υ 0 δ (k.1.through _) (rdR p I c ε I.driver (coordField _ Φ a (chi p.q) (restrictField _ k.2))) 0 v
    rw [coord_rest hv hf.cht hB]
    obtain ⟨v, hv', b1, b2⟩ := k1
    have hT := N37_3.firstTime_mem k.1 (outerCircle o.R)
    have hTv : k.1.firstTime (outerCircle o.R) * v ≤ v := mul_le_of_le_one_left hv'.1.le hT.2
    have e : (k.1.through (outerCircle o.R)).part 0 v = k.1.part 0 (k.1.firstTime (outerCircle o.R) * v) :=
      N65_4Fin.through_part k.1 (outerCircle o.R) ⟨hv'.1.le, hv'.2⟩
    have hsub : ((k.1.through (outerCircle o.R)).part 0 v).subarc (k.1.part 0 v) := by
      rw [e]; exact N79_1Pos.part_subarc _ le_rfl (mul_nonneg hT.1 hv'.1.le) hTv hv'.1
    have hin : ∀ t ∈ Icc (0:ℝ) v, ∃ z ∈ ball ((0:ℝ) : ℂ) δ, 0 ≤ z.im ∧ (k.1.through (outerCircle o.R)).run t = pt z := fun t ht => by
      have h4 : (k.1.through (outerCircle o.R)).run t ∈ ((k.1.through (outerCircle o.R)).part 0 v).trace := by
        rw [N15_1.trace_part _ le_rfl hv'.1.le hv'.2]; exact ⟨t, ht, rfl⟩
      have h6 := sub_trace hsub h4
      rw [N15_1.trace_part _ le_rfl hv'.1.le hv'.2] at h6
      obtain ⟨t', ht', e'⟩ := h6
      rw [← e']; exact b1 t' ht'
    refine ⟨v, hv', hin, N63_1Fin.subarc_trans (N60_1Fin.subarc_map hsub ?_) b2⟩
    rw [N15_1.trace_part _ le_rfl hv'.1.le hv'.2]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, -, e'⟩ := b1 t ht
    rw [e']
    refine ContinuousAt.continuousWithinAt ?_
    have h6 : ContinuousAt Υ z := hf.cht.cht.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
    exact OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp h6)
  filter_upwards [cap_transfer (Z := fun z => ∃ v ∈ Ioc (0:ℝ) 1, Runs Υ 0 δ z.1 (rdR p I c ε I.driver (coordField (halfDisc (c : ℝ) ε) Φ a (chi p.q) z.2)) 0 v)
    hp.1 hv hg hm h5, reg_ae hp.1.1 hL hv] with y hy hreg
  refine ⟨hreg, fun φ hφ => ?_⟩
  rw [hfl φ, hφ]; exact hy

/-- **The start in the clock of the function.** -/
theorem param_begin {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hC : Cht Υ x₀ δ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1)
    (h : Runs Υ x₀ δ (Curve.ofFun fun t => pt (γ t)) L 0 v) {m₂ : ℝ} (hm₂ : 0 < m₂) :
    ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ < m₂ ∧ t₂ ≤ 1 ∧ (∀ s ∈ Icc 0 t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im) ∧
      (Curve.ofFun fun u => pt (Υ (γ (0 + (t₂ - 0) * u)))).subarc L := by
  have hF : ContinuousOn (fun t => pt (γ t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hγ
  obtain ⟨φ, k1, k2, k3, k4, k5, -, k6⟩ := N11_1FinFin.clock_exists hF
  obtain ⟨hin, hsub⟩ := h
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ s in 𝓝[Icc 0 1] 0, φ s < v := (k2 0 m0).eventually_lt_const (by rw [k4]; exact hv.1)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨t₂, b1, b2⟩ := exists_between (show (0:ℝ) < min (min 1 m₂) ρ from lt_min (lt_min one_pos hm₂) hρ)
  have b3 := (b2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have b4 := (b2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have b5 := b2.trans_le (min_le_right _ _)
  have m2 : t₂ ∈ Icc (0:ℝ) 1 := ⟨b1.le, b3.le⟩
  have c2 : φ t₂ < v := hρ' ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos b1]; exact b5, m2⟩
  have hpt : ∀ s ∈ Icc 0 t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im := fun s hs => by
    have ms : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans m2.2⟩
    obtain ⟨z, z1, z2, z3⟩ := hin (φ s) ⟨(k3 ms).1, (k1 ms m2 hs.2).trans c2.le⟩
    rw [k6 s ms] at z3
    have := OnePoint.coe_injective z3
    rw [this]; exact ⟨z1, z2⟩
  refine ⟨t₂, b1, b4, b3.le, hpt, ?_⟩
  have e1 := part_clock (F := fun t => pt (γ t)) hF k1 k2 k3 k6 m0 m2 b1.le
  rw [k4] at e1
  have h3 : ((Curve.ofFun fun t => pt (γ t)).part 0 (φ t₂)).subarc ((Curve.ofFun fun t => pt (γ t)).part 0 v) :=
    N79_1Pos.part_subarc _ le_rfl (k3 m2).1 c2.le hv.1
  have hΥ : ∀ z ∈ ball (x₀ : ℂ) δ, ContinuousAt (fun x : Sph => pt (Υ (value x))) (pt z) := fun z hz =>
    OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp (hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)))
  have h4 := N60_1Fin.subarc_map (f := fun x : Sph => pt (Υ (value x))) h3 (by
    rw [N15_1.trace_part _ le_rfl hv.1.le hv.2]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, -, e⟩ := hin s hs
    rw [e]; exact (hΥ z hz).continuousWithinAt)
  have hγ' : ContinuousOn (fun w => pt (γ (0 + (t₂ - 0) * w))) (Icc 0 1) :=
    hF.comp (by fun_prop) fun w hw => ⟨(aff_in b1.le hw).1, (aff_in b1.le hw).2.trans m2.2⟩
  rw [e1, N47_2Fin.map_ofFun hγ' (by
    rintro _ ⟨w, hw, rfl⟩
    exact (hΥ _ (hpt _ (aff_in b1.le hw)).1).continuousWithinAt)] at h4
  exact N63_1Fin.subarc_trans h4 hsub

/-- A first piece of the path in radial time is a first piece of the line. -/
theorem piece_zero (hP : Rp I x r A τ Pt) {b : ℝ} (h0 : 0 < b) (hb : b < τ) : ∃ b' : ℝ, 0 < b' ∧ b' < 1 ∧
      A.part 0 b' = Curve.ofFun fun w => pt (Pt (b * w).toNNReal) := by
  have hτ : (0:ℝ) < τ := by exact_mod_cast hP.pos
  obtain ⟨ψ, k1, k2, k3, k4, k5, -, k6⟩ := N11_1FinFin.clock_exists hP.contI
  rw [← hP.eq] at k6
  have hinj : InjOn ψ (Icc 0 1) := fun y hy z hz e => hP.injI hy hz (by
    show pt (Pt (y.toNNReal * τ)) = pt (Pt (z.toNNReal * τ))
    rw [← k6 y hy, ← k6 z hz, e])
  have hm : StrictMonoOn ψ (Icc 0 1) := fun y hy z hz h => (k1 hy hz h.le).lt_of_ne fun e => h.ne (hinj hy hz e)
  have mb : b / τ ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hτ).2 (by linarith)⟩
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨ψ (b / τ), ?_, ?_, ?_⟩
  · have := hm m0 mb (by positivity); rwa [k4] at this
  · have := hm mb m1 ((div_lt_one hτ).2 hb); rwa [k5] at this
  · have h := part_clock hP.contI k1 k2 k3 (by rw [← hP.eq]; exact k6) m0 mb mb.1
    rw [← hP.eq, k4] at h
    rw [h]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun w hw => ?_
    show pt (Pt ((0 + (b / τ - 0) * w).toNNReal * τ)) = pt (Pt _)
    congr 2
    have h5 : 0 ≤ 0 + (b / τ - 0) * w := (aff_in mb.1 hw).1
    have h6 : 0 ≤ b * w := mul_nonneg h0.le hw.1
    rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ h5, Real.coe_toNNReal _ h6]
    field_simp
    ring

end IGBlueprint.Lib.N79_1Fed
