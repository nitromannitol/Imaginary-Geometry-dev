import IGBlueprint.Lib.N79_1FedTafLog
import IGBlueprint.Lib.N79_1FedTafSet
import IGBlueprint.Lib.N79_1FedTim
import IGBlueprint.Lib.N79_1FedConTop

/-!
# `follows_edge` of node 79.1: contacts of the path of a cap, in the coordinate of the cover

`Hitg`: at its contacts with the real line a curve runs along a line of the family `F`. `spot_ae`: this holds almost surely for the path of a cap near a
point with constant data, and the field, read in the cover, is there a good field of `fineSet`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)

variable {q st val c ε x₀ δ C : ℝ} {o : Opening} {Υ : ℂ → ℂ} {F : ℚ → Curve}

/-- At its contacts with the real line near `x₀` the curve `K`, read by `Υ`, runs along a line `F y`. -/
def Hitg (q val : ℝ) (Υ : ℂ → ℂ) (x₀ δ c ε : ℝ) (F : ℚ → Curve) (K : Curve) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, K.run τ = pt x₁ → |x₁ - x₀| < δ → ‖Υ x₁ + c‖ < ε →
    ∃ y : ℚ, (|(y : ℝ) - c| < ε ∧ ((flat val).word q (-(y : ℝ)) 0).ready) ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ 1 ∧ Runs Υ x₀ δ K (F y) u v

theorem hitg_sub {K N : Curve} (hK : K.Simple) (hN : N.Simple) (hKN : K.subarc N) (hC : Cht Υ x₀ δ) (h : Hitg q val Υ x₀ δ c ε F N) :
    Hitg q val Υ x₀ δ c ε F K := by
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

/-- **Contacts in the clock of the function.** -/
theorem hitg_param {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hC : Cht Υ x₀ δ)
    (hh : Hitg q val Υ x₀ δ c ε F (Curve.ofFun fun t => pt (γ t))) {t x₁ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : γ t = x₁) (h0 : γ 0 ≠ x₁)
    (h1 : γ 1 ≠ x₁) (hxδ : |x₁ - x₀| < δ) (hxε : ‖Υ x₁ + c‖ < ε) {m₁ m₂ : ℝ} (hm₁ : m₁ < t) (hm₂ : t < m₂) :
    ∃ y : ℚ, (|(y : ℝ) - c| < ε ∧ ((flat val).word q (-(y : ℝ)) 0).ready) ∧ ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ m₁ < t₁ ∧ t₁ < t ∧ t < t₂ ∧ t₂ < m₂ ∧ t₂ ≤ 1 ∧
      (∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im) ∧
      ∀ w₁ w₂ : ℝ, t₁ ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ t₂ → (Curve.ofFun fun u => pt (Υ (γ (w₁ + (w₂ - w₁) * u)))).subarc (F y) := by
  have hF : ContinuousOn (fun t => pt (γ t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hγ
  obtain ⟨φ, k1, k2, k3, k4, k5, -, k6⟩ := N11_1FinFin.clock_exists hF
  have mt : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have hrun : (Curve.ofFun fun t => pt (γ t)).run (φ t) = pt x₁ := by rw [k6 t mt, hx]
  have hτ : φ t ∈ Ioo (0:ℝ) 1 := by
    refine ⟨(k3 mt).1.lt_of_ne fun e => h0 ?_, (k3 mt).2.lt_of_ne fun e => h1 ?_⟩
    · have := k6 0 ⟨le_rfl, zero_le_one⟩
      rw [k4] at this
      exact OnePoint.coe_injective (this.symm.trans ((congrArg _ e).trans hrun))
    · have := k6 1 ⟨zero_le_one, le_rfl⟩
      rw [k5] at this
      exact OnePoint.coe_injective (this.symm.trans ((congrArg _ e.symm).trans hrun))
  obtain ⟨y, hy, u, v, u0, u1, v1, v2, hin, hsub⟩ := hh (φ t) hτ x₁ hrun hxδ hxε
  have hev : ∀ᶠ s in 𝓝 t, φ s ∈ Ioo u v := (k2.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually (Ioo_mem_nhds u1 v1)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t₁, a1, a2⟩ := exists_between (show max (max 0 m₁) (t - ρ) < t from max_lt (max_lt ht.1 hm₁) (by linarith))
  obtain ⟨t₂, b1, b2⟩ := exists_between (show t < min (min 1 m₂) (t + ρ) from lt_min (lt_min ht.2 hm₂) (by linarith))
  have a3 := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt a1)
  have a4 := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt a1)
  have a5 := (le_max_right _ _).trans_lt a1
  have b3 := (b2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have b4 := (b2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have b5 := b2.trans_le (min_le_right _ _)
  have m1 : t₁ ∈ Icc (0:ℝ) 1 := ⟨a3.le, a2.le.trans ht.2.le⟩
  have m2 : t₂ ∈ Icc (0:ℝ) 1 := ⟨ht.1.le.trans b1.le, b3.le⟩
  have c1 := hρ' (y := t₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c2 := hρ' (y := t₂) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hpt : ∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im := fun s hs => by
    have ms : s ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans hs.1, hs.2.trans m2.2⟩
    obtain ⟨z, z1, z2, z3⟩ := hin (φ s) ⟨c1.1.le.trans (k1 m1 ms hs.1), (k1 ms m2 hs.2).trans c2.2.le⟩
    rw [k6 s ms] at z3
    have := OnePoint.coe_injective z3
    rw [this]; exact ⟨z1, z2⟩
  refine ⟨y, hy, t₁, t₂, a3.le, a4, a2, b1, b4, b3.le, hpt, fun w₁ w₂ hw₁ h12 hw₂ => ?_⟩
  have n1 : w₁ ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans hw₁, h12.trans (hw₂.trans m2.2)⟩
  have n2 : w₂ ∈ Icc (0:ℝ) 1 := ⟨n1.1.trans h12, hw₂.trans m2.2⟩
  have e1 := part_clock (F := fun t => pt (γ t)) hF k1 k2 k3 k6 n1 n2 h12
  have h3 : ((Curve.ofFun fun t => pt (γ t)).part (φ w₁) (φ w₂)).subarc ((Curve.ofFun fun t => pt (γ t)).part u v) :=
    N79_1Pos.part_subarc _ (c1.1.le.trans (k1 m1 n1 hw₁)) (k1 n1 n2 h12) ((k1 n2 m2 hw₂).trans c2.2.le) (u1.trans v1)
  have hΥ : ∀ z ∈ ball (x₀ : ℂ) δ, ContinuousAt (fun x : Sph => pt (Υ (value x))) (pt z) := fun z hz =>
    OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp (hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)))
  have h4 := N60_1Fin.subarc_map (f := fun x : Sph => pt (Υ (value x))) h3 (by
    rw [N15_1.trace_part _ u0 (u1.trans v1).le v2]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, -, e⟩ := hin s hs
    rw [e]; exact (hΥ z hz).continuousWithinAt)
  have hγ' : ContinuousOn (fun w => pt (γ (w₁ + (w₂ - w₁) * w))) (Icc 0 1) :=
    hF.comp (by fun_prop) fun w hw => ⟨n1.1.trans (aff_in h12 hw).1, (aff_in h12 hw).2.trans n2.2⟩
  rw [e1, N47_2Fin.map_ofFun hγ' (by
    rintro _ ⟨w, hw, rfl⟩
    have := aff_in h12 hw
    exact (hΥ _ (hpt _ ⟨hw₁.trans this.1, this.2.trans hw₂⟩).1).continuousWithinAt)] at h4
  exact N63_1Fin.subarc_trans h4 hsub

/-- **The path of a cap near a point with constant data.** -/
theorem spot_ae (hq : flowing q) {J : Measure DiskPair} (hv : o.valid) (hg : o.graph q 0 C J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q 0 C x.2)) J) (hs : o.a.strength q = st) (hcal : o.calibration q 0 C = 0)
    (hc : CapCh o Υ x₀ δ) (hε : 0 < ε) (hcov : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x₀ : ℂ) δ)
    (hw : ∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = val) :
    ∀ᵐ x ∂J, logRead q st c ε x.2 ∈ fineSet q val c ε ∧
      Hitg q val Υ x₀ δ c ε (fun y => rdF q val c ε y (logRead q st c ε x.2)) (o.cut x.1) := by
  obtain ⟨A, a1, a2, a3⟩ := exists_turn hc.good
  set Φ := bk Υ x₀ δ with hΦ
  set a : ℂ → ℝ := fun ζ => -A (bk Υ x₀ δ ζ) with ha
  have hB : Back Υ Φ a x₀ δ c ε := exists_back hc.good a1 a2 a3 hε hcov
  have hf : ∀ φ, logRead q st c ε φ = coordField (halfDisc c ε) Φ a (chi q) (o.localField q 0 C φ) :=
    hc.field hv hs hcal a1 a2 (a3 x₀ (by simpa using hc.good.cht.pos)) hε hcov
  have hleg := N24_1.opening_word_legal hv
  obtain ⟨-, w2, -⟩ := N79_1FedCon.steps_word hq hleg
  have k1 : ∀ᵐ k ∂paired q o.word, coordField (halfDisc c ε) Φ a (chi q) k.2 ∈ fineSet q val c ε := by
    refine ae_of_ae_map (f := Prod.snd) (p := fun g : HField => coordField (halfDisc c ε) Φ a (chi q) g ∈ fineSet q val c ε) measurable_snd.aemeasurable ?_
    rw [w2]
    exact N79_1FedCon.law_transfer (P := fun g => g ∈ fineSet q val c ε) (N79_1FedCon.stepsOf_valid q o.word) flat_valid hc.good.cht hB
      (fun x hx => ⟨fun h => (hw x hx).2.1 (N42_1Fin.breaks_iff.1 h), (hw x hx).2.2⟩) (fun _ _ => rfl) (fineSet_spec hq).2.2
  have k2 := N79_1FedCon.contactStep q hq o.word hleg (flat val) flat_valid val (fun _ _ => rfl) Υ Φ a x₀ δ c ε hc.good.cht hB hw
    (fun y => rdF q val c ε y) fun y h2 h3 => rdF_reads hq h2 h3
  -- the inverse of the chart
  obtain ⟨g1, g2, g3⟩ := N79_1FedCon.back_conf hc.good.cht hB
  have hsub : ∀ ζ ∈ points (halfDisc c ε), ‖ζ + c‖ < 2 * ε ∧ 0 < ζ.im := fun ζ hζ => by
    have := N79_1FedCon.mem_disc.1 hζ
    exact ⟨by linarith [this.2], this.1⟩
  have hR := hv.2.1
  have hmap : MapsTo Φ (points (halfDisc c ε)) (points (hCap (2*o.R))) := fun ζ hζ => by
    obtain ⟨z, hz, e⟩ := hB.cov ζ (hsub ζ hζ).1
    have h4 : Φ ζ = z := by rw [← e]; exact hB.left z hz
    have h5 := hc.sub z hz
    refine N24_1Fin.mem_hCap.2 ⟨g3 ζ (hsub ζ hζ).1 (hsub ζ hζ).2, ?_⟩
    rw [h4]; linarith
  have hac : ContinuousOn (fun ζ => -chi q * a ζ) (points (halfDisc c ε)) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => N79_1FedCon.mem_disc.2 ⟨(hsub ζ hζ).2, (hsub ζ hζ).1⟩)
  have hrest : ∀ g : HField, coordField (halfDisc c ε) Φ a (chi q) (restrictField (hCap (2*o.R)) g) = coordField (halfDisc c ε) Φ a (chi q) g :=
    fun g => N27_1.pullAdd_restrict_input (fun z hz => (N24_1Fin.mem_hCap.1 hz).1) (g1.mono fun ζ hζ => (hsub ζ hζ).1)
      (g2.mono fun ζ hζ => (hsub ζ hζ).1) hmap hac g
  set Z : Curve × Fld (hCap (2*o.R)) → Prop := fun z => coordField (halfDisc c ε) Φ a (chi q) z.2 ∈ fineSet q val c ε ∧
    Hitg q val Υ x₀ δ c ε (fun y => rdF q val c ε y (coordField (halfDisc c ε) Φ a (chi q) z.2)) z.1 with hZ
  have h5 : ∀ᵐ k ∂paired q o.word, Z (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2) := by
    filter_upwards [k1, k2, N37_4Fin.path_offl hq (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hq.1 hleg.1] with k k1 k2 k3 k4
    show coordField _ Φ a (chi q) (restrictField _ k.2) ∈ _ ∧ Hitg q val Υ x₀ δ c ε (fun y => rdF q val c ε y (coordField _ Φ a (chi q) (restrictField _ k.2))) _
    rw [hrest]
    obtain ⟨h6, h7⟩ := through_piece k3.1 k4.1 hR
    refine ⟨k1, hitg_sub h6 k3.1 h7 hc.good.cht fun τ hτ x₁ h8 h9 h10 => ?_⟩
    obtain ⟨y, y1, y2, rest⟩ := k2 τ hτ x₁ h8 h9 h10
    exact ⟨y, ⟨y1, y2⟩, rest⟩
  filter_upwards [cap_transfer (Z := Z) hq hv hg hm h5] with x hx
  rw [hf x.2]; exact hx

end IGBlueprint.Lib.N79_1Fed.Taf
