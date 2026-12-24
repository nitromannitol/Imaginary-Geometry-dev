import IGBlueprint.Lib.N79_1FedPtdDch

/-!
# `DoorRun` of node 79.1: contacts of the path of a cap, read in the door

`door_spot_ae`: near a point of the cap with constant data `val` the path of the cap runs at its contacts, in the coordinate of the door, along lines of the field in the door; and this
field has each almost sure property of the field with the constant `val`. The proof is that of `spot_ae`, with the chart `Ψ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Fed.Cha IGBlueprint.Lib.N79_1Fed.Taf
open IGBlueprint.AnnularCut (halfDisc)

variable {q st val c ε c' ε' x₁ δ C : ℝ} {o : Opening} {f Υ Ψ : ℂ → ℂ} {a : ℂ → ℝ}

theorem door_spot_ae (hq : flowing q) {J : Measure DiskPair} (hv : o.valid) (hg : o.graph q 0 C J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q 0 C x.2)) J) (hs : o.a.strength q = st) (hcal : o.calibration q 0 C = 0)
    (hf : Into c ε f a) (L : DoorCh o c ε f Υ Ψ x₁ δ) (hε : 0 < ε') (hcov : ∀ ζ : ℂ, ‖ζ + c'‖ < 2 * ε' → ζ ∈ Ψ '' ball (x₁ : ℂ) δ)
    (hw : ∀ x : ℝ, |x - x₁| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = val) {P : Fld (halfDisc c' ε') → Prop}
    (hP : ∀ᵐ h ∂(Taf.flat val).law, P (restrictField (halfDisc c' ε') h)) {F : ℚ → Fld (halfDisc c' ε') → Curve}
    (hF : ∀ y : ℚ, |(y : ℝ) - c'| < ε' → ((Taf.flat val).word q (-(y : ℝ)) 0).ready → Reads q (Taf.flat val) c' ε' y (F y)) :
    ∀ᵐ x ∂J, P (discRead q st c' ε' f a x.2) ∧ Hitg q val Ψ x₁ δ c' ε' (fun y => F y (discRead q st c' ε' f a x.2)) (o.cut x.1) := by
  obtain ⟨A, a1, a2, a3⟩ := exists_turn L.good
  set Φ := bk Ψ x₁ δ with hΦ
  set a' : ℂ → ℝ := fun ζ => -A (bk Ψ x₁ δ ζ) with ha
  have hB : Back Ψ Φ a' x₁ δ c' ε' := exists_back L.good a1 a2 a3 hε hcov
  have hfd : ∀ φ, discRead q st c' ε' f a φ = coordField (halfDisc c' ε') Φ a' (chi q) (o.localField q 0 C φ) :=
    L.field hv hf hs hcal a1 a2 a3 hε hcov
  have hleg := N24_1.opening_word_legal hv
  obtain ⟨-, w2, -⟩ := N79_1FedCon.steps_word hq hleg
  have k1 : ∀ᵐ k ∂paired q o.word, P (coordField (halfDisc c' ε') Φ a' (chi q) k.2) := by
    refine ae_of_ae_map (f := Prod.snd) (p := fun g : HField => P (coordField (halfDisc c' ε') Φ a' (chi q) g)) measurable_snd.aemeasurable ?_
    rw [w2]
    exact N79_1FedCon.law_transfer (P := P) (N79_1FedCon.stepsOf_valid q o.word) flat_valid L.good.cht hB
      (fun x hx => ⟨fun h => (hw x hx).2.1 (N42_1Fin.breaks_iff.1 h), (hw x hx).2.2⟩) (fun _ _ => rfl) hP
  have k2 := N79_1FedCon.contactStep q hq o.word hleg (Taf.flat val) flat_valid val (fun _ _ => rfl) Ψ Φ a' x₁ δ c' ε' L.good.cht hB hw F hF
  -- the inverse of the chart
  obtain ⟨g1, g2, g3⟩ := N79_1FedCon.back_conf L.good.cht hB
  have hsub : ∀ ζ ∈ points (halfDisc c' ε'), ‖ζ + c'‖ < 2 * ε' ∧ 0 < ζ.im := fun ζ hζ => by
    have := N79_1FedCon.mem_disc.1 hζ
    exact ⟨by linarith [this.2], this.1⟩
  have hR := hv.2.1
  have hmap : MapsTo Φ (points (halfDisc c' ε')) (points (hCap (2*o.R))) := fun ζ hζ => by
    obtain ⟨z, hz, e⟩ := hB.cov ζ (hsub ζ hζ).1
    have h4 : Φ ζ = z := by rw [← e]; exact hB.left z hz
    have h5 := L.cap.sub z hz
    refine N24_1Fin.mem_hCap.2 ⟨g3 ζ (hsub ζ hζ).1 (hsub ζ hζ).2, ?_⟩
    rw [h4]; linarith
  have hac : ContinuousOn (fun ζ => -chi q * a' ζ) (points (halfDisc c' ε')) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => N79_1FedCon.mem_disc.2 ⟨(hsub ζ hζ).2, (hsub ζ hζ).1⟩)
  have hrest : ∀ g : HField, coordField (halfDisc c' ε') Φ a' (chi q) (restrictField (hCap (2*o.R)) g) = coordField (halfDisc c' ε') Φ a' (chi q) g :=
    fun g => N27_1.pullAdd_restrict_input (fun z hz => (N24_1Fin.mem_hCap.1 hz).1) (g1.mono fun ζ hζ => (hsub ζ hζ).1)
      (g2.mono fun ζ hζ => (hsub ζ hζ).1) hmap hac g
  set Z : Curve × Fld (hCap (2*o.R)) → Prop := fun z => P (coordField (halfDisc c' ε') Φ a' (chi q) z.2) ∧
    Hitg q val Ψ x₁ δ c' ε' (fun y => F y (coordField (halfDisc c' ε') Φ a' (chi q) z.2)) z.1 with hZ
  have h5 : ∀ᵐ k ∂paired q o.word, Z (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2) := by
    filter_upwards [k1, k2, N37_4Fin.path_offl hq (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hq.1 hleg.1] with k k1 k2 k3 k4
    show P (coordField _ Φ a' (chi q) (restrictField _ k.2)) ∧ Hitg q val Ψ x₁ δ c' ε' (fun y => F y (coordField _ Φ a' (chi q) (restrictField _ k.2))) _
    rw [hrest]
    obtain ⟨h6, h7⟩ := through_piece k3.1 k4.1 hR
    refine ⟨k1, hitg_sub h6 k3.1 h7 L.good.cht fun τ hτ x₁ h8 h9 h10 => ?_⟩
    obtain ⟨y, y1, y2, rest⟩ := k2 τ hτ x₁ h8 h9 h10
    exact ⟨y, ⟨y1, y2⟩, rest⟩
  filter_upwards [cap_transfer (Z := Z) hq hv hg hm h5] with x hx
  rw [hfd x.2]; exact hx

/-- A small half disc in the door, with constant data, and the chart of the cap over it. -/
structure DSpot (q ρ : ℝ) (o : Opening) (c ε : ℝ) (f : ℂ → ℂ) (i : Fin 4) (c' ε' : ℝ) (Υ Ψ : ℂ → ℂ) (x₁ δ : ℝ) : Prop where
  chart : DoorCh o c ε f Υ Ψ x₁ δ
  pos : 0 < ε'
  cov : ∀ ζ : ℂ, ‖ζ + c'‖ < 2 * ε' → ζ ∈ Ψ '' ball (x₁ : ℂ) δ
  data : ∀ x : ℝ, |x - x₁| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = vals q ρ i

variable {ρ ξ x₀ : ℝ}

/-- **Around a point of the flat side there is a rational half disc with a chart.** -/
theorem exists_dspot (hv : o.valid) (hf : Into c ε f a) (hx : |x₀| < o.R) (hξ : capT o x₀ = f ξ) (hξc : |ξ + c| < ε) {i : Fin 4}
    (h : ∀ᶠ x : ℝ in 𝓝 x₀, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = vals q ρ i) :
    ∃ c' ε' : ℚ, (0:ℝ) < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε ∧ |ξ + c'| < ε' ∧ ∃ Υ Ψ x₁ δ, DSpot q ρ o c ε f i c' ε' Υ Ψ x₁ δ := by
  obtain ⟨Υ, δ₀, hc₀⟩ := exists_cap hv hx
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 h
  have hδ₀ := hc₀.good.cht.pos
  have hc := hc₀.shrink (lt_min hδ₀ hη) (min_le_left _ _)
  have hm0 : (x₀ : ℂ) ∈ ball (x₀ : ℂ) (min δ₀ η) := mem_ball_self (lt_min hδ₀ hη)
  have hξm : (ξ : ℂ) ∈ ball ((-c : ℝ) : ℂ) (2 * ε) := N79_1Fed.Cha.real_mem.2 (by rw [sub_neg_eq_add]; linarith [abs_nonneg (ξ + c)])
  obtain ⟨Ψ, δ, hδ, hle, L, e⟩ := exists_doorCh hf.good hc hξm (by rw [hc.eq _ hm0 (by simp), hξ])
  have hmem : (x₀ : ℂ) ∈ ball (x₀ : ℂ) δ := mem_ball_self hδ
  have hop : IsOpen (Ψ '' ball (x₀ : ℂ) δ) := N24_3Fin.isOpen_image isOpen_ball L.good.cht.diff L.good.cht.inj
  obtain ⟨σ, hσ, hσ'⟩ := Metric.isOpen_iff.1 hop _ (mem_image_of_mem Ψ hmem)
  obtain ⟨ε', e1, e2⟩ := exists_rat_btwn (show (0:ℝ) < min (σ / 4) ((ε - |ξ + c|) / 2) from lt_min (by linarith) (by linarith))
  have e3 := e2.trans_le (min_le_left _ _)
  have e4 := e2.trans_le (min_le_right _ _)
  obtain ⟨c', f1, f2⟩ := exists_rat_btwn (show -ξ - ε' < -ξ by linarith)
  have f3 : |ξ + c'| < ε' := by rw [abs_lt]; constructor <;> linarith
  refine ⟨c', ε', e1, ?_, f3, Υ, Ψ, x₀, δ, L, e1, fun ζ hζ => hσ' ?_, fun x hx => h1 ?_⟩
  · have := abs_sub (ξ + c') (ξ + c)
    rw [add_sub_add_left_eq_sub] at this
    linarith
  · rw [mem_ball, dist_eq_norm, e, show ζ - ξ = (ζ + (c' : ℝ)) - ((ξ + c' : ℝ) : ℂ) by push_cast; ring]
    have := norm_sub_le (ζ + ((c' : ℝ) : ℂ)) ((ξ + c' : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · rw [Real.dist_eq]; exact hx.trans_le (hle.trans (min_le_right _ _))

/-- The chart of a spot reads the contact. -/
theorem DSpot.reads {i : Fin 4} (S : DSpot q ρ o c ε f i c' ε' Υ Ψ x₁ δ) (hv : o.valid) (hx : |x₀| < o.R) (hξ : capT o x₀ = f ξ)
    (h : |ξ + c'| < ε') : |x₀ - x₁| < δ ∧ Ψ x₀ = ξ := by
  have hG := S.chart.good
  obtain ⟨z, hz, e⟩ := S.cov ξ (by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith [S.pos])
  have h0 : z.im = 0 := good_real hG hz (by rw [e]; simp)
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
  have h2 := S.chart.cap.eq z hz h0.ge
  rw [← S.chart.comp z hz, e] at h2
  have h3 := S.chart.cap.sub z hz
  rw [hzr] at h2 h3 hz e
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 : x₀ = z.re := capT_inj_real hv hx h3 (hξ.trans h2)
  rw [h4]
  exact ⟨N79_1Fed.Cha.real_mem.1 hz, e⟩

end IGBlueprint.Lib.N79_1FedPtd
