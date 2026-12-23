import IGBlueprint.Lib.N79_1FedSnfRdr
import IGBlueprint.Lib.N79_1FedSnfCht
import IGBlueprint.Lib.N79_1FedTim

/-!
# Second line of node 79.1: the contacts of the path of a cap

`hits_ae`, `param_hit`: as in `N79_1FedLaw`, `N79_1FedTim`, for the readers `rdS` of the lines of angle `pathAngle p true` and the constant `refC p + p.d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {c ε : ℚ} {o : Opening} {Υ : ℂ → ℂ} {x₀ δ : ℝ} {r : Radial} {s : ℝ≥0}

/-- The curve `C` runs, in the coordinate `Υ`, near each contact in the half disc along an edge line of the field `f`. -/
def Hitf (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (Υ : ℂ → ℂ) (x₀ δ : ℝ) (c ε : ℚ) (f : Fld (halfDisc c ε)) (C : Curve) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, C.run τ = pt x₁ → |x₁ - x₀| < δ → ‖Υ x₁ + (c : ℝ)‖ < ε →
    ∃ y : ℚ, OkS p I r₁ c ε y ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ 1 ∧ N79_1Fed.Runs Υ x₀ δ C (rdS p I c ε y f) u v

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

/-- **The contacts of the path of a cap** in one chart. -/
theorem hits_ae (h1 : ContactStep) (hp : p.good) {J : Measure DiskPair} (hv : o.valid) (hg : o.graph p.q 0 (refC p + p.d) J)
    (hm : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField p.q 0 (refC p + p.d) x.2)) J)
    (hc : IsChS p I r s o Υ x₀ δ) (hε : 0 < ε) (hε2 : 2 * (ε : ℝ) < min π I.modulus) (hεr : (ε : ℝ) < r₁)
    (hcov : ∀ ζ : ℂ, ‖ζ + (c : ℝ)‖ < 2 * (ε : ℝ) → ζ ∈ Υ '' ball (x₀ : ℂ) δ) {v : ℝ}
    (hw : ∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v)
    (hb : ∀ x ∉ (stp p I c ε).changes, (stp p I c ε).value x = v) :
    ∀ᵐ y ∂J, ∀ φ : DiskField, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ = y.2 →
      Hitf p I r₁ Υ x₀ δ c ε (readHalf p I c ε φ) (o.cut y.1) := by
  obtain ⟨Φ, a, hB, hf⟩ := hc.field c ε (by exact_mod_cast hε) hε2 hcov
  have hleg := N24_1.opening_word_legal hv
  have hk := h1 p.q hp.1 o.word hleg (stp p I c ε) (stp_valid p I c ε) v hb Υ Φ a x₀ δ c ε hc.cht hB hw
    (fun y => rdS p I c ε y) fun y h2 h3 => rdS_reads (r₁ := r₁) hp ⟨hε, hε2, hεr, h2, h3⟩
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

/-- **Contacts in the clock of the function.** -/
theorem param_hit {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {f : Fld (halfDisc c ε)} (hC : Cht Υ x₀ δ)
    (hh : Hitf p I r₁ Υ x₀ δ c ε f (Curve.ofFun fun t => pt (γ t))) {t x₁ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : γ t = x₁) (h0 : γ 0 ≠ x₁)
    (h1 : γ 1 ≠ x₁) (hxδ : |x₁ - x₀| < δ) (hxε : ‖Υ x₁ + (c : ℝ)‖ < ε) {m₁ m₂ : ℝ} (hm₁ : m₁ < t) (hm₂ : t < m₂) :
    ∃ y : ℚ, OkS p I r₁ c ε y ∧ ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ m₁ < t₁ ∧ t₁ < t ∧ t < t₂ ∧ t₂ < m₂ ∧ t₂ ≤ 1 ∧
      (∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im) ∧
      (Curve.ofFun fun u => pt (Υ (γ (t₁ + (t₂ - t₁) * u)))).subarc (rdS p I c ε y f) := by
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
  -- times near `t`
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
  have h12 : t₁ ≤ t₂ := (a2.trans b1).le
  have c1 := hρ' (y := t₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c2 := hρ' (y := t₂) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hpt : ∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₀ : ℂ) δ ∧ 0 ≤ (γ s).im := fun s hs => by
    have ms : s ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans hs.1, hs.2.trans m2.2⟩
    obtain ⟨z, z1, z2, z3⟩ := hin (φ s) ⟨c1.1.le.trans (k1 m1 ms hs.1), (k1 ms m2 hs.2).trans c2.2.le⟩
    rw [k6 s ms] at z3
    have := OnePoint.coe_injective z3
    rw [this]; exact ⟨z1, z2⟩
  refine ⟨y, hy, t₁, t₂, a3.le, a4, a2, b1, b4, b3.le, hpt, ?_⟩
  have e1 := part_clock (F := fun t => pt (γ t)) hF k1 k2 k3 k6 m1 m2 h12
  have h3 : ((Curve.ofFun fun t => pt (γ t)).part (φ t₁) (φ t₂)).subarc ((Curve.ofFun fun t => pt (γ t)).part u v) :=
    N79_1Pos.part_subarc _ c1.1.le (k1 m1 m2 h12) c2.2.le (u1.trans v1)
  have hΥ : ∀ z ∈ ball (x₀ : ℂ) δ, ContinuousAt (fun x : Sph => pt (Υ (value x))) (pt z) := fun z hz =>
    OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp (hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)))
  have h4 := N60_1Fin.subarc_map (f := fun x : Sph => pt (Υ (value x))) h3 (by
    rw [N15_1.trace_part _ u0 (u1.trans v1).le v2]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, -, e⟩ := hin s hs
    rw [e]; exact (hΥ z hz).continuousWithinAt)
  have hγ' : ContinuousOn (fun w => pt (γ (t₁ + (t₂ - t₁) * w))) (Icc 0 1) :=
    hF.comp (by fun_prop) fun w hw => ⟨m1.1.trans (aff_in h12 hw).1, (aff_in h12 hw).2.trans m2.2⟩
  rw [e1, N47_2Fin.map_ofFun hγ' (by
    rintro _ ⟨w, hw, rfl⟩
    exact (hΥ _ (hpt _ (aff_in h12 hw)).1).continuousWithinAt)] at h4
  exact N63_1Fin.subarc_trans h4 hsub

end IGBlueprint.Lib.N79_1FedSnf
