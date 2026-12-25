import MoTWeld.AddContinuous
import MoTWeld.BeadReadings
import MoTWeld.CircleLimit
import MoTWeld.StripAdd
import MoTWeld.TranslatedShore
import MoT.S16C3BF

/-!
# The readings of a bead after a dilation and after a bounded continuous addition

`Rd γ h`: the bead `h`, read in the strip, has circle averages, an area in `(0,∞)`, and inward averages and lengths on both shores along all radii, and
the lengths are the bank lengths. This holds for almost every bead, and is kept by dilations and by additions which are bounded and continuous up to
the shores.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PlaneShores

open MoT.Anc MoT.S16C3B Labelled

/-- The strip form of a bead. -/
abbrev sf (γ : ℝ) (h : HField) : Fld quantumStrip := chg γ quantumStrip Complex.exp h

structure Rd (γ : ℝ) (h : HField) : Prop where
  good : Good γ h
  circ : CirclePatch (sf γ h) (points quantumStrip)
  area : ∃ μ, AreaLimit γ (sf γ h) μ ∧ μ univ ∈ Ioo 0 ⊤
  inw : ∀ s, InwardPatch (stripShore (sf γ h) s)
  len : ∀ s, ∃ ν, StripLengthLimit γ (stripShore (sf γ h) s) ν ∧ ν.map (fun y => Real.exp (s.sign * y)) = bankLen γ h s

variable {γ : ℝ} {h : HField}

/-- The area and the lengths of a bead with all readings, along all radii. -/
theorem Rd.concl (H : Rd γ h) : let k := chg γ quantumStrip Complex.exp h
    (AreaLimit γ k (areaLimit γ k) ∧ areaLimit γ k univ ∈ Ioo 0 ⊤) ∧
      ∀ s, StripLengthLimit γ (stripShore k s) (stripLengthLimit γ (stripShore k s)) ∧
        (stripLengthLimit γ (stripShore k s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ h s := by
  obtain ⟨μ, h1, h2⟩ := H.area
  refine ⟨?_, fun s => ?_⟩
  · rw [AllRadii.areaLimit_eq H.circ h1]; exact ⟨h1, h2⟩
  · obtain ⟨ν, h3, h4⟩ := H.len s
    rw [stripLimit_eq (H.inw s) h3]; exact ⟨h3, h4⟩

/-- Almost every bead has all readings. -/
theorem ae_rd (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂beadMeasure γ c, Rd γ h := by
  obtain ⟨-, -, -, -, -, -, B, -⟩ := S03S2.fields hγ
  have hμ := (B c hc).2
  filter_upwards [Readings.beadReadings γ hγ c hc, S03A2.edge_class hγ _ _ _ flat hμ, S03A2M.edgeTest_ae hμ] with h h0 h1 h2
  obtain ⟨⟨a1, a2, -, a4, a5⟩, b, -⟩ := h0
  exact ⟨⟨h1.self.lim, h1.self.bands, h2⟩, a1, ⟨_, a2, a4⟩, fun s => (a5 s).1, fun s => ⟨_, (a5 s).2.1, b s⟩⟩

/-! ## Dilations -/

theorem sf_dil (γ : ℝ) (h : HField) {a : ℝ} (ha : 0 < a) : sf γ (chg γ hWin (mulChart a) h) = tr (Real.log a) (sf γ h) := by
  unfold sf
  rw [tr_eq γ, chg_comp γ (conf_mul_half ha) conf_exp, chg_comp γ conf_exp (Disk.conf_trans _)]
  congr 1
  funext z
  show ((a : ℝ) : ℂ) * Complex.exp z = Complex.exp (z + (Real.log a : ℝ))
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha, mul_comm]

theorem Rd.dil (hγ : γ ∈ Ioo 0 2) (H : Rd γ h) {a : ℝ} (ha : 0 < a) : Rd γ (chg γ hWin (mulChart a) h) := by
  obtain ⟨g1, g2⟩ := H.good.dil hγ ha
  obtain ⟨μ, h1, h2⟩ := H.area
  refine ⟨g1, ?_, ⟨μ.map (back (Real.log a)), ?_, ?_⟩, fun s => ?_, fun s => ?_⟩
  · rw [sf_dil γ h ha]; exact circle_trans _ H.circ
  · rw [sf_dil γ h ha]; exact AreaLimit_trans _ h1
  · rw [map_back_univ]; exact h2
  · rw [sf_dil γ h ha, shore_trans]; exact patch_trans _ (H.inw s)
  · obtain ⟨ν, h3, h4⟩ := H.len s
    refine ⟨_, by rw [sf_dil γ h ha, shore_trans]; exact length_trans _ h3, ?_⟩
    have me : Measurable fun y : ℝ => Real.exp (s.sign * y) := by fun_prop
    rw [g2 s, ← h4, Measure.map_map me (backR _).continuous.measurable, Measure.map_map (measurable_const_mul _) me]
    congr 1
    funext y
    show Real.exp (s.sign * (y - s.sign * Real.log a)) = a⁻¹ * Real.exp (s.sign * y)
    rw [mul_sub, ← mul_assoc, sign_sq, one_mul, Real.exp_sub, Real.exp_log ha]; field_simp

/-! ## Additions -/

/-- A chart of a sum with a function which is continuous on the image. -/
theorem chg_add {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) {u : ℂ → ℝ} (hl : LocallyIntegrableOn u (points U))
    (hu : ContinuousOn (fun z => u (f z)) (points V)) : chg γ V f (h + regular U u) = chg γ V f h + regular V fun z => u (f z) := by
  obtain ⟨P, -, hP, hI, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps (hf.corr_cont γ)
  refine S03S2.fext fun φ => ?_
  unfold chg
  rw [S03S2.add_app, hP, hP, S03S2.add_app, S03S2.reg_apply hl, hI, S03S2.reg_apply (S03S2.loc_cont hu)]
  ring

/-- The shore charts are good up to the shore. -/
theorem shoreChart_edge (s : Side) {z : ℂ} (hz : 0 ≤ z.im ∧ z.im < π) : shoreChart s z ∈ {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := by
  cases s
  · refine ⟨?_, Complex.exp_ne_zero _⟩
    show 0 ≤ (Complex.exp (π * Complex.I - z)).im
    rw [Complex.exp_im]
    have e : (π * Complex.I - z).im = π - z.im := by simp
    rw [e, Real.sin_pi_sub]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2.le)
  · refine ⟨?_, Complex.exp_ne_zero _⟩
    show 0 ≤ (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2.le)

theorem continuous_shoreChart (s : Side) : Continuous (shoreChart s) := by
  cases s
  · exact Complex.continuous_exp.comp (continuous_const.sub continuous_id)
  · exact Complex.continuous_exp

/-- A bounded factor keeps the mass in `(0,∞)`. -/
theorem weight_mass {μ : Measure ℂ} (h : μ univ ∈ Ioo 0 ⊤) (h0 : μ (points quantumStrip)ᶜ = 0) {v : ℂ → ℝ} {C : ℝ}
    (hC : ∀ z ∈ points quantumStrip, |v z| ≤ C) : weight μ (fun z => Real.exp (v z)) univ ∈ Ioo 0 ⊤ := by
  have hae : ∀ᵐ z ∂μ, z ∈ points quantumStrip := h0
  unfold weight
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  constructor
  · refine lt_of_lt_of_le ?_ (lintegral_mono_ae (f := fun _ => ENNReal.ofReal (Real.exp (-C))) (by
      filter_upwards [hae] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hC z hz)).1)))
    rw [lintegral_const]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h.1.ne'
  · refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp C)) (by
      filter_upwards [hae] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hC z hz)).2))).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

/-- **A bounded addition, continuous up to the shores.** -/
theorem Rd.add (hγ : γ ∈ Ioo (0 : ℝ) 2) (H : Rd γ h) {u : ℂ → ℝ}
    (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z ≠ 0}) {C : ℝ} (hC : ∀ z ∈ points hWin, |u z| ≤ C) : Rd γ (h + regular hWin u) := by
  obtain ⟨g1, g2⟩ := H.good.add hu
  have hu1 : ContinuousOn u (points hWin) := hu.mono (subset_union_left.trans edge_sub)
  have hl : LocallyIntegrableOn u (points hWin) := S03S2.loc_cont hu1
  have c1 : ContinuousOn (fun z => u (Complex.exp z)) (points quantumStrip) :=
    hu1.comp Complex.continuous_exp.continuousOn conf_exp.maps
  have e1 : sf γ (h + regular hWin u) = sf γ h + regular quantumStrip fun z => u (Complex.exp z) := chg_add conf_exp h hl c1
  have c2 : ∀ s, ContinuousOn (fun z => u (shoreChart s z)) {z | 0 ≤ z.im ∧ z.im < π} := fun s =>
    hu.comp (continuous_shoreChart s).continuousOn fun z hz => shoreChart_edge s hz
  have e2 : ∀ s, stripShore (sf γ (h + regular hWin u)) s = stripShore (sf γ h) s + regular quantumStrip fun z => u (shoreChart s z) := fun s => by
    unfold sf
    rw [stripShore_exp, stripShore_exp]
    exact chg_add (conf_shoreChart s) h hl (hu1.comp (continuous_shoreChart s).continuousOn (conf_shoreChart s).maps)
  obtain ⟨μ, h1, h2⟩ := H.area
  obtain ⟨a1, a2⟩ := AllRadii.areaAdd γ hγ quantumStrip (sf γ h) μ _ c1 H.circ h1
  refine ⟨g1, by rw [e1]; exact a1, ⟨_, by rw [e1]; exact a2, ?_⟩, fun s => ?_, fun s => ?_⟩
  · refine weight_mass (C := γ * C) h2 h1.1 fun z hz => ?_
    rw [abs_mul, abs_of_pos hγ.1]
    exact mul_le_mul_of_nonneg_left (hC _ (conf_exp.maps hz)) hγ.1.le
  · obtain ⟨ν, h3, -⟩ := H.len s
    rw [e2]; exact (StripSum.stripAdd γ hγ _ ν _ (c2 s) (H.inw s) h3).1
  · obtain ⟨ν, h3, h4⟩ := H.len s
    refine ⟨_, by rw [e2]; exact (StripSum.stripAdd γ hγ _ ν _ (c2 s) (H.inw s) h3).2, ?_⟩
    have me : Measurable fun y : ℝ => Real.exp (s.sign * y) := by fun_prop
    rw [g2 s, ← h4, map_dens me.aemeasurable (meas_line hu _ (sign_ne s))]
    unfold weight
    congr 1
    refine congrArg _ (funext fun y => ?_)
    show ENNReal.ofReal (Real.exp (γ / 2 * u (shoreChart s y))) = _
    rw [shoreChart_real]

/-! ## All beads of a thin wedge -/

theorem ae_rd_wedge {W : ℝ} (h : Rng γ W) : ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → Rd γ h := by
  obtain ⟨hγ, hW, hW'⟩ := h
  unfold rawWedge
  rw [ite_eq_right (not_le.2 hW')]
  have hc : 0 < -wedgeDrift γ W := by
    have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this
  have := SRO3.sigmaFinite_beadMeasure hγ hc
  have h3 : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)), Rd γ q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_rd hγ hc)
  filter_upwards [ae_poisson h3] with r hr i l h hi using hr i (l, h) hi

theorem rd_same (hγ : γ ∈ Ioo 0 2) {r r' : RawChain HField} (h : SameBeads γ r r') (hr : ∀ i l h, r i = some (l, h) → Rd γ h) {m : ℕ}
    (hm : (r' m).isSome) : Rd γ (fieldAt r' m) := by
  obtain ⟨e, h1, -⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, e n = ⟨m, hm⟩ := e.surjective _
  obtain ⟨a, ha, h3⟩ := h1 n
  rw [hn] at h3
  obtain ⟨⟨l, g⟩, e1⟩ := Option.isSome_iff_exists.1 n.2
  rw [fieldAt_eq e1] at h3
  exact h3 ▸ (hr _ _ _ e1).dil hγ ha

end MoT.Weld.PlaneShores
