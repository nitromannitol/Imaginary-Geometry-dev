import MoT.S16C3BB
import MoT.S13C0

/-!
# 16.C3c, part E: additions and dilations of a good bead

`Good γ h`: the bead `h` is on the event `Sk03.EdgeGood` of 3.A2. This is stable under every continuous addition (`Good.add`, 3.A2) and every
dilation (`Good.dil`, 3.A4), with the formulas for the lengths of the banks. `ae_good`: all beads of a wedge are good.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3B

variable {γ : ℝ} {h : HField}

/-- The bead is on the good event of 3.A2 for the length on both banks. -/
abbrev Good (γ : ℝ) (h : HField) : Prop := Sk03.EdgeGood γ {0}ᶜ h

theorem flat : FlatEdge hWin ({0}ᶜ : Set ℝ) := (edgeChart_mul one_pos).2.1

theorem edge_sub : points hWin ∪ onLine {0}ᶜ ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · have hz' : 0 < z.im := hz
    exact ⟨hz'.le, fun h0 => by simp [h0] at hz'⟩
  · exact ⟨by simp, by simpa using hx⟩

/-- A function which is continuous on the closed half-plane without `0` is measurable on the line. -/
theorem meas_line {u : ℂ → ℝ} (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z ≠ 0}) (e : ℝ) (he : e ≠ 0) :
    Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u ((e * x : ℝ) : ℂ))) := by
  have h1 : Measurable fun x : ℝ => u ((e * x : ℝ) : ℂ) := by
    refine measurable_of_continuousOn_compl_singleton 0 (hu.comp (by fun_prop) fun x hx => ⟨?_, ?_⟩)
    · simp
    · exact Complex.ofReal_ne_zero.2 (mul_ne_zero he hx)
  exact ((h1.const_mul (γ / 2)).exp).ennreal_ofReal

theorem Good.add (H : Good γ h) {u : ℂ → ℝ} (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z ≠ 0}) :
    Good γ (h + regular hWin u) ∧ ∀ s, bankLen γ (h + regular hWin u) s =
      (bankLen γ h s).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u ((s.sign * x : ℝ) : ℂ))) := by
  have hu' := hu.mono edge_sub
  have h1 : S03A1B.EdgeEvent γ {0}ᶜ h := ⟨H.lim, H.bands⟩
  have h2 := S03A2.edge_event flat h1
  have h3 := h2.add u hu'
  refine ⟨⟨h3.lim, h3.bands, S03A2M.edgeTest_add flat hu' H.test⟩, fun s => ?_⟩
  have h4 : qLen γ (h + regular hWin u) = (qLen γ h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
    have := h2.weyl u hu'
    rwa [edgeLen_half, edgeLen_half] at this
  ext B hB
  have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  rw [bankLen_apply _ s hB, h4, withDensity_apply _ (hm (hB.inter measurableSet_Ioi)), withDensity_apply _ hB, bankLen,
    Measure.restrict_restrict hB, setLIntegral_map (hB.inter measurableSet_Ioi) (meas_line hu _ (sign_ne s)) hm]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, sign_sq, one_mul]

theorem Good.dil (hγ : γ ∈ Ioo 0 2) (H : Good γ h) {a : ℝ} (ha : 0 < a) :
    Good γ (chg γ hWin (mulChart a) h) ∧ ∀ s, bankLen γ (chg γ hWin (mulChart a) h) s = (bankLen γ h s).map fun x => a⁻¹ * x := by
  obtain ⟨-, -, h1, h2⟩ := S03A4.edge_chart hγ flat H (edgeChart_mul ha)
  refine ⟨h1, bankLen_dil' ha ?_⟩
  simp only [edgeLen_half] at h2
  exact h2

/-! ### All beads of a wedge are good -/

/-- A property of almost every object holds for all objects of the Poisson list. -/
theorem ae_poisson {X : Type} [MeasurableSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ] {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n x, r n = some x → p x := by
  obtain ⟨A, hA, hAm, hA0⟩ := ae_iff_exists_measurableSet_conull h
  have hN := S04J0.isPoisson_poissonSeq μ
  have hf : Measurable (Aᶜ.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hAm.compl
  have h0 := POIA.lintegral_lintegral hN hf
  rw [lintegral_indicator_one hAm.compl, show μ Aᶜ = 0 from hA0, lintegral_eq_zero_iff' (POIA.aemeasurable_lintegral hN hf)] at h0
  filter_upwards [h0] with r hr n x hx
  refine hA x (by_contra fun hn => ?_)
  have h1 : (pointMeasure r) Aᶜ = 0 := by rw [← lintegral_indicator_one hAm.compl]; exact hr
  rw [pointMeasure, Measure.sum_apply _ hAm.compl, ENNReal.tsum_eq_zero] at h1
  have := h1 n
  rw [hx] at this
  simp [hAm.compl, hn] at this

/-- **All beads of a wedge are good.** -/
theorem ae_good {W : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → Good γ h := by
  have cls : ∀ μ : Measure HField, LocGFFEdge hWin {0}ᶜ μ → ∀ᵐ h ∂μ, Good γ h := fun μ hμ => by
    filter_upwards [S03A2.edge_class hγ _ _ μ flat hμ, S03A2M.edgeTest_ae hμ] with h h1 h2
    exact ⟨h1.self.lim, h1.self.bands, h2⟩
  obtain ⟨-, -, -, -, -, T, B, -⟩ := S03S2.fields hγ
  unfold rawWedge
  split_ifs with hw
  · have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
    filter_upwards [ae_map_exists (RawChain.measurable_single (X := HField)) (cls _ (T W hw).2)] with r ⟨g, hg, hr⟩ i l h hi
    rw [← hr] at hi
    exact (S13C0.single_eq hi).2 ▸ hg
  · have hw' := not_le.1 hw
    have hc : 0 < -wedgeDrift γ W := by
      have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this
    have := SRO3.sigmaFinite_beadMeasure hγ hc
    have h3 : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)), Good γ q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (cls _ (B _ hc).2)
    filter_upwards [ae_poisson h3] with r hr i l h hi using hr i (l, h) hi

theorem SameBeads.good (hγ : γ ∈ Ioo 0 2) {r r' : RawChain HField} (h : SameBeads γ r r') (hr : ∀ i l h, r i = some (l, h) → Good γ h) {m : ℕ}
    (hm : (r' m).isSome) : Good γ (fieldAt r' m) := by
  obtain ⟨e, h1, -⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, e n = ⟨m, hm⟩ := e.surjective _
  obtain ⟨a, ha, h3⟩ := h1 n
  rw [hn] at h3
  obtain ⟨⟨l, g⟩, e1⟩ := Option.isSome_iff_exists.1 n.2
  rw [fieldAt_eq e1] at h3
  exact h3 ▸ ((hr _ _ _ e1).dil hγ ha).1

end MoT.S16C3B
