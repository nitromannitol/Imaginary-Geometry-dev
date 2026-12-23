import IGBlueprint.Lib.N79_1PosStaCodD
import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N25_6FinThe

/-!
# Step 1a of 79.1, `CodeStep`: the reader

`unread`: the field in a cap is read back from the field in the band. `reader`: the chord in the band, up to its exit from the narrow band, is a
measurable function of the field in a window of the band which contains the narrow band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

attribute [-instance] curveTopology
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up kcap)

variable {q F : SphereMap} {B B₁ : Set ℂ} {x y : Sph} {g k : ℂ → ℂ} {arg : ℂ → ℝ}

theorem pull_restrict {U V : Window} (hVU : V ≤ U) (h : Fld U) : pullAdd V (fun z => z) (fun _ => 0) h = restrictField V h := by
  obtain ⟨P, h1, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := V) (f := fun z => z) (b := fun _ => 0) differentiableOn_id
    (injOn_id _) hVU continuousOn_const
  ext φ
  have e : P φ = asTest U φ := by
    ext z
    rw [N4_7.asTest_apply hVU]
    by_cases hz : z ∈ points V
    · have := h4 φ z hz
      rwa [show deriv (fun z : ℂ => z) z = 1 from deriv_id z, norm_one, one_pow, mul_one] at this
    · have z1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      have z2 : P φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by
        obtain ⟨w, hw, e⟩ := h1 φ h
        rwa [← e])
      rw [z1, z2]
  rw [h2, e, N4_7.restrictField_apply hVU]
  simp

/-- The field in a cap from the field in the band. -/
theorem unread (hq : ChordChart q (pt '' B) x y) (hL : Lift H (localCoord q) arg) {V W : Window} (hV : points V ⊆ B) (hW : points W ⊆ H)
    (hm : MapsTo (localCoord q) (points W) (points V)) (c : ℝ) (h : HField) :
    pullAdd W (localCoord q) (fun z => -(c * arg z)) (pullAdd V (inv q) (fun w => c * arg (inv q w)) h) = restrictField W h := by
  have h1 : MapsTo (inv q) (points V) H := fun w hw => (inv_spec hq (hV hw)).1
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (f := inv q) (a := fun w => c * arg (inv q w))
    (b := fun z => -(c * arg z)) ((inv_diff hq).mono hV) ((inv_inj hq).mono hV) h1
    (continuousOn_const.mul (hL.1.comp ((inv_diff hq).continuousOn.mono hV) h1)) ((chart_diff hq).mono hW) ((chart_inj hq).mono hW) hm
    (continuousOn_const.mul (hL.1.mono hW)).neg, ← pull_restrict (show W ≤ hWin from hW)]
  have e : ∀ z ∈ points W, inv q (localCoord q z) = z := fun z hz =>
    chart_inj hq (inv_spec hq (hV (hm hz))).1 (hW hz) (inv_spec hq (hV (hm hz))).2
  exact pull_congr e (fun z hz => by
    show c * arg (inv q (localCoord q z)) + -(c * arg z) = 0
    rw [e z hz, add_neg_cancel]) h

/-- **The reader.** -/
theorem reader {κ : ℝ} (hκ : 0 < κ) {w : Word} (hw : w.ready) (hq : ChordChart q (pt '' B) x y) (hqi : InjOn q (closure half))
    (hL : Lift H (localCoord q) arg) (hF : Extended F half (pt '' B₁)) (h0 : F (pt 0) = x)
    (hr : ∀ t : ℝ, |t| < 4 → ∃ w, F (realPt t) = pt w ∧ w ∉ B ∧ y ≠ pt w) {V : Window} (hV : points V ⊆ B) (hV₁ : B₁ ⊆ points V)
    {O : Set Sph} (hO : IsOpen O) (h1 : ∀ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) → F (pt z) ∈ O)
    (h2 : ∀ u ∈ closure half, q u ∈ O → ∃ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) ∧ F (pt z) = q u) (c : ℝ) :
    ∃ Φ : Fld V → Curve, Measurable Φ ∧
      ∀ᵐ x ∂paired κ w, Φ (pullAdd V (inv q) (fun w => c * arg (inv q w)) x.2) = (x.1.map q).through Oᶜ := by
  obtain ⟨g, k, hG, hG₁, hG₂⟩ := pass hq hqi hF (hV₁.trans hV) h0 hr
  set Q := N6_3.foldChart q with hQ
  have hQc : Continuous Q := N6_3.continuous_foldChart hq.1.2
  have hQe : EqOn Q q (closure half) := fun u hu => N6_3.foldChart_of_mem q hu
  have hhat : ∀ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) → pt (hat g k z) ∈ closure half := fun z hz => by
    refine N4_5.pt_mem_closure_half ?_
    by_cases h : 0 < z.im
    · rw [hat_up h]; exact le_of_lt (show 0 < (g z).im from hG.maps h)
    · obtain ⟨h3, h4⟩ := hz.resolve_left h
      rw [hG.hat_ball h4]
      exact (hG.flat.real z (by rwa [ball_cast]) h3).ge
  set S : Set Sph := Q ⁻¹' Oᶜ with hS
  have hSc : IsClosed S := hO.isClosed_compl.preimage hQc
  have a1 : ∀ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) → pt (hat g k z) ∉ S := fun z hz hn => hn (by
    rw [hQe (hhat z hz), hG₂ z hz]; exact h1 z hz)
  have a2 : ∀ u ∈ closure half, u ∉ S → ∃ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) ∧ pt (hat g k z) = u := fun u hu hn => by
    have h3 : q u ∈ O := by rw [← hQe hu]; exact not_not.1 hn
    obtain ⟨z, hz, e⟩ := h2 u hu h3
    exact ⟨z, hz, hqi (hhat z hz) hu ((hG₂ z hz).trans e)⟩
  have key : ∀ n, ∃ Φ : Fld V → Curve, Measurable Φ ∧ ∀ᵐ H ∂w.field κ, Φ (pullAdd V (inv q) (fun w => c * arg (inv q w)) H) =
      ((graphPath κ w H).through (cn g k n).inner.edge.trace).map Q ∧
        (graphPath κ w H).start = pt 0 ∧ (graphPath κ w H).trace ⊆ closure half := fun n => by
    obtain ⟨R, hR, h3⟩ := HalfDiscLine.read_word (cn_valid hG n) hκ hw
    have hM := cn_middle hG n
    have hMH : points (cn g k n).middle.inside ⊆ IGBlueprint.H := by
      rw [hM]; rintro _ ⟨z, hz, rfl⟩; exact hG.maps hz.1
    have hMV : MapsTo (localCoord q) (points (cn g k n).middle.inside) (points V) := by
      rw [hM]; rintro _ ⟨z, hz, rfl⟩
      have := hG₁ z hz.1
      rw [this.1]; exact hV₁ this.2
    refine ⟨fun f => (R (pullAdd _ (localCoord q) (fun z => -(c * arg z)) f)).map Q,
      (N17_2Chart.continuous_mapCurve hQc).measurable.comp (hR.comp (N25_6Fin.measurable_pull ((chart_diff hq).mono hMH)
        ((chart_inj hq).mono hMH) hMV (continuousOn_const.mul (hL.1.mono hMH)).neg)), h3.mono fun H hH => ⟨?_, hH.2⟩⟩
    show (R _).map Q = _
    rw [unread hq hL hV hMH hMV c H, hH.1]
  choose Φ hΦ hΦe using key
  refine ⟨fun f => limUnder atTop fun n => Φ n f, (StronglyMeasurable.limUnder fun n => (hΦ n).stronglyMeasurable).measurable, ?_⟩
  have h4 : ∀ᵐ H ∂w.field κ, limUnder atTop (fun n => Φ n (pullAdd V (inv q) (fun w => c * arg (inv q w)) H)) =
      ((graphPath κ w H).map q).through Oᶜ := by
    filter_upwards [ae_all_iff.2 hΦe] with H hH
    obtain ⟨-, b1, b2⟩ := hH 0
    refine Tendsto.limUnder_eq ?_
    have h5 := ((N17_2Chart.continuous_mapCurve hQc).tendsto _).comp (caps_limit hG b1 b2 a1 a2)
    have e : ((graphPath κ w H).map q).through Oᶜ = ((graphPath κ w H).through S).map Q := by
      rw [← N17_2Chart.map_congr b2 hQe]
      exact N77_3Fin.Sup.through_map (K := univ) hQc.continuousOn (subset_univ _) hSc hO.isClosed_compl (E := univ) (fun _ _ => Iff.rfl)
        (subset_univ _)
    rw [e]
    exact h5.congr fun n => (hH n).1.symm
  rw [← N37_3.paired_snd hκ hw.1] at h4
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h4, (N15_6.fieldGraph_graphPath hκ hw.1).2] with x h5 h6
  rw [h6] at h5
  exact h5

end IGBlueprint.Lib.N79_1PosSta
