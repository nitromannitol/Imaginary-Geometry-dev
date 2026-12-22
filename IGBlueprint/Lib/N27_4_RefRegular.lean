import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N27_4_RefPositive
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_FutureVersion
import IGBlueprint.Lib.N27_4_LabelLaunch
import IGBlueprint.Lib.N27_4_LabelSupport
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_RefMeans

/-! Regularity of the reference comparison (Node 27.4, card 213). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

attribute [local instance] N7_1F.isProb_word

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem RefCut.regular {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) :
    let d := e.sign * g.height k
    let P := (refWordL k d).field k
    ∃ (r : HField → (Window × Window) × HField) (L R : HField → Curve) (B : Set HField),
      Measurable r ∧ Measurable L ∧ Measurable R ∧ MeasurableSet B ∧
      Measurable z.A ∧ Measurable z.B ∧
      (∀ h ∈ B, InnerStage (z.A h) ∧ InnerStage (z.B h) ∧
        L h = (z.A h).liftedFuture z.s ∧ R h = (z.B h).liftedFuture z.t ∧
        ((z.A h).reword (refWordL k d) z.s).ready ∧ ((z.B h).reword (refWordR k d) z.t).ready) ∧
      ∀ᵐ h ∂P, let Q := condDistrib id r P (r h)
               h ∈ B ∧ (∀ᵐ y ∂Q, y ∈ B) ∧
               LabelLaunch k 0 z.s z.A (z.A h) Q ∧ LabelLaunch k (-d) z.t z.B (z.B h) Q ∧
               (h ∈ z.positive → z.MeanData h Q) := by
  intro d P
  obtain ⟨hP, hDL, hDR, -, -⟩ := refPair_couplings hk hg.2.2
  have h41 : N4_6.Launch41 k := (n4_1 k hk.1).1
  obtain ⟨hA, hB, U, V, J, hU, hV, hJ, hin, hm⟩ := z.means hk hg
  have hr : Measurable fun h => ((U h, V h), J h) := (hU.prodMk hV).prodMk hJ
  have hls : ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib id (fun h => ((U h, V h), J h)) P ((U x, V x), J x),
      True ∧ U y = U x ∧ V y = V x ∧ J y = J x :=
    label_support hU hV hJ (D := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hDL' : HasLawOn P (fun h => (z.A h, shift h 0)) (coupled k (Word.one .right 0 (d / lam k))) := by
    have e1 : (fun h => (z.A h, shift h 0)) = fun h => (z.A h, h) :=
      funext fun h => by rw [N25_2Pin.shift_zero]
    rw [e1]
    exact hDL
  have hDR' : HasLawOn P (fun h => (z.B h, shift h (-d))) (coupled k (Word.one .left 0 (d / lam k))) :=
    hDR
  obtain ⟨rdA, lA⟩ := label_launch hk.1 h41 z.times.1 (U := U) hDL'
    (hin.mono fun h hh => ⟨hh.1, hh.2.1⟩) hr (hls.mono fun x hx => hx.mono fun y hy => hy.2.1)
  obtain ⟨rdB, lB⟩ := label_launch hk.1 h41 z.times.2 (U := V) hDR'
    (hin.mono fun h hh => ⟨hh.2.2.1, hh.2.2.2⟩) hr
    (hls.mono fun x hx => hx.mono fun y hy => hy.2.2.1)
  have hlL : ∀ᵐ p ∂coupled k (Word.one .right 0 (d / lam k)), (z.s : ℝ≥0∞) < p.1.life := by
    rw [← hDL'.2]
    refine (ae_map_iff hDL'.1 (measurableSet_lt measurable_const
      (PathMeasurable.measurable_life.comp measurable_fst))).2 ?_
    filter_upwards [hin] with h hh
    have h1 : (z.A h).life = ⊤ := hh.1.2.2.2.1
    change (z.s : ℝ≥0∞) < (z.A h).life
    rw [h1]
    exact ENNReal.coe_lt_top
  have hlR : ∀ᵐ p ∂coupled k (Word.one .left 0 (d / lam k)), (z.t : ℝ≥0∞) < p.1.life := by
    rw [← hDR'.2]
    refine (ae_map_iff hDR'.1 (measurableSet_lt measurable_const
      (PathMeasurable.measurable_life.comp measurable_fst))).2 ?_
    filter_upwards [hin] with h hh
    have h1 : (z.B h).life = ⊤ := hh.2.2.1.2.2.2.1
    change (z.t : ℝ≥0∞) < (z.B h).life
    rw [h1]
    exact ENNReal.coe_lt_top
  obtain ⟨L, hL, eL⟩ := future_version hk.1 z.times.1 hlL hDL'
  obtain ⟨R, hR, eR⟩ := future_version hk.1 z.times.2 hlR hDR'
  let B₀ : Set HField := {h | InnerStage (z.A h) ∧ InnerStage (z.B h) ∧
    L h = (z.A h).liftedFuture z.s ∧ R h = (z.B h).liftedFuture z.t ∧
    ((z.A h).reword (refWordL k d) z.s).ready ∧ ((z.B h).reword (refWordR k d) z.t).ready}
  have hB₀ : ∀ᵐ h ∂P, h ∈ B₀ := by
    filter_upwards [hin, eL, eR, rdA, rdB] with h h1 h2 h3 h4 h5
    exact ⟨h1.1, h1.2.2.1, h2, h3, h4, h5⟩
  have hBm : MeasurableSet (toMeasurable P B₀ᶜ)ᶜ := (measurableSet_toMeasurable _ _).compl
  have hBs : (toMeasurable P B₀ᶜ)ᶜ ⊆ B₀ := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable P B₀ᶜ hn)
  have hBa : ∀ᵐ h ∂P, h ∈ (toMeasurable P B₀ᶜ)ᶜ := by
    have h0 : P (toMeasurable P B₀ᶜ) = 0 := by
      rw [measure_toMeasurable]
      exact mem_ae_iff.1 hB₀
    exact compl_mem_ae_iff.2 h0
  have hlB : ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib id (fun h => ((U h, V h), J h)) P ((U x, V x), J x),
      y ∈ (toMeasurable P B₀ᶜ)ᶜ ∧ U y = U x ∧ V y = V x ∧ J y = J x :=
    label_support hU hV hJ (D := fun h => h ∈ (toMeasurable P B₀ᶜ)ᶜ) hBa
  refine ⟨fun h => ((U h, V h), J h), L, R, (toMeasurable P B₀ᶜ)ᶜ, hr, hL, hR, hBm, hA, hB,
    fun h hh => hBs hh, ?_⟩
  filter_upwards [hBa, hlB, lA, lB, hm] with h h1 h2 h3 h4 h5
  exact ⟨h1, h2.mono fun y hy => hy.1, h3, h4, h5⟩

end IGBlueprint.Lib.N27_4
