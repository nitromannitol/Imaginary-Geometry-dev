import IGBlueprint.Lib.N62_5FinPul
import IGBlueprint.Lib.N78_MocMea

/-!
# Node 78.1, `ContSidesStep`: the pull-back to the slit is measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N62_5Fin
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

section Pull

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **The pull-back to the slit of a field `T h` which varies with the sample is a measurable function** (`N62_5Fin.aem_unz`: `T h = h`). -/
theorem aem_pull (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {P : Measure HField}
    (hA : ∀ᵐ h ∂P, crv k θ b z h = (⟨k, θ, b, z, h⟩ : Arrival).stem ∧ ∃ l r, Hyd z (halfRay k θ b z h) (halfPath k θ b z h)
      (⟨k, θ, b, z, h⟩ : Arrival).x l r)
    {X : HField → HField} (hX : AEMeasurable X P) :
    AEMeasurable (fun h => pullAdd hWin (hf (halfPath k θ b z h)) (fun v => θ * chi k - chi k * (halfPath k θ b z h).hydroArg v) (X h)) P := by
  classical
  obtain ⟨G, hG, hGa, hGp⟩ := exists_core hA
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_hyd
  have hc := meas_crv (θ := θ) hk hb hz
  have hN : MeasurableSet {c : Curve | c ∈ Nice} := measurableSet_nice
  -- the chart, jointly measurable
  let u : IGBlueprint.H → Curve → ℂ := fun y c => if c ∈ Nice then Ψ c y else y
  have hu : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable
    (fun c => by
      by_cases h1 : c ∈ Nice
      · have e : (fun y => u y c) = fun y : IGBlueprint.H => Ψ c y := funext fun y => ite_eq_left h1
        rw [e]; exact (hΨ c h1).1.1.continuousOn.comp_continuous continuous_subtype_val fun y => y.2
      · have e : (fun y => u y c) = fun y : IGBlueprint.H => (y : ℂ) := funext fun y => ite_eq_right h1
        rw [e]; exact continuous_subtype_val)
    fun y => Measurable.ite hN (hΨm y) measurable_const
  have hHm : MeasurableSet (IGBlueprint.H) := QuantumZipper.isOpen_H.measurableSet
  let F : HField × ℂ → ℂ := fun x => if h : x.2 ∈ IGBlueprint.H then u ⟨x.2, h⟩ (crv k θ b z x.1) else x.2
  have hF : Measurable F := by
    refine Measurable.dite (s := {x : HField × ℂ | x.2 ∈ IGBlueprint.H})
      (f := fun x => u ⟨x.1.2, x.2⟩ (crv k θ b z x.1.1)) (g := fun x => x.1.2) ?_ (measurable_snd.comp measurable_subtype_coe)
      (measurable_snd hHm)
    exact hu.comp (((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk (hc.comp (measurable_fst.comp measurable_subtype_coe)))
  have hFe : ∀ ω ∈ G, EqOn (fun y => F (ω, y)) (hf (halfPath k θ b z ω)) H := fun ω hω y hy => by
    obtain ⟨e1, l, r, hH⟩ := hGp ω hω
    have hn : crv k θ b z ω ∈ Nice := by rw [e1]; exact hH.nice
    have e2 : F (ω, y) = Ψ (crv k θ b z ω) y := by
      show (if h : y ∈ IGBlueprint.H then u ⟨y, h⟩ (crv k θ b z ω) else y) = _
      rw [dite_eq_left hy]; exact ite_eq_left hn
    have hn' : halfPath k θ b z ω ∈ Nice := hH.nice
    show F (ω, y) = _
    rw [e2, e1]
    exact hH.eq_psi (hΨ _ hn').1.2.mapsTo (hΨ _ hn').2 hy
  obtain ⟨T, hT, hTe⟩ := N43_3Fin.Rst.mea_lift hF
  have hTe' : ∀ ω ∈ G, ∀ y ∈ H, T (ω, y) = (halfPath k θ b z ω).hydroArg y := fun ω hω => by
    obtain ⟨-, l, r, hH⟩ := hGp ω hω
    exact hTe ω _ (hH.near.diff.congr (hFe ω hω)) (N5_2Fin.lift_congr QuantumZipper.isOpen_H hH.lift.1 (hFe ω hω).symm) hH.lift.2
  let f : HField → ℂ → ℂ := fun ω v => if ω ∈ G then F (ω, v) else v
  let g : HField → ℂ → ℝ := fun ω v => if ω ∈ G then θ * chi k - chi k * T (ω, v) else 0
  have hfe : ∀ ω ∈ G, EqOn (f ω) (hf (halfPath k θ b z ω)) H := fun ω hω v hv => (ite_eq_left hω).trans (hFe ω hω hv)
  have hge : ∀ ω ∈ G, EqOn (g ω) (fun v => θ * chi k - chi k * (halfPath k θ b z ω).hydroArg v) H := fun ω hω v hv =>
    (ite_eq_left hω).trans (by rw [hTe' ω hω v hv])
  have hid : ∀ ω ∉ G, f ω = id := fun ω hω => funext fun v => ite_eq_right hω
  have hconf : ∀ ω, N42_1Fin.Conf (f ω) := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨-, l, r, hH⟩ := hGp ω hω
      exact ⟨hH.near.diff.congr (hfe ω hω), hH.bij.injOn.congr (hfe ω hω).symm, fun v hv => by
        rw [hfe ω hω hv]; exact (hH.bij.mapsTo hv).1⟩
    · rw [hid ω hω]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  have hgc : ∀ ω, ContinuousOn (g ω) H := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨-, l, r, hH⟩ := hGp ω hω
      exact (continuousOn_const.sub (continuousOn_const.mul hH.lift.1.1)).congr (hge ω hω)
    · exact continuousOn_const.congr fun v _ => ite_eq_right hω
  have hm := N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) f g (fun ω => (hconf ω).hol) (fun ω => (hconf ω).inj)
    (fun ω => (hconf ω).maps) (fun v _ => Measurable.ite hG (hF.comp (measurable_id.prodMk measurable_const)) measurable_const) hgc
    fun v _ => Measurable.ite hG (measurable_const.sub (measurable_const.mul (hT.comp (measurable_id.prodMk measurable_const)))) measurable_const
  refine (hm.comp_aemeasurable (hX.prodMk aemeasurable_id)).congr ?_
  filter_upwards [hGa] with ω hω
  exact N42_1Fin.pullAdd_congr (hfe ω hω) (hge ω hω) (X ω)

end Pull

open IGBlueprint.Lib.N78_Moc

variable {q : ℝ} {w : Word} {z : ℂ}

/-- **The pull-back of `X h` to the slit seen from the corner.** -/
theorem aem_slit (hq : flowing q) (hz : z ∈ H) {X : HField → HField} (hX : AEMeasurable X (w.field q)) :
    AEMeasurable (fun h => pullAdd hWin (Uy (arr q w z h).stem (cor q w z h)) (my q (arr q w z h).stem (cor q w z h)) (X h))
      ((w.field q).restrict (GoesSet q w z)) := by
  have hb := N7_1H.stepsOf_valid q w
  obtain ⟨M, -, -, hC⟩ := ae_core (θ := 0) hq hb hz
  rw [N43_2Fin.law_stepsOf w] at hC
  have hle : (w.field q).restrict (GoesSet q w z) ≤ (w.field q).restrict (Hits q w z) := Measure.restrict_mono goes_sub le_rfl
  have h1 : ∀ᵐ h ∂(w.field q).restrict (Hits q w z), crv q 0 (N7_1H.stepsOf q w) z h = (arr q w z h).stem ∧ Core (arr q w z h) (hvalue (M h)) :=
    (ae_restrict_iff'₀ (null_hits hq hz)).2 (by filter_upwards [ae_stem hq hz, hC] with h a b c using ⟨a, b c⟩)
  have h2 : ∀ᵐ h ∂(w.field q).restrict (GoesSet q w z), crv q 0 (N7_1H.stepsOf q w) z h = (arr q w z h).stem ∧ Core (arr q w z h) (hvalue (M h)) :=
    hle.absolutelyContinuous.ae_le h1
  have hy := (goes_data (w := w) hq hz).2.1
  have h3 := aem_pull (θ := 0) hq hb hz (h2.mono fun h a => ⟨a.1, _, _, a.2.hyd⟩) (hX.mono_measure Measure.restrict_le_self)
  refine (N62_7Fin.meas_moveF.comp_aemeasurable (h3.prodMk hy)).congr ?_
  filter_upwards [h2] with h ⟨_, hc⟩
  have hcf : N42_1Fin.Conf (hf (arr q w z h).stem) := ⟨hc.hyd.near.diff, hc.hyd.bij.injOn, fun v hv => (hc.hyd.bij.mapsTo hv).1⟩
  have hac : ContinuousOn (fun v => 0 * chi q - chi q * (arr q w z h).stem.hydroArg v) H := continuousOn_const.sub (continuousOn_const.mul hc.hyd.lift.1.1)
  show moveField hWin _ 0 _ = _
  rw [← corner_field q]
  exact hcf.pullAdd_comp (N42_1Fin.conf_shift _) hac continuousOn_const _

end IGBlueprint.Lib.N78_Mvc
