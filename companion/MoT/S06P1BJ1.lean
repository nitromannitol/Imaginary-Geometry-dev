import IGBlueprint.Lib.N30_1FinKoebeBoundaryLimit
import MoT.S06O2
import MoT.S05M6

/-!
# 6.J1: the modes for random geometry (text 08-crosscuts 28 to 32)

Prefix `S06P1B`. The geometry is frozen by `S05M6.freeze_ae`; the event which is frozen speaks only of
`h ∘ F + Q log|F'|`. The logarithms and the constant which are added afterwards are continuous functions of slow growth (`S06O2.LogB`), so they are
added for one sample point, for all constants at once; nothing has to be known of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1B

open Anc6 S05M6 S06O2

/-- **Liouville.** The strip has no conformal map onto the plane. -/
theorem image_strip_ne {U : Window} {F : ℂ → ℂ} (hF : Conf F quantumStrip U) : F '' stripArea ≠ univ := by
  intro hu
  have hE : IsOpen (points quantumStrip) := quantumStrip.isOpen
  let e := QuantumZipper.CA.univalentOPH hE hF.diff hF.inj
  have hs : ∀ w, w ∈ F '' points quantumStrip := fun w => by rw [points_strip, hu]; trivial
  have heE : ∀ w, e.symm w ∈ points quantumStrip := fun w => e.map_target (hs w)
  have hH : ∀ w, Complex.exp (e.symm w) ∈ QuantumZipper.H := fun w => S03F1.mem_half.1 (conf_exp.maps (heE w))
  have hq : Differentiable ℂ fun w => QuantumZipper.CA.cayley (Complex.exp (e.symm w)) := fun w => by
    have h1 : DifferentiableAt ℂ e.symm w :=
      (QuantumZipper.CA.hasDerivAt_univalentOPH_symm hE hF.diff hF.inj (hs w)).differentiableAt
    exact (QuantumZipper.CA.differentiableAt_cayley (Lib.HydroBdry.mem_H_ne (hH w))).comp w h1.cexp
  have hb : Bornology.IsBounded (range fun w => QuantumZipper.CA.cayley (Complex.exp (e.symm w))) :=
    Metric.isBounded_ball.subset (by
      rintro _ ⟨w, rfl⟩
      exact QuantumZipper.CA.cayley_mem_ball (hH w))
  have h01 := hq.apply_eq_apply_of_bounded hb 0 1
  have h2 := conf_exp.inj (heE 0) (heE 1) (QuantumZipper.CA.bijOn_cayley_H.injOn (hH 0) (hH 1) h01)
  have h3 : (0 : ℂ) = 1 := by
    rw [← e.right_inv (hs 0), ← e.right_inv (hs 1), h2]
  exact zero_ne_one h3

/-- A finite sum of logarithms, in the words of `S06O2`: the points and weights continued by zero. -/
def ext0 {α : Type} [Zero α] {m : ℕ} (p : Fin m → α) (j : ℕ) : α := if h : j < m then p ⟨j, h⟩ else 0

theorem sum_ext0 {m : ℕ} (p : Fin m → ℂ) (c : Fin m → ℝ) (w : ℂ) :
    ∑ j ∈ Finset.range m, ext0 c j * Real.log ‖w - ext0 p j‖ = ∑ j, c j * Real.log ‖w - p j‖ := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => ext0 c j * Real.log ‖w - ext0 p j‖)]
  exact Finset.sum_congr rfl fun j _ => by simp [ext0, j.2]

theorem locInt_sum {m : ℕ} (p : Fin m → ℂ) (c : Fin m → ℝ) (S : Set ℂ) :
    LocallyIntegrableOn (fun z => ∑ j, c j * Real.log ‖z - p j‖) S := by
  have h : LocallyIntegrableOn (∑ j, fun z => c j * Real.log ‖z - p j‖) S :=
    Finset.sum_induction _ (fun f => LocallyIntegrableOn f S) (fun _ _ => LocallyIntegrableOn.add)
      ((continuous_const (y := (0 : ℝ))).locallyIntegrable.locallyIntegrableOn S) fun j _ => (locInt_log (p j) S).smul (c j)
  convert h using 1
  funext z; simp

theorem logB_sum' {U : Window} {F : ℂ → ℂ} (hF : Conf F quantumStrip U) {m : ℕ} {p : Fin m → ℂ}
    (hp : ∀ j, p j ∉ F '' points quantumStrip) (c : Fin m → ℝ) : LogB fun z => ∑ j, c j * Real.log ‖F z - p j‖ := by
  have h := logB_sum m (f := fun j z => ext0 c j * Real.log ‖F z - ext0 p j‖) fun j hj =>
    (logB_log hF (image_strip_ne hF) (p := ext0 p j) (by simpa [ext0, hj, points_strip] using hp ⟨j, hj⟩)).mul _
  simpa only [sum_ext0] using h

/-- A function which is subtracted from the field is added again in the chart. -/
theorem chg_sub_regular (γ : ℝ) {U : Window} {F : ℂ → ℂ} (hF : Conf F quantumStrip U) {M : ℂ → ℝ}
    (hM : LocallyIntegrableOn M (points U)) (hc : ContinuousOn (fun z => M (F z)) (points quantumStrip)) (y : Fld U) :
    chg γ quantumStrip F y = chg γ quantumStrip F (y - regular U M) + regular quantumStrip fun z => M (F z) := by
  obtain ⟨T, h1, h2⟩ := push_rule hF
  refine fld_ext fun φ => ?_
  show pullAdd quantumStrip F (corr γ F) y φ = pullAdd quantumStrip F (corr γ F) (y - regular U M) φ + regular quantumStrip (fun z => M (F z)) φ
  rw [h1 _ (hF.corr_cont γ), h1 _ (hF.corr_cont γ), regular_eval hc, ← h2 M φ]
  have h3 : (y - regular U M) (T φ) = y (T φ) - regular U M (T φ) := rfl
  rw [h3, Lib.N25_2.regular_apply hM]
  ring

/-- **One geometry**: the field in a fixed chart, for a free field plus logarithms. -/
theorem ae_modeGood_logs {U : Window} {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) (γ : ℝ) {F : ℂ → ℂ} (hF : Conf F quantumStrip U)
    {m : ℕ} {p : Fin m → ℂ} (hp : ∀ j, p j ∉ F '' points quantumStrip) (c : Fin m → ℝ) {ν : Measure (Fld U)}
    (hν : S03F1.IsFree U K ν fun y => y - regular U fun z => ∑ j, c j * Real.log ‖z - p j‖) :
    ∀ᵐ y ∂ν, ModeGood (chg γ quantumStrip F y) := by
  have hl := logB_sum' hF hp c
  filter_upwards [ae_modeGood hM hν γ hF (image_strip_ne hF) 0 (fun _ => 0) (by simp) (fun _ => 0)] with y hy
  have h1 := hy 0
  rw [chg_sub_regular γ hF (locInt_sum p c _) hl.1 y]
  have h2 : compFld γ F 0 (fun _ => 0) (fun _ => 0) 0 (y - regular U fun z => ∑ j, c j * Real.log ‖z - p j‖) =
      chg γ quantumStrip F (y - regular U fun z => ∑ j, c j * Real.log ‖z - p j‖) := by
    refine fld_ext fun φ => ?_
    show _ + regular quantumStrip (fun z => (∑ j ∈ Finset.range 0, (0 : ℝ) * Real.log ‖F z - 0‖) + 0) φ = _
    rw [regular_eval (by simpa using continuousOn_const)]
    simp
    rfl
  rw [h2] at h1
  exact h1.add hl.modeGood

/-- **6.J1, the modes for random geometry.** -/
theorem modes_random {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) {Ω : Type} {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} {h : Ω → Fld U} {F : Ω → ℂ → ℂ} {m m' : ℕ} {p : Ω → Fin m → ℂ} {c : Ω → Fin m → ℝ}
    {p' : Ω → Fin m' → ℂ} {c' : Ω → Fin m' → ℝ}
    (hh : FreeGivenOn 𝒟 P E U K (fun ω z => ∑ j, c ω j * Real.log ‖z - p ω j‖) h)
    (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P (E.indicator fun ω => F ω z))
    (hp : ∀ j, KnownBy 𝒟 P (E.indicator fun ω => p ω j)) (hc : ∀ j, KnownBy 𝒟 P (E.indicator fun ω => c ω j))
    (hp' : ∀ j, KnownBy 𝒟 P (E.indicator fun ω => p' ω j)) (hc' : ∀ j, KnownBy 𝒟 P (E.indicator fun ω => c' ω j))
    (hE : ∀ᵐ ω ∂P, ω ∈ E → Conf (F ω) quantumStrip U ∧ (∀ j, p ω j ∉ F ω '' points quantumStrip) ∧ ∀ j, p' ω j ∉ F ω '' points quantumStrip) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ A : ℝ, S06O2.ModeGood
      (chg γ quantumStrip (F ω) (h ω) + regular quantumStrip fun z => ∑ j, c' ω j * Real.log ‖F ω z - p' ω j‖ + A) := by
  let C : Set Ω := {ω | ω ∈ E ∧ Conf (F ω) quantumStrip U}
  have hCE : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ C := hE.mono fun ω a hω => ⟨hω, (a hω).1⟩
  have hC : MeasurableSet[star 𝒟 P] C := ⟨E, hh.event, hCE.mono fun ω a => propext ⟨fun b => b.1, a⟩⟩
  rcases Set.eq_empty_or_nonempty C with hC0 | ⟨ω₀, h₀⟩
  · filter_upwards [hCE] with ω a hω
    exact absurd (a hω) (hC0 ▸ notMem_empty ω)
  let r := move C ω₀
  have hrC : ∀ ω, Conf (F (r ω)) quantumStrip U := fun ω => (move_mem h₀ ω).2
  have hFr : ∀ z ∈ points quantumStrip, Measurable[star 𝒟 P] fun ω => F (r ω) z := fun z hz => by
    have e : (fun ω => F (r ω) z) = fun ω => if ω ∈ C then E.indicator (fun ω => F ω z) ω else F ω₀ z := by
      funext ω
      by_cases hω : ω ∈ C
      · simp only [r, move, ite_eq_left hω, indicator_of_mem hω.1]
      · simp only [r, move, ite_eq_right hω]
    rw [e]
    exact Measurable.ite hC (hF z hz).star (@measurable_const _ _ _ (star 𝒟 P) _)
  have h1 : Measurable[(star 𝒟 P).prod inferInstance] fun q : Ω × Fld U => chg γ quantumStrip (F (r q.1)) q.2 :=
    (@meas_family Ω (star 𝒟 P) γ U quantumStrip (fun ω => F (r ω)) hrC hFr).comp (@measurable_swap _ _ (star 𝒟 P) _)
  obtain ⟨g, hg, hge⟩ := prod_version h1
  have key := freeze_ae hh hM.ker (Eventually.of_forall fun ω _ => locInt_sum (p ω) (c ω) _) (hg measurableSet_modeGood) (by
    filter_upwards [hE, hge, hCE] with ω a1 a2 a3 hω ν hν
    filter_upwards [ae_modeGood_logs hM γ (a1 hω).1 (a1 hω).2.1 (c ω) hν] with y hy
    show ModeGood (g (ω, y))
    rw [← a2 y]
    show ModeGood (chg γ quantumStrip (F (r ω)) y)
    rw [show r ω = ω from move_eq (a3 hω)]
    exact hy)
  filter_upwards [key, hge, hE, hCE] with ω a1 a2 a3 a4 hω A
  have h2 : ModeGood (g (ω, h ω)) := a1 hω
  rw [← a2 (h ω)] at h2
  replace h2 : ModeGood (chg γ quantumStrip (F (r ω)) (h ω)) := h2
  rw [show r ω = ω from move_eq (a4 hω)] at h2
  exact h2.add ((logB_sum' (a3 hω).1 (a3 hω).2.2 (c' ω)).add (logB_const A)).modeGood

end MoT.S06P1B
