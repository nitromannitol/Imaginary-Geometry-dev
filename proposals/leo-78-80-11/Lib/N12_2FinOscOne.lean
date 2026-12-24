import IGBlueprint.Lib.N12_2FinOscWgt
import IGBlueprint.Lib.N12_2FinInp

/-!
# Node 12.2: the oscillation of the density on one copy

`nn_le`: the density `Nn` is bounded. `Wd`: the density with respect to the comparison law. `wd_close`: it changes little between two good
outputs with the same observation. `fib_osc`: it is close to its average.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)

/-- The bound of the density. -/
def bW (I : ℕ) : ℝ := S.M ^ 3 * Real.exp I

/-- The density with respect to the comparison law. -/
def Wd (C : Copy S.A) (D : ℝ) (I : ℕ) (Φ : Pst × (Output × Remainders) → ℝ≥0∞) (κ : Kernel Curve Pst) (z : Update) : ℝ≥0∞ :=
  min (Nn S C D Φ κ z / (ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z)) (ENNReal.ofReal (bW S I))

theorem wd_le (I : ℕ) (Φ : Pst × (Output × Remainders) → ℝ≥0∞) (κ : Kernel Curve Pst) (z : Update) :
    Wd S C D I Φ κ z ≤ ENNReal.ofReal (bW S I) := min_le_right _ _

/-- The minimum plays no role where the two densities are bounded. -/
theorem wd_eq {I : ℕ} (hI : idx C ≤ I) {Φ : Pst × (Output × Remainders) → ℝ≥0∞} {κ : Kernel Curve Pst} {z : Update}
    (h1 : Nn S C D Φ κ z ≤ ENNReal.ofReal S.M) (h2 : ENNReal.ofReal (1 / S.M ^ 2) ≤ S.den D C z) (h3 : S.den D C z ≤ ENNReal.ofReal S.M) :
    Wd S C D I Φ κ z = Nn S C D Φ κ z / (ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z) ∧
    (Wd S C D I Φ κ z).toReal = (Nn S C D Φ κ z).toReal / (Real.exp (-idx C) * (S.den D C z).toReal) ∧
    (ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z) * Wd S C D I Φ κ z = Nn S C D Φ κ z ∧
    1 / S.M ^ 2 ≤ (S.den D C z).toReal := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  have hc : (0 : ℝ) < Real.exp (-idx C) := Real.exp_pos _
  have fd : S.den D C z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
  have hd : 1 / S.M ^ 2 ≤ (S.den D C z).toReal := by
    have := ENNReal.toReal_mono fd h2
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hd0 : S.den D C z ≠ 0 := fun h => by
    rw [h, ENNReal.toReal_zero] at hd
    exact absurd hd (not_le.2 (by positivity))
  have e0 : ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' hd0
  have et : ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fd
  have key : Nn S C D Φ κ z / (ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z) ≤ ENNReal.ofReal (bW S I) := by
    rw [ENNReal.div_le_iff e0 et]
    calc Nn S C D Φ κ z ≤ ENNReal.ofReal S.M := h1
      _ ≤ ENNReal.ofReal (bW S I) * (ENNReal.ofReal (Real.exp (-idx C)) * ENNReal.ofReal (1 / S.M ^ 2)) := by
          have hb : 0 ≤ bW S I := by unfold bW; positivity
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hb]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : 1 ≤ Real.exp I * Real.exp (-idx C) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            have : (idx C : ℝ) ≤ I := Nat.cast_le.2 hI
            linarith
          have e : bW S I * (Real.exp (-idx C) * (1 / S.M ^ 2)) = S.M * (Real.exp I * Real.exp (-idx C)) := by
            unfold bW; field_simp
          rw [e]; nlinarith
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
  have e1 : Wd S C D I Φ κ z = _ := min_eq_left key
  refine ⟨e1, ?_, ?_, hd⟩
  · rw [e1, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  · rw [e1]; exact ENNReal.mul_div_cancel e0 et

include hC hD

theorem meas_Wd (hQ : IsProbabilityMeasure (p.Q k)) (I : ℕ) {Φ : Pst × (Output × Remainders) → ℝ≥0∞} (mΦ : Measurable Φ) (κ : Kernel Curve Pst)
    [IsMarkovKernel κ] : Measurable (Wd S C D I Φ κ) :=
  ((meas_Nn S hC hD mΦ κ).div (measurable_const.mul (meas_den S hC hD hQ))).min measurable_const

/-- The density is bounded. -/
theorem nn_le {Φ : Pst × (Output × Remainders) → ℝ≥0∞} (mΦ : Measurable Φ) (h1 : ∀ q, Φ q ≤ 1) {κ : Kernel Curve Pst} [IsMarkovKernel κ]
    {X : Curve} (hκ : ∀ᵐ y ∂κ X, y.1 ∈ C.mTest S.L D false false ∧ C.middle S.L D false y.1 = X) :
    ∀ᵐ z ∂(S.F C D).reference X, Nn S C D Φ κ (X, z) ≤ ENNReal.ofReal S.M := by
  have hsf : SFinite ((S.F C D).reference X) := by rw [← rK_eq (ff S hC hD)]; infer_instance
  have h2 : ∀ᵐ y ∂κ X, ∀ᵐ z ∂(S.F C D).reference X, fE S C D Φ (y, z) ≤ ENNReal.ofReal S.M := by
    filter_upwards [hκ] with y ⟨a, b⟩
    have := mass_bd S hC hD a
    rw [b] at this
    filter_upwards [this] with z hz
    unfold fE
    refine (lintegral_mono fun r => h1 _).trans ?_
    rw [lintegral_const, one_mul, b]; exact hz.1
  have h3 := (Measure.ae_ae_comm (p := fun y z => fE S C D Φ (y, z) ≤ ENNReal.ofReal S.M)
    (measurableSet_le (meas_fE S hC hD mΦ) measurable_const)).1 h2
  filter_upwards [h3] with z hz
  calc Nn S C D Φ κ (X, z) ≤ ∫⁻ _, ENNReal.ofReal S.M ∂κ X := lintegral_mono_ae hz
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

variable (hk : ordinary k) (hp : p.valid) (hw : p.one = none)
include hk hp hw

/-- The size of the oscillation. -/
def eW (I : ℕ) (ε : ℝ) : ℝ := (S.M ^ 2 + S.M ^ 5) * (2 * ε) * Real.exp I

/-- **The density changes little** between two good outputs with the same observation. -/
theorem wd_close {n I : ℕ} (hI : idx C ≤ I) {τ : Kernel (Curve × SteO) Output} [IsMarkovKernel τ] {X : Curve}
    (hr : (S.F C D).reference X univ ≤ ENNReal.ofReal S.M)
    (h : ∀ h : SteO × Output → ℝ≥0∞, Measurable h → ∫⁻ z, h (steO n z, z) ∂cutK S hC hD X =
      ∫⁻ z, ∫⁻ t, h (steO n z, t) ∂τ (X, steO n z) ∂cutK S hC hD X)
    {Φ : Pst × (Output × Remainders) → ℝ≥0∞} (mΦ : Measurable Φ) (g1 : ∀ q, Φ q ≤ 1) {H R ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ y z t r, Whole (z, r) → Whole (t, r) → steO n z = steO n t → MatO H z t → Φ (y, (z, r)) = Φ (y, (t, r)))
    (hl : C.locality p S.L D R ε (S.F C D)) {B : Set Output} (mB : MeasurableSet B)
    (hB : ∀ z ∉ B, ∀ t ∉ B, steO n z = steO n t → MatO H z t ∧ C.matchEnds p S.L D R z t)
    {κ : Kernel Curve Pst} [IsMarkovKernel κ] (hκ : ∀ᵐ y ∂κ X, y.1 ∈ C.mTest S.L D false false ∧ C.middle S.L D false y.1 = X)
    (hρ : ∀ᵐ x ∂S.rho D C X, x ∈ C.mTest S.L D false false ∧ C.middle S.L D false x = X)
    (hd : ∀ᵐ z ∂(S.F C D).reference X, ENNReal.ofReal (1 / S.M ^ 2) ≤ S.den D C (X, z) ∧ S.den D C (X, z) ≤ ENNReal.ofReal S.M) :
    ∀ᵐ q ∂twin (cutK S hC hD) τ (meas_steO n) X, q.1 ∉ B → q.2 ∉ B →
      |(Wd S C D I Φ κ (X, q.1)).toReal - (Wd S C D I Φ κ (X, q.2)).toReal| ≤ eW S I ε := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  have hQ := prob_Q hk hp hw
  have hmk := (rho_good S hC hD hQ).1
  have a1 := avg_diff (ρ := cutK S hC hD) (τ := τ) (meas_steO n) (x := X) (θ := κ X) (f := fE S C D Φ) (meas_fE S hC hD mΦ)
    (M := S.M) (e := 2 * ε) mB (by
      filter_upwards [hκ] with y ⟨a, b⟩
      subst b
      exact pair_diff S hC hD hk hp hw a hr h (g := fun q => Φ (y, q)) (mΦ.comp measurable_prodMk_left) (fun q => g1 _) (hg y) hl hB)
  have mo : Measurable fun q : Curve × Output => (S.F C D).outer X (C.missing S.L D false q.1) q.2 univ :=
    ((oK _ (ff S hC hD)).measurable_coe .univ).comp (measurable_const.prodMk
      (((meas_missing S C D false).comp measurable_fst).prodMk measurable_snd))
  have a2 := avg_diff (ρ := cutK S hC hD) (τ := τ) (meas_steO n) (x := X) (θ := S.rho D C X) mo
    (M := S.M) (e := 2 * ε) mB (by
      filter_upwards [hρ] with y ⟨a, b⟩
      subst b
      have := pair_diff S hC hD hk hp hw a hr h (g := fun _ => 1) measurable_const (fun q => le_rfl) (fun _ _ _ _ _ _ _ => rfl) hl hB
      simpa only [lintegral_const, one_mul] using this)
  have a3 := (nn_le S hC hD mΦ g1 hκ).and hd
  rw [← cut_eq' S hC hD hr] at a3
  filter_upwards [a1, a2, twin_ae (meas_steO n) h a3] with q b1 b2 ⟨b3, b4, _⟩ n1 n2
  have c1 : |(Nn S C D Φ κ (X, q.1)).toReal - (Nn S C D Φ κ (X, q.2)).toReal| ≤ 2 * ε := b1 n1 n2
  have c2 : |(S.den D C (X, q.1)).toReal - (S.den D C (X, q.2)).toReal| ≤ 2 * ε := b2 n1 n2
  obtain ⟨-, d1, -, d2⟩ := wd_eq S hI b3.1 b3.2.1 b3.2.2
  obtain ⟨-, d3, -, d4⟩ := wd_eq S hI b4.1 b4.2.1 b4.2.2
  rw [d1, d3]
  have hN : (Nn S C D Φ κ (X, q.2)).toReal ≤ S.M := ENNReal.toReal_le_of_le_ofReal hM.le b4.1
  refine (quot_close hM (Real.exp_pos _) ENNReal.toReal_nonneg hN d2 d4 c1 c2).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (Nat.cast_le.2 hI)) (by positivity)

end IGBlueprint.Lib.N12_2Fin.Osc
