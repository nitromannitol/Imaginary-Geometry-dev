import IGBlueprint.Lib.N12_2FinOscOne

/-!
# Node 12.2: the density on one copy is almost a function of the ends

`fib_osc`: the density is close to its average, for almost every record of the input. `copy_osc`: the same on one copy, with the identity of
the laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} (S : Sys k p)

theorem bW_pos (I : ℕ) : 0 < bW S I := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  unfold bW; positivity

variable {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D) (hk : ordinary k) (hp : p.valid) (hw : p.one = none)
include hC hD hk hp hw

/-- **The density on one copy.** -/
theorem copy_osc {P : Measure Chain} (hP : StripChain p k P) {n I : ℕ} (hI : idx C ≤ I) {Φ : Pst × (Output × Remainders) → ℝ≥0∞}
    (mΦ : Measurable Φ) (g1 : ∀ q, Φ q ≤ 1) {H R ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ y z t r, Whole (z, r) → Whole (t, r) → steO n z = steO n t → MatO H z t → Φ (y, (z, r)) = Φ (y, (t, r)))
    (hl : C.locality p S.L D R ε (S.F C D)) {B : Set Update} (mB : MeasurableSet B)
    (hB : ∀ X z t, (X, z) ∉ B → (X, t) ∉ B → steO n z = steO n t → MatO H z t ∧ C.matchEnds p S.L D R z t) :
    ∃ (u : Curve × SteO → ℝ) (W : Update → ℝ≥0∞), Measurable u ∧ (∀ x, 0 ≤ u x) ∧ Measurable W ∧
      ((P.restrict {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C}).withDensity fun X =>
        Φ (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1))).map (fun X => S.obs D C (Sys.upd k p X)) = (S.qOne P D C).withDensity W ∧
      ∫⁻ z, ENNReal.ofReal |u (z.1, steO n z.2) - (W z).toReal| ∂S.qOne P D C ≤ ENNReal.ofReal (Real.exp (-idx C)) *
        (ENNReal.ofReal S.M * (ENNReal.ofReal (eW S I ε) * ENNReal.ofReal S.M + 2 * (ENNReal.ofReal (bW S I) * S.ref P D C B))) := by
  have hPp := hP.1
  have hM : 0 < S.M := one_pos.trans_le S.hM
  have hQ := prob_Q hk hp hw
  have he : 0 ≤ eW S I ε := by unfold eW; positivity
  have hb := (bW_pos S I).le
  have hc : (0 : ℝ) < Real.exp (-idx C) := Real.exp_pos _
  obtain ⟨E, κ, i1, mE, h1, h2, h3, h4⟩ := past_dis S hC hD hk hp hP
  have hOne : Nonempty Output := (nonempty_of_isProbabilityMeasure P).map fun X => ((X 0).walks p k, X.old 1)
  obtain ⟨τ, i2, hτ⟩ := pair_ker (cutK S hC hD) (meas_steO n)
  have mW := meas_Wd S hC hD hQ I mΦ κ
  have md := meas_den S hC hD hQ
  have mN := meas_Nn S hC hD mΦ κ
  have h4' : ∀ᵐ X ∂S.inp P D C, ∀ᵐ y ∂κ X, y.1 ∈ C.mTest S.L D false false ∧ C.middle S.L D false y.1 = X :=
    h4.mono fun X hX => hX.mono fun y hy => ⟨broad_of_longer S C D _ (h1 y hy.1), hy.2⟩
  have hmass : ∀ᵐ X ∂S.inp P D C, (S.F C D).reference X univ ≤ ENNReal.ofReal S.M := by
    filter_upwards [h4] with X hX
    obtain ⟨y, hy, he⟩ := hX.exists
    rw [← he]; exact ref_mass S hC hD hk hp hw (h1 y hy)
  have hac := inp_ac S hC hD hk hp hw hP
  -- the density with respect to the comparison law
  have hN : ∀ᵐ z ∂S.ref P D C, Nn S C D Φ κ z ≤ ENNReal.ofReal S.M :=
    ref_ae S hC hD (B := {z | Nn S C D Φ κ z ≤ ENNReal.ofReal S.M}) (measurableSet_le mN measurable_const)
      (h4'.mono fun X hX => nn_le S hC hD mΦ g1 hX)
  have hden := den_bd S hC hD hk hp hw hP
  have mcd : Measurable fun z => ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z := measurable_const.mul md
  let u₀ : Curve × SteO → ℝ≥0∞ := fun q => ∫⁻ t, Wd S C D I Φ κ (q.1, t) ∂τ q
  have mu₀ : Measurable u₀ :=
    (mW.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd) : Measurable fun q : (Curve × SteO) × Output =>
      Wd S C D I Φ κ (q.1.1, q.2)).lintegral_kernel_prod_right' (κ := τ)
  refine ⟨fun q => (u₀ q).toReal, Wd S C D I Φ κ, mu₀.ennreal_toReal, fun q => ENNReal.toReal_nonneg, mW, ?_, ?_⟩
  · rw [comp_eq S hC hD hk hp hw hP mΦ mE h1 h2 h3]
    unfold Sys.qOne
    rw [← withDensity_mul _ mcd mW]
    refine withDensity_congr_ae ?_
    filter_upwards [hN, hden] with z a b
    exact (wd_eq S hI a b.1 b.2).2.2.1.symm
  -- the oscillation
  let g : Update → ℝ≥0∞ := fun z => ENNReal.ofReal |(u₀ (z.1, steO n z.2)).toReal - (Wd S C D I Φ κ z).toReal|
  have mg : Measurable g := by
    have m1 : Measurable fun z : Update => (z.1, steO n z.2) := measurable_fst.prodMk ((meas_steO n).comp measurable_snd)
    exact (continuous_abs.measurable.comp ((mu₀.comp m1).ennreal_toReal.sub mW.ennreal_toReal)).ennreal_ofReal
  have fib : ∀ᵐ X ∂S.inp P D C, ∫⁻ z, g (X, z) ∂(S.F C D).reference X ≤ ENNReal.ofReal (eW S I ε) * ENNReal.ofReal S.M +
      2 * (ENNReal.ofReal (bW S I) * (S.F C D).reference X (Prod.mk X ⁻¹' B)) := by
    filter_upwards [h4', hmass, hac.ae_le (rho_good S hC hD hQ).2.2, hac.ae_le (den_bd' S hC hD hQ)] with X a1 a2 a3 a4
    have a5 := wd_close S hC hD hk hp hw hI a2 (hτ X) mΦ g1 hε hg hl (B := Prod.mk X ⁻¹' B) (measurable_prodMk_left mB)
      (fun z hz t ht => hB X z t hz ht) a1 a3.1 a4
    have a6 := osc_avg (meas_steO n) (hτ X) (w := fun z => Wd S C D I Φ κ (X, z)) (mW.comp measurable_prodMk_left) hb he
      (fun z => wd_le S I Φ κ _) (measurable_prodMk_left mB) a5
    rw [cut_eq' S hC hD a2] at a6
    exact a6.trans (add_le_add (mul_le_mul' le_rfl a2) le_rfl)
  have inp1 : S.inp P D C univ ≤ 1 := by
    have mmo : Measurable fun X : Chain => C.middle S.L D false (X.old 0) := (meas_middle S C D false).comp (measurable_old 0)
    unfold Sys.inp
    rw [Measure.map_apply mmo .univ, preimage_univ, Measure.restrict_apply_univ]
    exact prob_le_one
  have e1 : ∫⁻ z, g z ∂S.ref P D C ≤ ENNReal.ofReal (eW S I ε) * ENNReal.ofReal S.M + 2 * (ENNReal.ofReal (bW S I) * S.ref P D C B) := by
    have e2 : ∫⁻ z, g z ∂S.ref P D C = ∫⁻ X, ∫⁻ z, g (X, z) ∂(S.F C D).reference X ∂S.inp P D C := lint_ref' (ff S hC hD) mg
    have e3 : S.ref P D C B = ∫⁻ X, (S.F C D).reference X (Prod.mk X ⁻¹' B) ∂S.inp P D C := by
      rw [← lintegral_indicator_one mB]
      refine (lint_ref' (ff S hC hD) (measurable_one.indicator mB)).trans (lintegral_congr fun X => ?_)
      rw [← lintegral_indicator_one (measurable_prodMk_left mB)]; rfl
    have m3 : Measurable fun X => (S.F C D).reference X (Prod.mk X ⁻¹' B) := by
      have := Kernel.measurable_kernel_prodMk_left (κ := rK (S.F C D) (ff S hC hD)) mB
      simpa only [rK_eq] using this
    rw [e2, e3]
    refine (lintegral_mono_ae fib).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (m3.const_mul _), lintegral_const_mul _ m3]
    exact add_le_add ((mul_le_mul' le_rfl inp1).trans (mul_one _).le) le_rfl
  have e4 : ∫⁻ z, g z ∂S.qOne P D C ≤ ENNReal.ofReal (Real.exp (-idx C)) * (ENNReal.ofReal S.M * ∫⁻ z, g z ∂S.ref P D C) := by
    unfold Sys.qOne
    rw [lintegral_withDensity_eq_lintegral_mul _ mcd mg, ← mul_assoc, ← lintegral_const_mul _ mg]
    refine lintegral_mono_ae ?_
    filter_upwards [hden] with z hz
    exact mul_le_mul' (mul_le_mul' le_rfl hz.2) le_rfl
  exact e4.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl e1))

end IGBlueprint.Lib.N12_2Fin.Osc
