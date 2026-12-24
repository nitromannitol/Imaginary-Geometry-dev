import IGBlueprint.Lib.N12_2FinOscCop
import IGBlueprint.Lib.N12_2FinOscPrb
import IGBlueprint.Lib.N12_2FinLocAux

/-!
# Node 12.2: the step `OscStep`

`oscStep`: a density which sees the output through its ends only is almost a function of the ends (`copy_osc`, on each copy).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The error on one copy. -/
def errC (S : Sys k p) (I : ℕ) (ε : ℝ) : ℝ := S.M * (eW S I ε * S.M + 2 * (bW S I * (S.M * ε)))

/-- **One copy**, for a large starting level. -/
theorem one_osc (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) {P : Measure Chain} (hP : StripChain p k P)
    (n I : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ H : ℝ, 0 < H ∧ ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → Adm S D ∧ ∀ C : Copy S.A, C.compatible →
      ∀ Φ : Pst × (Output × Remainders) → ℝ≥0∞, Measurable Φ → (∀ q, Φ q ≤ 1) → (I < idx C → ∀ q, Φ q = 0) →
      (∀ y z t r, Whole (z, r) → Whole (t, r) → steO n z = steO n t → MatO H z t → Φ (y, (z, r)) = Φ (y, (t, r))) →
      ∃ (u : Curve × SteO → ℝ) (W : Update → ℝ≥0∞), Measurable u ∧ (∀ x, 0 ≤ u x) ∧ Measurable W ∧
        ((P.restrict {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C}).withDensity fun X =>
          Φ (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1))).map (fun X => S.obs D C (Sys.upd k p X)) = (S.qOne P D C).withDensity W ∧
        ∫⁻ z, ENNReal.ofReal |u (z.1, steO n z.2) - (W z).toReal| ∂S.qOne P D C ≤
          ENNReal.ofReal (Real.exp (-idx C)) * ENNReal.ofReal (errC S I ε) := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  obtain ⟨R, hR, hloc⟩ := S.local' ε hε
  obtain ⟨H, hH, D₁, h1⟩ := good_ev hk hp hw S hP n hε
  obtain ⟨D₂, h2⟩ := good_match S n H R hR
  obtain ⟨D₃, h3⟩ := adm_ev S
  obtain ⟨D₄, h4⟩ := clear_ev p
  refine ⟨H, hH, max (max D₁ D₂) (max D₃ (D₄ + 2 * R)), fun D hD => ?_⟩
  have d1 : D₁ ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have d2 : D₂ ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hA : Adm S D := h3 D ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have d4 : D₄ + 2 * R ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  refine ⟨hA, fun C hC Φ mΦ g1 g0 hg => ?_⟩
  by_cases hI : idx C ≤ I
  · obtain ⟨B, mB, b1, b2⟩ := bad_set hk hp S hP hC hA {u | GoodU p n H D u}
    obtain ⟨u, W, a1, a2, a3, a4, a5⟩ := copy_osc S hC hA hk hp hw hP hI mΦ g1 hε.le hg (hloc C hC D hA.1 (h4 _ (by linarith))) mB
      (fun X z t hz ht hs => by
        obtain ⟨u, u1, u2, u3⟩ := b2 _ hz
        obtain ⟨v, v1, v2, v3⟩ := b2 _ ht
        have := h2 D d2 C u v u1 v1 u2 v2 (by rw [u3, v3]; exact hs)
        rwa [u3, v3] at this)
    refine ⟨u, W, a1, a2, a3, a4, a5.trans (mul_le_mul' le_rfl ?_)⟩
    have r1 : S.ref P D C B ≤ ENNReal.ofReal (S.M * ε) := by
      rw [ENNReal.ofReal_mul hM.le]
      exact (ref_le S hC hA hk hp hw hP mB).trans (mul_le_mul' le_rfl (b1.trans (h1 D d1)))
    have hb := (bW_pos S I).le
    have he : 0 ≤ eW S I ε := by unfold eW; positivity
    unfold errC
    rw [ENNReal.ofReal_mul hM.le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul he, ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_mul hb, ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl r1)))
  · have g0' : ∀ X : Chain, Φ (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1)) = 0 := fun X => g0 (not_le.1 hI) _
    refine ⟨fun _ => 0, fun _ => 0, measurable_const, fun _ => le_rfl, measurable_const, ?_, ?_⟩
    · simp only [g0']
      have e : ∀ {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω), m.withDensity (fun _ => (0 : ℝ≥0∞)) = 0 := fun m => withDensity_zero
      rw [e, e, Measure.map_zero]
    · simp

/-- **The step `OscStep`.** -/
theorem oscStep (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : OscStep S := by
  intro A P hP n I ε hε
  have hM : 0 < S.M := one_pos.trans_le S.hM
  -- the size of the error is linear
  set K : ℝ := (Wt S).toReal * errC S I 1 with hK
  have hK0 : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg (by unfold errC eW bW; positivity)
  have lin : ∀ x : ℝ, errC S I x = errC S I 1 * x := fun x => by unfold errC eW; ring
  have hx : 0 < ε / (K + 1) := by positivity
  obtain ⟨H, hH, D₁, h1⟩ := one_osc hk hp hw S hP.1 n I hx
  refine ⟨H, hH, D₁, fun D hD Φ mΦ g1 g0 hg => ?_⟩
  obtain ⟨hA, h2⟩ := h1 D hD
  choose u W a1 a2 a3 a4 a5 using fun C : {C : Copy S.A // C.compatible} =>
    h2 C.1 C.2 (Φ C.1) (mΦ C.1) (g1 C.1) (fun h q => g0 C.1 q h) (hg C.1)
  let u' : (Copy S.A × Curve) × SteO → ℝ := fun q => if h : q.1.1.compatible then u ⟨q.1.1, h⟩ (q.1.2, q.2) else 0
  let W' : Copy S.A × Update → ℝ≥0∞ := fun q => if h : q.1.compatible then W ⟨q.1, h⟩ q.2 else 0
  have mW' : Measurable W' := measurable_from_prod_countable_right fun C => by
    by_cases h : C.compatible
    · have : (fun z => W' (C, z)) = W ⟨C, h⟩ := funext fun z => dite_eq_left h
      show Measurable fun z => W' (C, z)
      rw [this]; exact a3 _
    · have : (fun z => W' (C, z)) = fun _ => 0 := funext fun z => dite_eq_right h
      show Measurable fun z => W' (C, z)
      rw [this]; exact measurable_const
  have mu' : Measurable u' := by
    have m1 : Measurable fun q : Copy S.A × (Curve × SteO) => u' ((q.1, q.2.1), q.2.2) := measurable_from_prod_countable_right fun C => by
      by_cases h : C.compatible
      · have : (fun z : Curve × SteO => u' ((C, z.1), z.2)) = u ⟨C, h⟩ := funext fun z => dite_eq_left h
        show Measurable fun z : Curve × SteO => u' ((C, z.1), z.2)
        rw [this]; exact a1 _
      · have : (fun z : Curve × SteO => u' ((C, z.1), z.2)) = fun _ => 0 := funext fun z => dite_eq_right h
        show Measurable fun z : Curve × SteO => u' ((C, z.1), z.2)
        rw [this]; exact measurable_const
    exact m1.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine ⟨u', W', mu', fun q => ?_, mW', ?_, ?_⟩
  · show 0 ≤ if h : q.1.1.compatible then u ⟨q.1.1, h⟩ (q.1.2, q.2) else 0
    split_ifs
    · exact a2 _ _
    · exact le_rfl
  · unfold Sys.wLaw Sys.qLaw
    rw [withDensity_sum]
    refine congrArg Measure.sum (funext fun C => ?_)
    have mU := upd_aem hk hp hP.1
    have mg : AEMeasurable (fun X => S.obs D C.1 (Sys.upd k p X)) P := (meas_obs S C.1 D).comp_aemeasurable mU
    have hac : ∀ (G : Chain → ℝ≥0∞) (N : Set Chain), (P.restrict N).withDensity G ≪ P := fun G N =>
      (withDensity_absolutelyContinuous _ G).trans Measure.absolutelyContinuous_restrict
    have e1 := congrArg (Measure.map (Prod.mk C.1)) (a4 C)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable (mg.mono_ac (hac _ _))] at e1
    refine e1.trans (Measure.ext fun B hB => ?_)
    have e2 : ∀ z, W' (C.1, z) = W C z := fun z => dite_eq_left C.2
    rw [Measure.map_apply measurable_prodMk_left hB, withDensity_apply _ (measurable_prodMk_left hB), withDensity_apply _ hB,
      setLIntegral_map hB mW' measurable_prodMk_left]
    simp only [e2]
  · have mq : Measurable fun z : Copy S.A × Update => ENNReal.ofReal |u' (keep n z) - (W' z).toReal| :=
      (continuous_abs.measurable.comp ((mu'.comp (meas_keep n)).sub mW'.ennreal_toReal)).ennreal_ofReal
    unfold Sys.qLaw
    rw [lintegral_sum_measure]
    calc _ ≤ ∑' C : {C : Copy S.A // C.compatible}, ENNReal.ofReal (Real.exp (-idx C.1)) * ENNReal.ofReal (errC S I (ε / (K + 1))) := by
          refine ENNReal.tsum_le_tsum fun C => ?_
          rw [lintegral_map mq measurable_prodMk_left]
          refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (a5 C)
          have e2 : W' (C.1, z) = W C z := dite_eq_left C.2
          have e3 : u' (keep n (C.1, z)) = u C (z.1, steO n z.2) := dite_eq_left C.2
          rw [e2, e3]
      _ = Wt S * ENNReal.ofReal (errC S I (ε / (K + 1))) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((Wt S).toReal * errC S I (ε / (K + 1))) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (wt_fin S)]
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [lin, ← mul_assoc, ← hK, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

end IGBlueprint.Lib.N12_2Fin.Osc

namespace IGBlueprint.Lib.N12_2Fin

/-- **The step `OscStep`.** -/
theorem oscStep {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : OscStep S :=
  Osc.oscStep hk hp hw S

end IGBlueprint.Lib.N12_2Fin
