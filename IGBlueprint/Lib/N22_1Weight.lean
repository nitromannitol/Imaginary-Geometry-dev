import IGBlueprint.Lib.N22_1WeightCmp
import IGBlueprint.Lib.N22_1WeightRec
import IGBlueprint.Lib.N24_3FinStop

/-!
# Node 22.1: finite weights for the lifted law

`finite_weight`: the law `flatLift J O` of the ray of an exit law and the flat plane field gives a
finite integral to some positive weight `w ≤ 1` of the record of the ray at the time `S` stopped at
the exit from `V`.

The levels `C n` of `exists_levels` cover the record space up to a null set. The conditional
probability `β n` of `C n` given the field on `O` has, after the shift of the field by `y`, mean at
most `exp((n+1)|y| - y²/(2(n+1)))` under the proper field (`tilt_mean`: the shift is the tilt by a
cutoff function `y θ`, and the tilt is conditioned on the record). By `flat_le` the mean of `β n`
under the flat field is at most a constant times `∫ dy/(1 + y²)`. So the law of the record under
`flatLift J O` is σ-finite, which gives the weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- the conditional probability of a set of rays given the field on `O` -/
def cp (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) (B : Set PlaneRay)
    (f : Fld O) : ℝ≥0∞ := rayCond J O f (rayDecode ⁻¹' B)

section Cond

variable {J : Measure (ExitPair U)} [IsProbabilityMeasure J] {B : Set PlaneRay}

theorem measurable_cp (hB : MeasurableSet B) : Measurable (cp J O B) :=
  Kernel.measurable_coe _ (measurable_rayDecode hB)

theorem cp_le_one (f : Fld O) : cp J O B f ≤ 1 := by
  have : IsMarkovKernel (rayCond J O) := by unfold rayCond; infer_instance
  exact prob_le_one

/-- **Locality, for sets of rays and nonnegative functions of the field.** -/
theorem lint_loc (hOU : O ≤ U)
    (hloc : ∀ v : PlaneRay → ℂ, Measurable v → (∀ e, ‖v e‖ ≤ 1) →
      ∀ g : Fld U → ℂ, Measurable g → (∀ h, ‖g h‖ ≤ 1) → ∫ x, g x.2 * v x.1 ∂J =
        ∫ x, g x.2 * ∫ s, v (rayDecode s) ∂rayCond J O (restrictField O x.2) ∂J)
    (hB : MeasurableSet B) {F : Fld U → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Prod.fst ⁻¹' B, F x.2 ∂J = ∫⁻ x, cp J O B (restrictField O x.2) * F x.2 ∂J := by
  have hmk : IsMarkovKernel (rayCond J O) := by unfold rayCond; infer_instance
  have hres : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hOU
  have hβ : Measurable fun x : ExitPair U => cp J O B (restrictField O x.2) :=
    (measurable_cp hB).comp (hres.comp measurable_snd)
  have hB' : MeasurableSet (Prod.fst ⁻¹' B : Set (ExitPair U)) := measurable_fst hB
  have key : (J.restrict (Prod.fst ⁻¹' B)).map Prod.snd =
      (J.withDensity fun x => cp J O B (restrictField O x.2)).map Prod.snd := by
    refine Measure.ext fun A hA => ?_
    have hA' : MeasurableSet (Prod.snd ⁻¹' A : Set (ExitPair U)) := measurable_snd hA
    rw [Measure.map_apply measurable_snd hA, Measure.map_apply measurable_snd hA,
      Measure.restrict_apply hA', withDensity_apply _ hA']
    have hbd : ∀ {α : Type} (T : Set α) (a : α), ‖T.indicator (fun _ => (1 : ℂ)) a‖ ≤ 1 :=
      fun T a => by by_cases h : a ∈ T <;> simp [h]
    have h1 := hloc (B.indicator fun _ => 1) (measurable_const.indicator hB) (hbd B)
      (A.indicator fun _ => 1) (measurable_const.indicator hA) (hbd A)
    have e1 : ∀ x : ExitPair U, A.indicator (fun _ => (1 : ℂ)) x.2 *
        B.indicator (fun _ => (1 : ℂ)) x.1 =
          (Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B).indicator (fun _ => (1 : ℂ)) x := fun x => by
      by_cases h2 : x.2 ∈ A <;> by_cases h3 : x.1 ∈ B <;> simp [h2, h3]
    have e2 : ∀ f : Fld O, ∫ s, B.indicator (fun _ => (1 : ℂ)) (rayDecode s) ∂rayCond J O f =
        ((cp J O B f).toReal : ℂ) := fun f => by
      have : (fun s => B.indicator (fun _ => (1 : ℂ)) (rayDecode s)) =
          (rayDecode ⁻¹' B).indicator fun _ => 1 := rfl
      rw [this, integral_indicator_const _ (measurable_rayDecode hB)]
      simp [cp, measureReal_def]
    have e3 : ∀ x : ExitPair U, A.indicator (fun _ => (1 : ℂ)) x.2 *
        ((cp J O B (restrictField O x.2)).toReal : ℂ) =
          (((Prod.snd ⁻¹' A).indicator
            (fun x => (cp J O B (restrictField O x.2)).toReal) x : ℝ) : ℂ) := fun x => by
      by_cases h2 : x.2 ∈ A <;> simp [h2]
    simp only [e1, e2, e3] at h1
    rw [integral_indicator_const _ (hA'.inter hB'), integral_complex_ofReal,
      integral_indicator hA'] at h1
    have h2 : (J (Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B)).toReal =
        ∫ x in Prod.snd ⁻¹' A, (cp J O B (restrictField O x.2)).toReal ∂J := by
      have h3 : ((J.real (Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B) : ℝ) : ℂ) =
          ((∫ x in Prod.snd ⁻¹' A, (cp J O B (restrictField O x.2)).toReal ∂J : ℝ) : ℂ) := by
        rw [← h1]; simp
      exact_mod_cast h3
    rw [integral_toReal hβ.aemeasurable (Eventually.of_forall fun x =>
      (cp_le_one _).trans_lt ENNReal.one_lt_top)] at h2
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).1 h2
    refine ((lintegral_mono fun x => cp_le_one _).trans_lt ?_).ne
    rw [lintegral_const, one_mul]
    exact measure_lt_top _ _
  rw [← lintegral_map hF measurable_snd, key, lintegral_map hF measurable_snd]
  exact lintegral_withDensity_eq_lintegral_mul _ hβ (hF.comp measurable_snd)

/-- **The mean after a shift is a tilted mean.** -/
theorem tilt_mean (hU : properData U m) (hOU : O ≤ U) (hG : GFF J Prod.snd m)
    (hloc : ∀ v : PlaneRay → ℂ, Measurable v → (∀ e, ‖v e‖ ≤ 1) →
      ∀ g : Fld U → ℂ, Measurable g → (∀ h, ‖g h‖ ≤ 1) → ∫ x, g x.2 * v x.1 ∂J =
        ∫ x, g x.2 * ∫ s, v (rayDecode s) ∂rayCond J O (restrictField O x.2) ∂J)
    (hB : MeasurableSet B) (θ : zsSub (U : Set ℂ)) (hθ : ∀ z ∈ points O, θ.1 z = 1) (y : ℝ) :
    ∫⁻ T, cp J O B (shift (restrictField O T) y) ∂gffLaw U m =
      ∫⁻ x in Prod.fst ⁻¹' B, ENNReal.ofReal (N26_1Fin.dens m θ y x.2) ∂J := by
  have hml := locallyIntegrableOn_of_proper hU
  have hZ := hU.1.2
  have hG0 := N25_2.gff_gffLaw hZ hml
  have hres : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hOU
  have hs : Measurable fun f : Fld O => shift f y :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  have hd : Measurable fun T : Fld U => ENNReal.ofReal (N26_1Fin.dens m θ y T) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact ((measurable_distOn_apply _).const_mul y).add_const _
  have hF : Measurable fun T : Fld U => cp J O B (shift (restrictField O T) y) :=
    (measurable_cp hB).comp (hs.comp hres)
  have hc : Measurable fun T : Fld U => cp J O B (restrictField O T) := (measurable_cp hB).comp hres
  have ha : Measurable fun T : Fld U => id T + (-y) • regular U θ.1 := N25_2.measurable_add_fld _
  have e1 : ∀ T : Fld U, shift (restrictField O (id T + (-y) • regular U θ.1)) y =
      restrictField O T := fun T => by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, N2_3R.restrictField_apply hOU, N2_3R.restrictField_apply hOU]
    show T _ + (-y) * regular U θ.1 _ + y * mass φ = _
    rw [N26_1Fin.regular_zs θ.2.1.continuous]
    have e2 : ∫ z, θ.1 z * asTest U φ z = mass φ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show θ.1 z * asTest U φ z = φ z
      rw [N4_7.asTest_apply hOU]
      by_cases hz : z ∈ points O
      · rw [hθ z hz, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
    rw [e2]; ring
  have h1 := gff_map_eq hU (N26_1Fin.gff_tilt hZ hml hG0 θ y)
  calc ∫⁻ T, cp J O B (shift (restrictField O T) y) ∂gffLaw U m
      = ∫⁻ T, cp J O B (restrictField O T) ∂(gffLaw U m).withDensity
          fun T => ENNReal.ofReal (N26_1Fin.dens m θ y (id T)) := by
        rw [← h1, lintegral_map hF ha, h1]
        exact lintegral_congr fun T => by rw [e1]
    _ = ∫⁻ T, ENNReal.ofReal (N26_1Fin.dens m θ y T) * cp J O B (restrictField O T) ∂gffLaw U m :=
        lintegral_withDensity_eq_lintegral_mul _ hd hc
    _ = ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens m θ y x.2) * cp J O B (restrictField O x.2) ∂J := by
        rw [← gff_map_eq hU hG]
        exact lintegral_map (hd.mul hc) measurable_snd
    _ = _ := by
        rw [lint_loc hOU hloc hB hd]
        exact lintegral_congr fun x => mul_comm _ _

end Cond

/-- the elementary integral over the shifts -/
theorem shift_integral {N : ℝ} (hN : 1 ≤ N) {D : ℝ≥0∞} (hD : D < ⊤) {X : ℝ → ℝ≥0∞}
    (hX : ∀ y, X y ≤ ENNReal.ofReal (Real.exp (N * |y| - y ^ 2 / (2 * N)))) :
    ∫⁻ y : ℝ, min 1 ((ENNReal.ofReal ((1 + y ^ 2) / (4 * N)))⁻¹ *
      (D + ENNReal.ofReal (Real.exp ((1 + y ^ 2) / (4 * N)) - 1) * X y)) < ⊤ := by
  have hN0 : 0 < N := by linarith
  set c := D + ENNReal.ofReal (Real.exp (N ^ 3 + 1)) with hc
  have hct : c < ⊤ := ENNReal.add_lt_top.2 ⟨hD, ENNReal.ofReal_lt_top⟩
  have hi : ∫⁻ y : ℝ, ENNReal.ofReal (4 * N * (1 + y ^ 2)⁻¹) < ⊤ := by
    have := (integrable_inv_one_add_sq.const_mul (4 * N)).lintegral_lt_top
    exact this
  refine lt_of_le_of_lt (lintegral_mono (g := fun y =>
    ENNReal.ofReal (4 * N * (1 + y ^ 2)⁻¹) * c) fun y => ?_) ?_
  · refine (min_le_right _ _).trans ?_
    have hl : 0 < (1 + y ^ 2) / (4 * N) := by positivity
    refine mul_le_mul' (le_of_eq ?_) (add_le_add_right ?_ D)
    · rw [← ENNReal.ofReal_inv_of_pos hl]
      congr 1
      field_simp
    · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)) (hX y)).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : (1 + y ^ 2) / (4 * N) = 1 / (4 * N) + y ^ 2 / (4 * N) := add_div _ _ _
      have h2 : y ^ 2 / (2 * N) = 2 * (y ^ 2 / (4 * N)) := by field_simp; norm_num
      have h3 : 1 / (4 * N) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h4 : N * |y| ≤ N ^ 3 + y ^ 2 / (4 * N) := by
        have h5 : N ^ 3 + y ^ 2 / (4 * N) - N * |y| = (2 * N ^ 2 - |y|) ^ 2 / (4 * N) := by
          rw [← sq_abs y]; field_simp; ring
        have h6 : 0 ≤ (2 * N ^ 2 - |y|) ^ 2 / (4 * N) := by positivity
        linarith
      rw [h1, h2]
      linarith
  · rw [lintegral_mul_const' _ _ hct.ne]
    exact ENNReal.mul_lt_top hi hct

/-- a measurable version of the record -/
def recM (V : Window) (S : ℝ) (e : PlaneRay) : ℝ × PlaneRay :=
  (min S (onGood (fun e => e.exitTime V) e),
    onGood (fun e' => e'.absolute (min S (onGood (fun e => e.exitTime V) e'))) e)

theorem measurable_recM (V : Window) (S : ℝ) : Measurable (recM V S) := by
  have h : Measurable fun e : PlaneRay => min S (onGood (fun e => e.exitTime V) e) :=
    measurable_const.min (measurable_onGood (measurable_exitTime V))
  exact h.prodMk (N24_3Fin.abs_read h)

theorem recM_eq (V : Window) (S : ℝ) {e : PlaneRay} (he : e ∈ Good) :
    recM V S e = (min S (e.exitTime V), e.absolute (min S (e.exitTime V))) := by
  unfold recM
  rw [onGood_eq he, onGood_eq he, onGood_eq he]

theorem finite_weight (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] (hJ : ExitPrescription p m V J)
    (hloc : ∀ v : PlaneRay → ℂ, Measurable v → (∀ e, ‖v e‖ ≤ 1) →
      ∀ g : Fld U → ℂ, Measurable g → (∀ h, ‖g h‖ ≤ 1) → ∫ x, g x.2 * v x.1 ∂J =
        ∫ x, g x.2 * ∫ s, v (rayDecode s) ∂rayCond J O (restrictField O x.2) ∂J) (S : ℝ) :
    ∃ w : ℝ × PlaneRay → ℝ≥0∞, Measurable w ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      ∫⁻ x, w (min S ((rayDecode x.1).exitTime V),
        (rayDecode x.1).absolute (min S ((rayDecode x.1).exitTime V))) ∂flatLift J O < ⊤ := by
  have _ := hp
  have _ := hVO
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  obtain ⟨ψ, hψ1, hψ2, hψ3, W, -, hW, hψ4⟩ :=
    N26_1Fin.exists_plateau (U := U) hO.2.2.1 hO.2.2.2
  let θ : zsSub (U : Set ℂ) := ⟨ψ, hψ1, hψ2, hψ3⟩
  have hθ : ∀ z ∈ points O, θ.1 z = 1 := fun z hz => hψ4 (hW (subset_closure hz))
  obtain ⟨C, hC, hcov, hlev⟩ := exists_levels hU hV hJ hO.1 θ hθ S
  obtain ⟨D, hD, hflat⟩ := flat_le hU hO.2.2 hO.1
  have hgood := ae_good hJ
  have hres : Measurable (restrictField (U := ⊤) O) := N2_3R.measurable_restrictField le_top
  have hrd : Measurable fun x : RayPath × Fld ⊤ => recM V S (rayDecode x.1) :=
    (measurable_recM V S).comp (measurable_rayDecode.comp measurable_fst)
  set ρ : Measure (ℝ × PlaneRay) :=
    (flatLift J O).map fun x => recM V S (rayDecode x.1) with hρ
  -- the levels have finite mass
  have hfin : ∀ n, ρ (C n) < ⊤ := fun n => by
    have hB : MeasurableSet (recM V S ⁻¹' C n) := measurable_recM V S (hC n)
    have h1 : ρ (C n) = ∫⁻ x, cp J O (recM V S ⁻¹' C n) (restrictField O x) ∂flat := by
      have hi : Measurable fun x : RayPath × Fld ⊤ =>
          ((fun x : RayPath × Fld ⊤ => recM V S (rayDecode x.1)) ⁻¹' C n).indicator
            (1 : RayPath × Fld ⊤ → ℝ≥0∞) x := measurable_one.indicator (hrd (hC n))
      rw [hρ, Measure.map_apply hrd (hC n), ← lintegral_indicator_one (hrd (hC n)),
        lintegral_flatLift J O hi]
      refine lintegral_congr fun h => ?_
      exact lintegral_indicator_one (measurable_rayDecode hB)
    rw [h1]
    have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    refine (hflat _ (measurable_cp hB) cp_le_one (fun y => (1 + y ^ 2) / (4 * ((n : ℝ) + 1)))
      fun y => by positivity).trans_lt (shift_integral hN hD fun y => ?_)
    rw [tilt_mean hU hOU hJ.1 hloc hB θ hθ y]
    refine le_trans (le_of_eq ?_) (hlev n y)
    rw [← lintegral_indicator (measurable_fst hB)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with x hx
    have e : recM V S x.1 = capRec V S x.1 := recM_eq V S hx
    by_cases hxC : capRec V S x.1 ∈ C n
    · rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' (recM V S ⁻¹' C n) by
        show recM V S x.1 ∈ C n; rwa [e]), indicator_of_mem hxC, one_mul]
    · rw [indicator_of_notMem (show x ∉ Prod.fst ⁻¹' (recM V S ⁻¹' C n) by
        show recM V S x.1 ∉ C n; rwa [e]), indicator_of_notMem hxC, zero_mul, ENNReal.ofReal_zero]
  -- they cover almost everything
  have hnull : ρ (⋃ n, C n)ᶜ = 0 := by
    have hm : MeasurableSet (⋃ n, C n)ᶜ := (MeasurableSet.iUnion hC).compl
    rw [hρ, Measure.map_apply hrd hm]
    have h1 : ∀ᵐ x ∂J, recM V S x.1 ∈ ⋃ n, C n := by
      filter_upwards [hcov, hgood] with x h2 h3
      rw [show recM V S x.1 = capRec V S x.1 from recM_eq V S h3]
      exact mem_iUnion.2 h2
    have h2 := ae_lift_ray hU hO hJ (q := fun e => recM V S e ∈ ⋃ n, C n) h1
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h2)
    exact hx
  have hσ : SigmaFinite ρ := by
    refine ⟨⟨⟨fun n => C n ∪ (⋃ n, C n)ᶜ, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
    · exact (measure_union_le _ _).trans_lt (by rw [hnull, add_zero]; exact hfin n)
    · rw [← iUnion_union]
      exact union_compl_self _
  obtain ⟨g, hg0, hg, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ one_ne_zero
  have hw : Measurable fun y => min (g y : ℝ≥0∞) 1 := hg.coe_nnreal_ennreal.min measurable_const
  refine ⟨fun y => min (g y : ℝ≥0∞) 1, hw, fun y =>
    ⟨lt_min (ENNReal.coe_pos.2 (hg0 y)) one_pos, min_le_right _ _⟩, ?_⟩
  calc ∫⁻ x, min (g (min S ((rayDecode x.1).exitTime V),
        (rayDecode x.1).absolute (min S ((rayDecode x.1).exitTime V))) : ℝ≥0∞) 1 ∂flatLift J O
      = ∫⁻ x, min (g (recM V S (rayDecode x.1)) : ℝ≥0∞) 1 ∂flatLift J O :=
        lintegral_congr fun x => by rw [recM_eq V S (rayDecode_good x.1)]
    _ = ∫⁻ y, min (g y : ℝ≥0∞) 1 ∂ρ := (lintegral_map hw hrd).symm
    _ ≤ ∫⁻ y, (g y : ℝ≥0∞) ∂ρ := lintegral_mono fun y => min_le_left _ _
    _ < 1 := hgi
    _ < ⊤ := ENNReal.one_lt_top

end IGBlueprint.Lib.N22_1Weight
