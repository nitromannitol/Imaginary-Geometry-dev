import IGBlueprint.Lib.N29_6Banks
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1ExitSeamSetup
import IGBlueprint.Lib.N24_5H

/-!
# Node 29.6 (Stage 3): Invariance & Transfer to `exitJoint p m V U`

Proves:
1. **`banksAt_liftRay`**: `FreshTip`, `OuterArc`, and `BanksAt` are invariant under `N22_1.liftRay e i`.
2. **`banksAt_absolute`**: for `t ≤ T`, `FreshTip (e.absolute T) t ↔ FreshTip e t` and
   `BanksAt (e.absolute T) t ↔ BanksAt e t`.
3. **`ae_banksAt_rayLaw`**: Clause 1 of `IGBlueprint.n29_6` (100% unconditional!).
4. **`ae_banksAt_exitJoint_of_exitUnique`**: Clause 2 of `IGBlueprint.n29_6`, transferring
   `ae_banksAt_rayLaw` along the absolute compact-exit coupling (`N22_1.exists_absolute_exit_with_source`
   + `N22_1.forward_absolute_exit_graph_ac`) using ONLY the exact `n22_1` uniqueness premise
   `ExitUniquePremise p U m` (strictly `S22`-free and `S29Banks`-free).
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric InteractingSLE.GFF

/-- Exact verbatim first-clause uniqueness premise from `IGBlueprint.n22_1` (kept `S22`-free). -/
def ExitUniquePremise (p : Seed) (U : Window) (m : ℂ → ℝ) : Prop :=
  ∀ V, exitWindow V U → ∃! J' : Measure (ExitPair U), ExitPrescription p m V J'

/-! ### Part 1: Exact `Curve.ofFun` congruence on `unitInterval` -/

theorem curve_ofFun_congr_unitInterval {f g : ℝ → Sph}
    (h : ∀ u : unitInterval, f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 1
  congr 1
  funext p
  exact propext ⟨fun hp u => (hp u).trans (h u), fun hp u => (hp u).trans (h u).symm⟩

/-! ### Part 2: Invariance under `N22_1.liftRay` -/

theorem freshTip_liftRay (e : PlaneRay) (i : ℤ) (t : ℝ) :
    FreshTip (liftRay e i) t ↔ FreshTip e t := Iff.rfl

theorem outerArc_liftRay (e : PlaneRay) (i : ℤ) (t : ℝ) (s : Side) :
    OuterArc (liftRay e i) t s = OuterArc e t s := by
  have hw : (liftRay e i).w t = e.w t := by
    unfold PlaneRay.w
    rw [liftRay_frac]
  have hv : (liftRay e i).v t = e.v t := by
    unfold PlaneRay.v
    rw [hw]; rfl
  unfold OuterArc
  simp only [hv]
  rfl

theorem banksAt_liftRay (e : PlaneRay) (i : ℤ) (t : ℝ) :
    BanksAt (liftRay e i) t ↔ BanksAt e t := by
  have hw : (liftRay e i).w t = e.w t := by
    unfold PlaneRay.w
    rw [liftRay_frac]
  have hv : (liftRay e i).v t = e.v t := by
    unfold PlaneRay.v
    rw [hw]; rfl
  unfold BanksAt
  simp only [outerArc_liftRay, hv]
  rfl

/-! ### Part 3: Invariance under `PlaneRay.absolute T` for `t ≤ T` -/

theorem trace_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) :
    (e.absolute T).trace t = e.trace t := by
  unfold PlaneRay.trace PlaneRay.absolute
  congr 1
  ext z
  simp only [mem_image, mem_Iic, Function.comp_apply]
  constructor
  · rintro ⟨s, hst, rfl⟩
    exact ⟨s, hst, by rw [min_eq_right (hst.trans htT)]⟩
  · rintro ⟨s, hst, rfl⟩
    exact ⟨s, hst, by rw [min_eq_right (hst.trans htT)]⟩

theorem inv_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) :
    (e.absolute T).inv t = e.inv t := by
  unfold PlaneRay.inv
  rw [trace_absolute_of_le e htT]

theorem freshTip_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) :
    FreshTip (e.absolute T) t ↔ FreshTip e t := by
  have hηt : (e.absolute T).η t = e.η t := by
    simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right htT]
  have himg : (e.absolute T).η '' Iio t = e.η '' Iio t := by
    ext z
    simp only [mem_image, mem_Iio, PlaneRay.absolute, Function.comp_apply]
    constructor
    · rintro ⟨s, hst, rfl⟩
      exact ⟨s, hst, by rw [min_eq_right (hst.le.trans htT)]⟩
    · rintro ⟨s, hst, rfl⟩
      exact ⟨s, hst, by rw [min_eq_right (hst.le.trans htT)]⟩
  unfold FreshTip
  rw [hηt, himg]

theorem prefixTo_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) :
    (e.absolute T).prefixTo t = e.prefixTo t := by
  unfold PlaneRay.prefixTo
  apply curve_ofFun_congr_unitInterval
  intro u
  by_cases hu : (u : ℝ) ≤ 0
  · simp [hu]
  · have hu_pos : 0 < (u : ℝ) := lt_of_not_ge hu
    have hlog : Real.log (u : ℝ) ≤ 0 := Real.log_nonpos hu_pos.le u.2.2
    have hle : t + Real.log (u : ℝ) ≤ T := by linarith
    simp only [hu, ↓reduceIte, PlaneRay.absolute, Function.comp_apply, min_eq_right hle]

theorem portion_absolute_of_le (e : PlaneRay) {u t T : ℝ} (hut : u ≤ t) (htT : t ≤ T) :
    (e.absolute T).portion u t = e.portion u t := by
  unfold PlaneRay.portion
  apply curve_ofFun_congr_unitInterval
  intro x
  have hle : u + (t - u) * (x : ℝ) ≤ T := by
    have h1 : (t - u) * (x : ℝ) ≤ (t - u) * 1 :=
      mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.2 hut)
    linarith
  simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right hle]

theorem outerArc_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) (s : Side) :
    OuterArc (e.absolute T) t s = OuterArc e t s := by
  have hUt : (e.absolute T).U t = e.U t := by
    simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right htT]
  have hXt : (e.absolute T).X t = e.X t := by
    simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right htT]
  have hvt : (e.absolute T).v t = e.v t := by
    unfold PlaneRay.v PlaneRay.w
    rw [hUt, hXt]
  unfold OuterArc
  rw [inv_absolute_of_le e htT, hvt, hXt]

theorem banksAt_absolute_of_le (e : PlaneRay) {t T : ℝ} (htT : t ≤ T) :
    BanksAt (e.absolute T) t ↔ BanksAt e t := by
  have hUt : (e.absolute T).U t = e.U t := by
    simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right htT]
  have hXt : (e.absolute T).X t = e.X t := by
    simp only [PlaneRay.absolute, Function.comp_apply, min_eq_right htT]
  have hvt : (e.absolute T).v t = e.v t := by
    unfold PlaneRay.v PlaneRay.w
    rw [hUt, hXt]
  have hR_eq : {v | v < t ∧ ∃ u < v, (e.absolute T).η u = (e.absolute T).η v} =
      {v | v < t ∧ ∃ u < v, e.η u = e.η v} := by
    ext v
    simp only [mem_setOf_eq, PlaneRay.absolute, Function.comp_apply]
    constructor
    · rintro ⟨hvt', u, huv, heq⟩
      rw [min_eq_right ((huv.le.trans hvt'.le).trans htT), min_eq_right (hvt'.le.trans htT)] at heq
      exact ⟨hvt', u, huv, heq⟩
    · rintro ⟨hvt', u, huv, heq⟩
      refine ⟨hvt', u, huv, ?_⟩
      rw [min_eq_right ((huv.le.trans hvt'.le).trans htT), min_eq_right (hvt'.le.trans htT)]
      exact heq
  unfold BanksAt
  simp only [hR_eq, hXt, outerArc_absolute_of_le e htT, prefixTo_absolute_of_le e htT,
    inv_absolute_of_le e htT, hvt]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨v, u, s, hv, hu, hinv, h1, h2⟩
    have hvt' : v < t := hv.1.1
    have huv : u < v := hu.1.1
    have hu_set : {r | r < v ∧ (e.absolute T).η r = (e.absolute T).η v} =
        {r | r < v ∧ e.η r = e.η v} := by
      ext r
      simp only [mem_setOf_eq, PlaneRay.absolute, Function.comp_apply]
      constructor
      · rintro ⟨hrv, heq⟩
        rw [min_eq_right ((hrv.le.trans hvt'.le).trans htT), min_eq_right (hvt'.le.trans htT)] at heq
        exact ⟨hrv, heq⟩
      · rintro ⟨hrv, heq⟩
        refine ⟨hrv, ?_⟩
        rw [min_eq_right ((hrv.le.trans hvt'.le).trans htT), min_eq_right (hvt'.le.trans htT)]
        exact heq
    rw [hu_set] at hu
    have hηu : (e.absolute T).η u = e.η u := by
      simp only [PlaneRay.absolute, Function.comp_apply,
        min_eq_right ((huv.le.trans hvt'.le).trans htT)]
    rw [hηu] at hinv
    rw [portion_absolute_of_le e (huv.le.trans hvt'.le) htT] at h1
    rw [portion_absolute_of_le e hvt'.le htT] at h2
    exact ⟨v, u, s, hv, hu, hinv, h1, h2⟩
  · rintro ⟨v, u, s, hv, hu, hinv, h1, h2⟩
    have hvt' : v < t := hv.1.1
    have huv : u < v := hu.1.1
    have hu_set : {r | r < v ∧ (e.absolute T).η r = (e.absolute T).η v} =
        {r | r < v ∧ e.η r = e.η v} := by
      ext r
      simp only [mem_setOf_eq, PlaneRay.absolute, Function.comp_apply]
      constructor
      · rintro ⟨hrv, heq⟩
        rw [min_eq_right ((hrv.le.trans hvt'.le).trans htT), min_eq_right (hvt'.le.trans htT)] at heq
        exact ⟨hrv, heq⟩
      · rintro ⟨hrv, heq⟩
        refine ⟨hrv, ?_⟩
        rw [min_eq_right ((hrv.le.trans hvt'.le).trans htT), min_eq_right (hvt'.le.trans htT)]
        exact heq
    have hηu : (e.absolute T).η u = e.η u := by
      simp only [PlaneRay.absolute, Function.comp_apply,
        min_eq_right ((huv.le.trans hvt'.le).trans htT)]
    refine ⟨v, u, s, hv, hu_set.symm ▸ hu, hηu.symm ▸ hinv, ?_, ?_⟩
    · rwa [portion_absolute_of_le e (huv.le.trans hvt'.le) htT]
    · rwa [portion_absolute_of_le e hvt'.le htT]

/-! ### Part 4: Clause 1 (`p.rayLaw`, 100% unconditional) -/

/-- **Clause 1 of Node 29.6 (100% unconditional)**: `p.rayLaw`-almost surely, every fresh tip `t`
satisfies `BanksAt e t`. -/
theorem ae_banksAt_rayLaw (p : Seed) (hp : p.good) (hk : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ t, FreshTip e t → BanksAt e t := by
  filter_upwards [ae_rayFrontierBundle_rayLaw p hp hk] with e hB
  intro t hfresh
  exact banksAt_of_periodicFrontiers hB hfresh

/-! ### Part 5: Clause 2 (`exitJoint p m V U`, under `ExitUniquePremise p U m`) -/

/-- **Clause 2 of Node 29.6**: under `ExitUniquePremise p U m`, for every `properData U m` and
`exitWindow V U`, `exitJoint p m V U`-almost surely every fresh tip `t ≤ x.1.exitTime V`
satisfies `BanksAt x.1 t`. -/
theorem ae_banksAt_exitJoint_of_exitUnique (p : Seed) (hp : p.good) (hk : p.q < 4)
    {U : Window} {m : ℂ → ℝ} (hU : properData U m) (hUniq : ExitUniquePremise p U m)
    {V : Window} (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, FreshTip x.1 t → BanksAt x.1 t := by
  -- 1. Build a genuine absolute compact-exit law `J_abs` and transfer it to `J` with `J.map Prod.fst ≪ J_abs.map Prod.fst`.
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q, hQ, F, hF, hJoin, _, hAbsExit, hField⟩ :=
    N22_1.exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let S : Measure (N21_2.EntranceSample × ℤ) :=
    ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  let I : N21_2.EntranceSample × ℤ → PlaneRay × PlaneField := absoluteSampler p F
  let J_abs : Measure (PlaneRay × PlaneField) := S.map (fun z => ((I z).1.exitRay V, (I z).2))
  obtain ⟨G⟩ := N22_1.exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
  obtain ⟨J, hJpres, hJac, _⟩ :=
    N22_1.forward_absolute_exit_graph_ac hh hU hV G hAbsExit hField
  -- 2. Identify `J = exitJoint p m V U` from `ExitUniquePremise`.
  have hJ_eq : J = exitJoint p m V U := by
    have hEx : ∃ J' : Measure (ExitPair U), ExitPrescription p m V J' := ⟨J, hJpres⟩
    have hSpec : ExitPrescription p m V (exitJoint p m V U) := Classical.epsilon_spec hEx
    exact (hUniq V hV).unique hJpres hSpec
  -- 3. Establish `∀ t ≤ e.exitTime V, FreshTip e t → BanksAt e t` `J_abs.map Prod.fst`-a.e.
  have hQ_ray : Q.map (fun x : N21_2.EntranceSample => (entranceJoin p x).1) = p.rayLaw := by
    change Q.map (Prod.fst ∘ entranceJoin p) = p.rayLaw
    rw [← Measure.map_map measurable_fst (N21_2.measurable_entranceJoin p), hJoin]
    exact N24_5H.map_fst_entrance hp
  have hMe0 : Measurable (fun x : N21_2.EntranceSample => (entranceJoin p x).1) :=
    measurable_fst.comp (N21_2.measurable_entranceJoin p)
  have hQ_banks : ∀ᵐ x ∂Q, ∀ t, FreshTip (entranceJoin p x).1 t → BanksAt (entranceJoin p x).1 t :=
    ae_of_ae_map hMe0.aemeasurable (hQ_ray.symm ▸ ae_banksAt_rayLaw p hp hk)
  have hQ_gen : ∀ᵐ x ∂Q, (entranceJoin p x).1.generated :=
    ae_of_ae_map hMe0.aemeasurable (hQ_ray.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h => h.1)
  have hS_banks' : ∀ᵐ z ∂S,
      ∀ t ≤ ((I z).1.exitRay V).exitTime V, FreshTip ((I z).1.exitRay V) t → BanksAt ((I z).1.exitRay V) t := by
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
      (show Q {x | ¬((entranceJoin p x).1.generated ∧
          ∀ t, FreshTip (entranceJoin p x).1 t → BanksAt (entranceJoin p x).1 t)} = 0 from
        ae_iff.1 (hQ_gen.and hQ_banks))
    have hBad : S (Prod.fst ⁻¹' N) = 0 := by
      dsimp [S]
      rw [Measure.smul_apply, smul_eq_mul]
      have hprod : (Q.prod (Measure.count : Measure ℤ)) (Prod.fst ⁻¹' N) = 0 := by
        rw [show (Prod.fst ⁻¹' N : Set (N21_2.EntranceSample × ℤ)) = N ×ˢ (univ : Set ℤ) from rfl,
          Measure.prod_prod, hN_zero, zero_mul]
      rw [hprod, mul_zero]
    filter_upwards [compl_mem_ae_iff.2 hBad] with z hz
    have hgood : (entranceJoin p z.1).1.generated ∧
        ∀ t, FreshTip (entranceJoin p z.1).1 t → BanksAt (entranceJoin p z.1).1 t := by
      by_contra hnot
      exact hz (hN_sub hnot)
    let e₀ := (entranceJoin p z.1).1
    let e₁ := liftRay e₀ z.2
    change ∀ t ≤ (e₁.exitRay V).exitTime V, FreshTip (e₁.exitRay V) t → BanksAt (e₁.exitRay V) t
    have he₁_cont : Continuous e₁.η := (decodePlane_cont (z.1.1 0).1).1.2
    have he₁_0 : Tendsto e₁.η atBot (𝓝 0) := (hgood.1 0).1
    have he₁_hit : ∃ t, e₁.η t ∉ points V :=
      generated_has_exit hgood.1 hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    have hT : (e₁.exitRay V).exitTime V = e₁.exitTime V :=
      (exitRay_stopped_of_hit hV.1 he₁_cont he₁_0 he₁_hit).1
    intro t ht hfr
    rw [hT] at ht
    change FreshTip (e₁.absolute (e₁.exitTime V)) t at hfr
    rw [freshTip_absolute_of_le e₁ ht, freshTip_liftRay] at hfr
    change BanksAt (e₁.absolute (e₁.exitTime V)) t
    rw [banksAt_absolute_of_le e₁ ht, banksAt_liftRay]
    exact hgood.2 t hfr
  -- 4. Push `hS_banks'` forward to `J_abs.map Prod.fst` via `N22_1.ae_map_continuous_ray_sigmaFinite`.
  haveI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  haveI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  haveI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  haveI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  haveI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  haveI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  haveI : StandardBorelSpace (N21_2.EntranceSample × ℤ) := StandardBorelSpace.prod
  have hI : Measurable I := measurable_absoluteSampler p hF
  have hR : Measurable (Prod.fst ∘ I) := measurable_fst.comp hI
  have hRc : ∀ᵐ z ∂S, (Prod.fst ∘ I) z ∈ planeCont :=
    ae_of_all _ fun z => liftRay_cont (decodePlane_cont (z.1.1 0).1) z.2
  have hExitM : AEMeasurable (fun z => ((I z).1.exitRay V)) S :=
    aemeasurable_exitRay hR hRc V
  have hExitC : ∀ᵐ z ∂S, ((I z).1.exitRay V) ∈ planeCont := by
    filter_upwards [hRc] with z hz
    exact ⟨⟨hz.1.1.comp (continuous_const.min continuous_id),
      hz.1.2.comp (continuous_const.min continuous_id)⟩,
      hz.2.comp (continuous_const.min continuous_id)⟩
  have hMap_pair : AEMeasurable (fun z => ((I z).1.exitRay V, (I z).2)) S :=
    hExitM.prodMk (measurable_snd.comp hI).aemeasurable
  haveI : SigmaFinite S := by
    haveI : SigmaFinite (Q.prod (Measure.count : Measure ℤ)) := inferInstance
    rw [show S = (ENNReal.ofReal p.r).toNNReal • (Q.prod (Measure.count : Measure ℤ)) by
      dsimp [S]; rw [ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top)]; rfl]
    infer_instance
  have hJabs_fst : J_abs.map Prod.fst = S.map (fun z => (I z).1.exitRay V) := by
    dsimp [J_abs]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hMap_pair]
    rfl
  have hJabs_banks : ∀ᵐ e ∂J_abs.map Prod.fst, ∀ t ≤ e.exitTime V, FreshTip e t → BanksAt e t := by
    rw [hJabs_fst]
    exact ae_map_continuous_ray_sigmaFinite hExitM hExitC hS_banks'
  -- 5. Transfer along `hJac : J.map Prod.fst ≪ J_abs.map Prod.fst` and pull back along `Prod.fst`.
  have hJ_banks : ∀ᵐ e ∂J.map Prod.fst, ∀ t ≤ e.exitTime V, FreshTip e t → BanksAt e t :=
    hJac.ae_le hJabs_banks
  rw [← hJ_eq]
  exact ae_of_ae_map measurable_fst.aemeasurable hJ_banks

end IGBlueprint.Lib.N29_6
