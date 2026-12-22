import IGBlueprint.Lib.N9_4FinCnjC

/-!
# Node 9.4: the reversal of a left shield, for almost every path

`star_ae`: for almost every path under the signed law of one wall, the reversal of the left shield is the
right shield of the reversed path for the turned wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N3_2 (Free measurable_free)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {M : Curve} {u : Wall}

theorem continuous_ends : Continuous changeEnds :=
  (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).comp N17_2Rev.continuous_rev

/-- Means of a function of the shields under the walks of a path. -/
theorem wk_int (hk : ordinary k) (hp : p.valid) (hM : Middle M) {H : Shields → ℝ}
    (hH : ContinuousOn H {S | (M, S) ∈ GP}) {C : ℝ} (hC : ∀ S, (M, S) ∈ GP → |H S| ≤ C) :
    Integrable H ((shieldLaw k .left (p.wall .left) M).prod (shieldLaw k .right (p.wall .right) M)) ∧
    ∫ W, H (shields W) ∂wk k p M =
      ∫ S, H S ∂(shieldLaw k .left (p.wall .left) M).prod (shieldLaw k .right (p.wall .right) M) := by
  have hP := wk_prob (fam hk) hp hM
  have h1 : IsProbabilityMeasure ((wk k p M).map shields) :=
    (Measure.isProbabilityMeasure_map_iff measurable_shields.aemeasurable).2 hP
  have h2 : Integrable H ((wk k p M).map shields) := by
    refine good_int (G := {S | (M, S) ∈ GP}) ?_ hH hC
    exact (ae_map_iff measurable_shields.aemeasurable (measurableSet_gp.preimage measurable_prodMk_left)).2
      (wk_safe (fam hk) hp hM)
  rw [← wk_shields hp hk hM]
  exact ⟨h2, (integral_map measurable_shields.aemeasurable h2.aestronglyMeasurable).symm⟩

/-- One wall on the left. -/
def ZL (u : Wall) : Profile := twoWalls u (Wall.constant 0)

/-- One wall on the right. -/
def ZR (v : Wall) : Profile := twoWalls (Wall.constant 0) v

theorem ZL_valid (hu : u.valid) : (ZL u).valid :=
  ⟨fun s => by cases s; exacts [hu, zero_valid], fun h => absurd rfl h⟩

theorem ZR_valid (hu : u.valid) : (ZR u).valid :=
  ⟨fun s => by cases s; exacts [zero_valid, hu], fun h => absurd rfl h⟩

theorem ZL_turned : (ZL u).turned = ZR u.flip := by
  show (⟨fun s => ((ZL u).wall s.opp).flip, _, _⟩ : Profile) = ⟨_, _, _⟩
  congr 1
  funext s
  cases s
  · exact flip_zero
  · rfl

theorem wk_left (hk : ordinary k) (hu : u.valid) (hM : Middle M) {H : Shields → ℝ}
    (hH : ContinuousOn H {S | (M, S) ∈ GP}) {C : ℝ} (hC : ∀ S, (M, S) ∈ GP → |H S| ≤ C) :
    ∫ W, H (shields W) ∂wk k (ZL u) M = ∫ L, H (L, alongRay .right) ∂shieldLaw k .left u M := by
  obtain ⟨h1, h2⟩ := wk_int hk (ZL_valid hu) hM hH hC
  have e : shieldLaw k .right ((ZL u).wall .right) M = Measure.dirac (alongRay .right) := shield_zero hk hM .right
  rw [h2]
  rw [e] at h1 ⊢
  have := (shl_facts hk hu .left hM).1
  change Integrable H ((shieldLaw k .left u M).prod _) at h1
  change ∫ S, H S ∂(shieldLaw k .left u M).prod _ = _
  rw [Measure.prod_dirac] at h1 ⊢
  exact integral_map measurable_prodMk_right.aemeasurable h1.aestronglyMeasurable

theorem wk_right (hk : ordinary k) (hu : u.valid) (hM : Middle M) {H : Shields → ℝ}
    (hH : ContinuousOn H {S | (M, S) ∈ GP}) {C : ℝ} (hC : ∀ S, (M, S) ∈ GP → |H S| ≤ C) :
    ∫ W, H (shields W) ∂wk k (ZR u) M = ∫ R, H (alongRay .left, R) ∂shieldLaw k .right u M := by
  obtain ⟨h1, h2⟩ := wk_int hk (ZR_valid hu) hM hH hC
  have e : shieldLaw k .left ((ZR u).wall .left) M = Measure.dirac (alongRay .left) := shield_zero hk hM .left
  rw [h2]
  rw [e] at h1 ⊢
  have := (shl_facts hk hu .right hM).1
  change Integrable H (Measure.prod _ (shieldLaw k .right u M)) at h1
  change ∫ S, H S ∂Measure.prod _ (shieldLaw k .right u M) = _
  rw [Measure.dirac_prod] at h1 ⊢
  exact integral_map measurable_prodMk_left.aemeasurable h1.aestronglyMeasurable

/-- The shields of a random path are measurable. -/
theorem shl_aem (hk : ordinary k) (hu : u.valid) (s : Side) {μ : Measure Curve} (hμ : ∀ᵐ M ∂μ, Middle M) :
    AEMeasurable (shieldLaw k s u) μ :=
  (Measure.measurable_map _ N8_1Fin.measurable_shield).comp_aemeasurable (buf_aem hk (fam hk) s hu hμ)

theorem bnd (F h : ℝ) {a b : ℝ} (h1 : |F| ≤ a) (h2 : |h| ≤ b) : |F * h| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The left shields of the signed law of one wall are balanced against the right ray. -/
theorem lbal_left (hk : ordinary k) (hu : u.valid) {Q : Measure Curve} (hQ : ∀ᵐ M ∂Q, Middle M)
    (hb : Bal k (ZL u) Q) : LBal k Q (shieldLaw k .left u) := by
  intro F g
  have h := hb F (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
  refine Eq.trans (integral_congr_ae (hQ.mono fun M hM => ?_)) (h.trans (integral_congr_ae (hQ.mono fun M hM => ?_)))
  · exact (wk_left hk hu hM (H := fun S => F M * g S.1)
      (continuous_const.mul (g.continuous.comp continuous_fst)).continuousOn (C := ‖F‖ * ‖g‖)
      fun S _ => bnd _ _ (bcf_abs F _) (bcf_abs g _)).symm
  · exact wk_left hk hu hM (H := fun S => ρI k F S * g S.1)
      ((ρI_cont hk F M).mul (g.continuous.comp continuous_fst).continuousOn) (C := ‖F‖ * ‖g‖)
      fun S hS => bnd _ _ (ρI_abs hk F (z := (M, S)) hS) (bcf_abs g _)

/-- The exchange of the ends as an equivalence. -/
def endsE : Curve ≃ᵐ Curve where
  toFun := changeEnds
  invFun := changeEnds
  left_inv := N6_5Fin.changeEnds_invol
  right_inv := N6_5Fin.changeEnds_invol
  measurable_toFun := N17_2Rev.measurable_changeEnds
  measurable_invFun := N17_2Rev.measurable_changeEnds

theorem int_ends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Curve) (f : Curve → E) :
    ∫ c, f c ∂μ.map changeEnds = ∫ c, f (changeEnds c) ∂μ := integral_map_equiv endsE f

/-- The reversed right shields of the reversed law are balanced against the right ray. -/
theorem lbal_right (hk : ordinary k) (hu : u.valid) {Q Q' : Measure Curve} (hQ : ∀ᵐ M ∂Q', Middle M)
    (he : Q = Q'.map changeEnds) (hb : Bal k (ZR u) Q') :
    LBal k Q fun M => (shieldLaw k .right u (changeEnds M)).map changeEnds := by
  intro F g
  have hcc : ∀ M, changeEnds (changeEnds M) = M := N6_5Fin.changeEnds_invol
  set F' : Curve →ᵇ ℝ := F.compContinuous ⟨changeEnds, continuous_ends⟩ with hF'
  have hcg : Continuous fun S : Shields => g (changeEnds S.2) :=
    g.continuous.comp (continuous_ends.comp continuous_snd)
  have h := hb F' (g.compContinuous ⟨fun S : Shields => changeEnds S.2, continuous_ends.comp continuous_snd⟩)
  -- the reversal of the redraw
  have hr : ∀ {M R : Curve}, (M, (alongRay .left, R)) ∈ GP →
      ρI k F' (alongRay .left, R) = ρI k F (changeEnds R, alongRay .right) := fun {M R} hz => by
    have h1 := rd_rev hk hz
    have h2 : changeEnds (alongRay .left) = alongRay .right := ends_ray .left
    have h3 : (rd k (alongRay .left, R)).map changeEnds = rd k (changeEnds R, alongRay .right) := by
      rw [← h2]; exact h1
    unfold ρI
    rw [← h3]
    exact (int_ends _ _).symm
  rw [he, int_ends, int_ends]
  simp only [hcc, int_ends]
  refine Eq.trans (integral_congr_ae (hQ.mono fun M hM => ?_)) (h.trans (integral_congr_ae (hQ.mono fun M hM => ?_)))
  · exact (wk_right hk hu hM (H := fun S => F' M * g (changeEnds S.2))
      (continuous_const.mul hcg).continuousOn (C := ‖F'‖ * ‖g‖)
      fun S _ => bnd _ _ (bcf_abs F' _) (bcf_abs g _)).symm
  · refine (wk_right hk hu hM (H := fun S => ρI k F' S * g (changeEnds S.2))
      ((ρI_cont hk F' M).mul hcg.continuousOn) (C := ‖F'‖ * ‖g‖)
      fun S hS => bnd _ _ (ρI_abs hk F' (z := (M, S)) hS) (bcf_abs g _)).trans ?_
    refine integral_congr_ae ?_
    have h1 := (shl_facts hk zero_valid .left hM).2
    rw [shield_zero hk hM .left] at h1
    have h2 : (M, alongRay .left) ∈ GS .left :=
      (ae_dirac_iff ((measurableSet_gs .left).preimage measurable_prodMk_left)).1 h1
    filter_upwards [(shl_facts hk hu .right hM).2] with R hR
    show ρI k F' (alongRay .left, R) * g (changeEnds R) = _
    rw [hr (M := M) ⟨h2, hR⟩]

/-- **The reversal of the left shield, for almost every path.** -/
theorem star_ae (h74 : H74) (h65 : H65) (hk : ordinary k) (hu : u.valid) : ∀ᵐ M ∂(ZL u).Q k,
    shieldLaw k .left u M = (shieldLaw k .right u.flip (changeEnds M)).map changeEnds := by
  have hT := hTop hk
  have hv := ZL_valid hu
  have hu' := N8_1Fin.flip_valid hu
  have hv' := ZR_valid hu'
  have O := ok h74 hk hT hv rfl
  have O' := ok h74 hk hT hv' rfl
  have hQ := Q_mid hk hv rfl O.fin
  have hQ' := Q_mid hk hv' rfl O'.fin
  have hP := (Q_facts hk hv O.fin).1
  have hm := N17_2Rev.measurable_changeEnds
  have he' : (ZL u).Q k = ((ZR u.flip).Q k).map changeEnds := by
    have h1 := rev_Q h65 hk hv
    rw [ZL_turned] at h1
    rw [← h1]
    unfold reverseLaw
    rw [Measure.map_map hm hm, show changeEnds ∘ changeEnds = id from funext N6_5Fin.changeEnds_invol,
      Measure.map_id]
  have hends : ∀ᵐ M ∂(ZL u).Q k, Middle (changeEnds M) := hQ.mono fun M hM => middle_ends hM
  refine lbal_unique hk hQ (shl_aem hk hu .left hQ) (hQ.mono fun M hM => (shl_facts hk hu .left hM).1)
    (hQ.mono fun M hM => (shl_facts hk hu .left hM).2.mono fun L hL => shield_free hM hL.2)
    (lbal_left hk hu hQ O.bal) ?_ ?_ ?_ (lbal_right hk hu' hQ' he' O'.bal)
  · have a : AEMeasurable (shieldLaw k .right u.flip) (((ZL u).Q k).map changeEnds) :=
      shl_aem hk hu' .right ((ae_map_iff hm.aemeasurable measurableSet_middle).2 hends)
    exact (Measure.measurable_map _ hm).comp_aemeasurable (a.comp_measurable hm)
  · filter_upwards [hends] with M hM
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 (shl_facts hk hu' .right hM).1
  · filter_upwards [hends] with M hM
    refine (ae_map_iff hm.aemeasurable measurable_free).2 ?_
    exact (shl_facts hk hu' .right hM).2.mono fun R hR => shield_free' hM hR.2

end IGBlueprint.Lib.N9_4Fin
