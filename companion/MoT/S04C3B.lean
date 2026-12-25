import MoT.S04C3A
import MoT.S03A6B
import MoT.SRO3A

/-!
# 4.C3, part B: area and length of a bead in its radial and lateral parts

For almost every sample and every maximum `m` at once: the area of the bead is `e^{γ m} ∫ e^{γ hat(log|z|)}` against the area of the lateral field
(`plane_tot`), and the length of a bank is the same with `γ/2` (`edge_tot`). `bead_prod`: the bead measure is the law with maximum zero, plus an independent
constant with the density of the maximum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

open MoT.SRO3 MoT.S06O2 MoT.Anc

variable {γ : ℝ} {U V : Window} {X : ℝ → ℝ}

theorem shift_rad (hX : GoodPath X) (b : ℝ) (Y : Fld U) : shift (radField γ X Y) b = radField γ (fun x => b + X x) Y := by
  refine S03S2.fext fun φ => ?_
  rw [S03F1.shift_eval, radField_eval γ hX, radField_eval γ (GoodPath.add_const hX b), add_assoc, ← integral_const_mul,
    ← integral_add (integrable_rad γ hX φ) ((S03F1.integrable_test φ).const_mul b)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [rad]; ring

theorem rest_rad (hVU : V ≤ U) (hX : GoodPath X) (Y : Fld U) :
    restrictField V (radField γ X Y) = radField γ X (restrictField V Y) := by
  show restrictField V (Y + regular U (rad γ X)) = restrictField V Y + regular V (rad γ X)
  rw [S03S2.rest_add hVU, S03S2.rest_reg hVU ((locInt_rad γ hX).locallyIntegrableOn _)]

theorem rad_cts (hX : Continuous X) {A : Set ℂ} (h0 : (0 : ℂ) ∉ A) : ContinuousOn (rad γ X) A := by
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) A :=
    ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 fun h => h0 (h ▸ hz)
  exact (hX.comp_continuousOn hl).sub (continuousOn_const.mul hl)

theorem zero_cont : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const

theorem logn_meas : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm

/-- Two densities of the exponential kind. -/
theorem dens_split {E : Type} [MeasurableSpace E] (μ : Measure E) {l : E → ℝ} (hl : Measurable l) (hX : Measurable X) (lam γ : ℝ) :
    μ.withDensity (fun z => ENNReal.ofReal (Real.exp (lam * (X (l z) - Q γ * l z)))) =
      (μ.withDensity fun z => ENNReal.ofReal (Real.exp (lam * (0 - Q γ * l z)))).withDensity fun z => ENNReal.ofReal (Real.exp (lam * X (l z))) := by
  have m1 : Measurable fun z => ENNReal.ofReal (Real.exp (lam * (0 - Q γ * l z))) :=
    ((measurable_const.sub (hl.const_mul _)).const_mul _).exp.ennreal_ofReal
  have m2 : Measurable fun z => ENNReal.ofReal (Real.exp (lam * X (l z))) := ((hX.comp hl).const_mul _).exp.ennreal_ofReal
  rw [← withDensity_mul _ m1 m2]
  congr 1; funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- The area of a radial field, for one lateral field and all continuous radial paths. -/
theorem area_rad {Y : Fld U} (H : S03A2.AreaWeyl γ Y) (h0 : (0 : ℂ) ∉ points U) (hX : Continuous X) :
    qArea γ (radField γ X Y) = (qArea γ (latField γ Y)).withDensity fun z => ENNReal.ofReal (Real.exp (γ * X (Real.log ‖z‖))) := by
  have h1 := H.weyl _ (rad_cts (γ := γ) hX h0)
  have h2 := H.weyl _ (rad_cts (γ := γ) zero_cont h0)
  rw [show radField γ X Y = Y + regular U (rad γ X) from rfl, show latField γ Y = Y + regular U (rad γ fun _ => 0) from rfl, h1, h2]
  exact dens_split _ logn_meas hX.measurable γ γ

/-- The length of a radial field. -/
theorem edge_rad {Y : HField} (H : S03A2.EdgeWeyl γ {0}ᶜ Y) (hX : Continuous X) :
    qLen γ (radField γ X Y) = (qLen γ (latField γ Y)).withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * X (Real.log ‖(x : ℂ)‖))) := by
  have h1 := H.weyl _ (rad_cts (γ := γ) hX S03A6B.half_ne0)
  have h2 := H.weyl _ (rad_cts (γ := γ) zero_cont S03A6B.half_ne0)
  unfold qLen
  rw [← edgeLen_half, ← edgeLen_half, show radField γ X Y = Y + regular hWin (rad γ X) from rfl,
    show latField γ Y = Y + regular hWin (rad γ fun _ => 0) from rfl, h1, h2]
  exact dens_split _ (logn_meas.comp Complex.measurable_ofReal) hX.measurable (γ / 2) γ

/-! ## Almost every sample -/

theorem ae_plane (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField ⊤ latC, S03A2.AreaWeyl γ (restrictField deletedPlane Y) :=
  ae_of_ae_map S03A6B.meas_rest.aemeasurable (S03A2.area_class hγ _ _ S03A6B.loc_latD)

theorem ae_edge (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, S03A2.EdgeWeyl γ {0}ᶜ Y :=
  S03A2.edge_class hγ _ _ _ S03A6B.flat0 S03S2.edge_latH

theorem good_zero : GoodPath fun _ : ℝ => (0 : ℝ) := ⟨continuous_const, 0, le_rfl, fun x => by simp⟩

/-- `e^{λ X}`, with the logarithm of the modulus put in. -/
def wt (lam v c : ℝ) (b : TwoSided) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * hat v c b (Real.log r)))

theorem wt_meas (lam v c : ℝ) : Measurable fun p : TwoSided × ℝ => wt lam v c p.1 p.2 :=
  (((measurable_hat v c).comp (measurable_fst.prodMk (Real.measurable_log.comp measurable_snd))).const_mul lam).exp.ennreal_ofReal

theorem exp_split (lam m x : ℝ) :
    ENNReal.ofReal (Real.exp (lam * (m + x))) = ENNReal.ofReal (Real.exp (lam * m)) * ENNReal.ofReal (Real.exp (lam * x)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

theorem plane_one {c : ℝ} {p : TwoSided × PlaneField} (hp : GoodTwo p.1) (H : S03A2.AreaWeyl γ (restrictField deletedPlane p.2)) (m : ℝ) :
    planeArea γ (beadOf γ c 1 (p, m)) univ =
      ENNReal.ofReal (Real.exp (γ * m)) * ∫⁻ z, wt γ 1 c p.1 ‖z‖ ∂planeArea γ (latField γ p.2) := by
  have hg := hat_good (v := 1) zero_le_one c hp
  have hm := GoodPath.add_const hg m
  unfold planeArea beadOf
  rw [rest_rad le_top hm, area_rad H S03A6B.del_ne0 hm.1, show latField γ p.2 = radField γ (fun _ => 0) p.2 from rfl,
    rest_rad le_top good_zero, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [exp_split]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem edge_one {c : ℝ} {p : TwoSided × HField} (hp : GoodTwo p.1) (H : S03A2.EdgeWeyl γ {0}ᶜ p.2) (m : ℝ) (s : Side) :
    bankTotal γ (beadOf γ c 2 (p, m)) s =
      ENNReal.ofReal (Real.exp (γ / 2 * m)) * ∫⁻ x in s.ray, wt (γ / 2) 2 c p.1 ‖(x : ℂ)‖ ∂qLen γ (latField γ p.2) := by
  have hg := hat_good (v := 2) zero_le_two c hp
  have hm := GoodPath.add_const hg m
  have hs : MeasurableSet s.ray := (measurable_const_mul s.sign) measurableSet_Ioi
  rw [bankTotal_eq]
  unfold beadOf
  rw [edge_rad H hm.1, withDensity_apply _ hs]
  simp only [exp_split]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem ae_sample_plane (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ p ∂fieldSample ⊤ latC, GoodTwo p.1 ∧ S03A2.AreaWeyl γ (restrictField deletedPlane p.2) :=
  (ae_good_sample latC).and (Measure.quasiMeasurePreserving_snd.ae (ae_plane hγ))

theorem ae_sample_edge (hγ : γ ∈ Ioo 0 2) : ∀ᵐ p ∂fieldSample hWin latH, GoodTwo p.1 ∧ S03A2.EdgeWeyl γ {0}ᶜ p.2 :=
  (ae_good_sample latH).and (Measure.quasiMeasurePreserving_snd.ae (ae_edge hγ))

/-! ## The bead measure from the law with maximum zero -/

theorem aem_zero {U : Window} (G : ℂ → ℂ → ℝ) (γ : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    AEMeasurable (fun p => beadOf γ c (U := U) v (p, 0)) (fieldSample U G) :=
  aemeasurable_radField (X := fun p : TwoSided × Fld U => fun x => 0 + hat v c p.1 x) γ
    (measurable_const.add ((measurable_hat v c).comp (measurable_fst.fst.prodMk measurable_snd))) measurable_snd
    ((ae_good_sample G).mono fun _ h => GoodPath.add_const (hat_good hv c h) _)

theorem bead_shift {v : ℝ} (hv : 0 ≤ v) {c : ℝ} {p : TwoSided × Fld U} (hp : GoodTwo p.1) (m b : ℝ) :
    shift (beadOf γ c v (p, m)) b = beadOf γ c v (p, m + b) := by
  show shift (radField γ (fun x => m + hat v c p.1 x) p.2) b = radField γ (fun x => m + b + hat v c p.1 x) p.2
  rw [shift_rad (GoodPath.add_const (hat_good hv c hp) m)]
  congr 1; funext x; ring

theorem bead_prod (G : ℂ → ℂ → ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    ((fieldSample U G).prod (maxInt v c)).map (beadOf γ c v) =
      (((fieldSample U G).map fun p => beadOf γ c v (p, 0)).prod (maxInt v c)).map fun p => shift p.1 p.2 := by
  have h0 := aem_zero (U := U) G γ hv c
  have hms : Measurable fun p : Fld U × ℝ => shift p.1 p.2 := meas_shift measurable_fst measurable_snd
  have e : ((fieldSample U G).map fun p => beadOf γ c v (p, 0)) = (fieldSample U G).map (h0.mk _) := Measure.map_congr h0.ae_eq_mk
  have hF : Measurable (Prod.map (h0.mk _) (id : ℝ → ℝ)) := h0.measurable_mk.prodMap measurable_id
  rw [e]
  conv_rhs => rw [← Measure.map_id (μ := maxInt v c), Measure.map_prod_map _ _ h0.measurable_mk measurable_id, Measure.map_map hms hF]
  refine Measure.map_congr ?_
  have q1 := Measure.quasiMeasurePreserving_fst (μ := fieldSample U G) (ν := maxInt v c)
  filter_upwards [q1.ae (ae_good_sample G), q1.ae h0.ae_eq_mk] with p h1 h2
  show beadOf γ c v p = shift (h0.mk _ p.1) p.2
  rw [← h2, bead_shift hv h1, zero_add]

theorem prob_zero (G : ℂ → ℂ → ℝ) (γ : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    IsProbabilityMeasure ((fieldSample U G).map fun p => beadOf γ c v (p, 0)) :=
  (Measure.isProbabilityMeasure_map_iff (aem_zero G γ hv c)).2 inferInstance

/-! ## Measurability of the sizes -/

theorem meas_qLen (γ : ℝ) : Measurable (qLen γ) := by
  have h := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ S03A6B.flat0).1
  have e : (edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => edgeLen_half γ _ h
  rwa [e] at h

theorem meas_ray (s : Side) : MeasurableSet s.ray := (measurable_const_mul s.sign) measurableSet_Ioi

theorem meas_bank (γ : ℝ) (s : Side) : Measurable fun h => bankTotal γ h s := by
  simp only [bankTotal_eq]
  exact (Measure.measurable_coe (meas_ray s)).comp (meas_qLen γ)

theorem meas_perimeter (γ : ℝ) : Measurable (perimeter γ) := ((meas_bank γ .left).add (meas_bank γ .right)).ennreal_toReal

theorem meas_plane (γ : ℝ) : Measurable (planeArea γ) := ((S03A2M.choice_borel γ).1 deletedPlane).1.comp S03A6B.meas_rest

theorem meas_ptot (γ : ℝ) : Measurable fun h => planeArea γ h univ := (Measure.measurable_coe MeasurableSet.univ).comp (meas_plane γ)

theorem meas_sphere (γ : ℝ) : Measurable (sphereArea γ) := (meas_ptot γ).ennreal_toReal

end MoT.S04C3
