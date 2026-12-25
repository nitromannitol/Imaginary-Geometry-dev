import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S04L6A
import MoT.S04L4G
import MoT.S03A2
import MoT.S03S2H

/-!
# 4.L6, part B: the field with an insertion is the lateral field plus a radial function; one band

`insF U α (X, Y) = Y + X(log|z|) - α log|z|` has the law `modelH α` (`modelC α`). Its measures are `e^{λ(X + (Q-α) x)}`, `x = log|z|`, times those of
the lateral field `latField γ Y`. So the moment of a unit band is at most (radial factor) × (lateral moment).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04L6

open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03S2

variable {U : Window} {G : ℂ → ℂ → ℝ} {v γ α : ℝ}

/-- The radial function `X(x) + d x`, `x = log|z|`. -/
def uu {E : Type} [Norm E] (d : ℝ) (X : C(ℝ, ℝ)) (z : E) : ℝ := X (Real.log ‖z‖) + d * Real.log ‖z‖

/-- `Y + X(log|z|) - α log|z|`. -/
def insF (U : Window) (α : ℝ) (q : C(ℝ, ℝ) × Fld U) : Fld U := q.2 + regular U (uu (-α) q.1)

theorem loc_mul_log (d : ℝ) : LocallyIntegrable fun z : ℂ => d * Real.log ‖z‖ := S04L4.loc_log.smul d

theorem ae_loc (hv : 0 ≤ v) : ∀ᵐ X ∂radLaw v, LocallyIntegrable fun z : ℂ => X (Real.log ‖z‖) := radFld_loc.2 hv

/-- **The law of the field with an insertion.** -/
theorem ins_law (hv : Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = kerC ∧ σ = circ) ∨ (U = hWin ∧ K = kerH ∧ σ = semi)) (α : ℝ) :
    HasLawOn ((radLaw v).prod (gaussField U G)) (insF U α)
      ((gaussField U (pinKer K σ)).map fun g => g + regular U fun z => -α * Real.log ‖z‖) := by
  obtain ⟨h1, h2⟩ := S04L4.pinned_law hv hK
  have := (gpath_rad (S04L4.pos_of_lat hv).le).prob
  have mF : Measurable fun g : Fld U => g + regular U fun z => -α * Real.log ‖z‖ := Lib.N2_3R.measurable_fld_iff.2 fun ψ =>
    (Lib.N25_2.measurable_eval ψ).add_const _
  have e : (fun q : C(ℝ, ℝ) × Fld U => q.2 + radFld U q.1 + regular U fun z => -α * Real.log ‖z‖)
      =ᵐ[(radLaw v).prod (gaussField U G)] insF U α := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_loc (S04L4.pos_of_lat hv).le)] with q hq
    unfold insF uu radFld
    rw [add_assoc, ← reg_add (hq.locallyIntegrableOn _) ((loc_mul_log (-α)).locallyIntegrableOn _)]
  refine ⟨(mF.comp_aemeasurable h1).congr e, ?_⟩
  rw [← Measure.map_congr e, ← h2, AEMeasurable.map_map_of_aemeasurable mF.aemeasurable h1]
  rfl

theorem ins_law_H (α : ℝ) : HasLawOn ((radLaw 2).prod (gaussField hWin latH)) (insF hWin α) (modelH α) :=
  ins_law .strip (Or.inr ⟨rfl, rfl, rfl⟩) α

theorem ins_law_C (α : ℝ) : HasLawOn ((radLaw 1).prod (gaussField ⊤ latC)) (insF ⊤ α) (modelC α) :=
  ins_law .cylinder (Or.inl ⟨rfl, rfl, rfl⟩) α

theorem ins_eq (γ α : ℝ) {X : C(ℝ, ℝ)} (hX : LocallyIntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (points U)) (Y : Fld U) :
    insF U α (X, Y) = latField γ Y + regular U (uu (Q γ - α) X) := by
  have hl : ∀ d : ℝ, LocallyIntegrableOn (fun z : ℂ => d * Real.log ‖z‖) (points U) := fun d => (loc_mul_log d).locallyIntegrableOn _
  have e1 : latField γ Y = Y + regular U fun z => -Q γ * Real.log ‖z‖ := by
    unfold latField radField
    congr 2; funext z; ring
  have h2 : LocallyIntegrableOn (uu (Q γ - α) X) (points U) := hX.add (hl _)
  rw [e1, add_assoc, ← reg_add (hl _) h2]
  unfold insF uu
  congr 2; funext z; ring

theorem cont_uu (d : ℝ) (X : C(ℝ, ℝ)) : ContinuousOn (uu d X) ({0}ᶜ : Set ℂ) :=
  (log_cont X).add (continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 hz))

/-! ## The lateral fields lie in the class -/

theorem latField_eq (γ : ℝ) (Y : Fld U) : latField γ Y = Y + regular U (uu (-Q γ) 0) := by
  unfold latField radField uu
  congr 2; funext z; simp only [ContinuousMap.zero_apply]; ring

theorem measurable_latField (γ : ℝ) : Measurable (latField γ : Fld U → Fld U) := Lib.N2_3R.measurable_fld_iff.2 fun ψ => by
  simp only [latField_eq]
  exact (Lib.N25_2.measurable_eval ψ).add_const _

theorem ae_area_H (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, S03A2.AreaWeyl γ (latField γ Y) := by
  have h1 := loc_latH
  rw [← Measure.map_id (μ := gaussField hWin latH)] at h1
  have h2 := locGFF_add (u := fun _ => uu (-Q γ) 0) aemeasurable_id (fun z => measurable_const)
    (Eventually.of_forall fun _ => (cont_uu _ _).mono fun z hz => half_nz hz) h1
  simp only [id, ← latField_eq] at h2
  exact ae_of_ae_map (measurable_latField γ).aemeasurable (S03A2.area_class hγ _ _ h2)

theorem flat_zero : FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem ae_edge_H (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, S03A2.EdgeWeyl γ {0}ᶜ (latField γ Y) := by
  have h1 := edge_latH
  rw [← Measure.map_id (μ := gaussField hWin latH)] at h1
  have h2 := locGFFEdge_add (u := fun _ => uu (-Q γ) 0) isOpen_compl_singleton aemeasurable_id (fun z => measurable_const)
    (Eventually.of_forall fun _ => (cont_uu _ _).mono half_edge) h1
  simp only [id, ← latField_eq] at h2
  exact ae_of_ae_map (measurable_latField γ).aemeasurable (S03A2.edge_class hγ _ _ _ flat_zero h2)

theorem offMarks_zero : offMarks ![(0 : ℂ)] = deletedPlane := by
  unfold offMarks deletedPlane
  congr 1
  simp

theorem ae_area_C (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ Y ∂gaussField ⊤ latC, S03A2.AreaWeyl γ (restrictField deletedPlane (latField γ Y)) := by
  have h1 := marked_latC.1
  rw [← Measure.map_id (μ := gaussField ⊤ latC)] at h1
  have h2 := off_add (u := fun _ => uu (-Q γ) 0) measurable_id
    (show Measurable fun p : PlaneField × ℂ => uu (-Q γ) 0 p.2 from by
      unfold uu; simp only [ContinuousMap.zero_apply, zero_add]; exact (measurable_logn.comp measurable_snd).const_mul _)
    (fun _ => by unfold uu; simp only [ContinuousMap.zero_apply, zero_add]; exact loc_mul_log _) (fun _ => cont_uu _ _) h1
  simp only [id, ← latField_eq] at h2
  rw [offMarks_zero] at h2
  have h3 := S03A2.area_class hγ _ _ h2
  exact ae_of_ae_map (measurable_latField γ).aemeasurable
    (ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3)

/-! ## The measures of the field with an insertion -/

/-- `e^{λ(X(x) + d x)}`, `x = log|z|`. -/
def wt {E : Type} [Norm E] (lam d : ℝ) (X : C(ℝ, ℝ)) (z : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * uu d X z))

theorem area_H (hγ : γ ∈ Ioo 0 2) (α : ℝ) : ∀ᵐ q ∂(radLaw 2).prod (gaussField hWin latH),
    qArea γ (insF hWin α q) = (qArea γ (latField γ q.2)).withDensity (wt γ (Q γ - α) q.1) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_area_H hγ)] with q hq
  rw [show q = (q.1, q.2) from rfl, ins_eq γ α (radFld_loc.1 q.1) q.2]
  exact hq.weyl _ ((cont_uu _ _).mono fun z hz => half_nz hz)

theorem uu_real (d : ℝ) (X : C(ℝ, ℝ)) (x : ℝ) : uu d X (x : ℂ) = uu d X x := by unfold uu; rw [Complex.norm_real]

theorem qLen_edge (γ : ℝ) (h : HField) : qLen γ h = edgeLen γ {0}ᶜ h := (edgeLen_half γ _ h).symm

theorem len_H (hγ : γ ∈ Ioo 0 2) (α : ℝ) : ∀ᵐ q ∂(radLaw 2).prod (gaussField hWin latH),
    qLen γ (insF hWin α q) = (qLen γ (latField γ q.2)).withDensity (wt (γ / 2) (Q γ - α) q.1) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_edge_H hγ)] with q hq
  rw [show q = (q.1, q.2) from rfl, ins_eq γ α (radFld_loc.1 q.1) q.2, qLen_edge, qLen_edge]
  have h := hq.weyl _ ((cont_uu (Q γ - α) q.1).mono half_edge)
  simp only [uu_real] at h
  exact h

theorem area_C (hγ : γ ∈ Ioo 0 2) (α : ℝ) : ∀ᵐ q ∂(radLaw 1).prod (gaussField ⊤ latC),
    planeArea γ (insF ⊤ α q) = (planeArea γ (latField γ q.2)).withDensity (wt γ (Q γ - α) q.1) := by
  have := (gpath_rad zero_le_one).prob
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_area_C hγ), Measure.quasiMeasurePreserving_fst.ae (ae_loc zero_le_one)] with q hq hl
  rw [show q = (q.1, q.2) from rfl, ins_eq γ α (hl.locallyIntegrableOn _) q.2]
  unfold planeArea
  have h2 : LocallyIntegrableOn (uu (Q γ - α) q.1) (points ⊤) := (hl.add (loc_mul_log _)).locallyIntegrableOn _
  rw [rest_add le_top, rest_reg le_top h2]
  exact hq.weyl _ ((cont_uu _ _).mono fun z hz => (mem_deleted z).1 hz)

/-! ## One band -/

/-- `x ≤ log|z| ≤ x+1`. -/
def bnd (E : Type) [Norm E] (x : ℝ) : Set E := {z | ‖z‖ ∈ Icc (Real.exp x) (Real.exp (x + 1))}

theorem band_eq (x : ℝ) : Anc.band x = bnd ℂ x := rfl

theorem measurableSet_bnd {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] (x : ℝ) : MeasurableSet (bnd E x) :=
  measurable_norm measurableSet_Icc

theorem log_bnd {E : Type} [Norm E] {x : ℝ} {z : E} (hz : z ∈ bnd E x) : Real.log ‖z‖ ∈ Icc x (x + 1) := by
  have h0 := (Real.exp_pos x).trans_le hz.1
  exact ⟨(Real.le_log_iff_exp_le h0).2 hz.1, (Real.log_le_iff_le_exp h0).2 hz.2⟩

theorem wS_rpow {a p : ℝ} (hp : 0 < p) (x : ℝ) (X : C(ℝ, ℝ)) : wS a x X ^ p ≤ wS (p * a) x X := by
  rw [← ENNReal.le_rpow_inv_iff hp]
  refine wS_le fun t ht => ?_
  rw [ENNReal.le_rpow_inv_iff hp, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  refine le_trans (le_of_eq ?_) (le_wS (p * a) X ht)
  congr 2; ring

/-- The mass of a part `B` of a unit band. -/
theorem mass_le {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {lam d : ℝ} (hl : 0 ≤ lam * d) (X : C(ℝ, ℝ))
    (M : Measure E) {x : ℝ} {B : Set E} (hB : B ⊆ bnd E x) (mB : MeasurableSet B) :
    M.withDensity (wt lam d X) B ≤ wS lam x X * ENNReal.ofReal (Real.exp (lam * d * (x + 1))) * M B := by
  rw [withDensity_apply _ mB, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun z hz => ?_
  have h1 := log_bnd (hB hz)
  refine le_trans ?_ (mul_le_mul' (le_wS lam X h1) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  unfold uu
  nlinarith [mul_le_mul_of_nonneg_left h1.2 hl]

/-- **The moment of a band**: radial factor times lateral moment. No measurability of the masses is needed. -/
theorem moment_le {E H : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace H]
    {μ : Measure C(ℝ, ℝ)} {ν : Measure H} [SFinite ν] {M : C(ℝ, ℝ) × H → Measure E} {M₀ : H → Measure E} {lam d p : ℝ}
    (hl : 0 ≤ lam * d) (hp : 0 < p)
    (h : ∀ᵐ q ∂μ.prod ν, M q = (M₀ q.2).withDensity (wt lam d q.1)) {x : ℝ} {B : Set E} (hB : B ⊆ bnd E x) (mB : MeasurableSet B) :
    ∫⁻ q, M q B ^ p ∂μ.prod ν ≤
      (∫⁻ X, wS (p * lam) x X ∂μ) * (ENNReal.ofReal (Real.exp (p * lam * d * (x + 1))) * ∫⁻ Y, M₀ Y B ^ p ∂ν) := by
  have h1 : ∀ᵐ q ∂μ.prod ν, M q B ^ p ≤ wS (p * lam) x q.1 * (ENNReal.ofReal (Real.exp (p * lam * d * (x + 1))) * M₀ q.2 B ^ p) := by
    filter_upwards [h] with q hq
    rw [hq]
    refine (ENNReal.rpow_le_rpow (mass_le hl q.1 _ hB mB) hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    refine mul_le_mul' (wS_rpow hp x q.1) (mul_le_mul' (le_of_eq ?_) le_rfl)
    congr 2; ring
  refine (lintegral_mono_ae h1).trans ((lintegral_prod_le _).trans ?_)
  rw [← lintegral_mul_const _ (measurable_wS _ _)]
  refine lintegral_mono fun X => ?_
  dsimp only
  rw [lintegral_const_mul' _ _ (wS_lt_top _ _ _).ne, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end MoT.S04L6
