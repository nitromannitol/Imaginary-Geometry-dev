import MoT.S03S2A
import MoT.S04B2F
import MoT.Anc_3_text2Def
import MoT.S03F3M
import MoT.SRO3A

/-!
# 4.C1a, part A: a radial path plus a lateral field under reflections and charts; laws

`chg_rad`: a chart acts on the radial path and on the lateral field apart. `law_bead`: a symmetry of the lateral field and one of the pair of
halves give a symmetry of the bead measure (and of the sphere measure, `U = ⊤`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

open MoT.S06O2 MoT.SRO3

variable {γ : ℝ} {U V : Window} {X X' : ℝ → ℝ}

/-! ## The rules for one field -/

/-- A chart acts on the radial path (`X` becomes `X'`) and on the lateral field (composition) apart. -/
theorem chg_rad {f : ℂ → ℂ} (hf : Conf f V U) (hX : GoodPath X) (hX' : GoodPath X')
    (h : ∀ z ∈ points V, z ≠ 0 → rad γ X (f z) + corr γ f z = rad γ X' z) (Y : Fld U) :
    chg γ V f (radField γ X Y) = radField γ X' (S03F1.comp V f Y) := by
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, he⟩ := S03F3.push_eval hf φ
  unfold chg
  rw [hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont γ), radField_eval γ hX, radField_eval γ hX', he Y,
    hψ.integral hf.diff hf.inj hf.maps fun z => rad γ X z, add_assoc]
  congr 1
  have i1 := integrable_rad γ hX' φ
  have i2 : Integrable fun z => corr γ f z * φ z := S03S2.int_test (S03S2.loc_cont (hf.corr_cont γ)) φ
  have e : ∫ z, rad γ X (f z) * φ z = ∫ z, (rad γ X' z * φ z - corr γ f z * φ z) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    by_cases hV : z ∈ points V
    · rw [← h z hV hz]; ring
    · rw [S03F1.test_off φ hV]; ring
  rw [e, integral_sub i1 i2]
  ring

theorem flip_rad (hX : GoodPath X) (Y : HField) : Anc.flipFld (radField γ X Y) = radField γ X (Anc.flipFld Y) := by
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, he⟩ := S03F3.flip_eval (radField γ X Y) φ
  obtain ⟨ψ', hψ', he'⟩ := S03F3.flip_eval Y φ
  have e : ψ' = ψ := by ext z; rw [hψ, hψ']
  subst e
  rw [radField_eval γ hX, show Anc.flipFld (radField γ X Y) φ = _ from he, show Anc.flipFld Y φ = _ from he', radField_eval γ hX,
    ← S03F3.integral_flip]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hψ, rad, star_neg, star_star, neg_neg, norm_neg, norm_star]

theorem conj_rad (hX : GoodPath X) (Y : PlaneField) :
    S03F1.conjFld ⊤ (radField γ X Y) = radField γ X (S03F1.conjFld ⊤ Y) := by
  have hU : MapsTo star (points ⊤) (points ⊤) := fun _ _ => trivial
  refine S03S2.fext fun φ => ?_
  rw [S03F1.conjFld_eval hU le_rfl, radField_eval γ hX, radField_eval γ hX, S03F1.conjFld_eval hU le_rfl, ← S03F1.integral_star]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [S03F1.exists_flip hU le_rfl, star_star, rad, norm_star]

theorem rest_rad (hVU : V ≤ U) (hX : GoodPath X) (Y : Fld U) :
    restrictField V (radField γ X Y) = radField γ X (restrictField V Y) := by
  show restrictField V (Y + regular U (rad γ X)) = restrictField V Y + regular V (rad γ X)
  rw [S03S2.rest_add hVU, S03S2.rest_reg hVU ((locInt_rad γ hX).locallyIntegrableOn _)]

theorem shift_rad (hX : GoodPath X) (b : ℝ) (Y : Fld U) : shift (radField γ X Y) b = radField γ (fun x => b + X x) Y := by
  refine S03S2.fext fun φ => ?_
  rw [S03F1.shift_eval, radField_eval γ hX, radField_eval γ (GoodPath.add_const hX b), add_assoc, ← integral_const_mul,
    ← integral_add (integrable_rad γ hX φ) ((S03F1.integrable_test φ).const_mul b)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [rad]; ring

/-! ## The two halves -/

/-- Exchange of the two halves. -/
def swap (b : TwoSided) : TwoSided := (b.1, b.2.2, b.2.1)

theorem swap_law : MeasurePreserving swap twoSided twoSided :=
  (MeasurePreserving.id MoT.wiener).prod Measure.measurePreserving_swap

theorem good_swap {b : TwoSided} (h : GoodTwo b) : GoodTwo (swap b) := ⟨h.1, h.2.2, h.2.1⟩

theorem hat_swap {v : ℝ} (hv : 0 ≤ v) (c : ℝ) {b : TwoSided} (h : GoodTwo b) (x : ℝ) : hat v c (swap b) x = hat v c b (-x) := by
  have h1 := (condPos_good (d := c) hv h.2.1).1
  have h2 := (condPos_good (d := c) hv h.2.2).1
  unfold hat swap
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [not_le.2 hx, hx.le]
  · simp [h1, h2]
  · simp [not_le.2 hx, hx.le]

theorem good_max {v : ℝ} (hv : 0 ≤ v) (c m : ℝ) {b : TwoSided} (h : GoodTwo b) : GoodPath fun x => m + hat v c b x :=
  GoodPath.add_const (hat_good hv c h) m

/-! ## Laws -/

/-- Beads built from the lateral law `μ`. -/
def beadLaw (γ v c : ℝ) (μ : Measure (Fld U)) : Measure (Fld U) := ((twoSided.prod μ).prod (maxInt v c)).map (beadOf γ c v)

theorem aem_bead {v : ℝ} (hv : 0 ≤ v) (c : ℝ) (μ : Measure (Fld U)) [SFinite μ] :
    AEMeasurable (beadOf γ c (U := U) v) ((twoSided.prod μ).prod (maxInt v c)) :=
  aemeasurable_radField (X := fun p : (TwoSided × Fld U) × ℝ => fun x => p.2 + hat v c p.1.1 x) γ
    (measurable_fst.snd.add ((measurable_hat v c).comp (measurable_fst.fst.fst.prodMk measurable_snd))) measurable_fst.snd
    ((Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae ae_goodTwo)).mono fun _ h => good_max hv c _ h)

/-- If `T` acts on the halves by `σ` and on the lateral field by `T₀`, the law of `T` is built from the law of `T₀`. -/
theorem law_bead {v c : ℝ} (hv : 0 ≤ v) {μ : Measure (Fld U)} [IsProbabilityMeasure μ] {T T₀ : Fld U → Fld V} (hT : Measurable T) (hT₀ : Measurable T₀)
    {σ : TwoSided → TwoSided} (hσ : MeasurePreserving σ twoSided twoSided)
    (h : ∀ b, GoodTwo b → ∀ Y m, T (beadOf γ c v ((b, Y), m)) = beadOf γ c v ((σ b, T₀ Y), m)) :
    (beadLaw γ v c μ).map T = beadLaw γ v c (μ.map T₀) := by
  have : IsProbabilityMeasure (μ.map T₀) := inferInstance
  have hm : Measurable (Prod.map (Prod.map σ T₀) (id : ℝ → ℝ)) := (hσ.measurable.prodMap hT₀).prodMap measurable_id
  have e : ((twoSided.prod μ).prod (maxInt v c)).map (Prod.map (Prod.map σ T₀) id) = (twoSided.prod (μ.map T₀)).prod (maxInt v c) := by
    rw [← Measure.map_prod_map _ _ (hσ.measurable.prodMap hT₀) measurable_id, ← Measure.map_prod_map _ _ hσ.measurable hT₀, hσ.map_eq,
      Measure.map_id]
  unfold beadLaw
  rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (aem_bead hv c μ), ← e,
    AEMeasurable.map_map_of_aemeasurable (by rw [e]; exact aem_bead hv c _) hm.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae ae_goodTwo)] with p hp
  exact h p.1.1 hp p.1.2 p.2

/-- Adding `b` moves the maximum. -/
theorem law_shift {v : ℝ} (hv : 0 ≤ v) (c b : ℝ) (μ : Measure (Fld U)) [IsProbabilityMeasure μ] :
    (beadLaw γ v c μ).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (2 * c * b / v)) • beadLaw γ v c μ := by
  have hs : Measurable fun h : Fld U => shift h b := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [S03F1.shift_eval]
    exact (S03F1.measurable_eval φ).add_const _
  have hm : Measurable (Prod.map id fun m : ℝ => m + b : (TwoSided × Fld U) × ℝ → _) := measurable_id.prodMap (measurable_add_const b)
  have e : ((twoSided.prod μ).prod (maxInt v c)).map (Prod.map id fun m => m + b) =
      ENNReal.ofReal (Real.exp (2 * c * b / v)) • (twoSided.prod μ).prod (maxInt v c) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_add_const b), Measure.map_id, S04B2.map_maxInt_add, Measure.prod_smul_right]
  unfold beadLaw
  rw [AEMeasurable.map_map_of_aemeasurable hs.aemeasurable (aem_bead hv c μ), ← Measure.map_smul _ (aem_bead hv c μ), ← e,
    AEMeasurable.map_map_of_aemeasurable (by rw [e]; exact (aem_bead hv c μ).smul_measure _) hm.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae ae_goodTwo)] with p hp
  show shift (radField γ (fun x => p.2 + hat v c p.1.1 x) p.1.2) b = radField γ (fun x => p.2 + b + hat v c p.1.1 x) p.1.2
  rw [shift_rad (good_max hv c p.2 hp)]
  congr 1; funext x; ring

end MoT.S04C1
