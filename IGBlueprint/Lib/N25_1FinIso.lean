import IGBlueprint.Lib.N25_1FinSplit
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Gauges

/-!
# Node 25.1: the field as an isometry of the common Hilbert space

`Iso b P h r` packages what is used about the field: a continuous linear map `L` from the common
Hilbert space to `L²(P)` that reads Dirichlet pairings, together with the decorrelation of
`rg (U \ T)` from the field inside `T` (`decor`) and the locality of the remaining part of a
pairing (`loc0`, `loc`). The number `r` is zero for a proper window and the period in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The information in the field on `O`, in the given gauge. -/
@[instance_reducible] def sees (b : Background) (h : Ω → Fld b.U) (O : Window) :
    MeasurableSpace Ω := observed (fun x => b.gauge.localize O (h x))

def egau (s : ℝ) : ℂ := ((Real.exp (-(s / 2)) : ℝ) : ℂ)

structure Iso (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (r : ℝ) where
  L : HH →L[ℝ] Lp ℝ 2 P
  lap : ∀ f : zsSub (b.U : Set ℂ), (L (gd (up f)) : Ω → ℝ) =ᵐ[P] fun x => h x (cmTestOn f)
  decor : ∀ (T : Set ℂ) (hT : IsClosed T), ∀ v ∈ rg (off b.U T hT),
    ∀ B, MeasurableSet[sees b h (win (points b.U ∩ T))] B →
      ∫ x in B, cis (L v x) ∂P = P.real B • egau (‖v‖ ^ 2)
  loc0 : ∀ (T : Set ℂ) (hT : IsClosed T) (ε : ℝ) (S : Set ℂ) (O : Window), 0 < ε →
    thickening ε T ⊆ S → (Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) →
    ZBAdmissible (off b.U T hT) → (b.U = ⊤ → (interior T).Nonempty) → O ≤ b.U →
    points b.U ∩ S ⊆ points O → ∀ φ : Test b.U, r * mass φ = 0 →
      AEStronglyMeasurable[sees b h O]
        (fun x => h x φ - L (rv (off b.U T hT) (extC b.U φ)) x) P
  loc : ∀ (T : Set ℂ) (hT : IsClosed T) (ε : ℝ) (S : Set ℂ) (O : Window), 0 < ε →
    thickening ε T ⊆ S → (Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) →
    ZBAdmissible (off b.U T hT) → (b.U = ⊤ → (interior T).Nonempty) → O ≤ b.U →
    points b.U ∩ S ⊆ points O → ∀ φ : Test b.U, resonant r φ →
      AEStronglyMeasurable[sees b h O]
        (fun x => cis (h x φ - L (rv (off b.U T hT) (extC b.U φ)) x)) P

/-! ### Elementary facts on characters and limits -/

theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  unfold cis; exact Complex.norm_exp_ofReal_mul_I x

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_neg (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
  unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem cis_zero : cis 0 = 1 := by unfold cis; simp

theorem norm_cis_sub_le (x y : ℝ) : ‖cis x - cis y‖ ≤ |x - y| := by
  have h : cis x - cis y = cis y * (cis (x - y) - 1) := by
    rw [mul_sub, ← cis_add, mul_one]; congr 2; ring
  rw [h, norm_mul, norm_cis, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  unfold cis
  rwa [mul_comm Complex.I, Real.norm_eq_abs] at this

theorem integrable_cis [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    Integrable (fun x => cis (X x)) P :=
  (integrable_const (1 : ℝ)).mono' (measurable_cis.comp_aemeasurable hX).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_cis _).le)

theorem aemeasurable_Lp (u : Lp ℝ 2 P) : AEMeasurable (u : Ω → ℝ) P :=
  (Lp.aestronglyMeasurable u).aemeasurable

theorem integral_abs_le_norm [IsProbabilityMeasure P] (w : Lp ℝ 2 P) :
    ∫ x, |w x| ∂P ≤ ‖w‖ := by
  have h1 : ∫ x, |w x| ∂P = (eLpNorm w 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable w)
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable w))

/-- Characters of an `L²` limit. -/
theorem tendsto_integral_cis [IsProbabilityMeasure P] {u : ℕ → Lp ℝ 2 P} {v : Lp ℝ 2 P}
    (hu : Tendsto u atTop (𝓝 v)) (B : Set Ω) :
    Tendsto (fun n => ∫ x in B, cis (u n x) ∂P) atTop (𝓝 (∫ x in B, cis (v x) ∂P)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 hu))
  have hi : Integrable (fun x => |(u n - v : Lp ℝ 2 P) x|) P :=
    ((Lp.memLp (u n - v)).integrable (by norm_num)).abs
  have h1 : ‖(∫ x in B, cis (u n x) ∂P) - ∫ x in B, cis (v x) ∂P‖ ≤
      ∫ x, |(u n - v : Lp ℝ 2 P) x| ∂P := by
    rw [← integral_sub (integrable_cis (aemeasurable_Lp _)).integrableOn
      (integrable_cis (aemeasurable_Lp _)).integrableOn]
    refine (norm_integral_le_of_norm_le hi.integrableOn (ae_restrict_of_ae ?_)).trans
      (setIntegral_le_integral hi (ae_of_all _ fun x => abs_nonneg _))
    filter_upwards [Lp.coeFn_sub (u n) v] with x hx
    rw [hx]; exact norm_cis_sub_le _ _
  exact h1.trans (integral_abs_le_norm _)

theorem continuous_egau : Continuous egau := by unfold egau; fun_prop

/-- The decorrelation passes from Dirichlet pairings to their limits. -/
theorem decor_of_dense [IsProbabilityMeasure P] (L : HH →L[ℝ] Lp ℝ 2 P) {W : Opens ℂ}
    {B : Set Ω} (h : ∀ f : zsSub (W : Set ℂ), ∫ x in B, cis (L (gd (up f)) x) ∂P =
      P.real B • egau (‖gd (up f)‖ ^ 2)) {v : HH} (hv : v ∈ rg W) :
    ∫ x in B, cis (L v x) ∂P = P.real B • egau (‖v‖ ^ 2) := by
  obtain ⟨f, hf⟩ := exists_seq_rg hv
  refine tendsto_nhds_unique (tendsto_integral_cis ((L.continuous.tendsto v).comp hf) B)
    (Tendsto.congr (fun n => (h (f n)).symm) ?_)
  exact ((continuous_egau.tendsto _).comp (hf.norm.pow 2)).const_smul _

/-- Measurability passes to limits. -/
theorem meas_of_closure {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (L : HH →L[ℝ] Lp ℝ 2 P)
    {A : Set HH} (h : ∀ v ∈ A, AEStronglyMeasurable[m] (L v : Ω → ℝ) P) {y : HH}
    (hy : y ∈ closure A) : AEStronglyMeasurable[m] (L y : Ω → ℝ) P := by
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have hc : IsClosed {v : HH | AEStronglyMeasurable[m] (L v : Ω → ℝ) P} :=
    (isClosed_aestronglyMeasurable hm).preimage L.continuous
  exact closure_minimal h hc hy

/-- A test supported in `V`, as a test on `V`. -/
def cutTest (V : Window) (φ : TestC) (h : tsupport (φ : ℂ → ℝ) ⊆ points V) : Test V :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem fld_apply_cut {U V : Window} (hVU : V ≤ U) (g : Fld U) (φ : Test U)
    (h : tsupport (φ : ℂ → ℝ) ⊆ points V) :
    restrictField V g (⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩ : Test V) = g φ := by
  rw [N2_3R.restrictField_apply hVU]
  congr 1
  ext z
  rw [N2_3R.asTest_eq hVU]
  exact congrFun (InteractingSLE.GFF.coe_testIncl hVU _) z

theorem extC_cutTest {U : Opens ℂ} (φ : TestC) (h : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ)) :
    extC U (cutTest U φ h) = φ := by
  ext z; rw [coe_extC]; rfl

end IGBlueprint.Lib.N25_1Fin
