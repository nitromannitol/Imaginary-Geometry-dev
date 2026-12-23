import IGBlueprint.Lib.N5_3FinParts
import IGBlueprint.Lib.N5_3FinProd
import IGBlueprint.Lib.N5_3FinChar

/-! The factors of the character off both curves: one for each pocket of the first curve. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

variable {σ : Side} {c y : Curve} {p q : Pocket} {k e b : ℝ} {w w₁ w₂ v : Word} {μ : Measure HField}

/-- The character of a law of fields given the curve, at a test. -/
def condChar (k : ℝ) (v : Word) [IsFiniteMeasure (paired k v)] (φ : HTest) (Y : Curve) : ℂ :=
  ∫ u, Complex.exp (Complex.I * (u φ : ℂ)) ∂(paired k v).condKernel Y

theorem measurable_condChar (k : ℝ) (v : Word) [IsFiniteMeasure (paired k v)] (φ : HTest) :
    Measurable (condChar k v φ) :=
  ((measurable_cexp φ).stronglyMeasurable.integral_kernel (κ := (paired k v).condKernel)).measurable

theorem norm_condChar_le (k : ℝ) (v : Word) [IsFiniteMeasure (paired k v)] (φ : HTest) (Y : Curve) :
    ‖condChar k v φ Y‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun u =>
    (Complex.norm_exp_I_mul_ofReal _).le)).trans (by simp)

/-- The conditional character of a field with respect to its path. -/
theorem setIntegral_condChar [IsProbabilityMeasure μ] [IsFiniteMeasure (paired k v)]
    {X : HField → HField} {Y : HField → Curve} (hX : Measurable X) (hY : Measurable Y)
    (h : PathOf k v μ X Y) (φ : HTest) (κ : ℂ) {A : Set Curve} (hA : MeasurableSet A) :
    ∫ u in Y ⁻¹' A, Complex.exp (Complex.I * (X u φ : ℂ)) * κ ∂μ =
      ∫ u in Y ⁻¹' A, condChar k v φ (Y u) * κ ∂μ := by
  have hT : Measurable fun u => (Y u, X u) := hY.prodMk hX
  have hm : (paired k v).map Prod.fst = (paired k v).fst := rfl
  have hf : Measurable fun x : Curve × HField => Complex.exp (Complex.I * (x.2 φ : ℂ)) :=
    (measurable_cexp φ).comp measurable_snd
  have hg : Measurable fun x : Curve × HField => condChar k v φ x.1 :=
    (measurable_condChar k v φ).comp measurable_fst
  have hS : MeasurableSet (A ×ˢ (univ : Set HField)) := hA.prod MeasurableSet.univ
  have e0 : Y ⁻¹' A = (fun u => (Y u, X u)) ⁻¹' (A ×ˢ univ) := by
    ext u; simp
  have h1 : ∫ u in Y ⁻¹' A, Complex.exp (Complex.I * (X u φ : ℂ)) ∂μ =
      ∫ x in A ×ˢ univ, Complex.exp (Complex.I * (x.2 φ : ℂ)) ∂paired k v := by
    rw [← h.2, setIntegral_map hS hf.aestronglyMeasurable hT.aemeasurable, ← e0]
  have h2 : ∫ u in Y ⁻¹' A, condChar k v φ (Y u) ∂μ =
      ∫ x in A ×ˢ univ, condChar k v φ x.1 ∂paired k v := by
    rw [← h.2, setIntegral_map hS hg.aestronglyMeasurable hT.aemeasurable, ← e0]
  have hi : IntegrableOn (fun x : Curve × HField => Complex.exp (Complex.I * (x.2 φ : ℂ)))
      (A ×ˢ univ) (paired k v) :=
    (Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun u =>
      (Complex.norm_exp_I_mul_ofReal _).le)).integrableOn
  have h3 := Measure.setIntegral_condKernel_univ_right hA hi
  have h4 : ∫ x in A ×ˢ univ, condChar k v φ x.1 ∂paired k v =
      ∫ Y in A, condChar k v φ Y ∂(paired k v).fst := by
    rw [Measure.fst, setIntegral_map hA (measurable_condChar k v φ).aestronglyMeasurable
      measurable_fst.aemeasurable]
    congr 2
    ext x; simp
  rw [integral_mul_const, integral_mul_const, h1, h2, h4, ← h3]
  rfl

/-- Inside a pocket away from the second curve the character is that of the first curve. -/
theorem gCF_other {m M₁ : ℂ → ℝ} (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ.opp)
    (hm : EqOn m M₁ (points p.dom)) {Ψ : HTest} (hΨ : tsupport (Ψ : ℂ → ℝ) ⊆ points p.dom) :
    gCF (off2 (c, y)) m Ψ = gCF (offTr c) M₁ Ψ := by
  have hsub : points p.dom ⊆ (off2 (c, y) : Set ℂ) := fun z hz => by
    refine ⟨(dom_offTr hp hz).1, fun a => a.elim (dom_offTr hp hz).2 fun a => ?_⟩
    exact Set.disjoint_left.1 (other_side h hp hs) (mem_image_of_mem _ hz) a
  have h1 := InteractingSLE.LocalSets.zeroGFFTestCov_eq_of_isClopen (off2 (c, y)).isOpen (off2_sub _)
    p.dom.isOpen hsub (isOpen_off2_diff hp) Ψ hΨ
  have h2 := InteractingSLE.LocalSets.zeroGFFTestCov_eq_of_isClopen (offTr c).isOpen (offTr_sub c)
    p.dom.isOpen (dom_offTr hp) (isOpen_diff_comp (offTr c).isOpen hp.2.2.2.1) Ψ hΨ
  have h3 : ∫ z, m z * Ψ z = ∫ z, M₁ z * Ψ z := integral_congr_ae (Eventually.of_forall fun z => by
    by_cases hz : z ∈ tsupport (Ψ : ℂ → ℝ)
    · show m z * Ψ z = M₁ z * Ψ z
      rw [hm (hΨ hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz])
  unfold gCF
  rw [h1, h2, h3]

/-- The mean of the branch in its pocket, from the two-curve mean. -/
theorem branch_mean {m M : ℂ → ℝ} (h : Joint k w₁ w₂ e c y σ m) (D : Duo c y σ)
    (hw : w₂.ordered) (he : e = -(σ.sign * lam k * (2 + b))) (hp : p.ofChord c) (hs : p.side = σ)
    (hv : p.readsWord w₂ v b) (hM : ∀ q : Pocket, q.ofChord (p.branch y) → PointMean k v q M) :
    ∀ z ∈ (offTr (p.branch y) : Set ℂ), M z = m (localCoord p.chart z) + e - chi k * p.arg z := by
  intro z hz
  obtain ⟨q, hq, hzq⟩ := exists_pocket_at (branch_good D.fwd hp hs) (z := pt z)
    ⟨N4_5.pt_mem_half hz.1, hz.2⟩
  exact pointMean_unique hq (hM q hq) (h.restrict D hw he hp hs hv hq) (mem_dom_iff.2 hzq)

end IGBlueprint.Lib.N5_3Fin
