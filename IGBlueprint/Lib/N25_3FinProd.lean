import IGBlueprint.Lib.N25_3FinHloc
import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N25_3FinUnion
import IGBlueprint.Lib.N2_3Patch

/-!
# Node 25.3: reading the field inside a window that avoids the wall

If the wall satisfies containment, then on an event on which the window contains a fixed compact
set, the field read well inside that set is a centred Gaussian, independent of what is read off it
(`prod_key`). This is summed over the countably many values of a selection (`prod_sel`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N25_1Fin N2_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {A : Ω → Window}

/-- The window off the reading set. -/
def outW (b : Background) (s : Finset ℕ) : Window := win (points b.U ∩ (oSet s)ᶜ)

theorem outW_le (b : Background) (s : Finset ℕ) : outW b s ≤ b.U := fun _ hz =>
  (interior_subset hz).1

theorem mem_outW {s : Finset ℕ} {z : ℂ} (hz : z ∈ points b.U) (hs : z ∉ kSet s) :
    z ∈ points (outW b s) := by
  have ho : IsOpen (points b.U ∩ (kSet s)ᶜ) :=
    b.U.isOpen.inter (isCompact_kSet s).isClosed.isOpen_compl
  exact interior_maximal (inter_subset_inter_right _ (compl_subset_compl.2 (oSet_subset_kSet s)))
    ho ⟨hz, hs⟩

theorem mul_bd {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

theorem egau_bd (s : ℝ) (hs : 0 ≤ s) : ‖egau s‖ ≤ 1 := by
  unfold egau
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by linarith)

omit [IsProbabilityMeasure P] in
theorem meas_L (C : Core b P h) {U' : Window} (hU : U' ≤ b.U) {v : HH} (hv : v ∈ rg U') :
    AEStronglyMeasurable[observed h] (C.L v : Ω → ℝ) P := by
  obtain ⟨f, hf⟩ := exists_seq_rg hv
  refine meas_of_closure C.meas.comap_le C.L (A := range fun f : zsSub (b.U : Set ℂ) => gd (up f))
    ?_ (y := v) ?_
  · rintro _ ⟨g, rfl⟩
    have h1 : Measurable[observed h] fun x => h x (cmTestOn g) :=
      (measurable_distOn_apply (cmTestOn g)).comp (comap_measurable h)
    exact AEStronglyMeasurable.congr (m := observed h)
      h1.stronglyMeasurable.aestronglyMeasurable (C.lap g).symm
  · exact mem_closure_of_tendsto hf (Eventually.of_forall fun n =>
      ⟨⟨(f n).1, (f n).2.1, (f n).2.2.1, (f n).2.2.2.trans hU⟩, rfl⟩)

omit mΩ in
theorem oWin_le_of (hb : ∀ x, A x ≤ b.U) {s : Finset ℕ} {x : Ω} (hx : kSet s ⊆ points (A x)) :
    oWin s ≤ b.U := fun _ hz => hb x (hx (oSet_subset_kSet s hz))

/-- **Product rule on one event.** -/
theorem prod_key (C : Core b P h) (hA : Measurable A) (hAU : ∀ x, A x ≤ b.U)
    (hc : Cont b P h A) {s : Finset ℕ} {B : Set Window} (hB : MeasurableSet B)
    (hBs : ∀ V ∈ B, kSet s ⊆ points V) {Z : Ω → ℂ}
    (hZ : AEStronglyMeasurable[sees b h (outW b s)] Z P) (hZ1 : ∀ x, ‖Z x‖ ≤ 1) {v : HH}
    (hv : v ∈ rg (oWin s)) :
    ∫ x, wt (A ⁻¹' B) x * (Z x * cis (C.L v x)) ∂P =
      ∫ x, wt (A ⁻¹' B) x * (Z x * egau (‖v‖ ^ 2)) ∂P := by
  by_cases hne : (A ⁻¹' B).Nonempty
  swap
  · have h0 : ∀ x, wt (A ⁻¹' B) x = 0 := fun x => by
      unfold wt
      rw [indicator_of_notMem fun hx => hne ⟨x, hx⟩, Complex.ofReal_zero]
    simp only [h0, zero_mul]
  obtain ⟨x₀, hx₀⟩ := hne
  have hsU : oWin s ≤ b.U := oWin_le_of hAU (hBs _ hx₀)
  have hO := outW_le b s
  have hle := C.le _ hO
  have hH : observed h ≤ mΩ := C.meas.comap_le
  -- the event is local
  have hE : A ⁻¹' B = Ev b A (outW b s) B := by
    ext x
    refine ⟨fun hx => ⟨fun z hz => mem_outW hz.1 fun h' => hz.2 (hBs _ hx h'), hx⟩, fun hx => hx.2⟩
  have hEm : MeasurableSet (A ⁻¹' B) := hA hB
  have hcp : AEStronglyMeasurable[sees b h (outW b s)] (cp (observed h) P (A ⁻¹' B)) P := by
    rw [hE]; exact hc _ hO B hB
  let q : Ω → ℂ := fun x => ((max (min (cp (observed h) P (A ⁻¹' B) x) 1) 0 : ℝ) : ℂ)
  have hq : AEStronglyMeasurable[sees b h (outW b s)] q P :=
    (Complex.continuous_ofReal.comp ((continuous_id.min continuous_const).max
      continuous_const)).comp_aestronglyMeasurable hcp
  have hq1 : ∀ x, ‖q x‖ ≤ 1 := fun x => by
    show ‖((max (min _ 1) 0 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right _ _) zero_le_one
  have hwi : Integrable (wt (A ⁻¹' B)) P := (ind_int hEm).ofReal
  have hqe : P[wt (A ⁻¹' B) | observed h] =ᵐ[P] q := by
    have h1 := Complex.ofRealCLM.comp_condExp_comm (ind_int (P := P) hEm) (m := observed h)
    have h2 : ∀ᵐ x ∂P, 0 ≤ cp (observed h) P (A ⁻¹' B) x :=
      condExp_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) _)
    filter_upwards [h1, h2, cp_bd (m := observed h) (P := P) (A ⁻¹' B)] with x a1 a2 a3
    refine a1.symm.trans ?_
    show ((cp (observed h) P (A ⁻¹' B) x : ℝ) : ℂ) =
      ((max (min (cp (observed h) P (A ⁻¹' B) x) 1) 0 : ℝ) : ℂ)
    rw [min_eq_left ((le_abs_self _).trans a3), max_eq_left a2]
  have hcL : AEStronglyMeasurable[observed h] (fun x => cis (C.L v x)) P :=
    continuous_cis.comp_aestronglyMeasurable (meas_L C hsU hv)
  have step : ∀ Y : Ω → ℂ, AEStronglyMeasurable[observed h] Y P → (∀ x, ‖Y x‖ ≤ 1) →
      ∫ x, wt (A ⁻¹' B) x * Y x ∂P = ∫ x, q x * Y x ∂P := fun Y hY hY1 => by
    have h1 := integral_mul_condExp hH hY hY1 hwi
    calc _ = ∫ x, Y x * wt (A ⁻¹' B) x ∂P := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      _ = _ := h1
      _ = _ := integral_congr_ae (hqe.mono fun x hx => by
        show Y x * _ = q x * Y x
        rw [hx, mul_comm])
  have hZH : AEStronglyMeasurable[observed h] Z P := hZ.mono hle
  rw [step (fun x => Z x * cis (C.L v x)) (hZH.mul hcL) fun x => by rw [norm_mul, norm_cis, mul_one]; exact hZ1 x,
    step (fun x => Z x * egau (‖v‖ ^ 2)) (hZH.mul aestronglyMeasurable_const) fun x => by
      rw [norm_mul]
      exact mul_bd (hZ1 x) (norm_nonneg _) (egau_bd _ (sq_nonneg _))]
  -- the decorrelation
  have hT : IsClosed ((oSet s)ᶜ) := (isOpen_oSet s).isClosed_compl
  have hvT : v ∈ rg (off b.U _ hT) :=
    rg_mono (fun z hz => (⟨hsU hz, fun h' => h' hz⟩ : z ∈ (b.U : Set ℂ) \ (oSet s)ᶜ)) hv
  have h2 := integral_mul_const_mean (hle.trans hH) (W := fun x => q x * Z x) (hq.mul hZ) (C := 1) (fun x => by
    rw [norm_mul]; exact mul_bd (hq1 x) (norm_nonneg _) (hZ1 x))
    (integrable_cis (aemeasurable_Lp (C.L v))) (fun D hD => C.decor _ hT v hvT D hD)
  rw [← integral_mul_const] at h2
  simpa only [mul_assoc] using h2

omit [IsProbabilityMeasure P] in
/-- Integrals that agree on the fibres of a countable selection agree. -/
theorem integral_fibre {ι : Type} [Countable ι] {σ : Ω → ι} (hσ : ∀ i, MeasurableSet (σ ⁻¹' {i}))
    {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    (hfg : ∀ i, ∫ x in σ ⁻¹' {i}, f x ∂P = ∫ x in σ ⁻¹' {i}, g x ∂P) :
    ∫ x, f x ∂P = ∫ x, g x ∂P := by
  have hd : Pairwise (Function.onFun Disjoint fun i => σ ⁻¹' {i}) := fun i j hij =>
    Disjoint.preimage _ (disjoint_singleton.2 hij)
  have hU : ⋃ i, σ ⁻¹' {i} = univ := by
    rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ]
  have h1 := integral_iUnion hσ hd hf.integrableOn
  have h2 := integral_iUnion hσ hd hg.integrableOn
  rw [hU, setIntegral_univ] at h1 h2
  rw [h1, h2]
  exact tsum_congr hfg

theorem wt_inter {Ω : Type} (E F : Set Ω) (x : Ω) (f : ℂ) :
    E.indicator (fun _ => wt F x * f) x = wt (E ∩ F) x * f := by
  unfold wt
  by_cases h1 : x ∈ E <;> by_cases h2 : x ∈ F <;> simp [h1, h2]

/-- A countable selection of data from the window. -/
structure Sel (b : Background) (ι : Type) where
  σ : Window → ι
  meas : ∀ i, MeasurableSet (σ ⁻¹' {i})
  s : ι → Finset ℕ
  sub : ∀ V, V ≤ b.U → kSet (s (σ V)) ⊆ points V

/-- **Product rule for selections.** -/
theorem prod_sel (C : Core b P h) (hA : Measurable A) (hAU : ∀ x, A x ≤ b.U)
    (hc : Cont b P h A) {ι : Type} [Countable ι] (S : Sel b ι) {B : Set Window}
    (hB : MeasurableSet B) {Z : ι → Ω → ℂ} (hZ : ∀ i, (∃ x, S.σ (A x) = i) →
      AEStronglyMeasurable[sees b h (outW b (S.s i))] (Z i) P) (hZ1 : ∀ i x, ‖Z i x‖ ≤ 1)
    {v : ι → HH} (hv : ∀ i, v i ∈ rg (oWin (S.s i))) :
    ∫ x, wt (A ⁻¹' B) x * (Z (S.σ (A x)) x * cis (C.L (v (S.σ (A x))) x)) ∂P =
      ∫ x, wt (A ⁻¹' B) x * (Z (S.σ (A x)) x * egau (‖v (S.σ (A x))‖ ^ 2)) ∂P := by
  have hσ : ∀ i, MeasurableSet ((fun x => S.σ (A x)) ⁻¹' {i}) := fun i => hA (S.meas i)
  have hle : ∀ i, sees b h (outW b (S.s i)) ≤ mΩ := fun i =>
    (C.le _ (outW_le b _)).trans C.meas.comap_le
  -- measurability of the glued functions
  have glue : ∀ F : ι → Ω → ℂ, (∀ i, (∃ x, S.σ (A x) = i) → AEStronglyMeasurable (F i) P) →
      AEStronglyMeasurable (fun x => F (S.σ (A x)) x) P := fun F hF => by
    have h1 : ∀ i, AEStronglyMeasurable (fun x => F (S.σ (A x)) x)
        (P.restrict ((fun x => S.σ (A x)) ⁻¹' {i})) := fun i => by
      by_cases hi : ∃ x, S.σ (A x) = i
      · refine (hF i hi).restrict.congr ?_
        filter_upwards [ae_restrict_mem (hσ i)] with x hx
        rw [show S.σ (A x) = i from hx]
      · have : (fun x => S.σ (A x)) ⁻¹' {i} = ∅ := eq_empty_of_forall_notMem fun x hx => hi ⟨x, hx⟩
        rw [this, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
    have h2 := aestronglyMeasurable_iUnion_iff.2 h1
    rwa [← preimage_iUnion, iUnion_of_singleton, preimage_univ, Measure.restrict_univ] at h2
  have hwm : AEStronglyMeasurable (wt (A ⁻¹' B)) P :=
    (ind_int (P := P) (hA hB)).ofReal.aestronglyMeasurable
  have hi1 : Integrable (fun x => wt (A ⁻¹' B) x *
      (Z (S.σ (A x)) x * cis (C.L (v (S.σ (A x))) x))) P := by
    refine Integrable.of_bound (C := 1) (hwm.mul (glue (fun i x => Z i x * cis (C.L (v i) x))
      fun i hi => ((hZ i hi).mono (hle i)).mul
        (integrable_cis (aemeasurable_Lp (C.L (v i)))).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, norm_cis, mul_one]
    exact mul_bd (norm_wt _ _) (norm_nonneg _) (hZ1 _ _)
  have hi2 : Integrable (fun x => wt (A ⁻¹' B) x *
      (Z (S.σ (A x)) x * egau (‖v (S.σ (A x))‖ ^ 2))) P := by
    refine Integrable.of_bound (C := 1) (hwm.mul (glue (fun i x => Z i x * egau (‖v i‖ ^ 2))
      fun i hi => ((hZ i hi).mono (hle i)).mul aestronglyMeasurable_const)) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul]
    exact mul_bd (norm_wt _ _) (by positivity)
      (mul_bd (hZ1 _ _) (norm_nonneg _) (egau_bd _ (sq_nonneg _)))
  refine integral_fibre hσ hi1 hi2 fun i => ?_
  rw [← integral_indicator (hσ i), ← integral_indicator (hσ i)]
  by_cases hi : ∃ x, S.σ (A x) = i
  swap
  · have : (fun x => S.σ (A x)) ⁻¹' {i} = ∅ := eq_empty_of_forall_notMem fun x hx => hi ⟨x, hx⟩
    rw [this]; simp only [indicator_empty]
  have key := prod_key C hA hAU hc (s := S.s i) (B := S.σ ⁻¹' {i} ∩ {V | V ≤ b.U} ∩ B)
    (((S.meas i).inter (measurableSet_le b.U)).inter hB)
    (fun V hV => by
      have h1 := S.sub V hV.1.2
      rwa [show S.σ V = i from hV.1.1] at h1) (hZ i hi) (hZ1 i) (hv i)
  have hset : A ⁻¹' (S.σ ⁻¹' {i} ∩ {V | V ≤ b.U} ∩ B) =
      (fun x => S.σ (A x)) ⁻¹' {i} ∩ A ⁻¹' B := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hAU x⟩, hx.2⟩⟩
  rw [hset] at key
  have e : ∀ F : ι → Ω → ℂ, ∀ x, ((fun x => S.σ (A x)) ⁻¹' {i}).indicator
      (fun x => wt (A ⁻¹' B) x * F (S.σ (A x)) x) x =
        wt ((fun x => S.σ (A x)) ⁻¹' {i} ∩ A ⁻¹' B) x * F i x := fun F x => by
    rw [← wt_inter]
    by_cases hx : x ∈ (fun x => S.σ (A x)) ⁻¹' {i}
    · rw [indicator_of_mem hx, indicator_of_mem hx, show S.σ (A x) = i from hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [integral_congr_ae (ae_of_all _ (e fun i x => Z i x * cis (C.L (v i) x))),
    integral_congr_ae (ae_of_all _ (e fun i x => Z i x * egau (‖v i‖ ^ 2)))]
  exact key

end IGBlueprint.Lib.N25_3Fin
