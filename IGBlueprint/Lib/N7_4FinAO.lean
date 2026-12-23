import IGBlueprint.Lib.N7_4FinAN

/-!
# Node 7.4: the law of the arc of a pass, as a kernel in the starting state

`UU k s x` is the law of the arc of a pass that starts from the state `x` (on the event that it ends).
`UU_lint`: its means are the suprema of the values `VV`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Cst lst narc nst smp WK measurableSet_lst measurable_smp measurable_narc measurable_nst Emb
  Side1 realPt_mem realPt_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side}

/-- The law of the arcs that end with the piece `n + 1`. -/
def DD (k : ℝ) (s : Side) : ℕ → Cst → Measure Curve
  | 0, x => (WK k x.2.1).bind fun h => if (x, smp k (x.2.1, h)) ∈ lst s then
      Measure.dirac (narc s (x, smp k (x.2.1, h))) else 0
  | n + 1, x => (WK k x.2.1).bind fun h => if (x, smp k (x.2.1, h)) ∈ lst s then 0 else
      DD k s n (nst k s (x, smp k (x.2.1, h)))

theorem measurable_wr : Measurable fun x : Cst => x.2.1 := measurable_fst.comp measurable_snd

theorem measurable_xsm : Measurable fun q : Cst × HField => (q.1, smp k (q.1.2.1, q.2)) :=
  measurable_fst.prodMk ((measurable_smp k).comp ((measurable_wr.comp measurable_fst).prodMk measurable_snd))

/-- A bind over the field of the next piece is measurable. -/
theorem measurable_step {G : Cst × HField → Measure Curve} (hG : Measurable G) :
    Measurable fun x : Cst => (WK k x.2.1).bind fun h => G (x, h) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h1 : ∀ x : Cst, ((WK k x.2.1).bind fun h => G (x, h)) B = ∫⁻ h, G (x, h) B ∂WK k x.2.1 := fun x =>
    Measure.bind_apply hB (hG.comp measurable_prodMk_left).aemeasurable
  simp only [h1]
  exact Measurable.lintegral_kernel_prod_right' (κ := (WK k).comap (fun x : Cst => x.2.1) measurable_wr)
    ((Measure.measurable_coe hB).comp hG)

theorem measurable_g0 : Measurable fun q : Cst × HField => if (q.1, smp k (q.1.2.1, q.2)) ∈ lst s then
    Measure.dirac (narc s (q.1, smp k (q.1.2.1, q.2))) else 0 :=
  Measurable.ite (measurable_xsm (measurableSet_lst s))
    (Measure.measurable_dirac.comp ((measurable_narc s).comp measurable_xsm)) measurable_const

theorem measurable_g1 {D : Cst → Measure Curve} (hD : Measurable D) :
    Measurable fun q : Cst × HField => if (q.1, smp k (q.1.2.1, q.2)) ∈ lst s then 0 else
      D (nst k s (q.1, smp k (q.1.2.1, q.2))) :=
  Measurable.ite (measurable_xsm (measurableSet_lst s)) measurable_const
    (hD.comp ((measurable_nst k s).comp measurable_xsm))

theorem measurable_DD (n : ℕ) : Measurable (DD k s n) := by
  induction n with
  | zero =>
    have h := measurable_step (k := k) (measurable_g0 (k := k) (s := s))
    exact h
  | succ n ih =>
    have h := measurable_step (k := k) (measurable_g1 (k := k) (s := s) ih)
    exact h

theorem lint_D0 {F : Curve → ℝ≥0∞} (hF : Measurable F) (x : Cst) : ∫⁻ c, F c ∂DD k s 0 x =
    ∫⁻ h, (if (x, smp k (x.2.1, h)) ∈ lst s then F (narc s (x, smp k (x.2.1, h))) else 0) ∂WK k x.2.1 := by
  refine (Measure.lintegral_bind (measurable_g0.comp measurable_prodMk_left).aemeasurable hF.aemeasurable).trans ?_
  refine lintegral_congr fun h => ?_
  simp only [Function.comp_apply]
  split_ifs
  · exact lintegral_dirac' _ hF
  · exact lintegral_zero_measure _

theorem lint_D1 {F : Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (x : Cst) : ∫⁻ c, F c ∂DD k s (n + 1) x =
    ∫⁻ h, (if (x, smp k (x.2.1, h)) ∈ lst s then 0 else
      ∫⁻ c, F c ∂DD k s n (nst k s (x, smp k (x.2.1, h)))) ∂WK k x.2.1 := by
  refine (Measure.lintegral_bind ((measurable_g1 (measurable_DD n)).comp measurable_prodMk_left).aemeasurable
    hF.aemeasurable).trans ?_
  refine lintegral_congr fun h => ?_
  simp only [Function.comp_apply]
  split_ifs
  · exact lintegral_zero_measure _
  · rfl

variable {Z : Type} [MeasurableSpace Z]

/-- **The values are the partial sums.** -/
theorem VV_sum {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (z : Z) : ∀ x : Cst,
    VV k s F n (z, x) = ∑ i ∈ Finset.range n, ∫⁻ c, F (z, c) ∂DD k s i x := by
  have hFz : Measurable fun c => F (z, c) := hF.comp measurable_prodMk_left
  induction n with
  | zero => intro x; simp [VV]
  | succ n ih =>
    intro x
    rw [Finset.sum_range_succ']
    simp only [lint_D0 hFz, lint_D1 hFz]
    have hm : ∀ i, Measurable fun h => (if (x, smp k (x.2.1, h)) ∈ lst s then 0 else
        ∫⁻ c, F (z, c) ∂DD k s i (nst k s (x, smp k (x.2.1, h)))) := fun i => by
      have h1 : Measurable fun y : Cst => ∫⁻ c, F (z, c) ∂DD k s i y :=
        (Measure.measurable_lintegral hFz).comp (measurable_DD i)
      exact Measurable.ite ((measurable_xsm.comp measurable_prodMk_left) (measurableSet_lst s)) measurable_const
        (h1.comp ((measurable_nst k s).comp (measurable_xsm.comp measurable_prodMk_left)))
    have hm0 : Measurable fun h => (if (x, smp k (x.2.1, h)) ∈ lst s then
        F (z, narc s (x, smp k (x.2.1, h))) else 0) :=
      Measurable.ite ((measurable_xsm.comp measurable_prodMk_left) (measurableSet_lst s))
        (hFz.comp ((measurable_narc s).comp (measurable_xsm.comp measurable_prodMk_left))) measurable_const
    rw [← lintegral_finsetSum _ fun i _ => hm i, ← lintegral_add_right _ hm0]
    show ∫⁻ h, pay k s F (VV k s F n) ((z, x), smp k (x.2.1, h)) ∂WK k x.2.1 = _
    refine lintegral_congr fun h => ?_
    unfold pay
    dsimp only
    split_ifs
    · simp
    · rw [ih]; simp

omit [MeasurableSpace Z] in
theorem VV_le_one (n : ℕ) : ∀ p : Z × Cst, VV k s (fun _ => 1) n p ≤ 1 := by
  induction n with
  | zero => intro p; exact zero_le
  | succ n ih =>
    intro p
    show ∫⁻ h, pay k s (fun _ => 1) (VV k s (fun _ => 1) n) (p, smp k (p.2.2.1, h)) ∂WK k p.2.2.1 ≤ 1
    calc _ ≤ ∫⁻ _, 1 ∂WK k p.2.2.1 := lintegral_mono fun h => by
          unfold pay
          split_ifs
          · exact le_rfl
          · exact ih _
      _ = 1 := by simp

/-- **The law of the arc of a pass started from a state.** -/
def UU (k : ℝ) (s : Side) : Kernel Cst Curve where
  toFun x := Measure.sum fun n => DD k s n x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.sum_apply _ hB]
    exact Measurable.tsum fun n => (Measure.measurable_coe hB).comp (measurable_DD n)

theorem UU_lint {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (z : Z) (x : Cst) :
    ∫⁻ c, F (z, c) ∂UU k s x = ⨆ n, VV k s F n (z, x) := by
  show ∫⁻ c, F (z, c) ∂Measure.sum (fun n => DD k s n x) = _
  rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  exact iSup_congr fun n => (VV_sum hF n z x).symm

instance : IsFiniteKernel (UU k s) := ⟨⟨1, ENNReal.one_lt_top, fun x => by
  have h1 := UU_lint (k := k) (s := s) (F := fun _ : Unit × Curve => (1 : ℝ≥0∞)) measurable_const () x
  rw [lintegral_const, one_mul] at h1
  rw [h1]
  exact iSup_le fun n => VV_le_one n _⟩⟩

/-- A state is determined by its values. -/
theorem UU_ext {s' : Side} {x x' : Cst} (h : ∀ F : Unit × Curve → ℝ≥0∞, Measurable F → ∀ n,
    VV k s F n ((), x) = VV k s' F n ((), x')) : UU k s x = UU k s' x' := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun p : Unit × Curve => F p.2 := hF.comp measurable_snd
  have h1 := UU_lint (k := k) (s := s) hF' () x
  have h2 := UU_lint (k := k) (s := s') hF' () x'
  simp only at h1 h2
  rw [h1, h2]
  exact iSup_congr fun n => h _ hF' n

/-! ### The arcs of a pass -/

def InC (c : Curve) : Prop := c.trace ⊆ closure half ∧ c.start = pt 0

theorem measurableSet_inC : MeasurableSet {c : Curve | InC c} :=
  (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet.inter
    (measurableSet_eq_fun N1_1.measurable_start measurable_const)

/-- **The arcs stay in the closed half-plane.** -/
theorem UU_ae (hk : ordinary k) {x : Cst} (hx : Inw k s x) : ∀ᵐ c ∂UU k s x, InC c := by
  have hm : Measurable fun p : Unit × Curve => ({c : Curve | InC c}ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) p.2 :=
    (measurable_const.indicator measurableSet_inC.compl).comp measurable_snd
  have h1 := UU_lint (k := k) (s := s) hm () x
  have h2 : ∀ n, VV k s (fun p : Unit × Curve => ({c : Curve | InC c}ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) p.2) n ((), x) = 0 :=
    fun n => by
      rw [VV_inw hk hm n () hx, val_half hk (Φ' := fun _ => 0) (fun c hc h0 => ?_) n hx, ← VV_inw hk
        (F := fun _ : Unit × Curve => 0) measurable_const n () hx]
      · exact VV_zero n _
      · exact indicator_of_notMem (fun h : c ∈ {c : Curve | InC c}ᶜ => h ⟨hc, h0⟩) _
  simp only [h2, iSup_const] at h1
  rw [lintegral_indicator_const measurableSet_inC.compl, one_mul] at h1
  exact h1

end IGBlueprint.Lib.N7_4Fin
