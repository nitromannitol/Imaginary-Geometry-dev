import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N78_TrlFinBas
import IGBlueprint.Lib.N29_5Diamond

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 2241 to 2767, 2769 to 3129, with text and names unchanged,
over the common words `N78_1FinWrd`. The auxiliary curve and the landing are measurable. -/

section
/-! `AuxMeas` of `BaseRoot` from four named parts: the set where the lens exists is null measurable (`LensMeas`), the
chart seed is measurable there (`SeedMeas`), the chart of the lens is measurable there at each point of the closed half
plane (`ChartEval`), and the flow ray is regular (`RayGood`). The first two are the first two clauses of
`SeedMeasurable`.

Off the set where the lens exists the lens and the seed are constants and the ray law is a Dirac mass, so the auxiliary
curve is a.e. constant there. On that set the seed has height one, so the exhaustion of the window is one sequence for all
pairs, and the stages of the limit curve are read measurably from the seed and the ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel

/-! ### The parts -/

/-- Second clause of `SeedMeasurable`. -/
def SeedMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ (e : Exp) (j : Bool), AEMeasurable (fun x => chartSeed e x j) (P.restrict {x | ∃ l, lensProp e x j l})

/-- The chart of the chosen lens is measurable in the pair, at each point of the closed half plane. -/
def ChartEval : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ (e : Exp) (j : Bool), ∀ z ∈ closure half,
    AEMeasurable (fun x => (lensOf e x j).chart z) (P.restrict {x | ∃ l, lensProp e x j l})

/-- The flow ray from the chart seed has continuous paths starting at the origin, its limit path stays in the closed half
plane. -/
def RayGood : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  ∀ᵐ q ∂(P ⊗ₘ κ), (∃ l, lensProp e q.1 j l) →
    (∀ i, rayOf q.2 j i ∈ N20_0.planeCont ∧ Tendsto (rayOf q.2 j i).η atBot (𝓝 0)) ∧
    (Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j)).trace ⊆ closure half

/-! ### Elementary facts -/

theorem unpack_meas : Measurable unpack := by
  have _ : PolishSpace Sph := by
    let _ := CurveBorel.sphMetric
    have := CurveBorel.sph_secondCountable
    infer_instance
  have hc : Continuous packed := by
    have hs : Continuous squeeze := by
      unfold squeeze
      exact (continuous_const.mul Real.continuous_arctan).div_const _
    unfold packed
    refine OnePoint.continuous_coe.comp ?_
    have h1 : Continuous fun z : ℂ => squeeze z.re := hs.comp Complex.continuous_re
    have h2 : Continuous fun z : ℂ => squeeze z.im := hs.comp Complex.continuous_im
    exact (Complex.continuous_ofReal.comp h1).add
      ((Complex.continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)
  have hinj : Function.Injective packed := Function.LeftInverse.injective (g := unpack) N29_5.unpack_packed
  have he : MeasurableEmbedding packed := hc.measurableEmbedding hinj
  have h : unpack = Function.extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hinj.extend_apply, N29_5.unpack_packed]
      rfl
    · rw [Function.extend_apply' _ _ _ hx]
      unfold unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

theorem atInfinity_eq (f : ℂ → ℂ) (w : Sph) : atInfinity f w = if w = pole then pole else pt (f (value w)) := by
  induction w using OnePoint.rec with
  | infty => exact (if_pos rfl).symm
  | coe z => exact (if_neg (OnePoint.coe_ne_infty z)).symm

theorem translate_cont (a : ℂ) : Continuous (translate a) :=
  (Homeomorph.addRight a).onePointCongr.continuous

theorem aem_translate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℂ} {c : Ω → Curve}
    (hu : AEMeasurable u μ) (hc : AEMeasurable c μ) :
    AEMeasurable (fun q => (c q).map (translate (u q))) μ := by
  refine N25_6.aemeasurable_curve_ofFun (f := fun q => translate (u q) ∘ (c q).run)
    (ae_of_all _ fun q => (translate_cont _).comp ((N17_2Window.continuous_run _).comp continuous_subtype_val)) fun t => ?_
  have hF : Measurable fun p : ℂ × Sph => if p.2 = pole then pole else pt (value p.2 + p.1) :=
    Measurable.ite (measurable_snd (measurableSet_singleton pole)) measurable_const
      (OnePoint.continuous_coe.measurable.comp ((N1_1.measurable_value.comp measurable_snd).add measurable_fst))
  refine (hF.comp_aemeasurable (hu.prodMk ((N1_1.measurable_run t).comp_aemeasurable hc))).congr
    (ae_of_all _ fun q => ?_)
  exact (atInfinity_eq (fun z => z + u q) _).symm

attribute [-instance] curveTopology in
theorem measurable_ofRaw78 : Measurable Curve.ofRaw := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  borelize RawCurve
  exact CurveBorel.continuous_ofRaw.measurable

theorem ofFun_congr_unit {f g : ℝ → Sph} (h : ∀ u : unitInterval, f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by rw [h u])

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The set of samples with a continuous path is the complement of a projection of a Borel set. -/
theorem um_continuousPath {α : Type} [MeasurableSpace α] [StandardBorelSpace α] (F : α × ℝ → Sph)
    (hF : Measurable F) : UM {a | Continuous fun t : unitInterval => F (a, (t : ℝ))} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have e : {a | Continuous fun t : unitInterval => F (a, (t : ℝ))} =
      {a | ¬∃ t : unitInterval, ¬∀ k : ℕ, ∃ m : ℕ, ∀ r ∈ D, dist r t < 1 / ((m : ℝ) + 1) →
        dist (F (a, (r : ℝ))) (F (a, (t : ℝ))) ≤ 1 / ((k : ℝ) + 1)} := by
    ext a
    simp only [mem_setOf_eq, not_exists, not_not]
    constructor
    · intro hc t k
      obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc t (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact ⟨m, fun r _ hr => (h r (hr.trans hm)).le⟩
    · intro h
      refine Metric.continuous_iff.2 fun t ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      obtain ⟨m, hm⟩ := h t k
      have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      refine ⟨1 / ((m : ℝ) + 1) / 2, by positivity, fun t' ht' => ?_⟩
      obtain ⟨m', hm'⟩ := h t' k
      have hm'0 : (0 : ℝ) < 1 / ((m' : ℝ) + 1) := Nat.one_div_pos_of_nat
      obtain ⟨r, hrD, hr⟩ := hDd.exists_dist_lt t'
        (lt_min (show (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 by positivity) hm'0)
      rw [dist_comm] at hr
      have h1 := hm' r hrD (hr.trans_le (min_le_right _ _))
      have h2 : dist r t < 1 / ((m : ℝ) + 1) := by
        have := dist_triangle r t' t
        have := hr.trans_le (min_le_left _ _)
        linarith
      have h3 := hm r hrD h2
      have h4 := dist_triangle_left (F (a, (t' : ℝ))) (F (a, (t : ℝ))) (F (a, (r : ℝ)))
      show dist (F (a, (t' : ℝ))) (F (a, (t : ℝ))) < ε
      linarith
  rw [e]
  refine um_nex (B := fun a (t : unitInterval) => ¬∀ k : ℕ, ∃ m : ℕ, ∀ r ∈ D, dist r t < 1 / ((m : ℝ) + 1) →
    dist (F (a, (r : ℝ))) (F (a, (t : ℝ))) ≤ 1 / ((k : ℝ) + 1)) (MeasurableSet.compl ?_)
  have e2 : {q : α × unitInterval | ∀ k : ℕ, ∃ m : ℕ, ∀ r ∈ D, dist r q.2 < 1 / ((m : ℝ) + 1) →
        dist (F (q.1, (r : ℝ))) (F (q.1, (q.2 : ℝ))) ≤ 1 / ((k : ℝ) + 1)} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ r ∈ D, {q : α × unitInterval | dist r q.2 < 1 / ((m : ℝ) + 1) →
        dist (F (q.1, (r : ℝ))) (F (q.1, (q.2 : ℝ))) ≤ 1 / ((k : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
  show MeasurableSet {q : α × unitInterval | ∀ k : ℕ, ∃ m : ℕ, ∀ r ∈ D, dist r q.2 < 1 / ((m : ℝ) + 1) →
    dist (F (q.1, (r : ℝ))) (F (q.1, (q.2 : ℝ))) ≤ 1 / ((k : ℝ) + 1)}
  rw [e2]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.biInter hDc fun r _ => ?_
  refine MeasurableSet.imp (measurableSet_lt (measurable_const.dist measurable_snd) measurable_const) ?_
  exact measurableSet_le ((hF.comp (measurable_fst.prodMk measurable_const)).dist
    (hF.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))) measurable_const

end

/-- A curve read from a measurable family of paths. A path which is not continuous gives one fixed curve. -/
theorem aem_ofFun_of_measurable {α : Type} [MeasurableSpace α] [StandardBorelSpace α] (F : α × ℝ → Sph)
    (hF : Measurable F) (ν : Measure α) [IsFiniteMeasure ν] :
    AEMeasurable (fun a => Curve.ofFun fun t => F (a, t)) ν := by
  set C := {a | Continuous fun t : unitInterval => F (a, (t : ℝ))} with hCdef
  have hC : NullMeasurableSet C ν := um_continuousPath F hF ν
  have h1 : AEMeasurable (fun a => Curve.ofFun fun t => F (a, t)) (ν.restrict C) :=
    N25_6.aemeasurable_curve_ofFun (f := fun a t => F (a, t)) (ae_restrict_mem₀ hC)
      fun t => (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have h2 : AEMeasurable (fun a => Curve.ofFun fun t => F (a, t)) (ν.restrict Cᶜ) := by
    refine (aemeasurable_const (b := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False))).congr ?_
    filter_upwards [ae_restrict_mem₀ hC.compl] with a ha
    unfold Curve.ofFun
    congr 2
    funext p
    refine propext ⟨False.elim, fun h => ha ?_⟩
    have e : (fun t : unitInterval => F (a, (t : ℝ))) = p := funext fun u => (h u).symm
    show Continuous fun t : unitInterval => F (a, (t : ℝ))
    rw [e]
    exact p.continuous
  have h := aemeasurable_union_iff.2 ⟨h1, h2⟩
  rwa [union_compl_self, Measure.restrict_univ] at h

/-- Projection of a curve by the lens of each sample. `G` is a measurable version of the chart on a set which holds the
curve. -/
theorem aem_project {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] [StandardBorelSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] (L : Ω → Lens) (c : Ω → Curve) (x : Ω → β) (hx : Measurable x) (G : Sph × β → Sph)
    (hG : Measurable G) (K : Set Sph) (hc : AEMeasurable c μ)
    (h : ∀ᵐ q ∂μ, (c q).trace ⊆ K ∧ ∀ w ∈ K, G (w, x q) = (L q).chart w) :
    AEMeasurable (fun q => (c q).map (atInfinity (L q).project)) μ := by
  set F : (Curve × β) × ℝ → Sph := fun a =>
    if a.1.1.run a.2 = pole then pole else pt (Complex.exp (unpack (G (a.1.1.run a.2, a.1.2)))) with hFdef
  have hr : Measurable fun a : (Curve × β) × ℝ => a.1.1.run a.2 :=
    meas_run.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable F :=
    Measurable.ite (hr (measurableSet_singleton pole)) measurable_const
      (OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp
        (unpack_meas.comp (hG.comp (hr.prodMk (measurable_snd.comp measurable_fst))))))
  have hΦ : Measurable fun q => (hc.mk c q, x q) := hc.measurable_mk.prodMk hx
  refine ((aem_ofFun_of_measurable F hF (μ.map fun q => (hc.mk c q, x q))).comp_measurable hΦ).congr ?_
  filter_upwards [h, hc.ae_eq_mk] with q hq hq'
  show Curve.ofFun (fun t => F ((hc.mk c q, x q), t)) = Curve.ofFun (atInfinity (L q).project ∘ (c q).run)
  refine ofFun_congr_unit fun t => ?_
  have hmem : (c q).run t ∈ K := hq.1 (mem_image_of_mem _ t.2)
  show (if (hc.mk c q).run t = pole then pole else pt (Complex.exp (unpack (G ((hc.mk c q).run t, x q))))) =
    atInfinity (L q).project ((c q).run t)
  rw [← hq', atInfinity_eq, hq.2 _ hmem]
  generalize (c q).run (t : ℝ) = w
  split_ifs with hp
  · rfl
  · have hpt : pt (value w) = w := by
      induction w using OnePoint.rec with
      | infty => exact absurd rfl hp
      | coe z => rfl
    show _ = pt (Complex.exp (unpack ((L q).chart (pt (value w)))))
    rw [hpt]

/-! ### The stages of the limit path -/

def stage (V : ℕ → Window) (u : ℂ) (γ : Ray) (i : ℕ) : Curve :=
  (N22_1.prefixRead ((N20_0.planeContinuous (γ i)).exitTime (V i), γ i)).map (translate u)

theorem aem_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (V : ℕ → Window) {u : Ω → ℂ} {γ : Ω → Ray}
    (hu : AEMeasurable u μ) (hγ : Measurable γ) :
    AEMeasurable (fun q => CurveMeas.limitCurve (stage V (u q) (γ q))) μ := by
  refine CurveMeas.measurable_limitCurve.comp_aemeasurable (aemeasurable_pi_iff.2 fun i => ?_)
  have hi : Measurable fun q => γ q i := (measurable_pi_apply i).comp hγ
  exact aem_translate hu (N22_1.measurable_prefixRead.comp
    (((N22_1.measurable_exitTime_version (V i)).comp hi).prodMk hi)).aemeasurable

theorem limitPath_eq {u : ℂ} {γ : Ray} {V : ℕ → Window} (hV : ∀ i, exhauster (around hWin u) i = V i)
    (hγ : ∀ i, γ i ∈ N22_1.PrefixRegular) :
    Ray.limitPath hWin u γ = CurveMeas.limitCurve (stage V u γ) := by
  have e : Ray.geometry hWin u γ = stage V u γ := by
    funext i
    have h1 : N20_0.planeContinuous (γ i) = γ i := if_pos (hγ i).1
    show ((γ i).exitPath (exhauster (around hWin u) i)).map (translate u) = _
    unfold stage PlaneRay.exitPath
    rw [hV i, h1, N22_1.prefixRead_eq (hγ i)]
  rw [← e]
  rfl

theorem around_height {u : ℂ} (hu : u.im = 1) : around hWin u = around hWin Complex.I := by
  have e : {w : ℂ | w + u ∈ points hWin} = {w : ℂ | w + Complex.I ∈ points hWin} := by
    ext w
    show 0 < (w + u).im ↔ 0 < (w + Complex.I).im
    rw [Complex.add_im, Complex.add_im, hu, Complex.I_im]
  unfold around
  rw [e]

/-! ### The seed on the set where the lens exists -/

theorem seed_height {e : Exp} {x : DirectedPair} {j : Bool} (h : ∃ l, lensProp e x j l) :
    (chartSeed e x j).im = 1 := by
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨⟨k, hinc⟩, ⟨u0, hu0, him, he0⟩, -⟩ := hl
  have hv : (lensOf e x j).valid := by
    split_ifs at hinc <;> exact hinc.1
  obtain ⟨-, hmaps, -, hbij, -⟩ := hv
  have hs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨u0, hu0, he0⟩
  have key : ∀ u ∈ H, packed ((lensOf e x j).liftMap u) = (lensOf e x j).chart (pt u) := by
    intro u hu
    obtain ⟨z, -, hz⟩ := hmaps (mem_image_of_mem pt hu)
    show packed (unpack ((lensOf e x j).chart (pt u))) = _
    rw [← hz, N29_5.unpack_packed]
  have h2 : (lensOf e x j).chart (pt (chartSeed e x j)) = (lensOf e x j).chart (pt u0) := by
    rw [← key _ hs.1, ← key _ hu0, hs.2, he0]
  have h3 : pt (chartSeed e x j) = pt u0 :=
    hbij.injOn (subset_closure (mem_image_of_mem pt hs.1)) (subset_closure (mem_image_of_mem pt hu0)) h2
  rw [OnePoint.coe_injective h3]
  exact him

/-! ### The chart, jointly measurable in the pair and the point -/

theorem exists_joint (e : Exp) (j : Bool) (P : Measure DirectedPair)
    (hAn : NullMeasurableSet {x | ∃ l, lensProp e x j l} P)
    (h : ∀ z ∈ closure half,
      AEMeasurable (fun x => (lensOf e x j).chart z) (P.restrict {x | ∃ l, lensProp e x j l})) :
    ∃ G : Sph × DirectedPair → Sph, Measurable G ∧
      ∀ᵐ x ∂ P.restrict {x | ∃ l, lensProp e x j l}, ∀ w ∈ closure half, G (w, x) = (lensOf e x j).chart w := by
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have _ : TopologicalSpace.MetrizableSpace Sph := by
    let _ := CurveBorel.sphMetric
    infer_instance
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hne : Nonempty (closure half : Set Sph) :=
    ⟨⟨pt Complex.I, subset_closure ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (closure half : Set Sph)
  have hg : ∀ n, AEMeasurable (fun x => (lensOf e x j).chart (d n).1) (P.restrict A) :=
    fun n => h _ (d n).2
  have hae : ∀ᵐ x ∂ P.restrict A, x ∈ A ∧ ∀ n, (lensOf e x j).chart (d n).1 = (hg n).mk _ x := by
    have h1 : ∀ᵐ x ∂ P.restrict A, x ∈ A := ae_restrict_mem₀ hAn
    exact h1.and (ae_all_iff.2 fun n => (hg n).ae_eq_mk)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  set M := Nᶜ with hM
  have hMm : MeasurableSet M := hNm.compl
  have hMgood : ∀ x ∈ M, x ∈ A ∧ ∀ n, (lensOf e x j).chart (d n).1 = (hg n).mk _ x := by
    intro x hx
    by_contra hc
    exact hx (hN hc)
  let u : ↥(closure half : Set Sph) → DirectedPair → Sph :=
    fun w x => if x ∈ M then (lensOf e x j).chart w.1 else pt 0
  have hcont : ∀ x, Continuous fun w => u w x := by
    intro x
    by_cases hx : x ∈ M
    · have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec (hMgood x hx).1
      have hv : (lensOf e x j).valid := by
        obtain ⟨k, this⟩ := hl.1
        split_ifs at this <;> exact this.1
      have e1 : (fun w => u w x) = fun w : (closure half : Set Sph) => (lensOf e x j).chart w.1 :=
        funext fun w => if_pos hx
      rw [e1]
      exact hv.2.2.1.restrict
    · have e1 : (fun w => u w x) = fun _ => pt 0 := funext fun w => if_neg hx
      rw [e1]
      exact continuous_const
  have hdm : ∀ n, Measurable (u (d n)) := by
    intro n
    have e1 : u (d n) = fun x => if x ∈ M then (hg n).mk _ x else pt 0 := by
      funext x
      by_cases hx : x ∈ M
      · simp only [u, if_pos hx]
        exact (hMgood x hx).2 n
      · simp only [u, if_neg hx]
    rw [e1]
    exact Measurable.ite hMm (hg n).measurable_mk measurable_const
  have hum : ∀ w, Measurable (u w) := by
    intro w
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hd w)
    choose n hn using hy
    refine measurable_of_tendsto_metrizable (fun k => hdm (n k)) ?_
    rw [tendsto_pi_nhds]
    intro x
    have h1 := ((hcont x).tendsto w).comp hlim
    refine h1.congr fun k => ?_
    show u (y k) x = u (d (n k)) x
    rw [hn k]
  have hG : Measurable (Function.uncurry u) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont
      fun w => (hum w).stronglyMeasurable).measurable
  let k0 : (closure half : Set Sph) := Classical.choice hne
  let r : Sph → (closure half : Set Sph) := fun w => if hw : w ∈ closure half then ⟨w, hw⟩ else k0
  have hr : Measurable r :=
    Measurable.dite (s := closure half) measurable_id' measurable_const isClosed_closure.measurableSet
  refine ⟨fun p => Function.uncurry u (r p.1, p.2),
    hG.comp ((hr.comp measurable_fst).prodMk measurable_snd), ?_⟩
  have hMae : ∀ᵐ x ∂ P.restrict A, x ∈ M := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hN0
    exact not_not.1 hx
  filter_upwards [hMae] with x hx w hw
  show u (r w) x = _
  have e2 : (r w).1 = w := by simp only [r, dif_pos hw]
  simp only [u, if_pos hx, e2]

/-! ### The root -/

-- the definitions under the curves are large; keep the elaborator from unfolding them
attribute [local irreducible] stage CurveMeas.limitCurve Ray.limitPath lensOf chartSeed

theorem measurable_rayOf (j : Bool) : Measurable fun q : DirectedPair × (Ray × Ray) => rayOf q.2 j := by
  cases j
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

theorem measurable_limit_const (V : ℕ → Window) (u : ℂ) :
    Measurable fun γ : Ray => CurveMeas.limitCurve (stage V u γ) := by
  refine CurveMeas.measurable_limitCurve.comp (measurable_pi_iff.2 fun i => ?_)
  have hi : Measurable fun γ : Ray => γ i := measurable_pi_apply i
  have h1 := (N22_1.measurable_prefixRead.comp
    (((N22_1.measurable_exitTime_version (V i)).comp hi).prodMk hi))
  have h3 : Measurable fun c : Curve => c.map (translate u) := by
    let f : C(Sph, Sph) := ⟨translate u, translate_cont u⟩
    have e : (fun c : Curve => c.map (translate u)) = fun c => Curve.ofRaw (f.comp c.rep) := by
      funext c
      refine N1_2.ofFun_eq_ofRaw (q := f.comp c.rep) fun t => ?_
      show translate u (c.rep t) = translate u (c.run t)
      rw [CurveMeas.run_rep c t.2]
    rw [e]
    exact measurable_ofRaw78.comp
      ((ContinuousMap.continuous_postcomp f).measurable.comp CurveRepMeasurable.measurable_rep)
  unfold stage
  exact h3.comp h1

/-- Off the set where the lens exists the ray law is a Dirac mass, so the ray lies in every measurable set which holds the
default ray. -/
theorem ae_ray_default {p : PairParameters} {P : Measure DirectedPair} {e : Exp}
    {κ : Kernel DirectedPair (Ray × Ray)} {j : Bool} (s : Setting p P e κ) {A' : Set DirectedPair}
    (hA' : MeasurableSet A') (hAA' : A' =ᵐ[P] {x | ∃ l, lensProp e x j l}) (R : Set Ray) (hR : MeasurableSet R)
    (hdef : (default : Ray) ∈ R) : ∀ᵐ q ∂(P ⊗ₘ κ), q.1 ∈ A' ∨ rayOf q.2 j ∈ R := by
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  have hTm : MeasurableSet {q : DirectedPair × (Ray × Ray) | q.1 ∈ A' ∨ rayOf q.2 j ∈ R} :=
    (measurable_fst hA').union (measurable_rayOf j hR)
  rw [Measure.ae_compProd_iff hTm]
  filter_upwards [s.law, hAA'.mem_iff] with x hx hxA
  by_cases h : x ∈ A'
  · exact ae_of_all _ fun _ => Or.inl h
  · have hnA : ¬∃ l, lensProp e x j l := fun hh => h (hxA.2 hh)
    have hlaw : auxLaw p e x j = Measure.dirac default := by
      unfold auxLaw
      rw [if_neg fun hh => hnA hh.1]
    have hprob : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := by
      intro i
      unfold auxLaw
      split_ifs with hh
      · exact hh.2
      · infer_instance
    have := hprob false
    have := hprob true
    have h1 : ∀ᵐ γ ∂auxLaw p e x j, γ ∈ R := by
      rw [hlaw]
      exact (ae_dirac_iff (p := fun γ => γ ∈ R) hR).2 hdef
    have h2 : ∀ᵐ γ ∂κ x, rayOf γ j ∈ R := by
      rw [hx]
      cases j
      · exact Measure.quasiMeasurePreserving_fst.ae h1
      · exact Measure.quasiMeasurePreserving_snd.ae h1
    exact h2.mono fun _ h3 => Or.inr h3

theorem auxMeas_of (hL : LensMeas) (hS : SeedMeas) (hC : ChartEval) (hR : RayGood) : AuxMeas := by
  intro p P e κ s j
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  set μ := P ⊗ₘ κ with hμ
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hAn : NullMeasurableSet A P := hL p P s.good s.resampling e j
  set A' := toMeasurable P A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : A' =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) μ P :=
    ⟨measurable_fst, by
      show (μ.fst).AbsolutelyContinuous P
      rw [hμ, Measure.fst_compProd]⟩
  have hiff : ∀ᵐ q ∂μ, (q.1 ∈ A' ↔ q.1 ∈ A) := hfst.ae (hAA'.mem_iff)
  set S := (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) ⁻¹' A' with hSdef
  have hSm : MeasurableSet S := measurable_fst hA'm
  suffices h : AEMeasurable (fun q => aux e q.1 q.2 j) (μ.restrict S) ∧
      AEMeasurable (fun q => aux e q.1 q.2 j) (μ.restrict Sᶜ) by
    have h' := aemeasurable_union_iff.2 h
    rwa [union_compl_self, Measure.restrict_univ] at h'
  constructor
  · -- where the lens exists
    have hmap : (μ.restrict S).map Prod.fst = P.restrict A := by
      rw [hSdef, ← Measure.restrict_map measurable_fst hA'm]
      show (μ.fst).restrict A' = _
      rw [hμ, Measure.fst_compProd]
      exact Measure.restrict_congr_set hAA'
    have hq : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair)
        (μ.restrict S) (P.restrict A) := ⟨measurable_fst, by rw [hmap]⟩
    have hmem : ∀ᵐ q ∂μ.restrict S, q.1 ∈ A := by
      filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hiff] with q hq1 hq2
      exact hq2.1 hq1
    have hu : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => chartSeed e q.1 j) (μ.restrict S) :=
      (hS p P s.good s.resampling e j).comp_quasiMeasurePreserving hq
    obtain ⟨c, hcdef⟩ : ∃ c : DirectedPair × (Ray × Ray) → Curve, c = fun q => CurveMeas.limitCurve
        (stage (fun i => exhauster (around hWin Complex.I) i) (chartSeed e q.1 j) (rayOf q.2 j)) := ⟨_, rfl⟩
    have hcm : AEMeasurable c (μ.restrict S) := by
      rw [hcdef]
      exact aem_limit (fun i => exhauster (around hWin Complex.I) i) hu (measurable_rayOf j)
    have hgood : ∀ᵐ q ∂μ.restrict S, Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j) = c q ∧
        (c q).trace ⊆ closure half := by
      filter_upwards [hmem, ae_restrict_of_ae (hR p P e κ s j)] with q hq1 hq2
      obtain ⟨h1, h2⟩ := hq2 hq1
      have hreg : ∀ i, rayOf q.2 j i ∈ N22_1.PrefixRegular := fun i =>
        N22_1.prefixRegular_of_cont (h1 i).1 (h1 i).2
      have hV : ∀ i, exhauster (around hWin (chartSeed e q.1 j)) i = exhauster (around hWin Complex.I) i := by
        intro i
        rw [around_height (seed_height hq1)]
      have he : Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j) = c q := by
        rw [hcdef]
        exact limitPath_eq hV hreg
      rw [he] at h2
      exact ⟨he, h2⟩
    obtain ⟨G, hGm, hG⟩ := exists_joint e j P hAn (hC p P s.good s.resampling e j)
    have hcg : ∀ᵐ q ∂μ.restrict S, (c q).trace ⊆ closure half ∧
        ∀ w ∈ closure half, G (w, q.1) = (lensOf e q.1 j).chart w := by
      filter_upwards [hgood, hq.ae hG] with q hq1 hq2
      exact ⟨hq1.2, hq2⟩
    have key := aem_project (Ω := DirectedPair × (Ray × Ray)) (β := DirectedPair) (μ := μ.restrict S)
      (fun q => lensOf e q.1 j) c Prod.fst measurable_fst G hGm (closure half) hcm hcg
    refine key.congr (hgood.mono fun q hq' => ?_)
    show _ = (Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j)).map (atInfinity (lensOf e q.1 j).project)
    rw [hq'.1]
  · -- where there is no lens: everything is constant
    set l0 : Lens := Classical.epsilon fun _ : Lens => False with hl0
    set u0 : ℂ := Classical.epsilon fun u => u ∈ H ∧ l0.liftMap u = e.logSeed j with hu0
    set F : Ray → Curve := fun γ => CurveMeas.limitCurve
      (stage (fun i => exhauster (around hWin u0) i) u0 γ) with hF
    have hFm : Measurable F := measurable_limit_const _ u0
    have hFin : ∀ γ : Ray, (∀ i, γ i ∈ N22_1.PrefixRegular) → Ray.limitPath hWin u0 γ = F γ :=
      fun γ h => limitPath_eq (fun _ => rfl) h
    set R : Set Ray := {γ | ∀ i, γ i ∈ N22_1.PrefixRegular} ∩ F ⁻¹' {F default} with hRdef
    have hRm : MeasurableSet R := by
      have h1 : MeasurableSet {γ : Ray | ∀ i, γ i ∈ N22_1.PrefixRegular} := by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun i => measurable_pi_apply i N22_1.measurableSet_prefixRegular
      exact h1.inter (hFm (measurableSet_singleton _))
    have hdef : (default : Ray) ∈ R := by
      refine ⟨fun i => ?_, rfl⟩
      show (default : PlaneRay) ∈ N22_1.PrefixRegular
      refine N22_1.prefixRegular_of_cont ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩ ?_
      exact tendsto_const_nhds
    have hT := ae_ray_default (e := e) (j := j) s hA'm hAA' R hRm hdef
    refine (aemeasurable_const (b := (F default).map (atInfinity l0.project))).congr ?_
    filter_upwards [ae_restrict_mem hSm.compl, ae_restrict_of_ae hiff, ae_restrict_of_ae hT] with q hq1 hq2 hq3
    have hnA : ¬∃ l, lensProp e q.1 j l := fun hh => hq1 (hq2.2 hh)
    have hl : lensOf e q.1 j = l0 := by
      unfold lensOf
      rw [hl0]
      congr 1
      funext l
      exact propext ⟨fun h => hnA ⟨l, h⟩, False.elim⟩
    have hu : chartSeed e q.1 j = u0 := by
      unfold chartSeed
      rw [hl]
    have hr : rayOf q.2 j ∈ R := hq3.resolve_left hq1
    show _ = (Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j)).map (atInfinity (lensOf e q.1 j).project)
    rw [hl, hu, hFin _ hr.1, show F (rayOf q.2 j) = F default from hr.2]


end IGBlueprint.E3
end

section
/-! `LandingMeas` of `BaseRoot` from the parts of `AuxRoot` and one more, `RayLands`: where the lens exists, a ray that
lands at a real point has its limit path ending there.

Landing is tested on rational times: between two exit times the point is one continuous path, on an interval which is open
on the left, so rational times approximate every time. Hence landing is a Borel condition on the ray, the seed and the
landing point, and the landing point is the end of the limit path, which is measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel
-- unifying through the definition of the distance is very slow
attribute [local irreducible] sdist

def RayLands : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  ∀ᵐ q ∂(P ⊗ₘ κ), (∃ l, lensProp e q.1 j l) → ∀ y : ℝ,
    Ray.lands hWin (chartSeed e q.1 j) (rayOf q.2 j) (realPt y) →
      (Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j)).finish = pt y

/-! ### Landing on rational times -/

def tau (V : ℕ → Window) (γ : Ray) (n : ℕ) : ℝ := (N20_0.planeContinuous (γ n)).exitTime (V n)

def pos (γ : Ray) (n : ℕ) (t : ℝ) : ℂ := (N20_0.planeContinuous (γ n)).η t

def LandsQ (V : ℕ → Window) (γ : Ray) (u : ℂ) (w : Sph) : Prop :=
  ∀ k : ℕ, ∃ i : ℕ, ∀ (r : ℚ) (m : ℕ), (r : ℝ) ≤ tau V γ m → (∀ m' < m, tau V γ m' < (r : ℝ)) →
    tau V γ i < (r : ℝ) → sdist (pt (pos γ m r + u)) w ≤ 1 / ((k : ℝ) + 1)

theorem measurable_tau (V : ℕ → Window) (n : ℕ) : Measurable fun γ : Ray => tau V γ n :=
  (N22_1.measurable_exitTime_version (V n)).comp (measurable_pi_apply n)

theorem measurable_pos (n : ℕ) (t : ℝ) : Measurable fun γ : Ray => pos γ n t :=
  (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp (measurable_pi_apply n))
    (fun _ => N20_0.planeContinuous_cont _) (measurable_const (a := t))).2.2

theorem measurable_sdist78 : Measurable fun p : Sph × Sph => sdist p.1 p.2 := by
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  exact N17_2Moves.continuous_sdist.measurable

attribute [-instance] curveTopology in
theorem measurable_finish78 : Measurable Curve.finish := N17_2Ends.continuous_finish.measurable

theorem measurableSet_landsQ (V : ℕ → Window) :
    MeasurableSet {z : Ray × ℂ × Sph | LandsQ V z.1 z.2.1 z.2.2} := by
  have hτ : ∀ n, Measurable fun z : Ray × ℂ × Sph => tau V z.1 n := fun n =>
    (measurable_tau V n).comp measurable_fst
  unfold LandsQ
  simp only [setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun i => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun m => ?_
  have h1 : MeasurableSet {z : Ray × ℂ × Sph | (r : ℝ) ≤ tau V z.1 m} :=
    measurableSet_le measurable_const (hτ m)
  have h2 : MeasurableSet {z : Ray × ℂ × Sph | ∀ m' < m, tau V z.1 m' < (r : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun m' => MeasurableSet.iInter fun _ => measurableSet_lt (hτ m') measurable_const
  have h3 : MeasurableSet {z : Ray × ℂ × Sph | tau V z.1 i < (r : ℝ)} :=
    measurableSet_lt (hτ i) measurable_const
  have h4 : MeasurableSet {z : Ray × ℂ × Sph |
      sdist (pt (pos z.1 m r + z.2.1)) z.2.2 ≤ 1 / ((k : ℝ) + 1)} := by
    refine measurableSet_le (measurable_sdist78.comp (Measurable.prodMk ?_
      (measurable_snd.comp measurable_snd))) measurable_const
    exact OnePoint.continuous_coe.measurable.comp
      (((measurable_pos m r).comp measurable_fst).add (measurable_fst.comp measurable_snd))
  have e : {z : Ray × ℂ × Sph | (r : ℝ) ≤ tau V z.1 m → (∀ m' < m, tau V z.1 m' < (r : ℝ)) →
      tau V z.1 i < (r : ℝ) → sdist (pt (pos z.1 m r + z.2.1)) z.2.2 ≤ 1 / ((k : ℝ) + 1)} =
      {z : Ray × ℂ × Sph | (r : ℝ) ≤ tau V z.1 m}ᶜ ∪
      ({z : Ray × ℂ × Sph | ∀ m' < m, tau V z.1 m' < (r : ℝ)}ᶜ ∪
      ({z : Ray × ℂ × Sph | tau V z.1 i < (r : ℝ)}ᶜ ∪
      {z : Ray × ℂ × Sph | sdist (pt (pos z.1 m r + z.2.1)) z.2.2 ≤ 1 / ((k : ℝ) + 1)})) := by
    ext z
    simp only [mem_union, mem_compl_iff, mem_setOf_eq, imp_iff_not_or]
  rw [e]
  exact h1.compl.union (h2.compl.union (h3.compl.union h4))

theorem lands_iff {u : ℂ} {γ : Ray} {V : ℕ → Window} (hV : ∀ i, exhauster (around hWin u) i = V i)
    (hγ : ∀ i, γ i ∈ N20_0.planeCont) (w : Sph) : Ray.lands hWin u γ w ↔ LandsQ V γ u w := by
  have hc : ∀ n, N20_0.planeContinuous (γ n) = γ n := fun n => if_pos (hγ n)
  have hend : ∀ n, Ray.endTime (around hWin u) γ n = tau V γ n := by
    intro n
    unfold Ray.endTime tau
    rw [hc n, hV n]
  have hat : ∀ (t : ℝ) (m : ℕ), sInf {n | t ≤ Ray.endTime (around hWin u) γ n} = m →
      Ray.atPoint hWin u γ t = pos γ m t + u := by
    intro t m hm
    unfold Ray.atPoint Ray.atClock pos
    rw [hm, hc m]
    show (γ m).η (min t t) + u = _
    rw [min_self]
  have first : ∀ (t : ℝ) (m : ℕ), t ≤ tau V γ m → (∀ m' < m, tau V γ m' < t) →
      sInf {n | t ≤ Ray.endTime (around hWin u) γ n} = m := by
    intro t m hm hlt
    have hmem : m ∈ {n | t ≤ Ray.endTime (around hWin u) γ n} := by
      show t ≤ Ray.endTime (around hWin u) γ m
      rw [hend m]
      exact hm
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m, hmem⟩ fun n hn => ?_)
    by_contra h
    have hn' : t ≤ tau V γ n := by
      rw [← hend n]
      exact hn
    exact absurd (hlt n (not_le.1 h)) (not_lt.2 hn')
  have live : ∀ (t : ℝ) (m : ℕ), t ≤ tau V γ m → Ray.live (around hWin u) γ t :=
    fun t m hm => ⟨m, by rw [hend m]; exact hm⟩
  constructor
  · intro h k
    obtain ⟨i, hi⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨i, fun r m hm hlt hir => ?_⟩
    have h1 := hi r (live _ m hm) (by rw [hend i]; exact hir)
    rw [hat _ m (first _ m hm hlt)] at h1
    exact h1.le
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := h k
    refine ⟨i, fun t ht hit => ?_⟩
    have hne : {n | t ≤ Ray.endTime (around hWin u) γ n}.Nonempty := ht
    set m := sInf {n | t ≤ Ray.endTime (around hWin u) γ n} with hm
    have htm : t ≤ tau V γ m := by
      rw [← hend m]
      exact Nat.sInf_mem hne
    have hbefore : ∀ m' < m, tau V γ m' < t := by
      intro m' hm'
      have := Nat.notMem_of_lt_sInf hm'
      rw [← hend m']
      exact not_le.1 this
    have hit' : tau V γ i < t := by
      rw [← hend i]
      exact hit
    have hev : ∀ᶠ s in 𝓝[<] t, (∀ m' < m, tau V γ m' < s) ∧ tau V γ i < s := by
      have h1 : ∀ᶠ s in 𝓝 t, ∀ m' ∈ Finset.range m, tau V γ m' < s :=
        (Finset.eventually_all _).2 fun m' hm' => lt_mem_nhds (hbefore m' (Finset.mem_range.1 hm'))
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (lt_mem_nhds hit')] with s hs1 hs2
      exact ⟨fun m' hm' => hs1 m' (Finset.mem_range.2 hm'), hs2⟩
    have hcont : Continuous fun s : ℝ => sdist (pt (pos γ m s + u)) w := by
      have h1 : Continuous (pos γ m) := (N20_0.planeContinuous_cont (γ m)).1.2
      exact N17_2Moves.continuous_sdist.comp
        ((OnePoint.continuous_coe.comp (h1.add continuous_const)).prodMk continuous_const)
    have hle : sdist (pt (pos γ m t + u)) w ≤ 1 / ((k : ℝ) + 1) := by
      by_contra hcon
      have hU : ∀ᶠ s in 𝓝[<] t, 1 / ((k : ℝ) + 1) < sdist (pt (pos γ m s + u)) w :=
        nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds (not_le.1 hcon)))
      obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hev.and hU)
      obtain ⟨r, har, hrt⟩ := exists_rat_btwn (show a < t from ha)
      obtain ⟨⟨h1, h2⟩, h3⟩ := hsub ⟨har, hrt⟩
      exact absurd (hi r m (hrt.le.trans htm) h1 h2) (not_le.2 h3)
    rw [hat t m hm.symm]
    exact lt_of_le_of_lt hle hk

/-! ### The root -/

theorem pt_real_mem (y : ℝ) : pt (y : ℂ) ∈ closure half := by
  have h : (y : ℂ) ∈ closure H := by
    have e : H = {z : ℂ | 0 < z.im} := rfl
    rw [e, Complex.closure_setOf_lt_im]
    exact le_of_eq (Complex.ofReal_im y).symm
  exact map_mem_closure OnePoint.continuous_coe h fun z hz => mem_image_of_mem pt hz

-- the definitions under the curves are large; keep the elaborator from unfolding them
attribute [local irreducible] stage CurveMeas.limitCurve Ray.limitPath lensOf chartSeed

theorem landingMeas_of (hL : LensMeas) (hS : SeedMeas) (hC : ChartEval) (hR : RayGood) (hY : RayLands) :
    LandingMeas := by
  intro p P e κ s j
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have _ : TopologicalSpace.MetrizableSpace Sph := by
    let _ := CurveBorel.sphMetric
    infer_instance
  have haux := auxMeas_of hL hS hC hR p P e κ s j
  set μ := P ⊗ₘ κ with hμ
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hAn : NullMeasurableSet A P := hL p P s.good s.resampling e j
  set A' := toMeasurable P A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : A' =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) μ P :=
    ⟨measurable_fst, by
      show (μ.fst).AbsolutelyContinuous P
      rw [hμ, Measure.fst_compProd]⟩
  have hiff : ∀ᵐ q ∂μ, (q.1 ∈ A' ↔ q.1 ∈ A) := hfst.ae (hAA'.mem_iff)
  set S := (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) ⁻¹' A' with hSdef
  have hSm : MeasurableSet S := measurable_fst hA'm
  have hsign : MeasurableSet {t : ℝ | if e.side j ≠ j then 0 < t else t < 0} := by
    split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  -- where the lens exists
  have on : ∃ M : Set (DirectedPair × (Ray × Ray)), NullMeasurableSet M (μ.restrict S) ∧
      ∀ᵐ q ∂μ.restrict S, (Landed e q.1 q.2 j ↔ q ∈ M) := by
    have hmap : (μ.restrict S).map Prod.fst = P.restrict A := by
      rw [hSdef, ← Measure.restrict_map measurable_fst hA'm]
      show (μ.fst).restrict A' = _
      rw [hμ, Measure.fst_compProd]
      exact Measure.restrict_congr_set hAA'
    have hq : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair)
        (μ.restrict S) (P.restrict A) := ⟨measurable_fst, by rw [hmap]⟩
    have hmem : ∀ᵐ q ∂μ.restrict S, q.1 ∈ A := by
      filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hiff] with q hq1 hq2
      exact hq2.1 hq1
    have hu : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => chartSeed e q.1 j) (μ.restrict S) :=
      (hS p P s.good s.resampling e j).comp_quasiMeasurePreserving hq
    set V := fun i => exhauster (around hWin Complex.I) i with hVdef
    have hcm := aem_limit V hu (measurable_rayOf j)
    set c := fun q : DirectedPair × (Ray × Ray) => CurveMeas.limitCurve
      (stage V (chartSeed e q.1 j) (rayOf q.2 j)) with hcdef
    set Y := fun q : DirectedPair × (Ray × Ray) => (value (c q).finish).re with hYdef
    have hYm : AEMeasurable Y (μ.restrict S) :=
      Complex.measurable_re.comp_aemeasurable (N1_1.measurable_value.comp_aemeasurable
        (measurable_finish78.comp_aemeasurable hcm))
    obtain ⟨G, hGm, hG⟩ := exists_joint e j P hAn (hC p P s.good s.resampling e j)
    have hptY : AEMeasurable (fun q => pt ((Y q : ℝ) : ℂ)) (μ.restrict S) :=
      (OnePoint.continuous_coe.measurable.comp Complex.measurable_ofReal).comp_aemeasurable hYm
    set g := fun q : DirectedPair × (Ray × Ray) => G (pt ((Y q : ℝ) : ℂ), q.1) with hgdef
    have hg : AEMeasurable g (μ.restrict S) := hGm.comp_aemeasurable (hptY.prodMk measurable_fst.aemeasurable)
    set f := fun q : DirectedPair × (Ray × Ray) => (aux e q.1 q.2 j).finish with hfdef
    have hf : AEMeasurable f (μ.restrict S) :=
      measurable_finish78.comp_aemeasurable (haux.mono_measure Measure.restrict_le_self)
    set Φ : DirectedPair × (Ray × Ray) → (Ray × ℂ × Sph) × ℝ × Sph × Sph :=
      fun q => ((rayOf q.2 j, chartSeed e q.1 j, pt ((Y q : ℝ) : ℂ)), Y q, f q, g q) with hΦdef
    have hΦ : AEMeasurable Φ (μ.restrict S) :=
      ((measurable_rayOf j).aemeasurable.prodMk (hu.prodMk hptY)).prodMk (hYm.prodMk (hf.prodMk hg))
    set T : Set ((Ray × ℂ × Sph) × ℝ × Sph × Sph) :=
      {z | (if e.side j ≠ j then 0 < z.2.1 else z.2.1 < 0) ∧ LandsQ V z.1.1 z.1.2.1 z.1.2.2 ∧
        z.2.2.1 = pt (Complex.exp (unpack z.2.2.2))} with hTdef
    have hT : MeasurableSet T := by
      have h1 : MeasurableSet {z : (Ray × ℂ × Sph) × ℝ × Sph × Sph |
          if e.side j ≠ j then 0 < z.2.1 else z.2.1 < 0} :=
        (measurable_fst.comp measurable_snd) hsign
      have h2 : MeasurableSet {z : (Ray × ℂ × Sph) × ℝ × Sph × Sph | LandsQ V z.1.1 z.1.2.1 z.1.2.2} :=
        measurable_fst (measurableSet_landsQ V)
      have h3 : MeasurableSet {z : (Ray × ℂ × Sph) × ℝ × Sph × Sph |
          z.2.2.1 = pt (Complex.exp (unpack z.2.2.2))} :=
        measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd))
          (OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp
            (unpack_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      exact h1.inter (h2.inter h3)
    refine ⟨Φ ⁻¹' T, hΦ.nullMeasurable hT, ?_⟩
    filter_upwards [hmem, ae_restrict_of_ae (hR p P e κ s j), ae_restrict_of_ae (hY p P e κ s j), hq.ae hG]
      with q hq1 hq2 hq3 hq4
    obtain ⟨h1, -⟩ := hq2 hq1
    have hreg : ∀ i, rayOf q.2 j i ∈ N22_1.PrefixRegular := fun i =>
      N22_1.prefixRegular_of_cont (h1 i).1 (h1 i).2
    have hV : ∀ i, exhauster (around hWin (chartSeed e q.1 j)) i = V i := by
      intro i
      rw [around_height (seed_height hq1)]
    have hlim : Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j) = c q := limitPath_eq hV hreg
    have hland : ∀ w, Ray.lands hWin (chartSeed e q.1 j) (rayOf q.2 j) w ↔
        LandsQ V (rayOf q.2 j) (chartSeed e q.1 j) w := lands_iff hV (fun i => (h1 i).1)
    have hproj : ∀ t : ℝ, pt ((lensOf e q.1 j).project (t : ℂ)) =
        pt (Complex.exp (unpack (G (pt (t : ℂ), q.1)))) := by
      intro t
      rw [hq4 _ (pt_real_mem t)]
      rfl
    show Landed e q.1 q.2 j ↔ (if e.side j ≠ j then 0 < Y q else Y q < 0) ∧
      LandsQ V (rayOf q.2 j) (chartSeed e q.1 j) (pt ((Y q : ℝ) : ℂ)) ∧
      f q = pt (Complex.exp (unpack (g q)))
    constructor
    · rintro ⟨y, ⟨hs, hl⟩, hfin⟩
      have h2 := hq3 hq1 y hl
      rw [hlim] at h2
      have hy : Y q = y := by
        show (value (c q).finish).re = y
        rw [h2]
        exact Complex.ofReal_re y
      rw [hgdef]
      dsimp only
      rw [hy]
      exact ⟨hs, (hland _).1 hl, hfin.trans (hproj y)⟩
    · rintro ⟨hs, hl, hfin⟩
      exact ⟨Y q, ⟨hs, (hland _).2 hl⟩, hfin.trans (hproj (Y q)).symm⟩
  -- where there is no lens: everything is constant
  have off : ∃ b : Prop, ∀ᵐ q ∂μ.restrict Sᶜ, (Landed e q.1 q.2 j ↔ b) := by
    set l0 : Lens := Classical.epsilon fun _ : Lens => False with hl0
    set u0 : ℂ := Classical.epsilon fun u => u ∈ H ∧ l0.liftMap u = e.logSeed j with hu0
    set V := fun i => exhauster (around hWin u0) i with hVdef
    set F : Ray → Curve := fun γ => CurveMeas.limitCurve (stage V u0 γ) with hF
    have hFm : Measurable F := measurable_limit_const V u0
    set R : Set Ray := {γ | ∀ i, γ i ∈ N22_1.PrefixRegular} ∩ F ⁻¹' {F default} ∩
      ((⋂ n, (fun γ => tau V γ n) ⁻¹' {tau V default n}) ∩
        ⋂ (n : ℕ) (r : ℚ), (fun γ => pos γ n r) ⁻¹' {pos default n r}) with hRdef
    have hRm : MeasurableSet R := by
      have h1 : MeasurableSet {γ : Ray | ∀ i, γ i ∈ N22_1.PrefixRegular} := by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun i => measurable_pi_apply i N22_1.measurableSet_prefixRegular
      refine (h1.inter (hFm (measurableSet_singleton _))).inter (MeasurableSet.inter ?_ ?_)
      · exact MeasurableSet.iInter fun n => measurable_tau V n (measurableSet_singleton _)
      · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun r =>
          measurable_pos n r (measurableSet_singleton _)
    have hdef : (default : Ray) ∈ R := by
      refine ⟨⟨fun i => ?_, rfl⟩, mem_iInter.2 fun _ => rfl,
        mem_iInter.2 fun _ => mem_iInter.2 fun _ => rfl⟩
      show (default : PlaneRay) ∈ N22_1.PrefixRegular
      refine N22_1.prefixRegular_of_cont ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩ ?_
      exact tendsto_const_nhds
    have hT := ae_ray_default (e := e) (j := j) s hA'm hAA' R hRm hdef
    refine ⟨∃ y : ℝ, ((if e.side j ≠ j then 0 < y else y < 0) ∧ LandsQ V default u0 (realPt y)) ∧
      ((F default).map (atInfinity l0.project)).finish = pt (l0.project (y : ℂ)), ?_⟩
    filter_upwards [ae_restrict_mem hSm.compl, ae_restrict_of_ae hiff, ae_restrict_of_ae hT] with q hq1 hq2 hq3
    have hnA : ¬∃ l, lensProp e q.1 j l := fun hh => hq1 (hq2.2 hh)
    have hl : lensOf e q.1 j = l0 := by
      unfold lensOf
      rw [hl0]
      congr 1
      funext l
      exact propext ⟨fun h => hnA ⟨l, h⟩, False.elim⟩
    have hu : chartSeed e q.1 j = u0 := by
      unfold chartSeed
      rw [hl]
    have hr : rayOf q.2 j ∈ R := hq3.resolve_left hq1
    obtain ⟨⟨hreg, hFeq⟩, hτ, hpos⟩ := hr
    have hτ' : ∀ n, tau V (rayOf q.2 j) n = tau V default n := fun n => mem_iInter.1 hτ n
    have hpos' : ∀ (n : ℕ) (r : ℚ), pos (rayOf q.2 j) n r = pos default n r :=
      fun n r => mem_iInter.1 (mem_iInter.1 hpos n) r
    have hlands : ∀ w, Ray.lands hWin u0 (rayOf q.2 j) w ↔ LandsQ V default u0 w := by
      intro w
      rw [lands_iff (V := V) (fun _ => rfl) (fun i => (hreg i).1)]
      unfold LandsQ
      simp only [hτ', hpos']
    have haux0 : (aux e q.1 q.2 j).finish = ((F default).map (atInfinity l0.project)).finish := by
      show ((Ray.limitPath hWin (chartSeed e q.1 j) (rayOf q.2 j)).map
        (atInfinity (lensOf e q.1 j).project)).finish = _
      rw [hl, hu, limitPath_eq (V := V) (fun _ => rfl) hreg]
      have : F (rayOf q.2 j) = F default := hFeq
      rw [← this]
    unfold Landed landsAt
    rw [hl, hu]
    simp only [hlands, haux0]
  obtain ⟨M, hM, hMae⟩ := on
  obtain ⟨b, hb⟩ := off
  have h1 : NullMeasurableSet (S ∩ M) μ := by
    obtain ⟨B, hBm, hB⟩ := hM
    refine ⟨S ∩ B, hSm.inter hBm, ?_⟩
    filter_upwards [(ae_restrict_iff' hSm).1 (show ∀ᵐ q ∂μ.restrict S, (q ∈ M) = (q ∈ B) from
      hB.mono fun _ h => h)] with q hq
    exact propext (and_congr_right fun hs => iff_of_eq (hq hs))
  have h2 : NullMeasurableSet (Sᶜ ∩ {_q | b}) μ :=
    (hSm.compl.inter (MeasurableSet.const b)).nullMeasurableSet
  refine (h1.union h2).congr ?_
  filter_upwards [(ae_restrict_iff' hSm).1 hMae, (ae_restrict_iff' hSm.compl).1 hb] with q hq1 hq2
  refine propext ?_
  show (q ∈ S ∧ q ∈ M ∨ q ∈ Sᶜ ∧ b) ↔ Landed e q.1 q.2 j
  by_cases hs : q ∈ S
  · rw [hq1 hs]
    exact ⟨fun h => h.elim And.right fun h' => absurd hs h'.1, fun h => Or.inl ⟨hs, h⟩⟩
  · rw [hq2 hs]
    exact ⟨fun h => h.elim (fun h' => absurd h'.1 hs) And.right, fun h => Or.inr ⟨hs, h⟩⟩


end IGBlueprint.E3
end
