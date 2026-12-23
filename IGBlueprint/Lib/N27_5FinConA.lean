import IGBlueprint.Lib.N27_5FinCon
import IGBlueprint.Lib.N27_5FinWin

/-!
# Node 27.5, the conic side: measurability

`measurableSet_hitsK`: representations given the field are measurable in the field and the curve. `exists_arcM`: the
arc of a plane ray is a measurable function of the ray. `exists_stayM`: the rays which stay after the time `s` in a
disc and off their past form a measurable set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N43_1Fin (RepF Pair)
open IGBlueprint.Lib.N22_1Fin (Good hits measurableSet_good measurableSet_good_hits measurable_rayη)

/-- **Representations given the field are measurable.** -/
theorem measurableSet_hitsK (hR : RepMeas) {p : Seed} (hp : p.good) {N : Set ℂ} {ι : Type} [Countable ι]
    {w : ι → Window × Window} (hw : ∀ l, Pair N (w l)) (q : ℕ → ℂ) (c : ℝ) {U : Window} {O' D : Set ℂ}
    (hO : IsOpen O') (hD : D ⊆ points U) :
    MeasurableSet {y : Fld U × Curve | HitsK p c q w y.1 O' D y.2} := by
  have e : {y : Fld U × Curve | HitsK p c q w y.1 O' D y.2} = ⋃ j, ⋃ l,
      {y : Fld U × Curve | q j ∈ points (w l).1 ∧ closure (points (w l).2) ⊆ D ∧
        ¬ ∀ᵐ e ∂cl p (q j) c (w l).1 (w l).2 (restrictField (w l).2 y.1), ¬ RepF (pt '' O') y.2 e} := by
    ext y; simp only [mem_iUnion]; rfl
  rw [e]
  refine .iUnion fun j => .iUnion fun l => ?_
  by_cases h1 : q j ∈ points (w l).1
  swap
  · convert MeasurableSet.empty using 1
    ext y; simp [h1]
  by_cases h2 : closure (points (w l).2) ⊆ D
  swap
  · convert MeasurableSet.empty using 1
    ext y; simp [h2]
  have hle : (w l).2 ≤ U := subset_closure.trans (h2.trans hD)
  have hm : Measurable fun y : Fld U × Curve => restrictField (w l).2 y.1 :=
    (N25_2.measurable_restrictField hle).comp measurable_fst
  have := cl_markov hp (hw l) h1 c
  set κ := (cl p (q j) c (w l).1 (w l).2).comap (fun y : Fld U × Curve => restrictField (w l).2 y.1) hm
  have ht : MeasurableSet {z : (Fld U × Curve) × Curve | RepF (pt '' O') z.1.2 z.2} :=
    (hR O' hO).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h3 := Kernel.measurable_kernel_prodMk_left (κ := κ) ht
  convert h3 (measurableSet_singleton (0 : ℝ≥0∞)).compl using 1
  ext y
  simp only [mem_ofPred_eq, h1, h2, true_and, mem_preimage, mem_compl_iff, mem_singleton_iff, ae_iff, not_not]
  rfl

attribute [-instance] curveTopology in
theorem measurable_ofRaw' : Measurable Curve.ofRaw := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  borelize RawCurve
  exact CurveBorel.continuous_ofRaw.measurable

/-- **The arc of a ray is measurable.** -/
theorem exists_arcM (z : ℂ) {r v : ℝ} (hrv : r ≤ v) :
    ∃ f : PlaneRay → Curve, Measurable f ∧ ∀ e ∈ Good, f e = arc (fun t => e.η t + z) r v := by
  classical
  have hg : ∀ e : Good, Continuous fun u : unitInterval => pt (e.1.η (r + (v - r) * u) + z) := fun e =>
    OnePoint.continuous_coe.comp ((e.2.2.1.comp (by fun_prop)).add_const z)
  let F : Good → Curve := fun e => Curve.ofRaw ⟨_, hg e⟩
  have hF : Measurable F := by
    borelize Sph
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    refine measurable_ofRaw'.comp (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
    show Measurable fun e : Good => pt (e.1.η (r + (v - r) * u) + z)
    exact PathMeasurable.measurable_pt.comp (((measurable_rayη _).comp measurable_subtype_coe).add_const z)
  refine ⟨fun e => if h : e ∈ Good then F ⟨e, h⟩ else default, ?_, fun e he => ?_⟩
  · exact Measurable.dite hF measurable_const measurableSet_good
  · beta_reduce
    rw [dite_eq_left he, arc_eq hrv ((he.2.1.add_const z).continuousOn)]
    rfl

/-- **Staying in a disc and off the past is measurable.** -/
theorem exists_stayM (c : ℂ) (ρ : ℝ) (s v : ℝ) : ∃ M : Set PlaneRay, MeasurableSet M ∧
    ∀ e ∈ Good, Tendsto e.η atBot (𝓝 0) →
      (e ∈ M ↔ ∀ y ∈ Ioc s v, e.η y ∈ ball c ρ ∧ e.η y ∉ e.trace s) := by
  let F₀ := {F : Finset ((ℚ × ℚ) × ℚ) // closure (discs F) ⊆ ball c ρ ∧ (0 : ℂ) ∉ closure (discs F)}
  let A : ℕ → F₀ → Set PlaneRay := fun n F =>
    (Good ∩ hits (discs F.1)ᶜ (s + 1 / (n + 1)) v)ᶜ ∩ ⋂ N : ℕ, (Good ∩ hits (closure (discs F.1)) (-N) s)ᶜ
  refine ⟨⋂ n, ⋃ F, A n F, .iInter fun n => .iUnion fun F => ?_, fun e he h0 => ?_⟩
  · exact (measurableSet_good_hits (isOpen_discs _).isClosed_compl _ _).compl.inter
      (.iInter fun N => (measurableSet_good_hits isClosed_closure _ _).compl)
  have hK : IsClosed (e.trace s) := (N25_1Fin.isCompact_trace' he.2.1 h0 s).isClosed
  simp only [mem_iInter, mem_iUnion]
  constructor
  · intro h y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy.1)
    obtain ⟨F, h1, h2⟩ := h n
    have h3 : e.η y ∈ discs F.1 := by
      by_contra h4
      exact h1 ⟨he, y, ⟨by linarith, hy.2⟩, h4⟩
    refine ⟨F.2.1 (subset_closure h3), fun h4 => ?_⟩
    rcases h4 with h4 | ⟨t, ht, h4⟩
    · have h5 := subset_closure h3
      rw [h4] at h5
      exact F.2.2 h5
    · obtain ⟨N, hN⟩ := exists_nat_ge (-t)
      exact mem_iInter.1 h2 N ⟨he, t, ⟨by linarith, ht⟩, by rw [h4]; exact subset_closure h3⟩
  · intro h n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    rcases lt_or_ge v (s + 1 / (n + 1)) with h1 | h1
    · refine ⟨⟨∅, by simp [discs]⟩, fun h2 => ?_, mem_iInter.2 fun N h2 => ?_⟩
      · obtain ⟨-, t, ht, -⟩ := h2; linarith [ht.1, ht.2]
      · obtain ⟨-, t, -, ht⟩ := h2; simp [discs] at ht
    · have hK' : IsCompact (e.η '' Icc (s + 1 / (n + 1)) v) := isCompact_Icc.image he.2.1
      have hc : IsConnected (e.η '' Icc (s + 1 / (n + 1)) v) :=
        (isConnected_Icc h1).image _ he.2.1.continuousOn
      obtain ⟨F, f1, -, f2⟩ := exists_discs_one hK' hc (isOpen_ball.inter hK.isOpen_compl)
        (U := ball c ρ ∩ (e.trace s)ᶜ) (by
          rintro _ ⟨y, hy, rfl⟩; exact h y ⟨by linarith [hy.1], hy.2⟩)
      refine ⟨⟨F, fun y hy => (f2 hy).1, fun h2 => (f2 h2).2 (mem_insert _ _)⟩, fun h2 => ?_,
        mem_iInter.2 fun N h2 => ?_⟩
      · obtain ⟨-, t, ht, h3⟩ := h2; exact h3 (f1 ⟨t, ht, rfl⟩)
      · obtain ⟨-, t, ht, h3⟩ := h2; exact (f2 h3).2 (mem_insert_of_mem _ ⟨t, ht.2, rfl⟩)

end IGBlueprint.Lib.N27_5Fin
