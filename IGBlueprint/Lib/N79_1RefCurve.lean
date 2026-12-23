import IGBlueprint.Lib.N79_1Lift
import IGBlueprint.Lib.N79_1Inverse
import IGBlueprint.Lib.N79_1RefTail
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N20_1T

/-! # Node 79.1: the reference line

The line of the radial reference of a cut: the radial tip, lifted and read back in the strip of the cut by the
inverse of the exterior chart, up to its first visit of the level `x`. It is a simple curve from the driver's point,
it depends measurably on the radial path, and joined after the stub it is a piece of the reference ray. The chart,
the ray `a` of the stub and the glued rays `b r` enter as hypotheses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RefCurve

open IGBlueprint
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

local notation "I₁" => unitInterval

/-- The first visit of the level by a measurable family of paths is measurable. -/
theorem aemeasurable_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Set ℂ} {Φ : ℂ → ℂ} {x : ℝ}
    (hN : IsClosed N) (hΦ : ContinuousOn Φ N) {L : Ω → ℝ≥0 → ℂ} (hL : ∀ t, AEMeasurable (fun ω => L ω t) P)
    {τ : Ω → ℝ≥0}
    (h : ∀ᵐ ω ∂P, Continuous (L ω) ∧ (∀ t ≤ τ ω, L ω t ∈ N) ∧ (Φ (L ω (τ ω))).re = x ∧
      ∀ t < τ ω, (Φ (L ω t)).re < x) : AEMeasurable τ P := by
  classical
  set Φ' : ℂ → ℂ := N.piecewise Φ 0 with hΦ'
  have hΦm : Measurable Φ' := hΦ.measurable_piecewise continuousOn_const hN.measurableSet
  set M : ℚ≥0 → Ω → ℂ := fun q => (hL (q : ℝ≥0)).mk _ with hM
  have hMm : ∀ q, Measurable (M q) := fun q => (hL _).measurable_mk
  set A : ℚ≥0 → Set Ω := fun q => ⋃ c ∈ {c : ℚ | (c : ℝ) < x}, ⋂ s ∈ {s : ℚ≥0 | s ≤ q},
    {ω | M s ω ∈ N ∧ (Φ' (M s ω)).re ≤ c} with hA
  have hAm : ∀ q, MeasurableSet (A q) := by
    intro q
    refine MeasurableSet.biUnion (to_countable _) fun c _ => MeasurableSet.biInter (to_countable _) fun s _ => ?_
    exact (hMm s hN.measurableSet).inter
      (measurableSet_le (Complex.measurable_re.comp (hΦm.comp (hMm s))) measurable_const)
  set g : Ω → ℝ≥0∞ := fun ω => ⨆ q : ℚ≥0, (A q).indicator (fun _ => ((q : ℝ≥0) : ℝ≥0∞)) ω with hg
  have hgm : Measurable g := Measurable.iSup fun q => measurable_const.indicator (hAm q)
  refine ⟨fun ω => (g ω).toNNReal, hgm.ennreal_toNNReal, ?_⟩
  have hMae : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, L ω q = M q ω := ae_all_iff.2 fun q => (hL _).ae_eq_mk
  filter_upwards [h, hMae] with ω hω hq
  obtain ⟨hc, hmem, hat, hlt⟩ := hω
  have key : ∀ q : ℚ≥0, ω ∈ A q ↔ (q : ℝ≥0) < τ ω := by
    intro q
    simp only [hA, mem_iUnion, mem_iInter, mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨c, hcx, hall⟩
      by_contra hge
      have hge' : τ ω ≤ (q : ℝ≥0) := not_lt.1 hge
      -- approximate `τ` by rationals below `q`
      have happ : ∀ n : ℕ, ∃ s : ℚ≥0, s ≤ q ∧ dist ((s : ℝ≥0)) (τ ω) < 1 / ((n : ℝ) + 1) := by
        intro n
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rcases hge'.eq_or_lt with he | he
        · exact ⟨q, le_rfl, by rw [← he, dist_self]; exact hn⟩
        have hlo : (τ ω : ℝ) < min (q : ℝ) (τ ω + 1 / ((n : ℝ) + 1)) :=
          lt_min (by exact_mod_cast he) (by linarith)
        obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hlo
        have hs0 : 0 ≤ s := by exact_mod_cast (show (0 : ℝ) ≤ (s : ℝ) from (τ ω).2.trans hs1.le)
        obtain ⟨s', hs'⟩ : ∃ s' : ℚ≥0, (s' : ℚ) = s := ⟨⟨s, hs0⟩, rfl⟩
        have e : ((s' : ℝ≥0) : ℝ) = (s : ℝ) := by
          rw [← hs']; exact_mod_cast rfl
        refine ⟨s', ?_, ?_⟩
        · have : (s : ℝ) ≤ (q : ℝ) := (hs2.trans_le (min_le_left _ _)).le
          rw [← NNRat.coe_le_coe, hs']
          exact_mod_cast this
        · rw [NNReal.dist_eq, e, abs_of_nonneg (by linarith)]
          linarith [hs2.trans_le (min_le_right _ _)]
      choose s hsq hsd using happ
      have hst : Tendsto (fun n => (s n : ℝ≥0)) atTop (𝓝 (τ ω)) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hsd n).le) ?_)
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have hLt : Tendsto (fun n => L ω (s n)) atTop (𝓝 (L ω (τ ω))) := (hc.tendsto _).comp hst
      have hLN : ∀ n, L ω (s n) ∈ N := fun n => by
        rw [hq]
        exact (hall (s n) (hsq n)).1
      have hτN : L ω (τ ω) ∈ N := hN.mem_of_tendsto hLt (Eventually.of_forall hLN)
      have hre : Tendsto (fun n => (Φ (L ω (s n))).re) atTop (𝓝 (Φ (L ω (τ ω))).re) :=
        (Complex.continuous_re.tendsto _).comp
          ((hΦ _ hτN).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hLt, Eventually.of_forall hLN⟩))
      have : (Φ (L ω (τ ω))).re ≤ c := by
        refine le_of_tendsto hre (Eventually.of_forall fun n => ?_)
        have h2 := (hall (s n) (hsq n)).2
        rwa [← hq, hΦ', piecewise_eq_of_mem _ _ _ (hLN n)] at h2
      linarith
    · intro hlt'
      have hcont : ContinuousOn (fun t => (Φ (L ω t)).re) (Icc 0 (q : ℝ≥0)) :=
        Complex.continuous_re.comp_continuousOn
          (hΦ.comp hc.continuousOn fun t ht => hmem t (ht.2.trans hlt'.le))
      obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le) hcont
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (hlt t0 (ht0.2.trans_lt hlt'))
      refine ⟨c, hc2, fun s hs => ?_⟩
      have hsq : (s : ℝ≥0) ≤ q := by exact_mod_cast hs
      have hsN := hmem s (hsq.trans hlt'.le)
      rw [← hq, hΦ', piecewise_eq_of_mem _ _ _ hsN]
      exact ⟨hsN, (hmax ⟨zero_le, hsq⟩).trans hc1.le⟩
  have e : g ω = (τ ω : ℝ≥0∞) := by
    refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hcτ => ?_)
    · by_cases hqA : ω ∈ A q
      · rw [indicator_of_mem hqA]
        exact ENNReal.coe_le_coe.2 ((key q).1 hqA).le
      · rw [indicator_of_notMem hqA]
        exact zero_le
    · obtain ⟨c', rfl⟩ : ∃ c' : ℝ≥0, (c' : ℝ≥0∞) = c := ⟨c.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt hcτ)⟩
      have hc' : c' < τ ω := ENNReal.coe_lt_coe.1 hcτ
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (c' : ℝ) < (τ ω : ℝ) by exact_mod_cast hc')
      have hs0 : 0 ≤ s := by exact_mod_cast (show (0 : ℝ) ≤ (s : ℝ) from c'.2.trans hs1.le)
      obtain ⟨s', hs'⟩ : ∃ s' : ℚ≥0, (s' : ℚ) = s := ⟨⟨s, hs0⟩, rfl⟩
      have e : ((s' : ℝ≥0) : ℝ) = (s : ℝ) := by
        rw [← hs']; exact_mod_cast rfl
      have h1 : c' < (s' : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe, e]; exact hs1
      have h2 : (s' : ℝ≥0) < τ ω := by
        rw [← NNReal.coe_lt_coe, e]; exact hs2
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h1) (le_iSup_of_le s' ?_)
      rw [indicator_of_mem ((key _).2 h2)]
  simp [e]

/-- A measurable family of continuous paths, read at a measurable time, is measurable. -/
theorem aemeasurable_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Ω → ℝ≥0 → ℂ}
    (hL : ∀ t, AEMeasurable (fun ω => L ω t) P) (hc : ∀ᵐ ω ∂P, Continuous (L ω)) {τ : Ω → ℝ≥0}
    (hτ : AEMeasurable τ P) : AEMeasurable (fun ω => L ω (τ ω)) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => L ω ((⌊τ ω * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1))) (fun n => ?_) ?_
  · have hk : AEMeasurable (fun ω => ⌊τ ω * ((n : ℝ≥0) + 1)⌋₊) P :=
      Nat.measurable_floor.comp_aemeasurable (hτ.mul_const _)
    have hm : ∀ k : ℕ, AEMeasurable (fun ω => L ω ((k : ℝ≥0) / ((n : ℝ≥0) + 1))) P := fun k => hL _
    choose M hMm hMae using hm
    obtain ⟨k', hk'm, hk'ae⟩ := hk
    refine ⟨fun ω => M (k' ω) ω, ?_, ?_⟩
    · intro s hs
      have e : (fun ω => M (k' ω) ω) ⁻¹' s = ⋃ k, k' ⁻¹' {k} ∩ M k ⁻¹' s := by
        ext ω
        simp
      rw [e]
      exact MeasurableSet.iUnion fun k => (hk'm (measurableSet_singleton k)).inter (hMm k hs)
    · filter_upwards [ae_all_iff.2 hMae, hk'ae] with ω h1 h3
      rw [← h3, ← h1]
  · filter_upwards [hc] with ω hω
    refine (hω.tendsto _).comp ?_
    have h1 : Tendsto (fun n : ℕ => (⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (τ ω)) := by
      have h0 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (τ ω : ℝ)) (τ ω).2).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def] using h0
    rw [← NNReal.tendsto_coe]
    refine h1.congr fun n => ?_
    have e : ⌊τ ω * ((n : ℝ≥0) + 1)⌋₊ = ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ :=
      Nat.floor_congr fun m => by
        rw [← NNReal.coe_le_coe]
        push_cast
        rfl
    push_cast [e]
    rfl

/-- The curve of the path `F` mapped by `f` is the curve of `f ∘ F`, and its run is a reparametrization. -/
theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I₁) {f : Sph → Sph} {K : Set Sph} (hf : ContinuousOn f K)
    (hFK : MapsTo F I₁ K) :
    ∃ φ : ℝ → ℝ, MapsTo φ I₁ I₁ ∧ ContinuousOn φ I₁ ∧ MonotoneOn φ I₁ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ s ∈ I₁, ((Curve.ofFun F).map f).run (φ s) = f (F s) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := N11_1FinFin.clock_exists hF
  have hrun : ContinuousOn (Curve.ofFun F).run I₁ := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : Set.domRestrict I₁ (Curve.ofFun F).run = (Curve.ofFun F).rep := by
      funext u
      exact dif_pos u.2
    rw [e]
    exact (Curve.ofFun F).rep.continuous
  have hrunK : MapsTo (Curve.ofFun F).run I₁ K := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := h5 t ht
    rw [h6 s hs]
    exact hFK hs
  have hfr : ContinuousOn (f ∘ (Curve.ofFun F).run) I₁ := hf.comp hrun hrunK
  have e : (Curve.ofFun F).map f = Curve.ofFun (f ∘ F) := by
    change Curve.ofFun (f ∘ (Curve.ofFun F).run) = _
    rw [← N5_2.ofFun_comp hfr h3 h2 h1 h4 h4']
    exact N5_2.ofFun_congr fun s hs => congrArg f (h6 s hs)
  obtain ⟨ψ, g1, g2, g3, g4, g4', -, g6⟩ :=
    N11_1FinFin.clock_exists (hf.comp hF hFK : ContinuousOn (f ∘ F) I₁)
  exact ⟨ψ, g3, g2, g1, g4, g4', fun s hs => by rw [e]; exact g6 s hs⟩

/-- The coordinatewise measurability of a random path. -/
theorem aemeasurable_rawCurve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → RawCurve}
    (h : ∀ u, AEMeasurable (fun ω => f ω u) P) : AEMeasurable f P := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq unitInterval
  set E : RawCurve → ℕ → Sph := fun g n => g (D n) with hE
  have hEc : Continuous E := continuous_pi fun n => continuous_eval_const (D n)
  have hEi : Function.Injective E := fun g g' h => DFunLike.coe_injective
    (Continuous.ext_on hD g.continuous g'.continuous (by
      rintro _ ⟨n, rfl⟩
      exact congrFun h n))
  have h2 : AEMeasurable (E ∘ f) P := aemeasurable_pi_iff.2 fun n => h (D n)
  have : BorelSpace Sph := ⟨rfl⟩
  have := CurveBorel.sph_secondCountable
  letI := CurveBorel.sphMetric
  exact (hEc.measurableEmbedding hEi).aemeasurable_comp_iff.1 h2

/-- The path of a prefix of a generated ray is continuous. -/
theorem prefix_cont {a : PlaneRay} (ha : a.generated) (T : ℝ) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t))) I₁ := by
  set g : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t)) with hg
  have he : ∀ t : ℝ, 0 < t → pt (a.η (T + Real.log t)) = g t := fun t ht => (if_neg (not_le.2 ht)).symm
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · refine ContinuousWithinAt.mono (continuousWithinAt_Ioi_iff_Ici.1 ?_) Icc_subset_Ici_self
    have h1 : Tendsto (fun s => T + Real.log s) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun s => pt (a.η (T + Real.log s))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto _).comp ((ha T).1.comp h1)
    have e : g 0 = pt 0 := if_pos le_rfl
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
    rw [e]
    exact h2.congr' (eventually_nhdsWithin_of_forall he)
  · have hm : MapsTo (fun s => T + Real.log s) (I₁ ∩ Ioi 0) (Iic T) := fun s hs => by
      have := Real.log_nonpos hs.1.1 hs.1.2
      show T + Real.log s ≤ T
      linarith
    have h1 : ContinuousOn (fun s => pt (a.η (T + Real.log s))) (I₁ ∩ Ioi 0) :=
      OnePoint.continuous_coe.comp_continuousOn ((ha T).2.2.1.comp
        (continuousOn_const.add (Real.continuousOn_log.mono fun s hs => ne_of_gt hs.2)) hm)
    have h2 : ContinuousWithinAt g (I₁ ∩ Ioi 0) t :=
      (h1.congr fun s hs => (he s hs.2).symm) t ⟨ht, h0⟩
    exact (continuousWithinAt_inter (Ioi_mem_nhds h0)).1 h2

/-- The run of a curve is continuous. -/
theorem run_cont (c : Curve) : ContinuousOn c.run I₁ := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have e : Set.domRestrict I₁ c.run = c.rep := by
    funext u
    exact dif_pos u.2
  rw [e]
  exact c.rep.continuous

/-- The curve of `ref_curve_of`, chosen from the radial path alone: it continues every generated ray of the stub which
is driven by that path. -/
theorem ref_curve_path {P : Measure Radial} {a : PlaneRay} (ha : a.generated) {T m x y0 : ℝ} (hx : x ∈ Ioo 0 m)
    {S : Set ℂ} (hS : S = {w : ℂ | w.re ∈ Ioo 0 m}) {G : ℂ → ℂ} {α : ℝ → ℝ} {arg : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G S) (h1 : ∀ w ∈ S, ‖G w‖ < 1) (hper : ∀ w ∈ S, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ S, ∀ w' ∈ S, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (himg : ∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ S, G w = ζ)
    (hcpt : ∀ ε > 0, ∃ r < 1, ∀ w ∈ S, ε ≤ w.re → ‖G w‖ ≤ r)
    (hα : Continuous α) (hanti : StrictAnti α) (hαper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (harg : ContinuousOn arg S) (hargOf : ∀ w ∈ S, ArgOf (arg w) (G w))
    (hlim : ∀ y : ℝ, Tendsto arg (𝓝[S] ((y : ℂ) * I)) (𝓝 (α y)))
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[S] ((y : ℂ) * I)) (𝓝 1))
    {Lp : ℂ → Sph} (hLc : ContinuousOn Lp {w : ℂ | w.re ∈ Icc 0 m})
    (hLd : ∀ w ∈ S, Lp w ∈ a.domain T) (hLG : ∀ w ∈ S, G w = value (a.j T (Lp w)))
    (htip : ∀ᵐ r ∂P, AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧ Function.Injective (radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α y0) :
    ∃ Gc : Radial → Curve, Measurable Gc ∧ ∀ᵐ r ∂P, (Gc r).Simple ∧ (Gc r).start = pt (y0 * I) ∧
      (Gc r).finish ∈ pt '' S ∧ (Gc r).trace ⊆ pt '' S ∪ pt '' {z : ℂ | z.re = 0} ∧
      (Gc r).finish ∈ pt '' {z : ℂ | z.re = x} ∧ (Gc r).firstTime (pt '' {z : ℂ | z.re = x}) = 1 ∧
      (∀ b : PlaneRay, b.generated → (∀ t ≤ T, b.η t = a.η t) → (b.inward T).W = r.W →
        ∃ t > T, (a.prefixTo T).join ((Gc r).map (Lp ∘ value)) = b.prefixTo t) ∧
      ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
        (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧
          (0 < (Pt u).re → Pt u ∈ S ∧ G (Pt u) = radialTip r.W u ∧ arg (Pt u) = (radialCoverTip r.W u).re) ∧
          ((Pt u).re = 0 → (radialCoverTip r.W u).im = 0 ∧ α (Pt u).im = (radialCoverTip r.W u).re)) ∧
        Gc r = Curve.ofFun (fun s => pt (Pt (s.toNNReal * τ))) ∧
        ∀ b : PlaneRay, b.generated → (∀ t ≤ T, b.η t = a.η t) → (b.inward T).W = r.W →
          ∀ u : ℝ≥0, 0 < u → u ≤ τ →
            (a.prefixTo T).join ((Curve.ofFun fun s => pt (Pt (s.toNNReal * u))).map (Lp ∘ value)) =
              b.prefixTo (T + u) := by
  classical
  obtain ⟨N, Φ, C, δ, hNc, hΦc, hΦinj, hδ, hnear, hNp, hNo, hNα, hNi⟩ := N79_1Inverse.strip_inverse hx hS
    hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf hlim hmod
  set L : Radial → ℝ≥0 → ℂ := fun r => radialCoverTip r.W with hL
  have hxm : x < m := hx.2
  have hΦL : ∀ y : ℝ, Φ (α y) = y * I := fun y => (hNα y).2
  have hgen : ∀ r : Radial, AllGen r.W → ∀ t, diskGenerated r.W t := by
    intro r hA t
    have e : RadSew.shiftW r.W 0 = r.W := funext fun u => by simp [RadSew.shiftW]
    exact e ▸ hA.gen 0 t
  have hL0 : ∀ r : Radial, AllGen r.W → r.W 0 = α y0 → L r 0 = (α y0 : ℂ) := by
    intro r hA h
    rw [show L r 0 = radialCoverTip r.W 0 from rfl, N23_1.radialCoverTip_zero hA.cont (hgen r hA 0), h]
  set Q : Radial → ℝ≥0 → Prop := fun r τ => 0 < τ ∧ (∀ t ≤ τ, L r t ∈ N) ∧ (Φ (L r τ)).re = x ∧
    ∀ t < τ, (Φ (L r t)).re < x with hQ
  set τ : Radial → ℝ≥0 := fun r => Classical.epsilon (Q r) with hτ
  have good : ∀ᵐ r ∂P, Q r (τ r) := by
    filter_upwards [htip] with r hr
    obtain ⟨hA, hc, hi, he, h0, hw⟩ := hr
    refine Classical.epsilon_spec (p := Q r) ?_
    have hnorm : ∀ t, ‖radialTip r.W t‖ = Real.exp (-(L r t).im) := fun t => by
      rw [← he, Complex.norm_exp]
      simp [hL]
    have him : ∀ t, 0 ≤ (L r t).im := by
      intro t
      have h2 : ‖radialTip r.W t‖ ≤ 1 := by
        have h3 := RadSew.tip_mem_closure hA.cont (hgen r hA t)
        have h4 : closure D ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.closure_ball_subset_closedBall
        simpa using h4 h3
      rw [hnorm, Real.exp_le_one_iff] at h2
      linarith
    have hesc : Tendsto (fun t => (L r t).im) atTop atTop := by
      have h2 : Tendsto (fun t => ‖radialTip r.W t‖) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.norm, Eventually.of_forall fun t => ?_⟩
        rw [hnorm]
        exact Real.exp_pos _
      have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)
      refine h3.congr fun t => ?_
      simp only [Function.comp_apply, hnorm, Real.log_exp, neg_neg]
    have e0 := hL0 r hA hw
    exact N79_1Lift.first_hit hNc hΦc hNo (fun z hz => (hNp z hz).2.1) hc him (e0 ▸ (hNα y0).1)
      (by rw [e0, hΦL]; simpa using hx.1) hesc
  have hLm : ∀ t, AEMeasurable (fun r => L r t) P := by
    intro t
    obtain ⟨X, hXm, hXe⟩ : ∃ X : ℝ≥0 → Radial → ℂ, (∀ s, Measurable (X s)) ∧
        ∀ s (r : Radial), Continuous r.W → diskGenerated r.W s → X s r = radialTip r.W s :=
      ⟨fun s r => N20_1T.tipM s r.W, fun s => (N20_1T.measurable_tipM s).comp N20_1T.measurable_W,
        fun _ _ hc hg => N20_1T.tipM_eq hc hg⟩
    have hcm : Measurable fun r : Radial => ((r.W 0 : ℝ) : ℂ) := by
      have h1 : Measurable fun g : ℝ≥0 → ℝ => g 0 := measurable_pi_apply 0
      exact Complex.measurable_ofReal.comp (h1.comp N20_1T.measurable_W)
    refine N79_1Lift.aemeasurable_lift (P := P) (L := L) (X := X)
      (c := fun r : Radial => ((r.W 0 : ℝ) : ℂ)) hXm hcm ?_ t
    filter_upwards [htip] with r hr
    obtain ⟨hA, hc, -, he, -, hw⟩ := hr
    refine ⟨hc, fun s => ?_, ?_⟩
    · rw [hXe s r hA.cont (hgen r hA s)]
      exact he s
    · rw [hL0 r hA hw, hw]
  have hτm : AEMeasurable τ P := by
    refine aemeasurable_hit (x := x) hNc hΦc hLm ?_
    filter_upwards [htip, good] with r hr hg
    exact ⟨hr.2.1, hg.2⟩
  set F : Radial → ℝ → Sph := fun r s => pt (Φ (L r (s.toNNReal * τ r))) with hF
  have hmul : ∀ (r : Radial) (s : ℝ), s ∈ I₁ → s.toNNReal * τ r ≤ τ r := fun r s hs =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hs.2)
  have hFc : ∀ r, Continuous (L r) → Q r (τ r) → ContinuousOn (F r) I₁ := by
    intro r hc hg
    refine OnePoint.continuous_coe.comp_continuousOn (hΦc.comp (hc.comp
      (continuous_real_toNNReal.mul continuous_const)).continuousOn fun s hs => ?_)
    exact hg.2.1 _ (hmul r s hs)
  have hbs : BorelSpace Sph := ⟨rfl⟩
  set H : Radial → Curve := fun r => Curve.ofFun (F r) with hH
  have hHm : AEMeasurable H P := by
    set f : Radial → RawCurve := fun r => Classical.epsilon fun p : RawCurve => ∀ u : I₁, p u = F r u with hf
    have hfa : ∀ᵐ r ∂P, ∀ u : I₁, f r u = F r u := by
      filter_upwards [htip, good] with r hr hg
      exact Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : I₁, p u = F r u)
        ⟨⟨fun u => F r u, continuousOn_iff_continuous_domRestrict.1 (hFc r hr.2.1 hg)⟩, fun _ => rfl⟩
    have hΦ' : Measurable (N.piecewise Φ 0) := hΦc.measurable_piecewise continuousOn_const hNc.measurableSet
    have he : ∀ u : I₁, AEMeasurable (fun r => f r u) P := by
      intro u
      have h2 : AEMeasurable (fun r => L r ((u : ℝ).toNNReal * τ r)) P :=
        aemeasurable_at hLm (htip.mono fun r hr => hr.2.1) (hτm.const_mul _)
      have h3 : AEMeasurable (fun r => pt (N.piecewise Φ 0 (L r ((u : ℝ).toNNReal * τ r)))) P :=
        (OnePoint.continuous_coe.measurable.comp hΦ').comp_aemeasurable h2
      refine h3.congr ?_
      filter_upwards [hfa, good] with r hr hg
      rw [hr u, Set.piecewise_eq_of_mem _ _ _ (hg.2.1 _ (hmul r u u.2))]
    have hfm : AEMeasurable f P := by
      exact aemeasurable_rawCurve he
    refine (CurveBorel.continuous_ofRaw.measurable.comp_aemeasurable hfm).congr ?_
    exact Eventually.of_forall fun r => rfl
  refine ⟨hHm.mk H, hHm.measurable_mk, ?_⟩
  filter_upwards [hHm.ae_eq_mk, htip, good] with r hHr hr hg
  rw [← hHr]
  obtain ⟨hA, hc, hi, he, h0, hw⟩ := hr
  obtain ⟨hτ0, hτN, hτx, hτlt⟩ := hg
  have hFcr := hFc r hc ⟨hτ0, hτN, hτx, hτlt⟩
  have hsN : ∀ s ∈ I₁, L r (s.toNNReal * τ r) ∈ N := fun s hs => hτN _ (hmul r s hs)
  have hFi : InjOn (F r) I₁ := by
    intro s hs s' hs' h
    have h2 := hΦinj (hsN s hs) (hsN s' hs') (OnePoint.coe_injective h)
    have h3 := mul_right_cancel₀ hτ0.ne' (hi h2)
    have h4 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h3
    simpa [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ hs'.1] using h4
  obtain ⟨hsim, hst, hfin, htr, hft⟩ := N79_1Lift.simple_ends hFcr hFi
  have h1I : (1 : ℝ) ∈ I₁ := ⟨zero_le_one, le_rfl⟩
  have e0 : F r 0 = pt (y0 * I) := by
    change pt (Φ (L r ((0 : ℝ).toNNReal * τ r))) = _
    rw [Real.toNNReal_zero, zero_mul, hL0 r hA hw, hΦL]
  have e1 : F r 1 = pt (Φ (L r (τ r))) := by
    change pt (Φ (L r ((1 : ℝ).toNNReal * τ r))) = _
    rw [Real.toNNReal_one, one_mul]
  have hmemS : ∀ z ∈ N, 0 ≤ (Φ z).re ∧ (Φ z).re ≤ x := fun z hz => (hNp z hz).2.2.1
  have hend : Φ (L r (τ r)) ∈ S := by
    rw [hS]
    exact ⟨hτx ▸ hx.1, hτx ▸ hxm⟩
  have key : ∀ br : PlaneRay, br.generated → (∀ t ≤ T, br.η t = a.η t) → (br.inward T).W = r.W →
      ∀ u : ℝ≥0, 0 < u → u ≤ τ r →
        (a.prefixTo T).join ((Curve.ofFun fun s => pt (Φ (L r (s.toNNReal * u)))).map (Lp ∘ value)) =
          br.prefixTo (T + u) := by
    -- the continuation: the glued ray reads the radial tip through the chart of the stub
    intro br hbg hbη hbW u hu0 huτ
    have huN : ∀ s ∈ I₁, L r (s.toNNReal * u) ∈ N := fun s hs =>
      hτN _ ((mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hs.2)).trans huτ)
    set Fu : ℝ → Sph := fun s => pt (Φ (L r (s.toNNReal * u))) with hFu
    have hFuc : ContinuousOn Fu I₁ := by
      refine (OnePoint.continuous_coe.comp_continuousOn (hΦc.comp
        ((hc.comp (continuous_real_toNNReal.mul continuous_const)).continuousOn) fun s hs => huN s hs))
    have hat := ((ha T).2.2.2 T le_rfl).2.1
    obtain ⟨⟨-, -, hbij, -, -⟩, hcl⟩ := hat.1.1
    have hmemI : ∀ z ∈ N, Φ z ∈ {w : ℂ | w.re ∈ Icc 0 m} := fun z hz =>
      ⟨(hmemS z hz).1, (hmemS z hz).2.trans hxm.le⟩
    have hdisc : ∀ z : ℂ, 0 < z.im → pt (Complex.exp (I * z)) ∈ disc := by
      intro z hz
      refine ⟨_, ?_, rfl⟩
      have e : ‖Complex.exp (I * z)‖ < 1 := by
        rw [Complex.norm_exp]
        simpa using hz
      simpa [D] using e
    have phys1 : ∀ z ∈ N, 0 < z.im → a.inv T (pt (Complex.exp (I * z))) = Lp (Φ z) := by
      intro z hz hz0
      obtain ⟨hzS, hzG⟩ := hNi z hz hz0
      have hex : ∃ y, y ∈ disc ∧ a.inv T y = Lp (Φ z) := hbij.surjOn (hLd _ hzS)
      have hj : a.j T (Lp (Φ z)) ∈ disc ∧ a.inv T (a.j T (Lp (Φ z))) = Lp (Φ z) := Classical.epsilon_spec hex
      obtain ⟨⟨v, -, hv⟩, h2⟩ := hj
      have h3 := hLG _ hzS
      rw [← hv, hzG] at h3
      have h4 : v = Complex.exp (I * z) := h3.symm
      rw [← hv, h4] at h2
      exact h2
    have phys : ∀ z ∈ N, a.inv T (pt (Complex.exp (I * z))) = Lp (Φ z) := by
      intro z hz
      rcases (hNp z hz).1.eq_or_lt with h0 | h0
      swap
      · exact phys1 z hz h0
      set z' : ℕ → ℂ := fun n => z + ((δ / ((n : ℝ) + 2) : ℝ) : ℂ) * I with hz'
      have him : ∀ n, (z' n).im = δ / ((n : ℝ) + 2) := fun n => by
        simp only [hz', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, ← h0]
        ring
      have hpos : ∀ n, 0 < (z' n).im := fun n => by
        rw [him]
        positivity
      have hN' : ∀ n, z' n ∈ N := fun n => by
        refine hnear _ (hpos n).le ?_
        rw [him, div_lt_iff₀ (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)]
      have hz'z : Tendsto z' atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have h2 := (tendsto_const_nhds (x := z)).add
          (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const I)
        simpa only [Complex.ofReal_zero, zero_mul, add_zero, Function.comp_def] using h2
      have hexp : Tendsto (fun n => pt (Complex.exp (I * z' n))) atTop (𝓝 (pt (Complex.exp (I * z)))) :=
        (OnePoint.continuous_coe.tendsto _).comp
          (((by fun_prop : Continuous fun w => Complex.exp (I * w)).tendsto _).comp hz'z)
      have hcld : pt (Complex.exp (I * z)) ∈ closure disc :=
        mem_closure_of_tendsto hexp (Eventually.of_forall fun n => hdisc _ (hpos n))
      have h3 : Tendsto (fun n => a.inv T (pt (Complex.exp (I * z' n)))) atTop
          (𝓝 (a.inv T (pt (Complex.exp (I * z))))) :=
        (hcl _ hcld).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hexp, Eventually.of_forall fun n => subset_closure (hdisc _ (hpos n))⟩)
      have h4 : Tendsto (fun n => Lp (Φ (z' n))) atTop (𝓝 (Lp (Φ z))) := by
        have h5 : Tendsto (fun n => Φ (z' n)) atTop (𝓝[{w : ℂ | w.re ∈ Icc 0 m}] (Φ z)) :=
          tendsto_nhdsWithin_iff.2 ⟨(hΦc z hz).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨hz'z, Eventually.of_forall hN'⟩), Eventually.of_forall fun n => hmemI _ (hN' n)⟩
        exact (hLc _ (hmemI z hz)).tendsto.comp h5
      exact tendsto_nhds_unique h3 (h4.congr fun n => (phys1 _ (hN' n) (hpos n)).symm)
    -- the tip of the glued ray up to the time of the hit
    have htr : br.trace T = a.trace T := congrArg (insert 0) (image_congr fun t ht => hbη t ht)
    have htipb : ∀ u : ℝ≥0, u ≤ τ r → pt (br.η (T + u)) = Lp (Φ (L r u)) := by
      intro u hu
      have hstep : br.step T u := ((hbg (T + u)).2.2.2 T (by simp)).2.2.2 u le_rfl
      have h2 : br.inv T (pt ((br.inward T).tip u)) = pt (br.η (T + u)) := hstep.2.1
      have e1 : br.inv T = a.inv T := by
        unfold PlaneRay.inv
        rw [htr]
      have e2 : (br.inward T).tip u = Complex.exp (I * L r u) := by
        change radialTip (br.inward T).W u = _
        rw [hbW]
        exact (he u).symm
      rw [← h2, e1, e2]
      exact phys _ (hτN u hu)
    have hstart : Lp (y0 * I) = pt (a.η T) := by
      have h2 := htipb 0 zero_le
      rw [hL0 r hA hw, hΦL, NNReal.coe_zero, add_zero, hbη T le_rfl] at h2
      exact h2.symm
    -- the paths
    set f : Sph → Sph := Lp ∘ value with hf
    set P1 : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t)) with hP1
    set Q1 : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (br.η (T + u + Real.log t)) with hQ1
    set H1 : ℝ → Sph := fun t => if t ≤ 1 / 2 then P1 (2 * t) else f (Fu (2 * t - 1)) with hH1
    have hP1c : ContinuousOn P1 I₁ := prefix_cont ha T
    have hQ1c : ContinuousOn Q1 I₁ := prefix_cont hbg (T + u)
    have hfF : ∀ s ∈ I₁, f (Fu s) = Lp (Φ (L r (s.toNNReal * u))) := fun s _ => rfl
    have hfK : ContinuousOn f (pt '' {w : ℂ | w.re ∈ Icc 0 m}) := by
      have hv : ContinuousOn value (pt '' {w : ℂ | w.re ∈ Icc 0 m}) := by
        rintro _ ⟨z, -, rfl⟩
        refine ContinuousAt.continuousWithinAt ?_
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      refine hLc.comp hv ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have hFK : MapsTo (Fu) I₁ (pt '' {w : ℂ | w.re ∈ Icc 0 m}) := fun s hs =>
      ⟨_, hmemI _ (huN s hs), rfl⟩
    obtain ⟨φ1, a3, a2, a1, a4, a5, -, a6⟩ := N11_1FinFin.clock_exists hP1c
    obtain ⟨φ2, b1, b2, b3, b4, b5, b6⟩ := map_ofFun hFuc hfK hFK
    set c1 : Curve := a.prefixTo T with hc1
    set c2 : Curve := (Curve.ofFun Fu).map f with hc2
    have hc1r : ∀ s ∈ I₁, c1.run (φ1 s) = P1 s := a6
    have hc2r : ∀ s ∈ I₁, c2.run (φ2 s) = f (Fu s) := b6
    have h0I : (0 : ℝ) ∈ I₁ := ⟨le_rfl, zero_le_one⟩
    set J : ℝ → Sph := fun t => if t ≤ 1 / 2 then c1.run (2 * t) else c2.run (2 * t - 1) with hJ
    have hmid : c1.run 1 = c2.run 0 := by
      have h2 := hc1r 1 h1I
      have h3 := hc2r 0 h0I
      rw [a5] at h2
      rw [b4] at h3
      rw [h2, h3, hfF 0 h0I, Real.toNNReal_zero, zero_mul, hL0 r hA hw, hΦL, hstart]
      change (if (1 : ℝ) ≤ 0 then pt 0 else pt (a.η (T + Real.log 1))) = _
      rw [if_neg (by norm_num), Real.log_one, add_zero]
    have hJc : ContinuousOn J I₁ := by
      refine ContinuousOn.if ?_ ?_ ?_
      · rintro t ⟨-, ht⟩
        have e : t = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const ht
        rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
        exact hmid
      · refine (run_cont c1).comp (continuous_const.mul continuous_id).continuousOn fun t ht => ?_
        have e : closure {t : ℝ | t ≤ 1 / 2} = {t : ℝ | t ≤ 1 / 2} := (isClosed_le continuous_id continuous_const).closure_eq
        have h2 : t ≤ 1 / 2 := by
          have h3 := ht.2
          rwa [e] at h3
        exact ⟨by linarith [ht.1.1], by linarith⟩
      · refine (run_cont c2).comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          fun t ht => ?_
        have e : closure {t : ℝ | ¬t ≤ 1 / 2} ⊆ {t : ℝ | 1 / 2 ≤ t} :=
          closure_minimal (fun t ht => (not_le.1 ht).le) (isClosed_le continuous_const continuous_id)
        have h2 : 1 / 2 ≤ t := e ht.2
        have h3 := ht.1.2
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) ≤ 2 * t - 1
          linarith
        · change 2 * t - 1 ≤ (1 : ℝ)
          linarith
    set χ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then φ1 (2 * t) / 2 else (1 + φ2 (2 * t - 1)) / 2 with hχ
    have m1 : ∀ t ∈ I₁, t ≤ 1 / 2 → 2 * t ∈ I₁ := fun t ht h => ⟨by linarith [ht.1], by linarith⟩
    have m2 : ∀ t ∈ I₁, ¬t ≤ 1 / 2 → 2 * t - 1 ∈ I₁ := fun t ht h =>
      ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
    have hχm : MapsTo χ I₁ I₁ := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · have := a1 (m1 t ht h)
        simp only [hχ, if_pos h]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := b1 (m2 t ht h)
        simp only [hχ, if_neg h]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hχc : ContinuousOn χ I₁ := by
      refine ContinuousOn.if ?_ ?_ ?_
      · rintro t ⟨-, ht⟩
        have e : t = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const ht
        rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, a5, b4, add_zero]
      · refine (a2.comp (continuous_const.mul continuous_id).continuousOn fun t ht => ?_).div_const 2
        have e : closure {t : ℝ | t ≤ 1 / 2} = {t : ℝ | t ≤ 1 / 2} := (isClosed_le continuous_id continuous_const).closure_eq
        have h3 := ht.2
        rw [e] at h3
        exact m1 t ht.1 h3
      · refine (continuousOn_const.add (b2.comp ((continuous_const.mul continuous_id).sub
          continuous_const).continuousOn fun t ht => ?_)).div_const 2
        have e : closure {t : ℝ | ¬t ≤ 1 / 2} ⊆ {t : ℝ | 1 / 2 ≤ t} :=
          closure_minimal (fun t ht => (not_le.1 ht).le) (isClosed_le continuous_const continuous_id)
        have h2 : 1 / 2 ≤ t := e ht.2
        have h3 := ht.1.2
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) ≤ 2 * t - 1
          linarith
        · change 2 * t - 1 ≤ (1 : ℝ)
          linarith
    have hχmono : MonotoneOn χ I₁ := by
      intro s hs t ht hst
      by_cases h : t ≤ 1 / 2
      · have h' := hst.trans h
        simp only [hχ, if_pos h, if_pos h']
        have := a3 (m1 s hs h') (m1 t ht h) (by linarith)
        linarith
      · by_cases h' : s ≤ 1 / 2
        · simp only [hχ, if_neg h, if_pos h']
          linarith [(a1 (m1 s hs h')).2, (b1 (m2 t ht h)).1]
        · simp only [hχ, if_neg h, if_neg h']
          have := b3 (m2 s hs h') (m2 t ht h) (by linarith)
          linarith
    have hJH : ∀ t ∈ I₁, J (χ t) = H1 t := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · have h2 := a1 (m1 t ht h)
        have h3 : χ t = φ1 (2 * t) / 2 := if_pos h
        rw [show H1 t = P1 (2 * t) from if_pos h, ← hc1r _ (m1 t ht h), h3]
        rw [show J (φ1 (2 * t) / 2) = c1.run (2 * (φ1 (2 * t) / 2)) from if_pos (by linarith [h2.2]),
          mul_div_cancel₀ _ (two_ne_zero)]
      · have h2 := b1 (m2 t ht h)
        have h3 : χ t = (1 + φ2 (2 * t - 1)) / 2 := if_neg h
        rw [show H1 t = f (Fu (2 * t - 1)) from if_neg h, ← hc2r _ (m2 t ht h), h3]
        by_cases h4 : (1 + φ2 (2 * t - 1)) / 2 ≤ 1 / 2
        · have h5 : φ2 (2 * t - 1) = 0 := le_antisymm (by linarith) h2.1
          rw [h5, add_zero, show J (1 / 2) = c1.run (2 * (1 / 2)) from if_pos le_rfl,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num]
          exact hmid
        · rw [show J ((1 + φ2 (2 * t - 1)) / 2) = c2.run (2 * ((1 + φ2 (2 * t - 1)) / 2) - 1) from if_neg h4,
            mul_div_cancel₀ _ (two_ne_zero), add_sub_cancel_left]
    set χ' : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 2 * t * Real.exp (-(u : ℝ))
      else Real.exp ((u : ℝ) * (2 * t - 2)) with hχ'
    have hτr : (0 : ℝ) ≤ u := u.2
    have hex1 : Real.exp (-(u : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hχ'm : MapsTo χ' I₁ I₁ := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · simp only [hχ', if_pos h]
        exact ⟨mul_nonneg (by linarith [ht.1]) (Real.exp_pos _).le,
          mul_le_one₀ (by linarith) (Real.exp_pos _).le hex1⟩
      · simp only [hχ', if_neg h]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
          (mul_nonpos_of_nonneg_of_nonpos hτr (by linarith [ht.2]))⟩
    have hχ'c : ContinuousOn χ' I₁ := by
      refine (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_).continuousOn
      intro t ht
      have e : t = 1 / 2 := ht
      rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      congr 1
      ring
    have hχ'mono : MonotoneOn χ' I₁ := by
      intro s hs t ht hst
      by_cases h : t ≤ 1 / 2
      · have h' := hst.trans h
        simp only [hχ', if_pos h, if_pos h']
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      · by_cases h' : s ≤ 1 / 2
        · simp only [hχ', if_neg h, if_pos h']
          refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)).trans (Real.exp_le_exp.2 ?_)
          nlinarith [not_le.1 h]
        · simp only [hχ', if_neg h, if_neg h']
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hτr)
    have hQH : ∀ t ∈ I₁, Q1 (χ' t) = H1 t := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · have h3 : χ' t = 2 * t * Real.exp (-(u : ℝ)) := if_pos h
        rw [show H1 t = P1 (2 * t) from if_pos h, h3]
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, zero_mul]
          change (if (0 : ℝ) ≤ 0 then pt 0 else _) = (if (0 : ℝ) ≤ 0 then pt 0 else _)
          rw [if_pos le_rfl, if_pos le_rfl]
        · have h2 : 0 < 2 * t := by linarith
          have h4 : Real.log (2 * t) ≤ 0 := Real.log_nonpos h2.le (by linarith)
          rw [show Q1 _ = pt (br.η (T + u + Real.log (2 * t * Real.exp (-(u : ℝ))))) from
            if_neg (not_le.2 (mul_pos h2 (Real.exp_pos _))),
            show P1 (2 * t) = pt (a.η (T + Real.log (2 * t))) from if_neg (not_le.2 h2),
            Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp,
            show T + u + (Real.log (2 * t) + -(u : ℝ)) = T + Real.log (2 * t) by ring,
            hbη _ (by linarith)]
      · have h3 : χ' t = Real.exp ((u : ℝ) * (2 * t - 2)) := if_neg h
        have h2 := m2 t ht h
        rw [show H1 t = f (Fu (2 * t - 1)) from if_neg h, h3,
          show Q1 _ = pt (br.η (T + u + Real.log (Real.exp ((u : ℝ) * (2 * t - 2))))) from
            if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, hfF _ h2,
          ← htipb _ ((mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 h2.2)).trans huτ), NNReal.coe_mul, Real.coe_toNNReal _ h2.1]
        congr 2
        ring
    have e1 : c1.join c2 = Curve.ofFun H1 := by
      change Curve.ofFun J = _
      rw [← N5_2.ofFun_comp hJc hχm hχc hχmono (by
          rw [show χ 0 = φ1 (2 * 0) / 2 from if_pos (by norm_num), mul_zero, a4, zero_div]) (by
          rw [show χ 1 = (1 + φ2 (2 * 1 - 1)) / 2 from if_neg (by norm_num),
            show (2 : ℝ) * 1 - 1 = 1 by norm_num, b5]
          norm_num)]
      exact N5_2.ofFun_congr hJH
    have e2 : br.prefixTo (T + u) = Curve.ofFun H1 := by
      change Curve.ofFun Q1 = _
      rw [← N5_2.ofFun_comp hQ1c hχ'm hχ'c hχ'mono (by
          rw [show χ' 0 = 2 * 0 * Real.exp (-(u : ℝ)) from if_pos (by norm_num), mul_zero, zero_mul]) (by
          rw [show χ' 1 = Real.exp ((u : ℝ) * (2 * 1 - 2)) from if_neg (by norm_num),
            show (u : ℝ) * (2 * 1 - 2) = 0 by ring, Real.exp_zero])]
      exact N5_2.ofFun_congr hQH
    rw [e1, e2]
  refine ⟨hsim, hst.trans e0, ?_, ?_, ?_, ?_, ?_, ?last⟩
  case last =>
    have hsur : ∀ v : ℝ, ∃ y, α y = v := by
      intro v
      have hk : ∀ k : ℤ, α (2 * π * k) = α 0 - 2 * π * k := by
        intro k
        have hstep : ∀ y, α (y + 2 * π) = α y - 2 * π := hαper
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          push_cast at ih ⊢
          rw [mul_add, mul_one, hstep, ih]; ring
        | pred n ih =>
          push_cast at ih ⊢
          have := hstep (2 * π * (-(n : ℝ) - 1))
          rw [show 2 * π * (-(n : ℝ) - 1) + 2 * π = 2 * π * -(n : ℝ) by ring, ih] at this
          linarith
      obtain ⟨n, hn⟩ := exists_nat_ge ((|v - α 0|) / (2 * π))
      have h2π : (0 : ℝ) < 2 * π := by positivity
      rw [div_le_iff₀ h2π] at hn
      have h1 := hk n
      have h2 := hk (-n)
      push_cast at h1 h2
      have hab : 2 * π * -(n : ℝ) ≤ 2 * π * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hv := abs_le.1 (show |v - α 0| ≤ n * (2 * π) from hn)
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc' hab hα.continuousOn
        (show v ∈ Icc (α (2 * π * (n : ℝ))) (α (2 * π * -(n : ℝ))) by
          rw [h1, h2]; constructor <;> nlinarith [hv.1, hv.2])
      exact ⟨y, hy⟩
    have hmaps : MapsTo (L r) (Icc 0 (τ r)) N := fun u hu => hτN u hu.2
    have hPc : ContinuousOn (fun u => Φ (L r u)) (Icc 0 (τ r)) := hΦc.comp hc.continuousOn hmaps
    have hre0 : ∀ v ≤ τ r, (Φ (L r v)).re = 0 → α (Φ (L r v)).im = (L r v).re := by
      intro v hv h0
      have him : (L r v).im = 0 := (hNp _ (hτN v hv)).2.2.2.1 h0
      obtain ⟨y, hy⟩ := hsur (L r v).re
      have e1 : L r v = (α y : ℂ) := Complex.ext (by simp [hy]) (by simpa using him)
      have e2 : Φ (L r v) = y * I := by rw [e1]; exact (hNα y).2
      rw [e2]; simpa using hy
    have hpos : ∀ v ≤ τ r, (Φ (L r v)).re ≠ 0 → Φ (L r v) ∈ S ∧ G (Φ (L r v)) = radialTip r.W v := by
      intro v hv h0
      have hp := hNp _ (hτN v hv)
      have him : 0 < (L r v).im := lt_of_le_of_ne hp.1 fun e => h0 (hp.2.2.2.2 e.symm)
      obtain ⟨hS1, hG1⟩ := hNi _ (hτN v hv) him
      exact ⟨hS1, hG1.trans (he v)⟩
    have hSo : IsOpen S := hS ▸ (isOpen_Ioo.preimage Complex.continuous_re)
    set g : ℝ≥0 → ℝ := fun u => if (Φ (L r u)).re = 0 then α (Φ (L r u)).im else arg (Φ (L r u)) with hg
    have hgc : ContinuousOn g (Icc 0 (τ r)) := by
      intro v hv
      have hsplit : Icc 0 (τ r) = (Icc 0 (τ r) ∩ {u | (Φ (L r u)).re = 0}) ∪
          (Icc 0 (τ r) ∩ {u | (Φ (L r u)).re ≠ 0}) := by
        rw [← inter_union_distrib_left]
        exact (inter_eq_left.2 fun u _ => em _).symm
      by_cases h0 : (Φ (L r v)).re = 0
      · have hv0 : g v = α (Φ (L r v)).im := if_pos h0
        unfold ContinuousWithinAt
        have hnh : 𝓝[Icc 0 (τ r)] v = 𝓝[Icc 0 (τ r) ∩ {u | (Φ (L r u)).re = 0}] v ⊔
            𝓝[Icc 0 (τ r) ∩ {u | (Φ (L r u)).re ≠ 0}] v := by
          rw [← nhdsWithin_union, ← hsplit]
        rw [hnh, tendsto_sup, hv0]
        constructor
        · have h1 : ContinuousWithinAt (fun u => α (Φ (L r u)).im) (Icc 0 (τ r)) v :=
            (hα.comp Complex.continuous_im).continuousAt.comp_continuousWithinAt (hPc v hv)
          refine (h1.mono inter_subset_left).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (if_pos hu.2).symm
        · have e1 : (((Φ (L r v)).im : ℝ) : ℂ) * I = Φ (L r v) := Complex.ext (by simp [h0]) (by simp)
          have h1 : Tendsto (fun u => Φ (L r u)) (𝓝[Icc 0 (τ r) ∩ {u | (Φ (L r u)).re ≠ 0}] v)
              (𝓝[S] ((((Φ (L r v)).im : ℝ) : ℂ) * I)) := by
            rw [e1]
            refine tendsto_nhdsWithin_iff.2 ⟨(hPc v hv).mono inter_subset_left, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with u hu
            exact (hpos u hu.1.2 hu.2).1
          refine ((hlim _).comp h1).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (if_neg hu.2).symm
      · have hvS := (hpos v hv.2 h0).1
        have h1 : ContinuousWithinAt (fun u => arg (Φ (L r u))) (Icc 0 (τ r)) v :=
          (harg.continuousAt (hSo.mem_nhds hvS)).comp_continuousWithinAt (f := fun u => Φ (L r u)) (hPc v hv)
        refine h1.congr_of_eventuallyEq ?_ (if_neg h0)
        have h2 : ∀ᶠ u in 𝓝[Icc 0 (τ r)] v, (Φ (L r u)).re ≠ 0 :=
          (Complex.continuous_re.continuousAt.comp_continuousWithinAt (hPc v hv)).eventually_ne h0
        filter_upwards [h2] with u hu
        exact if_neg hu
    have hkz : ∀ v ≤ τ r, ∃ k : ℤ, g v - (L r v).re = k * (2 * π) := by
      intro v hv
      by_cases h0 : (Φ (L r v)).re = 0
      · exact ⟨0, by rw [show g v = α (Φ (L r v)).im from if_pos h0, hre0 v hv h0]; simp⟩
      · rw [show g v = arg (Φ (L r v)) from if_neg h0]
        obtain ⟨hvS, hvG⟩ := hpos v hv h0
        obtain ⟨hne, heq⟩ := hargOf _ hvS
        rw [hvG, ← he v] at heq hne
        have hn : ‖Complex.exp (I * L r v)‖ = Real.exp (-(L r v).im) := by
          rw [Complex.norm_exp]; simp
        have hsp : Complex.exp (I * L r v) =
            (Real.exp (-(L r v).im) : ℂ) * Complex.exp (((L r v).re : ℂ) * I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          exact Complex.ext (by simp) (by simp)
        rw [hn] at heq
        have h2 : Complex.exp ((arg (Φ (L r v)) : ℂ) * I) = Complex.exp (((L r v).re : ℂ) * I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos (-(L r v).im)).ne') (heq.symm.trans hsp)
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
        have h3 := congrArg Complex.im hk
        simp at h3
        exact ⟨k, by linarith⟩
    have hang : ∀ v ≤ τ r, g v = (L r v).re := by
      intro v hv
      set d : ℝ≥0 → ℝ := fun u => g u - (L r u).re with hd'
      have hdc : ContinuousOn d (Icc 0 v) :=
        (hgc.mono (Icc_subset_Icc_right hv)).sub (Complex.continuous_re.comp hc).continuousOn
      have hd0 : d 0 = 0 := by
        have h1 : L r 0 = (α y0 : ℂ) := hL0 r hA hw
        have h2 : Φ (L r 0) = y0 * I := by rw [h1]; exact hΦL y0
        have h3 : (Φ (L r 0)).re = 0 := by rw [h2]; simp
        have h4 := hre0 0 zero_le h3
        rw [show d 0 = g 0 - (L r 0).re from rfl, show g 0 = α (Φ (L r 0)).im from if_pos h3, h4, sub_self]
      obtain ⟨k, hk⟩ := hkz v hv
      have h2π : (0 : ℝ) < 2 * π := by positivity
      have hno : ∀ w ≤ v, d w ≠ π ∧ d w ≠ -π := by
        intro w hw
        obtain ⟨j, hj⟩ := hkz w (hw.trans hv)
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have h1 : ((2 * j : ℤ) : ℝ) * π = ((1 : ℤ) : ℝ) * π := by
            push_cast; rw [show d w = g w - (L r w).re from rfl, hj] at e; linear_combination e
          have h2 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
          omega
        · have h1 : ((2 * j : ℤ) : ℝ) * π = ((-1 : ℤ) : ℝ) * π := by
            push_cast; rw [show d w = g w - (L r w).re from rfl, hj] at e; linear_combination e
          have h2 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
          omega
      have hk0 : k = 0 := by
        have hdv : d v = k * (2 * π) := hk
        rcases lt_trichotomy k 0 with h | h | h
        · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' (zero_le : 0 ≤ v) hdc
            (show -π ∈ Icc (d v) (d 0) by
              rw [hd0, hdv]
              constructor <;> nlinarith [Real.pi_pos])
          exact ((hno w hw.2).2 hwe).elim
        · exact h
        · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc (zero_le : 0 ≤ v) hdc
            (show π ∈ Icc (d 0) (d v) by
              rw [hd0, hdv]
              constructor <;> nlinarith [Real.pi_pos])
          exact ((hno w hw.2).1 hwe).elim
      rw [hk0] at hk
      simp at hk
      linarith
    refine ⟨τ r, hτ0, fun u => Φ (L r u), hΦc.comp hc.continuousOn hmaps, fun u hu u' hu' h =>
      hi (hΦinj (hmaps hu) (hmaps hu') h), fun u hu => ?_, rfl,
      fun br h1 h2 h3 u h4 h5 => key br h1 h2 h3 u h4 h5⟩
    have hz := hτN u hu
    have hp := hNp _ hz
    refine ⟨hp.2.2.1, fun h0 => ?_, fun h0 => ?_⟩
    · have him : 0 < (L r u).im := lt_of_le_of_ne hp.1 fun e => h0.ne' (hp.2.2.2.2 e.symm)
      obtain ⟨hS1, hG1⟩ := hNi _ hz him
      refine ⟨hS1, hG1.trans (he u), ?_⟩
      have h1 := hang u hu
      rwa [show g u = arg (Φ (L r u)) from if_neg h0.ne'] at h1
    · have him : (L r u).im = 0 := hp.2.2.2.1 h0
      refine ⟨him, ?_⟩
      obtain ⟨y, hy⟩ := hsur (L r u).re
      have e1 : L r u = (α y : ℂ) := Complex.ext (by simp [hy]) (by simpa using him)
      have e2 : Φ (L r u) = y * I := by rw [e1]; exact (hNα y).2
      change α (Φ (L r u)).im = (L r u).re
      rw [e2]; simpa using hy
  · rw [hfin, e1]
    exact ⟨_, hend, rfl⟩
  · refine htr.trans ?_
    rintro _ ⟨s, hs, rfl⟩
    have hz := hmemS _ (hsN s hs)
    rcases hz.1.eq_or_lt with h | h
    · exact Or.inr ⟨_, h.symm, rfl⟩
    · exact Or.inl ⟨_, by rw [hS]; exact ⟨h, hz.2.trans_lt hxm⟩, rfl⟩
  · rw [hfin, e1]
    exact ⟨_, hτx, rfl⟩
  · refine hft _ (fun s hs hmem => ?_) (e1 ▸ ⟨_, hτx, rfl⟩)
    obtain ⟨z, hz, hze⟩ := hmem
    have hzx : (Φ (L r (s.toNNReal * τ r))).re = x := by
      rw [← OnePoint.coe_injective hze]
      exact hz
    have hnlt : ¬ s.toNNReal * τ r < τ r := fun h => (hτlt _ h).ne hzx
    have heq := le_antisymm (hmul r s hs) (not_lt.1 hnlt)
    have h2 : s.toNNReal = 1 := mul_right_cancel₀ hτ0.ne' (heq.trans (one_mul _).symm)
    have h3 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h2
    simpa [Real.coe_toNNReal _ hs.1] using h3
  · intro br hbg hbη hbW
    exact ⟨T + τ r, lt_add_of_pos_right T (by exact_mod_cast hτ0), key br hbg hbη hbW (τ r) hτ0 le_rfl⟩

/-- **The reference line.** `a` is the ray of the stub, `T` its time, `G` the exterior chart of the stub read on the
strip, `Lp` the chart of the cut, `b r` the ray of the stub continued by the radial path `r`. -/
theorem ref_curve_of {P : Measure Radial} {a : PlaneRay} (ha : a.generated) {T m x y0 : ℝ} (hx : x ∈ Ioo 0 m)
    {S : Set ℂ} (hS : S = {w : ℂ | w.re ∈ Ioo 0 m}) {G : ℂ → ℂ} {α : ℝ → ℝ} {arg : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G S) (h1 : ∀ w ∈ S, ‖G w‖ < 1) (hper : ∀ w ∈ S, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ S, ∀ w' ∈ S, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (himg : ∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ S, G w = ζ)
    (hcpt : ∀ ε > 0, ∃ r < 1, ∀ w ∈ S, ε ≤ w.re → ‖G w‖ ≤ r)
    (hα : Continuous α) (hanti : StrictAnti α) (hαper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (harg : ContinuousOn arg S) (hargOf : ∀ w ∈ S, ArgOf (arg w) (G w))
    (hlim : ∀ y : ℝ, Tendsto arg (𝓝[S] ((y : ℂ) * I)) (𝓝 (α y)))
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[S] ((y : ℂ) * I)) (𝓝 1))
    {Lp : ℂ → Sph} (hLc : ContinuousOn Lp {w : ℂ | w.re ∈ Icc 0 m})
    (hLd : ∀ w ∈ S, Lp w ∈ a.domain T) (hLG : ∀ w ∈ S, G w = value (a.j T (Lp w)))
    {b : Radial → PlaneRay}
    (hb : ∀ᵐ r ∂P, (b r).generated ∧ (∀ t ≤ T, (b r).η t = a.η t) ∧ ((b r).inward T).W = r.W)
    (htip : ∀ᵐ r ∂P, AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧ Function.Injective (radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α y0) :
    ∃ Gc : Radial → Curve, Measurable Gc ∧ ∀ᵐ r ∂P, (Gc r).Simple ∧ (Gc r).start = pt (y0 * I) ∧
      (Gc r).finish ∈ pt '' S ∧ (Gc r).trace ⊆ pt '' S ∪ pt '' {z : ℂ | z.re = 0} ∧
      (Gc r).finish ∈ pt '' {z : ℂ | z.re = x} ∧ (Gc r).firstTime (pt '' {z : ℂ | z.re = x}) = 1 ∧
      (∃ t > T, (a.prefixTo T).join ((Gc r).map (Lp ∘ value)) = (b r).prefixTo t) ∧
      ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
        (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧
          (0 < (Pt u).re → Pt u ∈ S ∧ G (Pt u) = radialTip r.W u ∧ arg (Pt u) = (radialCoverTip r.W u).re) ∧
          ((Pt u).re = 0 → (radialCoverTip r.W u).im = 0 ∧ α (Pt u).im = (radialCoverTip r.W u).re)) ∧
        Gc r = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ)) := by
  obtain ⟨Gc, hm, h⟩ := ref_curve_path ha hx hS hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf hlim hmod
    hLc hLd hLG htip
  refine ⟨Gc, hm, ?_⟩
  filter_upwards [h, hb] with r hr hbr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  obtain ⟨τ, hτ, Pt, hPc, hPi, hPu, hGe, -⟩ := h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7 _ hbr.1 hbr.2.1 hbr.2.2, τ, hτ, Pt, hPc, hPi, hPu, hGe⟩

#print axioms aemeasurable_hit
#print axioms aemeasurable_at
#print axioms map_ofFun
#print axioms ref_curve_path
#print axioms ref_curve_of

end IGBlueprint.Lib.N79_1RefCurve
