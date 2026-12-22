import IGBlueprint.Lib.N13_1FinSlim
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N6_3Cut

/-!
# Node 13.1: lifts and parts of converging curves

`lift_lim`: if charts converge continuously and the images of curves converge, then the curves converge,
provided that the points of the limit have single preimages. `part_lim`: parts of converging curves
converge if their end points converge and the limit is simple.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Uniformly close raw curves give close curves. -/
theorem ofRaw_lim {q : ℕ → RawCurve} {q' : RawCurve} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, dist (q n u) (q' u) < ε) :
    Tendsto (fun n => Curve.ofRaw (q n)) atTop (𝓝 (Curve.ofRaw q')) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hp := Real.pi_pos
  filter_upwards [h (ε / Real.pi) (by positivity)] with n hn
  rw [CurveBorel.dist_ofRaw]
  have h1 : dist (q n) q' ≤ ε / Real.pi := (ContinuousMap.dist_le (by positivity)).2 fun u => (hn u).le
  calc matchCost (q n) q' ≤ Real.pi / 2 * dist (q n) q' := CurveBorel.matchCost_le_dist _ _
    _ ≤ Real.pi / 2 * (ε / Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

theorem ofRaw_perm (p : RawCurve) (e : unitInterval ≃o unitInterval) :
    Curve.ofRaw (p.comp ⟨e, e.continuous⟩) = Curve.ofRaw p :=
  N6_3.ofRaw_comp_mono e.continuous e.monotone e.map_bot e.map_top fun _ => rfl

/-- **Convergence of lifts.** -/
theorem lift_lim {f : ℕ → SphereMap} {g : SphereMap} (hC : N8_1Fin.CC f g)
    (hf : ∀ n, ContinuousOn (f n) (closure half)) (hg : ContinuousOn g (closure half)) {c : ℕ → Curve}
    {a : Curve} (hc : ∀ n, (c n).trace ⊆ closure half) (ha : a.trace ⊆ closure half)
    (hu : ∀ p ∈ a.trace, ∀ q ∈ closure half, g q = g p → q = p)
    (hl : Tendsto (fun n => (c n).map (f n)) atTop (𝓝 (a.map g))) : Tendsto c atTop (𝓝 a) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcm := fun n (u : unitInterval) => hc n (N17_2Chart.rep_mem_trace (c n) u)
  have ham := fun u : unitInterval => ha (N17_2Chart.rep_mem_trace a u)
  have e1 := fun n => N17_2Chart.map_eq hK (hc n) (hf n)
  have e2 := N17_2Chart.map_eq hK ha hg
  simp only [e1, e2] at hl
  have h1 : ∀ n, ∃ e : unitInterval ≃o unitInterval,
      CurveBorel.mc (N17_2Chart.comp g a.rep hg ham) (N17_2Chart.comp (f n) (c n).rep (hf n) (hcm n)) e <
      dist (Curve.ofRaw (N17_2Chart.comp (f n) (c n).rep (hf n) (hcm n)))
        (Curve.ofRaw (N17_2Chart.comp g a.rep hg ham)) + 1 / ((n : ℝ) + 1) := fun n => by
    refine CurveBorel.exists_mc_lt ?_
    rw [← CurveBorel.dist_ofRaw, dist_comm]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose e he using h1
  have h2 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, dist (g (a.rep u)) (f n ((c n).rep (e n u))) < ε := fun ε hε => by
    have h3 := (tendsto_iff_dist_tendsto_zero.1 hl).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds hε)] with n hn u
    exact (CurveBorel.dist_le_sdist _ _).trans_lt
      ((CurveBorel.le_mc (N17_2Chart.comp g a.rep hg ham)
        (N17_2Chart.comp (f n) (c n).rep (hf n) (hcm n)) (e n) u).trans_lt ((he n).trans hn))
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, dist ((c n).rep (e n u)) (a.rep u) < ε := by
    intro ε hε
    by_contra hcon
    obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have hbad' : ∀ j, ∃ u, ε ≤ dist ((c (ns j)).rep (e (ns j) u)) (a.rep u) := fun j => by
      have := hbad j
      push Not at this
      exact this
    choose u hu' using hbad'
    obtain ⟨⟨q, u₀⟩, hq, φ, hφ, hlim⟩ := (hK.prod (isCompact_univ (X := unitInterval))).tendsto_subseq
      (x := fun j => ((c (ns j)).rep (e (ns j) (u j)), u j)) fun j => ⟨hcm _ _, mem_univ _⟩
    have l1 : Tendsto (fun j => (c (ns (φ j))).rep (e (ns (φ j)) (u (φ j)))) atTop (𝓝 q) :=
      (continuous_fst.tendsto _).comp hlim
    have l2 : Tendsto (fun j => u (φ j)) atTop (𝓝 u₀) := (continuous_snd.tendsto _).comp hlim
    have hn : Tendsto (fun j => ns (φ j)) atTop atTop := hns.tendsto_atTop.comp hφ.tendsto_atTop
    have l3 := (hC.sub hn).at l1 (fun j => hcm _ _) hq.1
    have l4 : Tendsto (fun j => g (a.rep (u (φ j)))) atTop (𝓝 (g (a.rep u₀))) :=
      ((hg.comp_continuous a.rep.continuous ham).tendsto u₀).comp l2
    have l5 : Tendsto (fun j => f (ns (φ j)) ((c (ns (φ j))).rep (e (ns (φ j)) (u (φ j))))) atTop
        (𝓝 (g (a.rep u₀))) := by
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      filter_upwards [hn.eventually (h2 (η / 2) (half_pos hη)),
        Metric.tendsto_nhds.1 l4 (η / 2) (half_pos hη)] with j j1 j2
      have j3 := j1 (u (φ j))
      rw [dist_comm] at j3
      linarith [dist_triangle (f (ns (φ j)) ((c (ns (φ j))).rep (e (ns (φ j)) (u (φ j)))))
        (g (a.rep (u (φ j)))) (g (a.rep u₀))]
    have h3 : q = a.rep u₀ := hu _ (N17_2Chart.rep_mem_trace a u₀) q hq.1 (tendsto_nhds_unique l3 l5)
    have l6 := l1.dist ((a.rep.continuous.tendsto u₀).comp l2)
    rw [h3, dist_self] at l6
    obtain ⟨j, hj⟩ := (l6.eventually (gt_mem_nhds hε)).exists
    exact absurd hj (not_lt.2 (hu' _))
  have h4 := ofRaw_lim (q := fun n => (c n).rep.comp ⟨e n, (e n).continuous⟩) (q' := a.rep) key
  simp only [ofRaw_perm, N17_2Chart.ofRaw_rep] at h4
  exact h4

/-- The point at the proportion `v` between two times. -/
def ln (a b v : unitInterval) : unitInterval :=
  ⟨a + (b - a) * v, by
    constructor
    · nlinarith [a.2.1, b.2.1, v.2.1, v.2.2, mul_nonneg b.2.1 v.2.1, mul_nonneg a.2.1 (sub_nonneg.2 v.2.2)]
    · nlinarith [a.2.2, b.2.2, v.2.1, v.2.2, mul_nonneg (sub_nonneg.2 b.2.2) v.2.1,
        mul_nonneg (sub_nonneg.2 a.2.2) (sub_nonneg.2 v.2.2)]⟩

theorem ln_cont (a b : unitInterval) : Continuous (ln a b) :=
  Continuous.subtype_mk (by fun_prop) _

theorem part_perm (c : Curve) (e : unitInterval ≃o unitInterval) (a b : unitInterval) :
    c.part (e a) (e b) = Curve.ofRaw (c.rep.comp ⟨fun v => e (ln a b v), e.continuous.comp (ln_cont a b)⟩) := by
  rw [N17_2Glue.part_eq]
  rcases eq_or_ne a b with rfl | hab
  · congr 1
    ext v
    rw [N17_2Glue.partRaw_apply]
    show c.run _ = c.rep (e (ln a a v))
    have h1 : ln a a v = a := Subtype.ext (by show (a : ℝ) + (a - a) * v = a; ring)
    rw [h1, sub_self, zero_mul, add_zero, N17_2Chart.run_coe]
  have hne : ((e b : unitInterval) : ℝ) - e a ≠ 0 := sub_ne_zero.2 fun h => hab (e.injective (Subtype.ext h)).symm
  set ψ : unitInterval → ℝ := fun v => ((e (ln a b v) : ℝ) - e a) / ((e b : ℝ) - e a) with hψ
  have hψm : Monotone ψ := by
    intro v w hvw
    rcases lt_or_gt_of_ne hab with h | h
    · have h1 : (0 : ℝ) < (e b : ℝ) - e a := sub_pos.2 (Subtype.coe_lt_coe.2 (e.lt_iff_lt.2 h))
      refine div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.2 (e.monotone ?_)) _) h1.le
      show (a : ℝ) + (b - a) * v ≤ a + (b - a) * w
      have : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (Subtype.coe_lt_coe.2 h)
      have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hvw) this.le
      linarith
    · have h1 : (e b : ℝ) - e a < 0 := sub_neg.2 (Subtype.coe_lt_coe.2 (e.lt_iff_lt.2 h))
      refine div_le_div_of_nonpos_of_le h1.le (sub_le_sub_right (Subtype.coe_le_coe.2 (e.monotone ?_)) _)
      show (a : ℝ) + (b - a) * w ≤ a + (b - a) * v
      have : (b : ℝ) - a < 0 := sub_neg.2 (Subtype.coe_lt_coe.2 h)
      have := mul_le_mul_of_nonpos_left (Subtype.coe_le_coe.2 hvw) this.le
      linarith
  have l0 : ln a b 0 = a := Subtype.ext (by show (a : ℝ) + (b - a) * (0 : ℝ) = a; ring)
  have l1 : ln a b 1 = b := Subtype.ext (by show (a : ℝ) + (b - a) * (1 : ℝ) = b; ring)
  have h0 : ψ 0 = 0 := by simp only [hψ]; rw [l0, sub_self, zero_div]
  have h1 : ψ 1 = 1 := by simp only [hψ]; rw [l1, div_self hne]
  have hI : ∀ v, ψ v ∈ unitInterval := fun v =>
    ⟨h0 ▸ hψm (unitInterval.nonneg' (t := v)), h1 ▸ hψm (unitInterval.le_one' (t := v))⟩
  have hc : Continuous ψ :=
    ((continuous_subtype_val.comp (e.continuous.comp (ln_cont a b))).sub continuous_const).div_const _
  symm
  refine N6_3.ofRaw_comp_mono (ψ := fun v => ⟨ψ v, hI v⟩) (hc.subtype_mk _) (fun v w h => hψm h)
    (Subtype.ext h0) (Subtype.ext h1) fun v => ?_
  rw [N17_2Glue.partRaw_apply]
  show c.rep (e (ln a b v)) = c.run ((e a : ℝ) + ((e b : ℝ) - e a) * ψ v)
  have h2 : (e a : ℝ) + ((e b : ℝ) - e a) * ψ v = (e (ln a b v) : ℝ) := by
    simp only [hψ]; field_simp; ring
  rw [h2, N17_2Chart.run_coe]

/-- **Convergence of parts.** -/
theorem part_lim {x : ℕ → Curve} {x' : Curve} (hx : Tendsto x atTop (𝓝 x')) (hs : x'.Simple)
    {α β : ℕ → ℝ} {α' β' : ℝ} (hα : ∀ n, α n ∈ unitInterval) (hβ : ∀ n, β n ∈ unitInterval)
    (hα' : α' ∈ unitInterval) (hβ' : β' ∈ unitInterval)
    (h1 : Tendsto (fun n => (x n).run (α n)) atTop (𝓝 (x'.run α')))
    (h2 : Tendsto (fun n => (x n).run (β n)) atTop (𝓝 (x'.run β'))) :
    Tendsto (fun n => (x n).part (α n) (β n)) atTop (𝓝 (x'.part α' β')) := by
  obtain ⟨e, he⟩ := rep_close hx
  have hinj : Function.Injective x'.rep := fun s t h => by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
    exact Subtype.ext (hs s.2 t.2 h)
  have key : ∀ {γ : ℕ → ℝ} {γ' : ℝ} (hγ : ∀ n, γ n ∈ unitInterval) (hγ' : γ' ∈ unitInterval),
      Tendsto (fun n => (x n).run (γ n)) atTop (𝓝 (x'.run γ')) →
      Tendsto (fun n => (e n).symm ⟨γ n, hγ n⟩) atTop (𝓝 (⟨γ', hγ'⟩ : unitInterval)) := by
    intro γ γ' hγ hγ' h
    have h3 : Tendsto (fun n => x'.rep ((e n).symm ⟨γ n, hγ n⟩)) atTop (𝓝 (x'.rep ⟨γ', hγ'⟩)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [he (ε / 2) (half_pos hε), Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε)] with n n1 n2
      have n3 := n1 ((e n).symm ⟨γ n, hγ n⟩)
      rw [(e n).apply_symm_apply, ← N17_2Chart.run_coe, dist_comm] at n3
      rw [← N17_2Chart.run_coe x' ⟨γ', hγ'⟩]
      linarith [dist_triangle (x'.rep ((e n).symm ⟨γ n, hγ n⟩)) ((x n).run (γ n)) (x'.run γ')]
    exact (x'.rep.continuous.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.2 h3
  have ka := key hα hα' h1
  have kb := key hβ hβ' h2
  set a := fun n => (e n).symm ⟨α n, hα n⟩ with ha
  set b := fun n => (e n).symm ⟨β n, hβ n⟩ with hb
  have ep : ∀ n, (x n).part (α n) (β n) = Curve.ofRaw ((x n).rep.comp
      ⟨fun v => e n (ln (a n) (b n) v), (e n).continuous.comp (ln_cont _ _)⟩) := fun n => by
    rw [← part_perm]
    simp only [ha, hb, OrderIso.apply_symm_apply]
  simp only [ep]
  rw [N17_2Glue.part_eq]
  refine ofRaw_lim fun ε hε => ?_
  have huc : UniformContinuous x'.rep := CompactSpace.uniformContinuous_of_continuous x'.rep.continuous
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  filter_upwards [he (ε / 2) (half_pos hε), Metric.tendsto_nhds.1 ka (δ / 2) (half_pos hδ),
    Metric.tendsto_nhds.1 kb (δ / 2) (half_pos hδ)] with n n1 n2 n3 v
  have n4 := n1 (ln (a n) (b n) v)
  have n5 : dist (ln (a n) (b n) v) (ln ⟨α', hα'⟩ ⟨β', hβ'⟩ v) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq] at n2 n3 ⊢
    show |((a n : ℝ) + (b n - a n) * v) - (α' + (β' - α') * v)| < δ
    have e1 : ((a n : ℝ) + (b n - a n) * v) - (α' + (β' - α') * v) =
        (a n - α') * (1 - v) + (b n - β') * v := by ring
    rw [e1]
    have n2' : |(a n : ℝ) - α'| < δ / 2 := n2
    have n3' : |(b n : ℝ) - β'| < δ / 2 := n3
    calc _ ≤ |((a n : ℝ) - α') * (1 - v)| + |((b n : ℝ) - β') * v| := abs_add_le _ _
      _ = |(a n : ℝ) - α'| * (1 - v) + |(b n : ℝ) - β'| * v := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 v.2.2), abs_of_nonneg v.2.1]
      _ < δ := by nlinarith [v.2.1, v.2.2, abs_nonneg ((a n : ℝ) - α'), abs_nonneg ((b n : ℝ) - β')]
  have n6 := hδ' n5
  have n7 : N17_2Glue.partRaw x' α' β' v = x'.rep (ln ⟨α', hα'⟩ ⟨β', hβ'⟩ v) := by
    rw [N17_2Glue.partRaw_apply, ← N17_2Chart.run_coe]; rfl
  rw [n7]
  exact (dist_triangle _ _ _).trans_lt (by
    calc _ < ε / 2 + ε / 2 := add_lt_add n4 n6
      _ = ε := add_halves ε)

end IGBlueprint.Lib.N13_1Fin
