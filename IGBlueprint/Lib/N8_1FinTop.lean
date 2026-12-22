import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 8.1: convergence of charts and of arcs

`CC f g`: the maps `f n` converge to `g` uniformly on the closed half-plane, in the form of continuous
convergence. It composes, it is the convergence of the codes `bk`, and it moves curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : CompactSpace BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Continuous convergence on the closed half-plane. -/
def CC (f : ℕ → SphereMap) (g : SphereMap) : Prop :=
  ∀ q ∈ closure half, Tendsto (fun y : ℕ × Sph => f y.1 y.2) (atTop ×ˢ 𝓝[closure half] q) (𝓝 (g q))

theorem CC.const {g : SphereMap} (h : ContinuousOn g (closure half)) : CC (fun _ => g) g :=
  fun q hq => (h q hq).tendsto.comp tendsto_snd

theorem CC.comp {f f' : ℕ → SphereMap} {g g' : SphereMap} (h : CC f g) (h' : CC f' g')
    (hm : ∀ n, MapsTo (f' n) (closure half) (closure half)) (hg : MapsTo g' (closure half) (closure half)) :
    CC (fun n => f n ∘ f' n) (g ∘ g') := by
  intro q hq
  refine (h (g' q) (hg hq)).comp (f := fun y : ℕ × Sph => (y.1, f' y.1 y.2))
    (tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨h' q hq, ?_⟩))
  have : ∀ᶠ y : ℕ × Sph in atTop ×ˢ 𝓝[closure half] q, y.2 ∈ closure half :=
    tendsto_snd.eventually self_mem_nhdsWithin
  exact this.mono fun y hy => hm _ hy

theorem CC.congr {f f' : ℕ → SphereMap} {g g' : SphereMap} (h : CC f g)
    (hf : ∀ᶠ n in atTop, EqOn (f' n) (f n) (closure half)) (hg : EqOn g' g (closure half)) :
    CC f' g' := by
  intro q hq
  rw [hg hq]
  refine (h q hq).congr' ?_
  filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually self_mem_nhdsWithin] with y h1 h2
  exact (h1 h2).symm

theorem CC.at {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g) {p : ℕ → Sph} {q : Sph}
    (hp : Tendsto p atTop (𝓝 q)) (hm : ∀ n, p n ∈ closure half) (hq : q ∈ closure half) :
    Tendsto (fun n => f n (p n)) atTop (𝓝 (g q)) :=
  (h q hq).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall hm⟩))

theorem CC.sub {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g) {ns : ℕ → ℕ}
    (hn : Tendsto ns atTop atTop) : CC (fun i => f (ns i)) g := fun q hq =>
  (h q hq).comp (f := fun y : ℕ × Sph => (ns y.1, y.2)) ((hn.comp tendsto_fst).prodMk tendsto_snd)

theorem cc_iff {F : ℕ → BankMap} {G : BankMap} :
    CC (fun n => fillChart (F n)) (fillChart G) ↔ Tendsto F atTop (𝓝 G) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  have key : ∀ q : BankDomain, Tendsto (fun y : ℕ × BankDomain => F y.1 y.2) (atTop ×ˢ 𝓝 q) (𝓝 (G q)) ↔
      Tendsto (fun y : ℕ × Sph => fillChart (F y.1) y.2) (atTop ×ˢ 𝓝[closure half] (q : Sph))
        (𝓝 (fillChart G q)) := by
    intro q
    have h1 : 𝓝[closure half] (q : Sph) = map ((↑) : BankDomain → Sph) (𝓝 q) :=
      (map_nhds_subtype_val q).symm
    have h2 : (atTop : Filter ℕ) ×ˢ map ((↑) : BankDomain → Sph) (𝓝 q) =
        map (fun y : ℕ × BankDomain => (y.1, (y.2 : Sph))) (atTop ×ˢ 𝓝 q) := by
      have := prod_map_map_eq (f₁ := (atTop : Filter ℕ)) (f₂ := 𝓝 q) (m₁ := id)
        (m₂ := ((↑) : BankDomain → Sph))
      rw [map_id] at this
      exact this
    rw [h1, h2, tendsto_map'_iff, fill_at G q.2]
    refine tendsto_congr fun y => ?_
    exact (fill_at (F y.1) y.2.2).symm
  rw [Metric.tendstoLocallyUniformly_iff]
  constructor
  · intro h ε hε q
    have h1 := (key q).2 (h q q.2)
    have h2 : Tendsto (fun y : ℕ × BankDomain => dist (G y.2) (F y.1 y.2)) (atTop ×ˢ 𝓝 q) (𝓝 0) := by
      have h3 : Tendsto (fun y : ℕ × BankDomain => G y.2) (atTop ×ˢ 𝓝 q) (𝓝 (G q)) :=
        (G.continuous.tendsto q).comp tendsto_snd
      simpa using h3.dist h1
    have h3 := h2.eventually (gt_mem_nhds hε)
    obtain ⟨u, hu, v, hv, huv⟩ := (eventually_prod_iff.1 h3)
    exact ⟨_, hv, hu.mono fun n hn y hy => huv hn hy⟩
  · intro h q hq
    refine (key ⟨q, hq⟩).1 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨t, ht, h1⟩ := h (ε / 2) (half_pos hε) ⟨q, hq⟩
    have h2 : ∀ᶠ x in 𝓝 (⟨q, hq⟩ : BankDomain), dist (G x) (G ⟨q, hq⟩) < ε / 2 :=
      (G.continuous.tendsto _).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [(h1.prod_mk (h2.and ht))] with y hy
    obtain ⟨h3, h4, h5⟩ := hy
    calc dist (F y.1 y.2) (G ⟨q, hq⟩) ≤ dist (F y.1 y.2) (G y.2) + dist (G y.2) (G ⟨q, hq⟩) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h3 _ h5) h4
      _ = ε := add_halves ε

theorem CC.bk {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g)
    (hf : ∀ n, ContinuousOn (f n) (closure half)) (hg : ContinuousOn g (closure half)) :
    Tendsto (fun n => bk (f n)) atTop (𝓝 (bk g)) :=
  cc_iff.1 (h.congr (.of_forall fun n => fill_bk (hf n)) (fill_bk hg))

/-- Curves converge under converging charts. -/
theorem CC.map {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g)
    (hf : ∀ n, ContinuousOn (f n) (closure half)) (hg : ContinuousOn g (closure half))
    {c : ℕ → Curve} {a : Curve} (hc : Tendsto c atTop (𝓝 a)) (hs : ∀ n, (c n).trace ⊆ closure half)
    (ha : a.trace ⊆ closure half) : Tendsto (fun n => (c n).map (f n)) atTop (𝓝 (a.map g)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h1 : Tendsto (fun n => (c n).map g) atTop (𝓝 (a.map g)) :=
    (N17_2Chart.continuousOn_map hK hg a ha).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc, .of_forall hs⟩)
  have h2 := Metric.tendsto_nhds.1 (h.bk hf hg)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε), h2 (ε / 4) (by positivity)]
    with n h3 h4
  have h5 : dist ((c n).map (f n)) ((c n).map g) ≤ Real.pi / 2 * (ε / 4) := by
    rw [N17_2Chart.map_eq hK (hs n) (hf n), N17_2Chart.map_eq hK (hs n) hg, CurveBorel.dist_ofRaw]
    refine (CurveBorel.matchCost_le_dist _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (ContinuousMap.dist_le (by positivity)).2 fun u => ?_
    have h6 := (ContinuousMap.dist_apply_le_dist (f := N8_1Fin.bk (f n)) (g := N8_1Fin.bk g)
      ⟨(c n).rep u, hs n (N17_2Chart.rep_mem_trace _ u)⟩).trans h4.le
    rwa [bk_eq (hf n), bk_eq hg] at h6
  calc dist ((c n).map (f n)) (a.map g) ≤ _ + _ := dist_triangle _ ((c n).map g) _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h5.trans (by nlinarith [Real.pi_le_four])) h3
    _ = ε := add_halves ε

theorem tendsto_join {a b : ℕ → Curve} {a' b' : Curve} (ha : Tendsto a atTop (𝓝 a'))
    (hb : Tendsto b atTop (𝓝 b')) (h : ∀ n, (a n).finish = (b n).start) (h' : a'.finish = b'.start) :
    Tendsto (fun n => (a n).join (b n)) atTop (𝓝 (a'.join b')) := by
  rw [tendsto_iff_dist_tendsto_zero] at ha hb ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => CurveMeas.dist_join_le (h n) h') ?_
  simpa using ha.max hb

open N17_2Chart (aff)

/-- Affine charts with converging coefficients. -/
theorem cc_aff {a b : ℕ → ℝ} {a' b' : ℝ} (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b'))
    (ha' : 0 < a') : CC (fun n => aff (a n) (b n)) (aff a' b') := by
  have hpos : ∀ᶠ n in atTop, a' / 2 < a n := ha.eventually (lt_mem_nhds (by linarith))
  have hbd : ∀ᶠ n in atTop, |b n| < |b'| + 1 := hb.abs.eventually (gt_mem_nhds (by linarith))
  intro q hq
  refine Tendsto.mono_left ?_ (prod_mono le_rfl nhdsWithin_le_nhds)
  induction q using OnePoint.rec with
  | coe z =>
    have h1 : Tendsto (fun y : ℕ × ℂ => ((a y.1 : ℝ) : ℂ) * y.2 + ((b y.1 : ℝ) : ℂ)) (atTop ×ˢ 𝓝 z)
        (𝓝 ((a' : ℂ) * z + b')) :=
      ((((Complex.continuous_ofReal.tendsto _).comp ha).comp tendsto_fst).mul tendsto_snd).add
        (((Complex.continuous_ofReal.tendsto _).comp hb).comp tendsto_fst)
    have h2 := (OnePoint.continuous_coe.tendsto ((a' : ℂ) * z + b')).comp h1
    rw [OnePoint.nhds_coe_eq]
    have h3 : (atTop : Filter ℕ) ×ˢ map ((↑) : ℂ → Sph) (𝓝 z) =
        map (fun y : ℕ × ℂ => (y.1, (y.2 : Sph))) (atTop ×ˢ 𝓝 z) := by
      have := prod_map_map_eq (f₁ := (atTop : Filter ℕ)) (f₂ := 𝓝 z) (m₁ := id)
        (m₂ := ((↑) : ℂ → Sph))
      rw [map_id] at this
      exact this
    rw [h3, tendsto_map'_iff]
    exact h2
  | infty =>
    show Tendsto _ _ (𝓝 (OnePoint.infty : Sph))
    rw [OnePoint.nhds_infty_eq, prod_sup, tendsto_sup]
    constructor
    · have h3 : (atTop : Filter ℕ) ×ˢ map ((↑) : ℂ → Sph) (coclosedCompact ℂ) =
          map (fun y : ℕ × ℂ => (y.1, (y.2 : Sph))) (atTop ×ˢ coclosedCompact ℂ) := by
        have := prod_map_map_eq (f₁ := (atTop : Filter ℕ)) (f₂ := coclosedCompact ℂ) (m₁ := id)
          (m₂ := ((↑) : ℂ → Sph))
        rw [map_id] at this
        exact this
      rw [h3, tendsto_map'_iff]
      refine Tendsto.mono_right ?_ le_sup_left
      refine (tendsto_map (f := ((↑) : ℂ → Sph)) (x := coclosedCompact ℂ)).comp
        (f := fun y : ℕ × ℂ => ((a y.1 : ℝ) : ℂ) * y.2 + ((b y.1 : ℝ) : ℂ)) ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      have h4 : Tendsto (fun y : ℕ × ℂ => a' / 2 * ‖y.2‖ + -(|b'| + 1))
          (atTop ×ˢ Bornology.cobounded ℂ) atTop :=
        tendsto_atTop_add_const_right _ _
          ((tendsto_norm_cobounded_atTop.comp tendsto_snd).const_mul_atTop (by linarith))
      refine tendsto_atTop_mono' _ ?_ h4
      filter_upwards [tendsto_fst.eventually hpos, tendsto_fst.eventually hbd] with y h5 h6
      have h7 : ‖((a y.1 : ℝ) : ℂ) * y.2‖ = a y.1 * ‖y.2‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h8 : ‖((b y.1 : ℝ) : ℂ)‖ = |b y.1| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h9 := norm_sub_norm_le (((a y.1 : ℝ) : ℂ) * y.2) (-((b y.1 : ℝ) : ℂ))
      rw [norm_neg, sub_neg_eq_add, h7, h8] at h9
      have h10 : a' / 2 * ‖y.2‖ ≤ a y.1 * ‖y.2‖ :=
        mul_le_mul_of_nonneg_right h5.le (norm_nonneg _)
      linarith
    · rw [prod_pure, tendsto_map'_iff]
      refine Tendsto.mono_right ?_ le_sup_right
      exact tendsto_pure.2 (.of_forall fun n => rfl)

end IGBlueprint.Lib.N8_1Fin
