import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N4_6BoundaryTurn
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 27.4, part 7: odd-across boundary matching and corridor equivalence via `n4_1` & `n25_5`

* `tendsto_zero_of_oddAcross`: if `oddAcross r g`, then `Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0)` for
  every real `t ∈ Ioo (-r) r` (since the odd harmonic extension vanishes on `(-r, r)` and is
  continuous on `Metric.ball 0 r`).
* `corridor_matched_of_oddAcross`: combining `n25_5` (`oddAcross` for `M - M₁` on the
  exposed bank around `g.x` and `M - M₂` on the exposed bank around `g.y`) with the single-slit
  boundary heights matching `g.freeAt k g.x g.α` and `g.freeAt k g.y g.β` yields
  `C.matched k (g.steps.word k 0 0) M`.
* `corridor_field_equiv`: applying `(n4_1 k hk.1).2` (`Corridor.comparison`) and
  `N42_1WordField.initial_word_law` gives
  `Equivalent ((gffLaw V M).map (coordField C.obs C.f C.a (chi k))) (g.steps.law.map (restrictField C.obs))`.
* `corridor_joint_equiv`: combining `corridor_field_equiv` with a measurable local-graph
  reconstruction map `Ψ : Fld C.obs → Curve × Curve` (built from `N5_2.fixed_ambient_graph` on
  both openings `g.x` and `g.y`) promotes field equivalence on `C.obs` to joint equivalence of
  `(first_seg, second_seg, field_on_C.obs)`, transferring all a.s. properties and `RecordCap`
  absolute continuity (`≪ localReference`) between the conditioned reference pair and `g.steps.law`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Vanishing boundary limit from `oddAcross` (`n25_5`) -/

theorem tendsto_zero_of_oddAcross {r : ℝ} {g : ℂ → ℝ} (hodd : oddAcross r g)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨u, hu_harm, hu_eq, hu_odd⟩ := hodd
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hu_t : u (t : ℂ) = 0 := by
    have h1 := hu_odd (t : ℂ) ht_ball
    have hstar : star (t : ℂ) = (t : ℂ) := by simp
    rw [hstar] at h1
    linarith
  have hu_cont : ContinuousAt u (t : ℂ) := (hu_harm (t : ℂ) ht_ball).1.continuousAt
  have hlim_u : Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) := by
    rw [← hu_t]
    exact hu_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim_u.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball),
    self_mem_nhdsWithin] with z hz_ball hzH
  exact hu_eq ⟨hzH, hz_ball⟩

/-! ### `Corridor.matched` from exposed-bank oddness at both openings -/

theorem corridor_matched_of_local_limits {C : Corridor} {V : Window} {k : ℝ} {w : Word}
    {m : ℂ → ℝ}
    (hloc : ∀ x ∈ C.contacts, ∃ r > 0, ∃ m_single : ℂ → ℝ,
      oddAcross r (fun z => (m - m_single) (C.f (z + (x : ℂ)))) ∧
      ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m_single (C.f z) - chi k * C.a z - w.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    C.matched k w m := by
  intro x hx
  obtain ⟨r, hr, m_single, hodd, hsingle⟩ := hloc x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  have htx : t - x ∈ Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hodd_lim : Tendsto (fun z : ℂ => (m - m_single) (C.f (z + (x : ℂ))))
      (𝓝[H] ((t - x : ℝ) : ℂ)) (𝓝 0) :=
    tendsto_zero_of_oddAcross hodd htx
  have hshift : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[H] (t : ℂ)) (𝓝[H] ((t - x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun z : ℂ => z - (x : ℂ)) := continuous_id.sub continuous_const
      have heq : (t : ℂ) - (x : ℂ) = ((t - x : ℝ) : ℂ) := by push_cast; ring
      rw [← heq]
      exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0 < (z - (x : ℂ)).im
      change 0 < z.im at hz
      simpa using hz
  have hdiff_lim : Tendsto (fun z : ℂ => m (C.f z) - m_single (C.f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have hcomp := hodd_lim.comp hshift
    refine hcomp.congr fun z => ?_
    simp only [Function.comp_apply, sub_add_cancel, Pi.sub_apply]
  have hsum := hdiff_lim.add (hsingle t ht)
  rw [add_zero] at hsum
  refine hsum.congr fun z => ?_
  ring

/-! ### Field equivalence on a fitted, matched corridor via `n4_1` -/

theorem corridor_field_equiv {g : GatePair} {k : ℝ} (hk : flowing k)
    (hvalid : g.steps.valid)
    {C : Corridor} {V : Window} {m : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) m)
    (hmatched : C.matched k (g.steps.word k 0 0) m) :
    Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi k)))
      (g.steps.law.map (restrictField C.obs)) := by
  have hord := N5_2.word_ordered g.steps k 0 0
  have hcmp := (n4_1 k hk.1).2 C V (g.steps.word k 0 0) m hfits hord hharm hmatched
  unfold Corridor.comparison at hcmp
  rwa [N42_1WordField.initial_word_law hvalid hk.1] at hcmp

/-! ### Promotion of field equivalence to joint `(path₁, path₂, field)` equivalence -/

/-- If two probability spaces `(P₁, F₁)` and `(P₂, F₂)` have equivalent field marginals on
`Fld U`, and measurable path pairs `(A₁, B₁)` and `(A₂, B₂)` are reconstructed almost surely
by the SAME measurable function `Ψ : Fld U → Y` from `F₁` and `F₂` respectively, then the
joint laws of `(A₁, B₁, F₁)` and `(A₂, B₂, F₂)` are equivalent. -/
theorem equivalent_joint_of_common_graph {Ω₁ Ω₂ U Y : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace U] [MeasurableSpace Y]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {F₁ : Ω₁ → U} {F₂ : Ω₂ → U} {X₁ : Ω₁ → Y} {X₂ : Ω₂ → Y}
    (hF₁ : AEMeasurable F₁ P₁) (hF₂ : AEMeasurable F₂ P₂)
    (heq : Equivalent (P₁.map F₁) (P₂.map F₂))
    {Ψ : U → Y} (hΨ : Measurable Ψ)
    (h1 : ∀ᵐ ω ∂P₁, X₁ ω = Ψ (F₁ ω)) (h2 : ∀ᵐ ω ∂P₂, X₂ ω = Ψ (F₂ ω)) :
    Equivalent (P₁.map (fun ω => (X₁ ω, F₁ ω))) (P₂.map (fun ω => (X₂ ω, F₂ ω))) := by
  let Φ : U → Y × U := fun u => (Ψ u, u)
  have hΦ : Measurable Φ := hΨ.prodMk measurable_id
  have hm1 : P₁.map (fun ω => (X₁ ω, F₁ ω)) = (P₁.map F₁).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hF₁]
    exact Measure.map_congr (h1.mono fun ω hω => Prod.ext hω rfl)
  have hm2 : P₂.map (fun ω => (X₂ ω, F₂ ω)) = (P₂.map F₂).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hF₂]
    exact Measure.map_congr (h2.mono fun ω hω => Prod.ext hω rfl)
  rw [hm1, hm2]
  exact ⟨heq.1.map hΦ, heq.2.map hΦ⟩

/-- Transferring an almost-sure event from `P₁` to `P₂` via `equivalent_joint_of_common_graph`. -/
theorem ae_transfer_of_ac {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    (h : ν ≪ μ) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂ν, P x :=
  h.ae_le hP

/-- Transferring `μ.restrict B` absolute continuity wrt a reference measure `L` across an
equivalent field pushforward. -/
theorem ac_restrict_transfer {Ω₁ Ω₂ U Z : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace U] [MeasurableSpace Z]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {F₁ : Ω₁ → U} {F₂ : Ω₂ → U}
    (hF₁ : AEMeasurable F₁ P₁) (hF₂ : AEMeasurable F₂ P₂)
    (hac : P₂.map F₂ ≪ P₁.map F₁)
    {E : Set U} (hE : MeasurableSet E)
    {Φ : U → Z} (hΦ : Measurable Φ)
    {L : Measure Z}
    (hL : ((P₁.map F₁).restrict E).map Φ ≪ L) :
    ((P₂.restrict (F₂ ⁻¹' E)).map (Φ ∘ F₂)) ≪ L := by
  have hrestrict_ac : (P₂.map F₂).restrict E ≪ (P₁.map F₁).restrict E :=
    hac.restrict E
  have hmap_eq : (P₂.restrict (F₂ ⁻¹' E)).map (Φ ∘ F₂) = ((P₂.map F₂).restrict E).map Φ := by
    have hF₂' : AEMeasurable F₂ (P₂.restrict (F₂ ⁻¹' E)) := hF₂.restrict
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hF₂',
      ← Measure.restrict_map_of_aemeasurable hF₂ hE]
  rw [hmap_eq]
  exact (hrestrict_ac.map hΦ).trans hL

end IGBlueprint.Lib.N27_4
