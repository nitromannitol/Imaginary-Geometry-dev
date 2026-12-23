import IGBlueprint.Lib.N79_1CloChg
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N33_1FinBd

/-!
# Step 1b of 79.1, `BaseStep`: a flow line in shifted boundary data

If the data `b'` are the data `b`, shifted by `t` and raised by `e`, then the same map of the field carries the law of `b` to the law of `b'`
(`shift_law`), and the lines of `b'` are the lines of `b` with the angle `θ + e/χ`, shifted (`shift_line`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR heights_value)
open IGBlueprint.Lib.N79_1Clo (moved_law ready_iff_lims)

attribute [-instance] curveTopology

/-- The map of the field for the shift `t` and the height `e`. -/
def shiftField (t e : ℝ) : HField → HField := pullAdd hWin (fun z => z + (t : ℂ)) (fun _ => e)

theorem add_diff (t : ℝ) (S : Set ℂ) : DifferentiableOn ℂ (fun z : ℂ => z + (t : ℂ)) S := (differentiable_id.add_const _).differentiableOn
theorem add_inj (t : ℝ) (S : Set ℂ) : InjOn (fun z : ℂ => z + (t : ℂ)) S := (add_left_injective _).injOn
theorem add_maps (t : ℝ) : MapsTo (fun z : ℂ => z + (t : ℂ)) (points hWin) (points hWin) := fun z hz => by
  have h : 0 < z.im := hz
  show 0 < (z + (t : ℂ)).im
  simpa using h

theorem add_conf (t : ℝ) : IsConformalBijection (fun z : ℂ => z + (t : ℂ)) (points hWin) (points hWin) :=
  ⟨add_diff t _, add_maps t, add_inj t _, fun z hz => ⟨z - t, by
    have h : 0 < z.im := hz
    show 0 < (z - (t : ℂ)).im
    simpa using h, by simp⟩⟩

theorem shift_meas (t e : ℝ) : Measurable (shiftField t e) := N9_5Fin.meas_pull (add_conf t) continuousOn_const

/-- `b'` is `b` shifted by `t` and raised by `e`. -/
def Shifted (b b' : Steps) (t e : ℝ) : Prop := ∀ x, x ∉ b'.changes → x + t ∉ b.changes → b'.value x = b.value (x + t) + e

variable {b b' : Steps} {t e k x θ : ℝ}

theorem shift_law (hb : b.valid) (hb' : b'.valid) (h : Shifted b b' t e) : HasLawOn b.law (shiftField t e) b'.law := by
  refine ⟨(shift_meas t e).aemeasurable, ?_⟩
  obtain ⟨p1, ⟨B, p2⟩, p3⟩ := N25_6Fin.mean_spec hb
  obtain ⟨q1, q2, q3⟩ := N25_6Fin.mean_spec hb'
  have hc : ContinuousOn b.mean (points hWin) := fun z hz => (p1 z hz).1.continuousAt.continuousWithinAt
  refine (N9_5Fin.pull_law N37_3.hWin_adm N37_3.hWin_adm (add_conf t) hc continuousOn_const).trans ?_
  refine N79_2.gffLaw_congr ?_
  have hS : ((b'.changes : Set ℝ) ∪ (fun x => x + t) ⁻¹' b.changes).Finite :=
    b'.changes.finite_toSet.union (b.changes.finite_toSet.preimage (add_left_injective t).injOn)
  refine Impl.eqOn_of_isBoundedHarmonicExtension (g := b'.value) hS ⟨q1, q2, fun x hx => q3 x fun h' => hx (Or.inl h')⟩ ⟨fun z hz => ?_, ?_, fun x hx => ?_⟩
  · have a1 : AnalyticAt ℂ (fun w : ℂ => w + (t : ℂ)) z := analyticAt_id.add analyticAt_const
    have a2 : InnerProductSpace.HarmonicAt b.mean ((fun w : ℂ => w + (t : ℂ)) z) := p1 _ (add_maps t hz)
    exact (N4_1.harmonicAt_comp (m := b.mean) (f := fun w : ℂ => w + (t : ℂ)) (z := z) a2 a1).add (InnerProductSpace.harmonicAt_const _)
  · exact ⟨B + |e|, fun z hz => (abs_add_le _ _).trans (add_le_add (p2 _ (add_maps t hz)) le_rfl)⟩
  · rw [mem_union, not_or] at hx
    rw [h x hx.1 hx.2]
    refine Tendsto.add ?_ tendsto_const_nhds
    refine (p3 (x + t) hx.2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => add_maps t hz⟩)
    have h1 : Continuous fun z : ℂ => z + (t : ℂ) := by fun_prop
    have h2 := h1.tendsto (x : ℂ)
    rw [← Complex.ofReal_add] at h2
    exact h2.mono_left nhdsWithin_le_nhds

theorem shift_lims (hb : b.valid) (hb' : b'.valid) (h : Shifted b b' t e) (x : ℝ) :
    limL b'.value x = limL b.value (x + t) + e ∧ limR b'.value x = limR b.value (x + t) + e := by
  have hc : Tendsto (fun z : ℝ => z + t) (𝓝 x) (𝓝 (x + t)) := (continuous_id.add continuous_const).tendsto x
  constructor
  · have h1 : Tendsto (fun z : ℝ => z + t) (𝓝[<] x) (𝓝[<] (x + t)) := tendsto_nhdsWithin_iff.2
      ⟨hc.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => add_lt_add_left (show z < x from hz) t⟩
    refine limL_eq ?_
    filter_upwards [eventually_limL hb' x, h1.eventually (eventually_limL hb (x + t))] with z a1 a2
    rw [h z a1.1 a2.1, a2.2]
  · have h1 : Tendsto (fun z : ℝ => z + t) (𝓝[>] x) (𝓝[>] (x + t)) := tendsto_nhdsWithin_iff.2
      ⟨hc.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => add_lt_add_left (show x < z from hz) t⟩
    refine limR_eq ?_
    filter_upwards [eventually_limR hb' x, h1.eventually (eventually_limR hb (x + t))] with z a1 a2
    rw [h z a1.1 a2.1, a2.2]

theorem chi_ne (hk : flowing k) : chi k ≠ 0 := (N43_1Fin.chi_pos hk).ne'

theorem shift_angle (hk : flowing k) (θ e : ℝ) : (θ + e / chi k) * chi k = e + θ * chi k := by
  rw [add_mul, div_mul_cancel₀ _ (chi_ne hk), add_comm]

theorem shift_ready (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (h : Shifted b b' t e) :
    (b'.word k x θ).ready ↔ (b.word k (x + t) (θ + e / chi k)).ready := by
  rw [ready_iff_lims hk.1 hb', ready_iff_lims hk.1 hb, (shift_lims hb hb' h x).1, (shift_lims hb hb' h x).2, shift_angle hk, ← add_assoc, ← add_assoc]

/-- The two words give the same pair of path and field. -/
theorem shift_paired (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (h : Shifted b b' t e) :
    paired k (b'.word k x θ) = paired k (b.word k (x + t) (θ + e / chi k)) := by
  refine N33_1FinBd.paired_eq_of_heights hk.1 (N5_2.word_ordered _ _ _ _) (N5_2.word_ordered _ _ _ _)
    (S := {0} ∪ (fun y => y + x) ⁻¹' b'.changes ∪ (fun y => y + (x + t)) ⁻¹' b.changes)
    (((finite_singleton 0).union (b'.changes.finite_toSet.preimage (add_left_injective x).injOn)).union
      (b.changes.finite_toSet.preimage (add_left_injective (x + t)).injOn)) fun y hy => ?_
  rw [mem_union, mem_union, not_or, not_or] at hy
  have h1 : y + x ∉ b'.changes := hy.1.2
  have h2 : y + (x + t) ∉ b.changes := hy.2
  rw [heights_value hk.1 hb' x θ hy.1.1 h1, heights_value hk.1 hb _ _ hy.1.1 h2, shift_angle hk, h _ h1 (by rwa [add_assoc]), add_assoc y x t]
  ring

/-- **The lines of the shifted data.** -/
theorem shift_line (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (h : Shifted b b' t e) (hr : (b'.word k x θ).ready) :
    ∀ᵐ g ∂b.law, b'.line k x θ (shiftField t e g) = (b.line k (x + t) (θ + e / chi k) g).map (translate ((-t : ℝ) : ℂ)) := by
  have hr2 := (shift_ready hk hb hb' h).1 hr
  have hl := moved_law hk hb hr2
  set w := b.word k (x + t) (θ + e / chi k) with hw
  have h1 : ∀ᵐ G ∂w.field k, graphPath k (b'.word k x θ) G = graphPath k w G := by
    have a1 := (N15_6.fieldGraph_graphPath hk.1 hr2.1).2
    have a2 := (N15_6.fieldGraph_graphPath hk.1 hr.1).2
    rw [shift_paired hk hb hb' h] at a2
    rw [← N37_3.paired_snd hk.1 (show w.ordered from hr2.1)]
    have := N18_1Fin.isProb_paired hk.1 hr2.1
    have s1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    refine IGBlueprint.Lib.N79_1Image.ae_map_of_standard measurable_snd.aemeasurable ?_
    filter_upwards [a1, a2] with z z1 z2
    rw [z1, z2]
  rw [← hl.2] at h1
  filter_upwards [ae_of_ae_map hl.1 h1] with g hg
  have e1 : pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => θ * chi k) (shiftField t e g) =
      pullAdd hWin (fun z : ℂ => z + ((x + t : ℝ) : ℂ)) (fun _ => (θ + e / chi k) * chi k) g := by
    unfold shiftField
    rw [N4_6FieldCompose.pullAdd_comp (add_diff t _) (add_inj t _) (add_maps t) continuousOn_const (add_diff x _) (add_inj x _) (add_maps x)
      continuousOn_const]
    refine N79_1PosSta.pull_congr (fun z _ => ?_) (fun z _ => (shift_angle hk θ e).symm) g
    show z + (x : ℂ) + (t : ℂ) = _
    push_cast; ring
  show (graphPath k (b'.word k x θ) (pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => θ * chi k) (shiftField t e g))).map (translate x) =
    ((graphPath k w (pullAdd hWin (fun z : ℂ => z + ((x + t : ℝ) : ℂ)) (fun _ => (θ + e / chi k) * chi k) g)).map (translate ((x + t : ℝ) : ℂ))).map _
  rw [e1, hg]
  rw [N73_1Fin.map_map_univ _ (N30_2Trace.continuous_translate _) (N30_2Trace.continuous_translate _)]
  congr 1
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + (x : ℂ)) = pt (z + ((x + t : ℝ) : ℂ) + ((-t : ℝ) : ℂ))
    congr 1; push_cast; ring

end IGBlueprint.Lib.N79_1RulBas
