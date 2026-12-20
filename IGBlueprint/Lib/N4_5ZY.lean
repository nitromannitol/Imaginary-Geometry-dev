import IGBlueprint.Lib.N4_5ZV
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N4_5I
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.GFF.LocalSets.Prop38Geom

/-! Normalized measurable Riemann maps on the components of a trace rooted on the real line. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ComplexOrder
open IGBlueprint

namespace IGBlueprint.Lib.N4_5ZY

open IGBlueprint.Lib.N4_5K

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- A chord avoids infinity before its last parameter on a measurable event. -/
theorem measurableSet_noPole_beforeEnd :
    MeasurableSet {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole} := by
  let K (n : ℕ) : Set (ℝ × ℝ) := Icc 0 (1 - 1 / ((n : ℝ) + 1)) ×ˢ {0}
  let E : Set (Sph × Sph) := ({pole} : Set Sph) ×ˢ univ
  have hK (n : ℕ) : IsCompact (K n) := isCompact_Icc.prod isCompact_singleton
  have hE : IsClosed E := isClosed_singleton.prod isClosed_univ
  have e : {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole} =
      ⋂ n : ℕ, {c : Curve | ∃ z ∈ K n, (c.run z.1, c.run z.2) ∈ E}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h n ⟨z, hz, he⟩
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h z.1 ⟨hz.1.1, by linarith [hz.1.2]⟩ he.1
    · intro h t ht hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
      exact h n ⟨(t, 0), ⟨⟨ht.1, by linarith⟩, rfl⟩, ⟨hp, mem_univ _⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (N4_5I.meas_exists (hK n) hE).compl

/-- The rooted, pole-free-before-end condition holds along the chord law of every ready word. -/
theorem ae_rooted_noPole {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, c.run 0 = pt 0 ∧ ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := by
  have hm : MeasurableSet {c : Curve |
      c.run 0 = pt 0 ∧ ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole} :=
    (N1_1.measurable_run 0 (measurableSet_singleton (pt 0))).inter
      measurableSet_noPole_beforeEnd
  have hS := N2_6.isStageLaw_stageLaw hk.1 hw.1
  obtain ⟨e, X, ⟨-, -, hfg⟩, hX, hlaw⟩ := hS
  have hsim := n2_8 k w hk hw
  rw [← hlaw] at hsim
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]
    exact PathMeasurable.aemeasurable_path hk.1 hw.1
  unfold chordal
  rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpath hX,
    ae_map_iff (hpath.comp_aemeasurable hX) hm]
  filter_upwards [hfg, ae_of_ae_map hX hsim] with ω hω hs
  refine ⟨by simpa [Function.comp_apply, Curve.start, realPt] using N4_3Start.path_start hω.2, ?_⟩
  intro t ht hp
  have htop := N4_5ZE.life_top_of_pole hω.2 ⟨t, ⟨ht.1, ht.2.le⟩, hp⟩
  have hg := N4_5I.path_good hω.2 hs htop
  exact ht.2.ne (hg.1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hg.2.2.1.symm))

private theorem preconnected_finiteTrace (c : Curve)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    IsPreconnected c.finiteTrace := by
  classical
  let T : Set ℝ := if c.run 1 = pole then Ico 0 1 else Icc 0 1
  have hT : T ⊆ Icc 0 1 := by
    dsimp [T]
    split <;> first | exact Ico_subset_Icc_self | exact Subset.rfl
  have hne : ∀ t ∈ T, c.run t ≠ pole := by
    intro t ht
    have ht' := hT ht
    by_cases h : t = 1
    · subst t
      intro he
      simpa only [T, if_pos he, mem_Ico, lt_irrefl, and_false] using ht
    · exact hfin t ⟨ht'.1, lt_of_le_of_ne ht'.2 h⟩
  have hcon : IsPreconnected T := by
    dsimp [T]
    split
    · exact isPreconnected_Ico
    · exact isPreconnected_Icc
  have hc : ContinuousOn (value ∘ c.run) T := by
    intro t ht
    exact (N4_5.continuousAt_value (hne t ht)).comp_continuousWithinAt
      (N17_2Window.continuous_run c).continuousWithinAt
  have e : (value ∘ c.run) '' T = c.finiteTrace := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change pt (value (c.run t)) ∈ c.trace
      rw [N4_5.pt_value' (hne t ht)]
      exact ⟨t, hT ht, rfl⟩
    · rintro ⟨t, ht, htz⟩
      have htz' : c.run t ≠ pole := by rw [htz]; exact OnePoint.coe_ne_infty z
      have htT : t ∈ T := by
        dsimp [T]
        split
        · rename_i he
          exact ⟨ht.1, lt_of_le_of_ne ht.2 fun h => htz' (by rw [h, he])⟩
        · exact ht
      exact ⟨t, htT, by change value (c.run t) = z; rw [htz]; rfl⟩
  rw [← e]
  exact hcon.image _ hc

/-- Every component off a trace rooted on the real line is simply connected, for finite or
infinite lifetime. A trace may visit infinity at its last parameter. -/
theorem simplyConnected_component (c : Curve) (hc : c.run 0 = pt 0)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    {x : ℂ} (hx : x ∈ (offTr c : Set ℂ)) :
    IsSimplyConnected (connectedComponentIn (offTr c : Set ℂ) x) := by
  have h0 : (0 : ℂ) ∈ c.finiteTrace := ⟨0, ⟨le_rfl, zero_le_one⟩, hc⟩
  have hR : IsPreconnected {z : ℂ | z.im = 0} :=
    (convex_hyperplane (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected
  have hpre := (preconnected_finiteTrace c hfin).union 0 h0 (by simp) hR
  exact InteractingSLE.LocalSets.isSimplyConnected_connectedComponentIn_compl
    (offTr c).isOpen (InteractingSLE.LocalSets.not_isBounded_of_isPreconnected_union_real hpre) hx

/-- An observable family of rooted traces admits jointly measurable normalized maps onto their
components about a fixed point, on a sample space where that point is off every trace. -/
theorem exists_normalized_component_map {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve}
    (hc : Measurable c) (h0 : ∀ ω, (c ω).run 0 = pt 0)
    (hfin : ∀ ω, ∀ t ∈ Ico (0 : ℝ) 1, (c ω).run t ≠ pole)
    (x : ℂ) (hx : ∀ ω, x ∈ (offTr (c ω) : Set ℂ)) :
    ∃ F : Ω → ℂ → ℂ,
      (∀ ω, SupercriticalConformalCovariance.IsConformalBijection (F ω) (ball 0 1)
          (connectedComponentIn (offTr (c ω) : Set ℂ) x) ∧
        F ω 0 = x ∧ 0 < deriv (F ω) 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Measurable fun ω => F ω z) ∧
      Measurable fun p : Ω × ball (0 : ℂ) 1 => F p.1 p.2 := by
  apply InteractingSLE.exists_measurable_normalizedRiemannMap
  · exact fun ω => (offTr (c ω)).isOpen.connectedComponentIn
  · exact fun ω => isConnected_connectedComponentIn_iff.2 (hx ω)
  · exact fun ω => simplyConnected_component (c ω) (h0 ω) (hfin ω) (hx ω)
  · intro ω he
    have hy : (-Complex.I : ℂ) ∈ connectedComponentIn (offTr (c ω) : Set ℂ) x := he ▸ mem_univ _
    have him : 0 < (-Complex.I : ℂ).im :=
      offTr_sub (c ω) (connectedComponentIn_subset _ _ hy)
    norm_num at him
  · exact fun ω => mem_connectedComponentIn (hx ω)
  · intro z r
    exact hc (N4_5ZV.measurableSet_closedBall_subset_component x z r)

end IGBlueprint.Lib.N4_5ZY
