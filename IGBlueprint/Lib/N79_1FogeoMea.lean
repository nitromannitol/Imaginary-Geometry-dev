import IGBlueprint.Lib.N79_1FogeoInn
import IGBlueprint.Lib.N30_4FinSMeB
import IGBlueprint.Lib.N29_2TipLogRead

/-!
# `GeoStep` of 79.1, part 12: the clock and the coordinate are measurable

`zero_meas`: the event that a continuous family has a zero in a compact set is measurable. `tm_meas`: the clock is measurable.
`ext_meas`: the event that a random point is outside the stub is measurable, and so is its coordinate there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N21_3 (GoodRay puncDisc jCoord_chart chart_jCoord jCoord_mem chart_spec)

variable {Ω : Type} [MeasurableSpace Ω]

open Classical in
theorem ray_U (t : ℝ) : Measurable fun e : PlaneRay => e.U t :=
  (measurable_pi_apply t).comp (measurable_fst.comp
    (comap_measurable fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))))

open Classical in
theorem ray_X (t : ℝ) : Measurable fun e : PlaneRay => e.X t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp
    (comap_measurable fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)))))

open Classical in
theorem ray_eta (t : ℝ) : Measurable fun e : PlaneRay => e.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (comap_measurable fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))))))

/-- **Zeros of a continuous family in a compact set.** -/
theorem zero_meas {X : Type} [PseudoMetricSpace X] [SecondCountableTopology X] {K : Set X} (hK : IsCompact K) {f : Ω → X → ℝ}
    (hc : ∀ ω, Continuous (f ω)) (h0 : ∀ ω x, 0 ≤ f ω x) (hm : ∀ x, Measurable fun ω => f ω x) :
    MeasurableSet {ω | ∃ x ∈ K, f ω x = 0} := by
  obtain ⟨d, hdK, hd, hdd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have h1 : {ω | ∃ x ∈ K, f ω x = 0} = ⋂ m : ℕ, ⋃ x ∈ d, {ω | f ω x < 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, h2⟩ m
      have h3 : {y | f ω y < 1 / ((m : ℝ) + 1)} ∈ 𝓝 x := (hc ω).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rw [h2]; positivity))
      obtain ⟨y, hy, hyd⟩ := mem_closure_iff_nhds.1 (hdd hx) _ h3
      exact ⟨y, hyd, hy⟩
    · intro h2
      obtain ⟨y, hy, -⟩ := h2 0
      obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨y, hdK hy⟩ (hc ω).continuousOn
      refine ⟨x, hx, le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h0 ω x)⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hz, h3⟩ := h2 m
      rw [zero_add]
      exact ((hmin (hdK hz)).trans_lt h3).trans hm
  rw [h1]
  exact MeasurableSet.iInter fun m => MeasurableSet.biUnion hd fun x _ => measurableSet_lt (hm x) measurable_const

section
variable {a b : Ω → ℝ → ℂ} (h : ∀ ω, Mid (a ω) (b ω)) (ha : ∀ t, Measurable fun ω => a ω t) (hb : ∀ t, Measurable fun ω => b ω t)
include h ha hb

theorem closing_after (x : ℝ) : MeasurableSet {ω | ∃ r ≥ x, Closing (a ω) (b ω) r} := by
  have h1 : {ω | ∃ r ≥ x, Closing (a ω) (b ω) r} = ⋃ N : ℕ, {ω | ∃ q ∈ Icc x (x + N) ×ˢ (Icc (-(N : ℝ)) 1 ×ˢ Icc (-(N : ℝ)) 1),
      ‖a ω q.2.1 - b ω q.1‖ + ‖deck 1 (a ω q.2.2) - b ω q.1‖ = 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨r, hr, s, hs, s', hs', e1, e2⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (max (r - x) (max (-s) (-s')))
      have h2 := (le_max_left _ _).trans hN
      have h3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      have h4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
      exact ⟨N, (r, s, s'), ⟨⟨hr, by linarith⟩, ⟨by linarith, hs⟩, ⟨by linarith, hs'⟩⟩, by simp [e1, e2]⟩
    · rintro ⟨N, ⟨r, s, s'⟩, ⟨hr, hs, hs'⟩, e1⟩
      have h2 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 e1
      exact ⟨r, hr.1, s, hs.2, s', hs'.2, sub_eq_zero.1 (norm_eq_zero.1 h2.1), sub_eq_zero.1 (norm_eq_zero.1 h2.2)⟩
  rw [h1]
  refine MeasurableSet.iUnion fun N => zero_meas (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun ω => ?_) (fun ω q => by positivity)
    fun q => ?_
  · have c1 := (h ω).la.cont
    have c2 := (h ω).lb.cont
    have c3 := ((h ω).da 1).cont
    have c4 : Continuous fun q : ℝ × ℝ × ℝ => deck 1 (a ω q.2.2) := c3.comp (continuous_snd.comp continuous_snd)
    have c5 : Continuous fun q : ℝ × ℝ × ℝ => a ω q.2.1 := c1.comp (continuous_fst.comp continuous_snd)
    have c6 : Continuous fun q : ℝ × ℝ × ℝ => b ω q.1 := c2.comp continuous_fst
    exact (c5.sub c6).norm.add (c4.sub c6).norm
  · have m1 : Measurable fun ω => deck 1 (a ω q.2.2) := (ha _).add_const _
    exact ((ha _).sub (hb _)).norm.add (m1.sub (hb _)).norm

theorem closing_ex : MeasurableSet {ω | ∃ r, Closing (a ω) (b ω) r} := by
  have h1 : {ω | ∃ r, Closing (a ω) (b ω) r} = ⋃ N : ℕ, {ω | ∃ r ≥ -(N : ℝ), Closing (a ω) (b ω) r} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (-r)
      exact ⟨N, r, by linarith, hr⟩
    · rintro ⟨N, r, -, hr⟩; exact ⟨r, hr⟩
  rw [h1]
  exact MeasurableSet.iUnion fun N => closing_after h ha hb _

/-- **The clock is measurable.** -/
theorem tm_meas (t : ℝ) : Measurable fun ω => tm (a ω) (b ω) t := by
  have hs : Measurable fun ω => sSup {r | Closing (a ω) (b ω) r} := by
    refine measurable_of_Ici fun x => ?_
    have h1 : (fun ω => sSup {r | Closing (a ω) (b ω) r}) ⁻¹' Ici x = {ω | ∃ r ≥ x, Closing (a ω) (b ω) r} ∪
        ({ω | ∃ r, Closing (a ω) (b ω) r}ᶜ ∩ {_ω | x ≤ 0}) := by
      ext ω
      by_cases h2 : ∃ r, Closing (a ω) (b ω) r
      · have h3 := (closing_closed (h ω)).csSup_mem h2 (closing_bdd (h ω))
        constructor
        · exact fun h4 => Or.inl ⟨_, h4, h3⟩
        · rintro (⟨r, hr, h4⟩ | h4)
          · exact (show x ≤ r from hr).trans (le_csSup (closing_bdd (h ω)) h4)
          · exact (h4.1 h2).elim
      · have h3 : {r | Closing (a ω) (b ω) r} = ∅ := eq_empty_of_forall_notMem fun r hr => h2 ⟨r, hr⟩
        constructor
        · intro h4
          have h4 : x ≤ sSup {r | Closing (a ω) (b ω) r} := h4
          rw [h3, Real.sSup_empty] at h4
          exact Or.inr ⟨h2, h4⟩
        · rintro (⟨r, -, h4⟩ | h4)
          · exact (h2 ⟨r, h4⟩).elim
          · show x ≤ sSup {r | Closing (a ω) (b ω) r}
            rw [h3, Real.sSup_empty]; exact h4.2
    rw [h1]
    exact (closing_after h ha hb x).union ((closing_ex h ha hb).compl.inter (MeasurableSet.const _))
  exact Measurable.ite (closing_ex h ha hb) (hs.add_const t) measurable_const

end

/-- **A random point outside the stub, and its coordinate.** -/
theorem ext_meas [StandardBorelSpace Ω] {e : Ω → PlaneRay} (he : Measurable e) (hf : ∀ ω, Fine (e ω)) {z : Ω → ℂ} (hz : Measurable z) :
    MeasurableSet {ω | z ω ∈ (e ω).exterior 1} ∧ ∃ g : Ω → ℂ, Measurable g ∧ ∀ ω, z ω ∈ (e ω).exterior 1 → g ω = (e ω).jCoord 1 (z ω) := by
  let T := {w : ℂ // w ∈ (puncDisc : Set ℂ)}
  have hT : StandardBorelSpace T := puncDisc.isOpen.measurableSet.standardBorel
  have hd : ∀ ω, reciprocalDisk ((e ω).trace 1) 1 ((e ω).inv 1) := fun ω => gen_disk (hf ω).gen 1
  have hc : ∀ ω, e ω ∈ N20_0.planeCont := fun ω =>
    ⟨⟨N28_1Fin.continuous_U (hf ω).gen, N28_1Fin.continuous_eta (hf ω).good⟩, N28_1Fin.continuous_X (hf ω).good⟩
  have hg : ∀ ω, GoodRay (e ω) := fun ω => ⟨(hf ω).log.cont, (hf ω).log.zero⟩
  set c : Ω × T → ℂ := fun q => localCoord ((e q.1).inv 1) q.2.1 with hcdef
  have hcm : Measurable c := (N30_4FinSMe.measurable_chart_point (default : Seed) (e := fun q : Ω × T => e q.1) (s := fun _ => 1) (he.comp measurable_fst)
    (fun q => hc q.1) measurable_const (fun q => hg q.1) (fun q => hd q.1) (w := fun q => q.2.1)
    (measurable_subtype_coe.comp measurable_snd) fun q => q.2.2).1
  have hΦ : MeasurableEmbedding fun q : Ω × T => (q.1, c q) := by
    refine (measurable_fst.prodMk hcm).measurableEmbedding ?_
    rintro ⟨ω, w⟩ ⟨ω', w'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : ω = ω' := h1
    have h3 := jCoord_chart (hd ω) w.2
    have h4 := jCoord_chart (hd ω) w'.2
    have h5 : w.1 = w'.1 := h3.symm.trans ((congrArg ((e ω).jCoord 1) h2).trans h4)
    rw [Subtype.ext h5]
  have hin : ∀ ω (hω : z ω ∈ (e ω).exterior 1), (ω, c (ω, ⟨(e ω).jCoord 1 (z ω), jCoord_mem (hd ω) hω⟩)) = (ω, z ω) := fun ω hω =>
    Prod.ext rfl (chart_jCoord (hd ω) hω)
  constructor
  · have h1 : {ω | z ω ∈ (e ω).exterior 1} = (fun ω => (ω, z ω)) ⁻¹' range fun q : Ω × T => (q.1, c q) := by
      ext ω
      constructor
      · exact fun hω => ⟨(ω, ⟨(e ω).jCoord 1 (z ω), jCoord_mem (hd ω) hω⟩), hin ω hω⟩
      · rintro ⟨⟨ω', w⟩, h1⟩
        obtain ⟨h2, h3⟩ := Prod.mk.inj h1
        obtain rfl : ω' = ω := h2
        show z ω' ∈ (e ω').exterior 1
        rw [← h3, ← N21_3.exterior_eq (hd ω')]
        exact ⟨w.1, w.2, rfl⟩
    rw [h1]
    exact (measurable_id.prodMk hz) hΦ.measurableSet_range
  · obtain ⟨G, hG, hGe⟩ := hΦ.exists_measurable_extend (g := fun q : Ω × T => q.2.1) (measurable_subtype_coe.comp measurable_snd) fun _ => ⟨0⟩
    refine ⟨fun ω => G (ω, z ω), hG.comp (measurable_id.prodMk hz), fun ω hω => ?_⟩
    have h1 := congrFun hGe (ω, ⟨(e ω).jCoord 1 (z ω), jCoord_mem (hd ω) hω⟩)
    simp only [Function.comp] at h1
    rw [hin ω hω] at h1
    exact h1

end IGBlueprint.Lib.N79_1Fogeo
