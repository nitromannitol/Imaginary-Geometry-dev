import IGBlueprint.Lib.WindSwap
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Borel facts about curves: limits, windings, joins

General measurability lemmas for the Fréchet space of curves (Polish, by `CurveBorel`):

* `limitCurve G`: the directed limit of a sequence of curves (as in `Ray.limitPath`), equal to
  `limUnder atTop G` (`limitCurve_eq`), hence `measurable_limitCurve`;
* `isOpen_winds`: the loops that wind `n` times about `w` form a relatively open subset of the
  closed loops; `measurableSet_winds`;
* `dist_join_le`: the join is 1-Lipschitz for the max metric on matching pairs, and
  `measurable_join`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.CurveMeas

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.WindSwap

attribute [local instance] CurveBorel.sphMetric

/-! ### Directed limits -/

/-- The directed limit of a sequence of curves, as in `Ray.limitPath`. -/
def limitCurve (G : ℕ → Curve) : Curve :=
  Classical.epsilon fun c : Curve => directedLimit atTop G c

theorem directedLimit_iff (G : ℕ → Curve) (c : Curve) :
    directedLimit atTop G c ↔ Tendsto G atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  rfl

theorem epsilon_eq_of_not_exists {α : Sort*} [Nonempty α] {p q : α → Prop}
    (hp : ¬∃ a, p a) (hq : ¬∃ a, q a) : Classical.epsilon p = Classical.epsilon q := by
  unfold Classical.epsilon Classical.strongIndefiniteDescription
  rw [dif_neg hp, dif_neg hq]

theorem limitCurve_eq (G : ℕ → Curve) : limitCurve G = limUnder atTop G := by
  by_cases h : ∃ c, Tendsto G atTop (𝓝 c)
  · obtain ⟨c, hc⟩ := h
    have h1 : directedLimit atTop G (limitCurve G) :=
      Classical.epsilon_spec (p := fun c => directedLimit atTop G c) ⟨c, (directedLimit_iff G c).2 hc⟩
    rw [directedLimit_iff] at h1
    exact tendsto_nhds_unique h1 (tendsto_nhds_limUnder ⟨c, hc⟩)
  · unfold limitCurve limUnder lim
    refine epsilon_eq_of_not_exists (fun ⟨c, hc⟩ => h ⟨c, (directedLimit_iff G c).1 hc⟩)
      fun ⟨c, hc⟩ => h ⟨c, hc⟩

theorem measurable_limitCurve : Measurable limitCurve := by
  have e : limitCurve = fun G : ℕ → Curve => limUnder atTop (fun i => G i) :=
    funext limitCurve_eq
  rw [e]
  exact (StronglyMeasurable.limUnder fun i => (measurable_pi_apply i).stronglyMeasurable).measurable

/-! ### Windings -/

theorem ofRaw_rep (c : Curve) : Curve.ofRaw c.rep = c := N1_2.ofRaw_rep (N4_3Rep.hasRep c)

/-- A closed curve near a winding loop winds equally. -/
theorem winds_of_near {c : Curve} {w : ℂ} {n : ℤ} (h : c.winds w n) :
    ∃ δ > 0, ∀ c' : Curve, dist c c' < δ → c'.start = c'.finish → c'.winds w n := by
  rw [winds_iff] at h
  obtain ⟨δ, hδ, hcl⟩ := rw_of_close c.rep.continuous h
  refine ⟨δ, hδ, fun c' hc' hse => ?_⟩
  rw [← ofRaw_rep c] at hc'
  obtain ⟨g, hg, hgc⟩ := exists_close c.rep c' δ hc'
  have hg01 : g 0 = g 1 := by
    rw [← N4_3Rep.start_ofRaw g, ← N4_3Rep.finish_ofRaw g, hg]; exact hse
  have hRg : RW g w n := hcl g g.continuous hg01 fun u => (dist_le_sdist _ _).trans_lt (hgc u)
  rw [winds_iff]
  have hm : matchCost g c'.rep = 0 := by
    rw [matchCost_comm, ← hg]; exact N17_2Rev.matchCost_rep_ofRaw g
  exact rw_of_matchCost hm hRg

theorem isClosed_loops : IsClosed {c : Curve | c.start = c.finish} :=
  isClosed_eq N4_3Start.continuous_start N17_2Ends.continuous_finish

theorem measurableSet_winds (w : ℂ) (n : ℤ) : MeasurableSet {c : Curve | c.winds w n} := by
  have hδ : ∀ c : Curve, ∃ δ > 0, c.winds w n →
      ∀ c' : Curve, dist c c' < δ → c'.start = c'.finish → c'.winds w n := by
    intro c
    by_cases hc : c.winds w n
    · obtain ⟨δ, hδ, h⟩ := winds_of_near hc
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose δ hδpos hδ using hδ
  set O := ⋃ c ∈ {c : Curve | c.winds w n}, Metric.ball c (δ c)
  have hO : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have e : {c : Curve | c.winds w n} = {c : Curve | c.start = c.finish} ∩ O := by
    ext c'
    constructor
    · intro h
      exact ⟨h.1, mem_biUnion h (Metric.mem_ball_self (hδpos c'))⟩
    · rintro ⟨hse, hO'⟩
      obtain ⟨c, hc, hb⟩ := mem_iUnion₂.1 hO'
      exact hδ c hc c' (by rw [dist_comm]; exact hb) hse
  rw [e]
  exact isClosed_loops.measurableSet.inter hO.measurableSet

/-! ### Joins -/

/-- The two halves of `[0,1]`. -/
def hu (i : ℕ) : ℝ := if i = 0 then 0 else 1 / 2
def hv (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 1

theorem halves_data : N17_2Glue.Data {0, 1} hu hv := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i (rfl | rfl) <;> norm_num [hu, hv]
  · rintro i (rfl | rfl) j (rfl | rfl) hij <;> norm_num [hu, hv] at hij <;> norm_num [hu, hv]
  · intro a b ha hab hb
    by_cases h : a < 1 / 2
    · have hu0 : hu 0 = 0 := rfl
      have hv0 : hv 0 = 1 / 2 := rfl
      refine ⟨0, by simp, (a + min b (1 / 2)) / 2, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try rw [hu0]) <;> (try rw [hv0])
      all_goals linarith [min_le_left b (1 / 2), min_le_right b (1 / 2), lt_min hab h]
    · push_neg at h
      refine ⟨1, by simp, (a + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
        norm_num [hu, hv] <;> linarith

theorem gj_low {a b : Curve} {t : ℝ} (ht : t ≤ 1 / 2) : gj a b t = a.run (2 * t) := by
  unfold gj; rw [if_pos ht]

theorem gj_high {a b : Curve} (hab : a.finish = b.start) {t : ℝ} (ht : 1 / 2 ≤ t) :
    gj a b t = b.run (2 * t - 1) := by
  unfold gj
  split_ifs with h
  · have : t = 1 / 2 := le_antisymm h ht
    subst this; norm_num; exact hab
  · rfl

theorem run_rep (c : Curve) {t : ℝ} (ht : t ∈ unitInterval) : c.run t = c.rep ⟨t, ht⟩ :=
  N1_2.run_eq_rep c ⟨t, ht⟩

/-- **The join is 1-Lipschitz** for the max metric, on pairs that meet. -/
theorem dist_join_le {a b a' b' : Curve} (hab : a.finish = b.start) (hab' : a'.finish = b'.start) :
    dist (a.join b) (a'.join b') ≤ max (dist a a') (dist b b') := by
  rw [join_eq hab, join_eq hab', dist_ofRaw]
  refine le_of_forall_pos_le_add fun ξ hξ => ?_
  have hA : matchCost a.rep a'.rep < dist a a' + ξ := by
    rw [← dist_ofRaw, ofRaw_rep, ofRaw_rep]; linarith
  have hB : matchCost b.rep b'.rep < dist b b' + ξ := by
    rw [← dist_ofRaw, ofRaw_rep, ofRaw_rep]; linarith
  obtain ⟨E0, hE0⟩ := exists_mc_lt hA
  obtain ⟨E1, hE1⟩ := exists_mc_lt hB
  obtain ⟨e, he⟩ := N17_2Glue.exists_iso halves_data halves_data (fun _ _ _ _ _ => Iff.rfl)
    (fun i => if i = 0 then E0 else E1)
  refine (matchCost_le_mc _ _ e).trans (mc_le _ _ _ fun s => ?_)
  show sdist (gj a b s) (gj a' b' (e s)) ≤ _
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have hσ : 2 * (s : ℝ) ∈ unitInterval := ⟨by linarith [s.2.1], by linarith⟩
    set σ : unitInterval := ⟨2 * s, hσ⟩
    have h1 := he 0 (by simp) σ s (by simp [hu, hv, σ])
    simp only [hu, hv, if_pos, zero_add, sub_zero] at h1
    have hE : (E0 σ : ℝ) ∈ unitInterval := (E0 σ).2
    rw [gj_low hs, gj_low (by rw [h1]; linarith [hE.2]), h1, run_rep a hσ,
      show 2 * (1 / 2 * (E0 σ : ℝ)) = E0 σ by ring, run_rep a' hE]
    exact (le_mc _ _ E0 σ).trans (hE0.le.trans (by linarith [le_max_left (dist a a') (dist b b')]))
  · push_neg at hs
    have hσ : 2 * (s : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [s.2.2]⟩
    set σ : unitInterval := ⟨2 * s - 1, hσ⟩
    have h1 := he 1 (by simp) σ s (by simp [hu, hv, σ]; try ring)
    simp only [hu, hv, one_ne_zero, if_false] at h1
    have hE : (E1 σ : ℝ) ∈ unitInterval := (E1 σ).2
    rw [gj_high hab hs.le, gj_high hab' (by rw [h1]; linarith [hE.1]), h1, run_rep b hσ,
      show 2 * (1 / 2 + (1 - 1 / 2) * (E1 σ : ℝ)) - 1 = E1 σ by ring, run_rep b' hE]
    exact (le_mc _ _ E1 σ).trans (hE1.le.trans (by linarith [le_max_right (dist a a') (dist b b')]))

/-- Off the matching pairs, the join is one fixed curve. -/
theorem join_of_ne {a b : Curve} (hab : a.finish ≠ b.start) :
    a.join b = Curve.ofRaw (Classical.epsilon fun _ : RawCurve => (2 : ℕ) = 3) := by
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = gj a b u) = _
  congr 1
  refine epsilon_eq_of_not_exists (fun ⟨p, hp⟩ => hab ?_) (fun ⟨_, h⟩ => by omega)
  -- a continuous function equal to `gj` on `[0,1]` forces the halves to meet
  have hc : ContinuousWithinAt (gj a b) (Icc (1 / 2) 1) (1 / 2) := by
    have h1 : ContinuousOn (fun t => b.run (2 * t - 1)) (Icc (1 / 2) 1) :=
      ((N17_2Window.continuous_run b).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
    have h2 : ContinuousOn (gj a b) (Icc (1 / 2) 1) := by
      have hp' : ContinuousOn (gj a b) unitInterval := by
        rw [continuousOn_iff_continuous_restrict]
        convert p.continuous using 1
        funext u; exact (hp u).symm
      exact hp'.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩
    exact h2 _ ⟨le_refl _, by norm_num⟩
  have h3 : Tendsto (fun t => b.run (2 * t - 1)) (𝓝[Ioc (1 / 2) 1] (1 / 2)) (𝓝 (b.run 0)) := by
    have hcont : Continuous fun t : ℝ => b.run (2 * t - 1) :=
      (N17_2Window.continuous_run b).comp ((continuous_const.mul continuous_id).sub continuous_const)
    have := hcont.continuousAt (x := (1 / 2 : ℝ))
    have e2 : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
    rw [ContinuousAt, e2] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (gj a b) (𝓝[Ioc (1 / 2) 1] (1 / 2)) (𝓝 (gj a b (1 / 2))) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hne : (𝓝[Ioc (1 / 2 : ℝ) 1] (1 / 2)).NeBot :=
    left_nhdsWithin_Ioc_neBot (by norm_num)
  have h5 : gj a b =ᶠ[𝓝[Ioc (1 / 2) 1] (1 / 2)] fun t => b.run (2 * t - 1) :=
    eventually_nhdsWithin_of_forall fun t ht => by unfold gj; rw [if_neg (not_le.2 ht.1)]
  have := tendsto_nhds_unique (h4.congr' h5) h3
  rw [gj_low (le_refl _)] at this
  norm_num at this
  exact this

theorem measurable_join : Measurable fun p : Curve × Curve => p.1.join p.2 := by
  classical
  set D := {p : Curve × Curve | p.1.finish = p.2.start}
  have hD : IsClosed D :=
    isClosed_eq (N17_2Ends.continuous_finish.comp continuous_fst)
      (N4_3Start.continuous_start.comp continuous_snd)
  have e : (fun p : Curve × Curve => p.1.join p.2) =
      D.piecewise (fun p => p.1.join p.2)
        (fun _ => Curve.ofRaw (Classical.epsilon fun _ : RawCurve => (2 : ℕ) = 3)) := by
    funext p
    by_cases hp : p ∈ D
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp, join_of_ne hp]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hD.measurableSet
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun p hp q hq => ?_).continuousOn
  rw [NNReal.coe_one, one_mul]
  exact (dist_join_le hp hq).trans (le_of_eq (Prod.dist_eq (x := p) (y := q)).symm)

/-! ### Parts of the constant-speed representative -/

/-- The clamped affine map of `[0,1]` used by `Curve.part`. -/
def aff (a b : ℝ) (s : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (a + (b - a) * s)

theorem continuous_aff :
    Continuous fun q : (ℝ × ℝ) × unitInterval => aff q.1.1 q.1.2 q.2 :=
  continuous_projIcc.comp ((continuous_fst.comp continuous_fst).add
    (((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)))

/-- A part of a raw curve. -/
def partOf (f : RawCurve) (a b : ℝ) : RawCurve :=
  ⟨fun s => f (aff a b s), f.continuous.comp
    (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩

theorem part_eq_partOf (c : Curve) (a b : ℝ) : c.part a b = Curve.ofRaw (partOf c.rep a b) := by
  rw [N17_2Glue.part_eq]
  congr 1
  ext s
  rw [N17_2Glue.partRaw_apply, N17_2Window.run_eq]
  rfl

theorem continuous_partOf : Continuous fun x : RawCurve × ℝ × ℝ => partOf x.1 x.2.1 x.2.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_aff.comp (((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

theorem measurable_part : Measurable fun x : Curve × ℝ × ℝ => x.1.part x.2.1 x.2.2 := by
  have e : (fun x : Curve × ℝ × ℝ => x.1.part x.2.1 x.2.2) =
      (fun y : RawCurve × ℝ × ℝ => Curve.ofRaw (partOf y.1 y.2.1 y.2.2)) ∘
        (fun x : Curve × ℝ × ℝ => (x.1.rep, x.2)) := by
    funext x; exact part_eq_partOf x.1 x.2.1 x.2.2
  rw [e]
  exact (continuous_ofRaw.comp continuous_partOf).measurable.comp
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

/-! ### Mergers -/

/-- The tail relation of two raw curves. -/
def tailRel : Set ((RawCurve × RawCurve) × (ℝ × ℝ)) :=
  {y | Curve.ofRaw (partOf y.1.1 y.2.1 1) = Curve.ofRaw (partOf y.1.2 y.2.2 1)}

theorem isClosed_tailRel : IsClosed tailRel :=
  isClosed_eq (continuous_ofRaw.comp (continuous_partOf.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const))))
    (continuous_ofRaw.comp (continuous_partOf.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))))

def box : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The tail pairs of two raw curves. -/
def T (x : RawCurve × RawCurve) : Set (ℝ × ℝ) := {q | q ∈ box ∧ (x, q) ∈ tailRel}

theorem tailPairs_eq (a b : Curve) : a.tailPairs b = T (a.rep, b.rep) := by
  ext q
  simp only [Curve.tailPairs, T, box, tailRel, mem_setOf_eq, mem_prod, part_eq_partOf]
  tauto

theorem isClosed_hits {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsClosed {x : RawCurve × RawCurve | ∃ q ∈ K, (x, q) ∈ tailRel} := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : IsClosed {y : (RawCurve × RawCurve) × K | (y.1, (y.2 : ℝ × ℝ)) ∈ tailRel} :=
    isClosed_tailRel.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h := isClosedMap_fst_of_compactSpace _ hc
  convert h using 1
  ext x
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨(x, ⟨q, hq⟩), h, rfl⟩
  · rintro ⟨⟨x', q⟩, h, rfl⟩
    exact ⟨q, q.2, h⟩

/-- Tail pairs below `(r₁, r₂)`. -/
def G (r₁ r₂ : ℝ) : Set (RawCurve × RawCurve) := {x | ∃ q ∈ T x, q.1 < r₁ ∧ q.2 < r₂}

theorem measurableSet_G (r₁ r₂ : ℝ) : MeasurableSet (G r₁ r₂) := by
  set K : ℕ → Set (ℝ × ℝ) := fun n =>
    Icc (1 / ((n : ℝ) + 2)) (min r₁ 1 - 1 / ((n : ℝ) + 2)) ×ˢ
      Icc (1 / ((n : ℝ) + 2)) (min r₂ 1 - 1 / ((n : ℝ) + 2))
  have e : G r₁ r₂ = ⋃ n, {x | ∃ q ∈ K n, (x, q) ∈ tailRel} := by
    ext x
    simp only [G, T, box, mem_setOf_eq, mem_iUnion, mem_prod, mem_Ioo, K, mem_Icc]
    constructor
    · rintro ⟨q, ⟨⟨⟨h1, h2⟩, h3, h4⟩, hq⟩, h5, h6⟩
      have hm : 0 < min (min q.1 (min r₁ 1 - q.1)) (min q.2 (min r₂ 1 - q.2)) :=
        lt_min (lt_min h1 (sub_pos.2 (lt_min h5 h2))) (lt_min h3 (sub_pos.2 (lt_min h6 h4)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
      have hn2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [lt_min_iff] at hn
      refine ⟨n, q, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hq⟩
    · rintro ⟨n, q, ⟨⟨h1, h2⟩, h3, h4⟩, hq⟩
      have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
      refine ⟨q, ⟨⟨⟨by linarith, by linarith [min_le_right r₁ 1]⟩, by linarith,
        by linarith [min_le_right r₂ 1]⟩, hq⟩, by linarith [min_le_left r₁ 1],
        by linarith [min_le_left r₂ 1]⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_hits (K := K n) (isCompact_Icc.prod isCompact_Icc)).measurableSet

theorem bdd_fst (x : RawCurve × RawCurve) : BddBelow (Prod.fst '' T x) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hq.1.1.1.le⟩

theorem bdd_snd (x : RawCurve × RawCurve) : BddBelow (Prod.snd '' T x) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hq.1.2.1.le⟩

theorem nonempty_iff (x : RawCurve × RawCurve) : (T x).Nonempty ↔ x ∈ G 2 2 := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, hq, by linarith [hq.1.1.2], by linarith [hq.1.2.2]⟩
  · rintro ⟨q, hq, -⟩
    exact ⟨q, hq⟩

/-- The coordinatewise infimum of the tail pairs. -/
def sig (x : RawCurve × RawCurve) : ℝ × ℝ := (sInf (Prod.fst '' T x), sInf (Prod.snd '' T x))

theorem measurable_sig : Measurable sig := by
  refine Measurable.prodMk (measurable_of_Iio fun r => ?_) (measurable_of_Iio fun r => ?_)
  · have e : (fun x => (sig x).1) ⁻¹' Iio r = G r 2 ∪ ((G 2 2)ᶜ ∩ {_x | 0 < r}) := by
      ext x
      simp only [mem_preimage, mem_Iio, sig, mem_union, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq]
      by_cases hn : (T x).Nonempty
      · rw [csInf_lt_iff (bdd_fst x) (hn.image _)]
        have : x ∈ G 2 2 := (nonempty_iff x).1 hn
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, hlt⟩
          exact Or.inl ⟨q, hq, hlt, by linarith [hq.1.2.2]⟩
        · rintro (⟨q, hq, hlt, -⟩ | ⟨h, -⟩)
          · exact ⟨q.1, ⟨q, hq, rfl⟩, hlt⟩
          · exact absurd this h
      · have he : T x = ∅ := not_nonempty_iff_eq_empty.1 hn
        have hG : x ∉ G r 2 := fun ⟨q, hq, _⟩ => hn ⟨q, hq⟩
        have hG2 : x ∉ G 2 2 := fun h => hn ((nonempty_iff x).2 h)
        rw [he, image_empty, Real.sInf_empty]
        tauto
    change MeasurableSet ((fun x => (sig x).1) ⁻¹' Iio r)
    rw [e]
    exact (measurableSet_G r 2).union ((measurableSet_G 2 2).compl.inter (MeasurableSet.const _))
  · have e : (fun x => (sig x).2) ⁻¹' Iio r = G 2 r ∪ ((G 2 2)ᶜ ∩ {_x | 0 < r}) := by
      ext x
      simp only [mem_preimage, mem_Iio, sig, mem_union, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq]
      by_cases hn : (T x).Nonempty
      · rw [csInf_lt_iff (bdd_snd x) (hn.image _)]
        have : x ∈ G 2 2 := (nonempty_iff x).1 hn
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, hlt⟩
          exact Or.inl ⟨q, hq, by linarith [hq.1.1.2], hlt⟩
        · rintro (⟨q, hq, -, hlt⟩ | ⟨h, -⟩)
          · exact ⟨q.2, ⟨q, hq, rfl⟩, hlt⟩
          · exact absurd this h
      · have he : T x = ∅ := not_nonempty_iff_eq_empty.1 hn
        have hG : x ∉ G 2 r := fun ⟨q, hq, _⟩ => hn ⟨q, hq⟩
        have hG2 : x ∉ G 2 2 := fun h => hn ((nonempty_iff x).2 h)
        rw [he, image_empty, Real.sInf_empty]
        tauto
    change MeasurableSet ((fun x => (sig x).2) ⁻¹' Iio r)
    rw [e]
    exact (measurableSet_G 2 r).union ((measurableSet_G 2 2).compl.inter (MeasurableSet.const _))

theorem isLeast_sig_iff (x : RawCurve × RawCurve) :
    (∃ p, IsLeast (T x) p) ↔ sig x ∈ T x := by
  constructor
  · rintro ⟨p, hp, hlow⟩
    have h1 : IsLeast (Prod.fst '' T x) p.1 :=
      ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact (hlow hq).1⟩
    have h2 : IsLeast (Prod.snd '' T x) p.2 :=
      ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact (hlow hq).2⟩
    have : sig x = p := Prod.ext h1.csInf_eq h2.csInf_eq
    rw [this]; exact hp
  · intro h
    exact ⟨sig x, h, fun q hq => ⟨csInf_le (bdd_fst x) ⟨q, hq, rfl⟩,
      csInf_le (bdd_snd x) ⟨q, hq, rfl⟩⟩⟩

theorem isLeast_sig {x : RawCurve × RawCurve} (h : sig x ∈ T x) : IsLeast (T x) (sig x) :=
  ⟨h, fun q hq => ⟨csInf_le (bdd_fst x) ⟨q, hq, rfl⟩, csInf_le (bdd_snd x) ⟨q, hq, rfl⟩⟩⟩

open Classical in
/-- The merger read through the representatives. -/
theorem merger_eq (a b : Curve) : a.merger b =
    if sig (a.rep, b.rep) ∈ T (a.rep, b.rep) then sig (a.rep, b.rep)
    else Classical.epsilon fun _ : ℝ × ℝ => (2 : ℕ) = 3 := by
  unfold Curve.merger
  rw [tailPairs_eq]
  split_ifs with h
  · have hs := Classical.epsilon_spec (p := IsLeast (T (a.rep, b.rep))) ⟨_, isLeast_sig h⟩
    exact hs.unique (isLeast_sig h)
  · exact epsilon_eq_of_not_exists (fun hp => h ((isLeast_sig_iff _).1 hp)) (fun ⟨_, h⟩ => by omega)

open Classical in
theorem measurable_merger : Measurable fun p : Curve × Curve => p.1.merger p.2 := by
  have hR : Measurable fun p : Curve × Curve => (p.1.rep, p.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have hS : MeasurableSet {x : RawCurve × RawCurve | sig x ∈ T x} := by
    have e : {x : RawCurve × RawCurve | sig x ∈ T x} =
        sig ⁻¹' box ∩ (fun x => (x, sig x)) ⁻¹' tailRel := rfl
    rw [e]
    exact (measurable_sig (isOpen_Ioo.prod isOpen_Ioo).measurableSet).inter
      ((measurable_id.prodMk measurable_sig) isClosed_tailRel.measurableSet)
  have e : (fun p : Curve × Curve => p.1.merger p.2) = fun p =>
      if sig (p.1.rep, p.2.rep) ∈ T (p.1.rep, p.2.rep) then sig (p.1.rep, p.2.rep)
      else Classical.epsilon fun _ : ℝ × ℝ => (2 : ℕ) = 3 := funext fun p => merger_eq p.1 p.2
  rw [e]
  exact Measurable.ite (hR hS) (measurable_sig.comp hR) measurable_const

/-! ### The join of two branches -/

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

theorem const_eq (z : Sph) : Curve.const z = Curve.ofRaw (ContinuousMap.const unitInterval z) := by
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = z) = _
  congr 1
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = z)
    ⟨ContinuousMap.const unitInterval z, fun _ => rfl⟩
  exact ContinuousMap.ext fun u => hs u

theorem measurable_const_curve : Measurable Curve.const := by
  have e : Curve.const = fun z => Curve.ofRaw (ContinuousMap.const unitInterval z) := funext const_eq
  rw [e]
  exact (continuous_ofRaw.comp ContinuousMap.continuous_const').measurable

/-- **The tree join of two curves is Borel.** -/
theorem measurable_joinPath : Measurable fun p : Curve × Curve => p.1.joinPath p.2 := by
  have hM1 : Measurable fun p : Curve × Curve => (p.1.merger p.2).1 :=
    measurable_fst.comp measurable_merger
  have hM2 : Measurable fun p : Curve × Curve => (p.1.merger p.2).2 :=
    measurable_snd.comp measurable_merger
  have hA : Measurable fun p : Curve × Curve => p.1.part 0 (p.1.merger p.2).1 :=
    measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk hM1))
  have hB : Measurable fun p : Curve × Curve => p.2.part 0 (p.1.merger p.2).2 :=
    measurable_part.comp (measurable_snd.prodMk (measurable_const.prodMk hM2))
  have hBr : Measurable fun p : Curve × Curve => (p.2.part 0 (p.1.merger p.2).2).rev :=
    measurable_part.comp (hB.prodMk (measurable_const (a := ((1 : ℝ), (0 : ℝ)))))
  have hS : MeasurableSet {p : Curve × Curve | p.1.start = p.2.start} :=
    measurableSet_eq_fun (N4_3Start.continuous_start.measurable.comp measurable_fst)
      (N4_3Start.continuous_start.measurable.comp measurable_snd)
  exact Measurable.ite hS (measurable_const_curve.comp
    (N4_3Start.continuous_start.measurable.comp measurable_fst))
    (measurable_join.comp (hA.prodMk hBr))

end IGBlueprint.Lib.CurveMeas
