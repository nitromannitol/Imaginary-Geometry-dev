import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N33_1FinHoDet
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 36.2, targets: the end of a branch

`branch_end`: the branch to a target `v` ends at `v` and is not at `v` before. This holds for the graph of the chord (`graph_end`), so in each
boundary chart, and for the radial path (`radial_end`), whose tip is never at the centre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

/-- The curve `c` ends at `v` and is not at `v` before. -/
def Ends (c : Curve) (v : Sph) : Prop := c.run 1 = v ∧ ∀ t ∈ I, c.run t = v → t = 1

theorem Ends.ne {c : Curve} {v : Sph} (h : Ends c v) : c.start ≠ c.finish := fun e => by
  have := h.2 0 ⟨le_rfl, zero_le_one⟩ (e.trans h.1)
  norm_num at this

theorem Ends.map {c : Curve} {v : Sph} (h : Ends c v) {T : SphereMap} (hT : Continuous T) (hi : Function.Injective T) :
    Ends (c.map T) (T v) := by
  refine ⟨?_, N17_1Fin.once_map hT hi h.2 h.ne⟩
  have := (N59_2Fin.map_facts' (K := univ) isCompact_univ (subset_univ c.trace) hT.continuousOn).2.1
  exact this.trans (congrArg T h.1)

theorem ends_iff {c : Curve} : Ends c pole ↔ c.finish = pole ∧ c.firstTime {pole} = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, le_antisymm (csInf_le ⟨0, by rintro t (rfl | ht); exacts [zero_le_one, ht.1.1]⟩ (Or.inl rfl)) (N16_1Fin.le_firstTime ⟨zero_le_one, le_rfl⟩ fun s hs e => (h2 s hs e).ge)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t ht e => le_antisymm ht.2 (h2 ▸ N16_1Fin.firstTime_le ht e)⟩

theorem measurableSet_ends : MeasurableSet {c : Curve | Ends c pole} := by
  have : {c : Curve | Ends c pole} = {c | c.finish = pole} ∩ (fun c : Curve => c.firstTime {pole}) ⁻¹' {1} := by
    ext c; exact ends_iff
  rw [this]
  exact N19_2.measurableSet_finish_pole.inter ((N6_1C.measurable_firstTime isClosed_singleton) (measurableSet_singleton 1))

theorem chord_end {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal K w, Ends c pole := by
  filter_upwards [N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1] with c h1 h2
  obtain ⟨a, ha, rfl⟩ := h2 h1
  have h := N33_1FinHo.times_pole ha
  refine ⟨h1, fun t ht e => ?_⟩
  have : t ∈ a.path.times pole := ⟨ht, e⟩
  rw [h] at this; exact this

theorem graph_end {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) (h : FieldGraph K w (graphPath K w)) :
    ∀ᵐ p ∂paired K w, Ends (graphPath K w p.2) pole := by
  have h1 := chord_end hK hw
  rw [← N15_6.paired_fst hK hw.1] at h1
  filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable h1] with p h2 h3
  rw [h2]; exact h3

theorem graph_end' {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) (h : FieldGraph K w (graphPath K w)) :
    ∀ᵐ g ∂w.field K, Ends (graphPath K w g) pole := by
  rw [← N37_3.paired_snd hK hw.1]
  exact (ae_map_iff measurable_snd.aemeasurable (h.1 measurableSet_ends)).2 (graph_end hK hw h)

/-- **The radial path is at the centre only at its end.** -/
theorem radial_end {r : Radial} (h1 : r.life = ⊤) (h2 : r.valid) (h3 : Tendsto r.tip atTop (𝓝 0)) : Ends r.path (pt 0) := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life := fun t => by rw [h1]; exact ENNReal.coe_lt_top
  have h0 : ∀ t, r.tip t ≠ 0 := by
    intro t e
    obtain ⟨-, -, b, -, -, hU⟩ := h2.2 t (hlt t)
    have hn : (connectedComponentIn (D \ radialTip r.W '' Icc 0 t) 0).Nonempty := by
      rw [← hU]
      exact ⟨_, b.mapsTo (Metric.mem_ball_self one_pos)⟩
    have := connectedComponentIn_nonempty_iff.1 hn
    exact this.2 ⟨t, ⟨bot_le, le_rfl⟩, e⟩
  have hc : Continuous r.tip := by
    rw [← continuousOn_univ]
    exact h2.1.mono fun t _ => hlt t
  set f : ℝ → Sph := fun u => if u < 1 then pt (r.tip (u/(1-u)).toNNReal) else pt 0 with hf
  have hcont : ContinuousOn f I := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | h1
    · have hev : f =ᶠ[𝓝 u] fun v => pt (r.tip (v/(1-v)).toNNReal) := by
        filter_upwards [Iio_mem_nhds h1] with v hv
        simp [hf, show v < 1 from hv]
      refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
      have hr : ContinuousAt (fun v : ℝ => v/(1-v)) u :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (ne_of_gt h1))
      exact (OnePoint.continuous_coe.comp hc).continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
    · subst h1
      have hsub : I ⊆ Iic (1:ℝ) := fun x hx => hx.2
      refine ContinuousWithinAt.mono ?_ hsub
      rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto f (𝓝[<] 1) (𝓝 (f 1))
      have hf1 : f 1 = pt 0 := by simp [hf]
      rw [hf1]
      have hev : f =ᶠ[𝓝[<] 1] fun v => pt (r.tip (v/(1-v)).toNNReal) :=
        eventually_nhdsWithin_of_forall fun v hv => by simp [hf, show v < 1 from hv]
      refine Tendsto.congr' hev.symm ?_
      have hr : Tendsto (fun v : ℝ => (v/(1-v)).toNNReal) (𝓝[<] 1) atTop :=
        tendsto_real_toNNReal_atTop.comp IGBlueprint.Lib.N1_2.tendsto_ratio
      exact ((OnePoint.continuous_coe.tendsto (0:ℂ)).comp h3).comp hr
  obtain ⟨φ, hφ⟩ := clocked_fun hcont
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hone := N33_1FinHo.clock_one hφ
  refine ⟨?_, fun t ht e => ?_⟩
  · have := hφ.run 1 h1I
    rw [hone] at this
    exact this.trans (by simp [hf])
  · obtain ⟨u, hu, rfl⟩ := hφ.surj ht
    have h4 : f u = pt 0 := (hφ.run u hu).symm.trans e
    rcases hu.2.lt_or_eq with h5 | h5
    · have h6 : f u = pt (r.tip (u/(1-u)).toNNReal) := by simp [hf, h5]
      exact absurd (OnePoint.coe_injective (h6.symm.trans h4)) (h0 _)
    · rw [h5]; exact hone

theorem inj_toHalf {u : ℂ} (hu : u ∈ H) : Function.Injective (diskToHalf u) := by
  have hne : u - star u ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    have hp : (0 : ℝ) < u.im := hu
    simp at this; linarith
  have e1 : diskToHalf u pole = pt (star u) := rfl
  have e2 : ∀ z : ℂ, z ≠ 1 → diskToHalf u (pt z) = pt ((u-z*star u)/(1-z)) := fun z hz => by
    simp [diskToHalf, pt, hz]
  have e3 : diskToHalf u (pt 1) = pole := by simp [diskToHalf, pt]
  have h1 : ∀ z : ℂ, z ≠ 1 → 1 - z ≠ 0 := fun z hz h => hz (by linear_combination -h)
  have k1 : ∀ z : ℂ, z ≠ 1 → (u-z*star u)/(1-z) ≠ star u := fun z hz h => by
    rw [div_eq_iff (h1 z hz)] at h
    exact hne (by linear_combination h)
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      by_cases hw : w = 1
      · subst hw
        exact absurd (e1.symm.trans (h.trans e3)) (OnePoint.coe_ne_infty _)
      · exact absurd (OnePoint.coe_injective (e1.symm.trans (h.trans (e2 w hw)))).symm (k1 w hw)
  | coe z =>
    by_cases hz : z = 1
    · subst hz
      induction y using OnePoint.rec with
      | infty => exact absurd (e1.symm.trans (h.symm.trans e3)) (OnePoint.coe_ne_infty _)
      | coe w =>
        by_cases hw : w = 1
        · rw [hw]
        · exact absurd ((e2 w hw).symm.trans (h.symm.trans e3)) (OnePoint.coe_ne_infty _)
    · induction y using OnePoint.rec with
      | infty => exact absurd (OnePoint.coe_injective (e1.symm.trans (h.symm.trans (e2 z hz)))).symm (k1 z hz)
      | coe w =>
        by_cases hw : w = 1
        · subst hw
          exact absurd ((e2 z hz).symm.trans (h.trans e3)) (OnePoint.coe_ne_infty _)
        · have h2 := OnePoint.coe_injective ((e2 z hz).symm.trans (h.trans (e2 w hw)))
          rw [div_eq_div_iff (h1 z hz) (h1 w hw)] at h2
          have h3 : (z - w) * (u - star u) = 0 := by linear_combination h2
          rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hne)]

theorem bare_cum (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by
  cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem bare_legal : Word.bare.legal := ⟨N1_3.ordered_bare, fun s r _ => by rw [bare_cum]; norm_num⟩

theorem bare_branching {K : ℝ} (hK : 4 < K) : Word.bare.branching K := ⟨bare_legal, fun s r _ => by rw [bare_cum]; linarith⟩

/-- **The branch to a target ends there** and is not there before. -/
theorem branch_end (h : Open35_3) {K : ℝ} (hK : 4 < K) {v : Sph} (hv : v ∈ closure half) (hv0 : v ≠ pt 0) :
    ∀ᵐ g ∂J K, Ends (targetBranch K .bare v g) v := by
  have hK0 : 0 < K := by linarith
  obtain ⟨a1, a2, a3, -⟩ := h K .bare hK (bare_branching hK) half (pt 0) pole id N17_2Close.stripChart_id
  by_cases hp : v = pole
  · subst hp
    filter_upwards [graph_end' hK0 bare_legal a1] with g hg
    unfold targetBranch
    rwa [ite_eq_right hv0, ite_eq_left rfl]
  by_cases hh : v ∈ half
  · obtain ⟨u, hu, rfl⟩ := hh
    obtain ⟨-, -, -, -, -, h1⟩ := (a2 u hu).1
    filter_upwards [h1] with g ⟨h2, h3, h4⟩
    unfold targetBranch
    rw [ite_eq_right hv0, ite_eq_right hp, ite_eq_left (show pt u ∈ half from ⟨u, hu, rfl⟩)]
    have h5 := (radial_end h2 h3 h4).map (N59_2Fin.continuous_diskToHalf u hu) (inj_toHalf hu)
    have h6 : diskToHalf u (pt 0) = pt u := by simp [diskToHalf, pt]
    rwa [h6] at h5
  · obtain ⟨z, rfl⟩ : ∃ z : ℂ, v = pt z := (OnePoint.ne_infty_iff_exists.1 hp).imp fun _ h => h.symm
    have hz : z.im = 0 := le_antisymm (not_lt.1 fun h' => hh ⟨z, h', rfl⟩) (N6_3Fin.closure_half_coe hv)
    set e := z.re with he
    have ez : pt z = realPt e := congrArg pt (Complex.ext (by simp [he]) (by simp [hz]))
    have he0 : e ≠ 0 := fun h' => hv0 (by rw [ez, h']; simp [realPt])
    obtain ⟨b1, b2, b3⟩ := a3 e he0
    have h1 := graph_end hK0 b1 b2
    have hc : Continuous (targetMap e) := N33_1Fin.continuous_targetMap he0
    have hi : Function.Injective (targetMap e) := by
      intro x y hxy
      have h2 := N33_1Fin.targetMap_inv (neg_ne_zero.2 he0)
      rw [neg_neg] at h2
      rw [← h2 x, ← h2 y, hxy]
    rw [← b3.2] at h1
    filter_upwards [ae_of_ae_map b3.1 h1] with g hg
    unfold targetBranch
    rw [ite_eq_right hv0, ite_eq_right hp, ite_eq_right hh]
    have h3 := Ends.map hg hc hi
    rw [ez]
    exact h3

end IGBlueprint.Lib.N36_2Fin
