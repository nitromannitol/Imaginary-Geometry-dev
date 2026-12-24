import IGBlueprint.Lib.N16_1FinJoint
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.StrongMarkovVisit
import IGBlueprint.S73ChangesData

/-!
# Node 16.1: the resampled chord meets the free axis

* `arm_hits`: for `r < -k/2`, a chord with the weights `(r;k-4)`, read in the left pocket of a chord with the
  weights `(-2-r;r)`, meets the positive axis with positive probability (the end of the proof of node 15.5);
* `short_hits`: the same with a counterflow chord of the weights `(b;0)`, which contains such an arm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_5Fin IGBlueprint.Lib.N5_3Fin

attribute [-instance] curveTopology

/-- The path misses the positive axis. -/
def Miss (c : Curve) : Prop := ∀ x : ℝ, 0 < x → realPt x ∉ c.trace

theorem measurableSet_miss : MeasurableSet {c : Curve | Miss c} := by
  have hm : ∀ n : ℕ, MeasurableSet {c : Curve | Disjoint c.trace (realPt '' Icc (1 / ((n : ℝ) + 1)) n)} :=
    fun n => N6_3Fin.measurableSet_miss (isCompact_Icc.image N61_1.continuous_realPt).isClosed
  have e : {c : Curve | Miss c} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' Icc (1 / ((n : ℝ) + 1)) n)} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h n
      rw [Set.disjoint_right]
      rintro _ ⟨x, hx, rfl⟩
      exact h x ((by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le hx.1)
    · intro h x hx hxt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      obtain ⟨m, hm⟩ := exists_nat_ge x
      refine Set.disjoint_left.1 (h (max n m)) hxt ⟨x, ⟨le_trans ?_ hn.le, hm.trans ?_⟩, rfl⟩
      · exact one_div_le_one_div_of_le (by positivity) (by
          have : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
          linarith)
      · exact_mod_cast le_max_right n m
  rw [e]
  exact MeasurableSet.iInter hm

theorem Miss.mono {c d : Curve} (h : Miss d) (hcd : c.trace ⊆ d.trace) : Miss c :=
  fun x hx hxt => h x hx (hcd hxt)

/-- **The second arm meets the positive axis.** -/
theorem arm_hits {k r : ℝ} (hk : flowing k) (hk2 : 2 < k) (hr : r ∈ Ioo (-2) (-k / 2)) :
    ¬ ∀ᵐ c ∂adjLaw k (-2 - r) r, ∀ᵐ y ∂adjLaw k r (k - 4), Miss (join .left (c, y)) := by
  intro a3
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hk4 := hk.2
  have hr0 := hr.1
  have hl : -2 < -k - r := by linarith [hr.2]
  have hm : k - 4 ∈ Ioo (-2 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have p1 := prob_adj hk.1 (-2 - r) r
  have p2 := prob_adj hk.1 r (k - 4)
  have p3 := prob_adj hk.1 (-k - r) (k - 4)
  obtain ⟨J, j1, j2, -⟩ := exists_glued (@ExtYu.prop_2_1) (a := -k - r) (b := r) (m := k - 4) hk hl hr0
    hm.1 (by show k / 2 - 2 ≤ -k - r + (k - 4) + 2; linarith [hr.2])
  rw [show -k - r + (k - 4) + 2 = -2 - r by ring] at j2
  have hq := crowd_pos hk hl (q := r + (k - 4) + 2) (by linarith)
    (by show r + (k - 4) + 2 < k / 2 - 2; linarith [hr.2])
  have hcm := measurableSet_crowd
  have hsm : MeasurableSet {x : Curve × Curve | Crowd (join .left x)} := measurable_join .left hcm
  have b1 : 0 < ((adjLaw k (-2 - r) r).prod (adjLaw k (-k - r) (k - 4)))
      {x | Crowd (join .left x)} := by
    have e : (glued .left (adjLaw k (-2 - r) r) (adjLaw k (-k - r) (k - 4))).map Prod.snd =
        J.map Prod.fst := by
      rw [← j2, Measure.map_map measurable_snd measurable_swap]
      rfl
    rw [← j1, ← e, glued, Measure.map_map measurable_snd (measurable_pair .left),
      Measure.map_apply (measurable_snd.comp (measurable_pair .left)) hcm] at hq
    exact hq
  refine b1.ne' ((Measure.measure_prod_null hsm).2 ?_)
  filter_upwards [a3, open_ae hk ⟨hr.1, hr.2.le⟩] with c c1 c2
  by_contra hpos
  have hp := c2.spec
  obtain ⟨d1, d2⟩ := over_spec c2 hp
  have key := swap_hit hk hl hr0 hm d1 d2 (M := {y | Crowd (join .left (c, y))})
    (measurable_read .left c hcm) ?_ (pos_iff_ne_zero.2 hpos)
  · refine key.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [c1, good_adjacent ho hr0 hm.1] with y e1 e2 ⟨t, ht, v, hv, hvt⟩
    obtain ⟨x, hx, hxt⟩ := hit_of_over hp e2.2 hv ⟨t, ht, hvt.symm⟩
    exact e1 x hx hxt
  · filter_upwards [good_adjacent ho hl hm.1] with y e2 hy
    exact crowd_over c2 hp e2.2 hy

/-! ### Chords for all parameters -/

theorem Nice.halfChord {a : Stage} (h : Nice a) : halfChord a.path := by
  refine ⟨?_, StrongMarkov.path_finish' h.1 h.2.1, fun p hp => ?_⟩
  · rw [h.path_eq, N4_3Rep.start_ofRaw, h.raw_zero]
  · rcases h.mem_trace.1 hp with rfl | ⟨t, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact N4_5.pt_mem_closure_half (h.1.2.1 t (by rw [h.2.1]; exact le_top))

theorem nice_of_goodSt {a : Stage} (h : a ∈ StrongMarkov.GoodSt) : Nice a := ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2⟩

theorem measurableSet_halfChord : MeasurableSet {c : Curve | halfChord c} :=
  (N4_3Start.measurableSet_start _).inter (N19_2.measurableSet_finish_pole.inter
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)

theorem ae_halfChord {K l r : ℝ} (hK : 0 < K) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw K l r, halfChord c := by
  have hw : (Word.adjacent l r).ordered := N3_2.ordered_adj l r
  refine (ae_map_iff (PathMeasurable.aemeasurable_path hK hw) measurableSet_halfChord).2 ?_
  filter_upwards [StrongMarkov.ae_goodSt hK hw (StrongMarkov.sum_min_adj_left hl r)
    (StrongMarkov.sum_min_adj_right l hr)] with a ha
  exact (nice_of_goodSt ha).halfChord

theorem join_mono {A c d : Curve} (hA : N15_5Fin.Open .left A) (hc : halfChord c) (hd : halfChord d)
    (h : c.trace ⊆ d.trace) : (join .left (A, c)).trace ⊆ (join .left (A, d)).trace := by
  have hp := hA.spec
  have hcont : ContinuousOn (incident A (Side.left).sign).chart (closure half) := hp.1.2.2.2.2.1.1.1.2
  rw [join_eq (s := .left) hp hc, join_eq (s := .left) hp hd, N19_2.trace_map_eq hc.2.2 hcont,
    N19_2.trace_map_eq hd.2.2 hcont]
  exact image_mono h

/-- **The short chord meets the positive axis in the pocket.** -/
theorem short_hits {K b : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) :
    ¬ ∀ᵐ A ∂adjLaw (16 / K) (-2 - armR K b) (armR K b), ∀ᵐ F ∂adjLaw K b 0,
      Miss (join .left (A, F)) := by
  intro h
  have hK0 : 0 < K := by linarith [hK.1]
  have hk : 0 < 16 / K := by positivity
  have hk4 : 16 / K < 4 := by rw [div_lt_iff₀ hK0]; linarith [hK.1]
  have hk2 : 2 < 16 / K := by rw [lt_div_iff₀ hK0]; linarith [hK.2]
  have hr := armR_mem hK hb hb'
  have hl : (Word.adjacent (16 / K - 4 + 4 / K * 0) (armR K b)).legal :=
    N7_1.legal_adj (by linarith) hr.1
  obtain ⟨Ω, _, P, hP, c, B, h1, h2, h3, h4, h5⟩ := joint_left hK hb (show (-2 : ℝ) < 0 by norm_num) hl
  rw [mul_zero, add_zero] at h4
  refine arm_hits ⟨hk, hk4⟩ hk2 hr ?_
  filter_upwards [h, open_ae ⟨hk, hk4⟩ ⟨hr.1, hr.2.le⟩] with A hA hA'
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap mob_exchange.cont
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have h32 : (adjLaw (16 / K) (16 / K - 4) (armR K b)).map Curve.rev =
      (adjLaw (16 / K) (armR K b) (16 / K - 4)).map fun c => c.map exchange :=
    (N3_2.Closed.n3_2 (16 / K) (16 / K - 4) (armR K b) ⟨hk, hk4⟩ (by linarith) hr.1).1
  have hee : ∀ c : Curve, (c.map exchange).map exchange = c := fun c => by
    rw [N61_1.map_comp_curve mob_exchange.cont mob_exchange.cont,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange, N61_1.map_id_curve]
  have hlaw : P.map (fun ω => (B ω).rev.map exchange) = adjLaw (16 / K) (armR K b) (16 / K - 4) := by
    rw [show (fun ω => (B ω).rev.map exchange) = (fun c : Curve => c.map exchange) ∘ Curve.rev ∘ B from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hex.aemeasurable (hrev.comp_aemeasurable h2),
      ← AEMeasurable.map_map_of_aemeasurable hrev.aemeasurable h2, h4, h32, Measure.map_map hex hex]
    rw [show ((fun c : Curve => c.map exchange) ∘ fun c => c.map exchange) = id from funext hee,
      Measure.map_id]
  rw [← hlaw]
  refine (ae_map_iff ((hex.comp hrev).comp_aemeasurable h2)
    (measurable_read .left A measurableSet_miss)).2 ?_
  rw [← h3] at hA
  have g1 := ae_halfChord hK0 hb (show (-2 : ℝ) < 0 by norm_num)
  have g2 := ae_halfChord hk hr.1 (show -2 < 16 / K - 4 by linarith)
  rw [← h3] at g1
  rw [← hlaw] at g2
  filter_upwards [ae_of_ae_map h1 hA, h5, ae_of_ae_map h1 g1,
    ae_of_ae_map ((hex.comp hrev).comp_aemeasurable h2) g2] with ω e1 e2 e3 e4
  refine Miss.mono e1 (join_mono hA' e4 e3 fun p hp => ?_)
  change p ∈ ((B ω).rev.map exchange).trace at hp
  rw [N6_3Fin.map_trace_of mob_exchange.cont, N14_1.trace_rev_eq] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases eq_or_ne q pole with rfl | hq0
  · rw [N7_1C.exchange_pole, ← e3.1]
    exact N9_8.run_mem_trace _ 0
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq0
    have h6 : pt z ∈ ((c ω).map exchange).trace := e2.1 hq
    rw [N6_3Fin.map_trace_of mob_exchange.cont] at h6
    obtain ⟨q', hq', he⟩ := h6
    have : exchange (pt z) = q' := by rw [← he, N3_2.exchange_exchange]
    show exchange (pt z) ∈ _
    rw [this]; exact hq'

end IGBlueprint.Lib.N16_1Fin
