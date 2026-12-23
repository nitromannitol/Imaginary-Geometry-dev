import IGBlueprint.Lib.N42_4FinCtp
import IGBlueprint.Lib.N40_4FinWrd

/-!
# Node 42.4: the tips of switched paths in a gap lie on the chord of the gap

`chord_tip`: a program with own tests and strict angles in the field of a gap; if all its cuts are before the lifetimes, every
later point of the next strand which is not on the real line belongs to the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Open42_2)
open IGBlueprint.Lib.N42_1Fin (Path)

variable {K k : ℝ}

theorem gap_permits (hk : flowing k) {u : BoundaryPlan} (hu : ∀ i ∈ u, i.θ ∈ strictAngles) : (gapHeights k).permits k u := by
  intro i hi s x hx _
  obtain ⟨h1, h2⟩ := hu i hi
  have hl : 0 < lam k := N42_1Fin.lam_pos hk.1
  have hc : 0 < chi k := by
    have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
    have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
    unfold chi QuantumZipper.chiC
    rw [sub_pos, div_lt_div_iff₀ two_pos h1, h2]
    linarith [hk.2]
  have ha : avoid k < 0 := by unfold avoid; linarith [hk.2]
  have h3 := N7_3Fin.lp_lam hk.1
  cases s
  · have hx' : x < 0 := N29_7Fin.mem_ray.2.1 hx
    show avoid k - 2 < -1 + -1 * ((if x < 0 then lp k else -lp k) - π * chi k + i.θ * chi k) / lam k
    rw [ite_eq_left hx']
    have e : -1 + -1 * (lp k - π * chi k + i.θ * chi k) / lam k = (3 * π / 2 - i.θ) * chi k / lam k - 2 := by
      field_simp
      linear_combination (-1 : ℝ) * h3
    have : 0 < (3 * π / 2 - i.θ) * chi k / lam k := div_pos (mul_pos (by linarith) hc) hl
    rw [e]; linarith
  · have hx' : 0 < x := N29_7Fin.mem_ray.1.1 hx
    show avoid k - 2 < -1 + 1 * ((if x < 0 then lp k else -lp k) - π * chi k + i.θ * chi k) / lam k
    rw [ite_eq_right (not_lt.2 hx'.le)]
    have e : -1 + 1 * (-lp k - π * chi k + i.θ * chi k) / lam k = (i.θ - π / 2) * chi k / lam k - 2 := by
      field_simp
      linear_combination (-1 : ℝ) * h3
    have : 0 < (i.θ - π / 2) * chi k / lam k := div_pos (mul_pos (by linarith) hc) hl
    rw [e]; linarith

/-- The result is the first ended stage. -/
theorem result_at {b : Steps} {u : BoundaryPlan} {g : HField} {n : ℕ} (h : (Outward.atStage k b u g n).ended u)
    (hn : ∀ j < n, ¬ (Outward.atStage k b u g j).ended u) : Outward.result k b u g = Outward.atStage k b u g n := by
  have e : Outward.count k b u g = n :=
    le_antisymm (Nat.sInf_le h) (le_csInf ⟨n, h⟩ fun m hm => not_lt.1 fun h' => hn m h' hm)
  unfold Outward.result; rw [e]

/-- The strict angles, lowered by `π`. -/
theorem low_strict {l : List Switch} (hne : l ≠ []) (hl : ∀ i ∈ l, OwnTest.valid i.2 ∧ i.1 ∈ strictAngles) :
    (plan l).valid ∧ (lower (plan l)).strict := by
  have hv : (plan l).valid := by
    refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), fun i hi => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
      exact tn_valid (hl i' hi').1
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
      have h1 := (hl i' hi').2
      have h2 := (hl j' hj').2
      show |i'.1 - j'.1| ≤ π
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨hv, lower_valid hv, fun i hi => ?_⟩
  obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
  obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hi'
  have h1 := (hl j' hj').2
  show j'.1 - π ∈ ordinaryAngles
  constructor <;> linarith [h1.1, h1.2]

theorem chord_tip (h42 : Open42_2) (hK : 4 < K) {l : List Switch} (hl : ∀ i ∈ l, OwnTest.valid i.2 ∧ i.1 ∈ strictAngles)
    {θ : ℝ} (hθ : θ ∈ strictAngles) (r : ℝ≥0) : ∀ᵐ g ∂(gapHeights (dual K)).law,
      ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).done = false →
      ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).runs (dual K) θ → 0 < r →
      (r : ℝ≥0∞) < (((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).strand (dual K) θ).life →
      ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).chart
        (pt ((((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).strand (dual K) θ).η r)) ∈ half →
      ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).chart
        (pt ((((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) l).strand (dual K) θ).η r)) ∈
          (gchord K g).trace := by
  have hk := N42_3Fin.hK_dual hK
  set k := dual K with hkd
  set b := gapHeights k with hb
  set i₀ : Switch := (θ, fun _ _ => (r : ℝ≥0∞)) with hi₀
  set ps : List Switch := l ++ [i₀] with hps
  have hpl : ∀ i ∈ ps, OwnTest.valid i.2 ∧ i.1 ∈ strictAngles := fun i hi => by
    rcases List.mem_append.1 hi with h | h
    · exact hl i h
    · rw [List.mem_singleton.1 h]; exact ⟨N40_1Fin.valid_const _, hθ⟩
  obtain ⟨hv, hlv⟩ := low_strict (l := ps) (by simp [hps]) hpl
  have hper : b.permits k (plan ps) := gap_permits hk fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (hpl j hj).2
  have h1 := outer_tip h42 hK hlv
  rw [← gap_law hK] at h1
  have h2 := ae_of_ae_map (meas_shift (π * chi k)).aemeasurable h1
  filter_upwards [h2, gap_rb hK hv hper, chordStep K hK, N42_1Fin.ae_path hk (N40_4Fin.heights_valid _) hv hper]
    with g g1 g2 g3 g4 c1 c2 c3 c4 c5
  set c := (SwitchState.start k b 0 g).run k l with hc
  set a := c.strand k θ with ha
  have hlen : l.length < ps.length := by simp [hps]
  have htk : ps.take l.length = l := by simp [hps]
  have hget : ps[l.length]'hlen = i₀ := by simp [hps]
  obtain ⟨s1, s2, s3, s4⟩ := sw_run (k := k) (b := b) ps g l.length hlen.le (by rw [htk]; exact c1)
  rw [htk, ← hc] at s1 s2
  have hstep := step_eq (c := c) (i := i₀) c2 c4
  have hd : (c.step k i₀).done = false := by rw [hstep]; rfl
  obtain ⟨t1, t2, t3, t4, e, t5, t6, t7, t8⟩ := sw_step (u := plan ps) s1 s2 (by
    rw [s3]; unfold plan; rw [List.getElem?_map, List.getElem?_eq_getElem hlen, hget]; rfl) hd
  rw [← N42_1Fin.atStage_succ] at t2 t3 t4 t5
  rw [hstep] at t2
  have hgo : ∀ j < l.length + 1, Goes k (plan ps) (Outward.atStage k b (plan ps) g j) := fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact s4 j h
    · exact t1
  have hR := g2 (l.length + 1) hgo
  set o' := Outward.atStage k ((criticalPair K).outerSteps K) (lower (plan ps)) (shift g (π * chi k)) (l.length + 1) with ho'
  have hres : Outward.result k ((criticalPair K).outerSteps K) (lower (plan ps)) (shift g (π * chi k)) = o' := by
    refine result_at (Or.inr ?_) fun j hj h => (hgo j hj).not_ended ((g2 j fun m hm => hgo m (hm.trans hj)).ended.1 h)
    show (lower (plan ps)).length ≤ o'.index
    rw [hR.idx, t4, s3]; simp [lower, plan, hps]
  have hlive : (Outward.atStage k b (plan ps) g (l.length + 1)).state.done = false := by rw [t2]; rfl
  have hgeo := ((g4.1 (l.length + 1)).live hlive).1.geo
  have hgood := g4.2 l.length (tn i₀) (by
    rw [s3]; unfold plan; rw [List.getElem?_map, List.getElem?_eq_getElem hlen, hget]; rfl) (by rw [s1]; exact c2)
  rw [s1] at hgood
  have hgr : N42_1Fin.Reg (c.turn k θ) a := hgood.ok.reg
  have hfin : (Outward.atStage k b (plan ps) g (l.length + 1)).state.past.finish = c.chart (pt (a.η r)) := by
    rw [← hgeo.tip, t2]
    show c.chart (a.zipChart (N40_1Fin.tm c k i₀) (pt 0)) = _
    have e0 : N40_1Fin.tm c k i₀ = r := ENNReal.toNNReal_coe r
    rw [e0, (N4_6PostPhys.zipChart_geom hgr.gen hgr.fr.1 hgr.zero c3 c4).2.2.2]
  rw [hres] at g1
  rw [← hfin, ← hR.past]
  rw [gchord_eq]
  refine g1 (by rw [← gchord_eq]; exact g3.half) (by rw [hR.past]; exact hgeo.sub) ⟨by rw [hR.past, hfin]; exact c5, mv (-π) e, ?_, ?_, ?_, ?_⟩
  · rw [hR.log, List.getLast?_map, t5]; rfl
  · show 0 < e.duration
    rw [t6]; exact ENNReal.coe_pos.2 c3
  · exact t7
  · exact t8

end IGBlueprint.Lib.N42_4Fin
