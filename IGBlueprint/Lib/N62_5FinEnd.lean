import IGBlueprint.Lib.N62_5FinDefs
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N8_4FinDn

/-!
# Node 62.5: the end points of the copies and of the completed curve

`endsStep : EndsStep`, `joinStep : JoinStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit place_facts target_pole target_zero width_pos turn_entry entry_real exists_clocked map_ofFun ofFun_run
  sign_cancel)
open IGBlueprint.Lib.N59_2Fin (hf ext)

theorem start_join {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := by
  rw [WindSwap.join_eq h, N4_3Rep.start_ofRaw, N7_3Fin.pj_apply]
  norm_num [Curve.start]

variable {a : Arrival}

/-- The end points of the copy of a chord. -/
theorem copy_ends (S : Slit a.stem a.z a.x a.port a.seam) {j : ℕ} {c : Curve} (hc : Ends c) :
    (copyOf a j c).start = realPt a.x ∧ (copyOf a j c).finish = if j < a.turns then realPt a.x else pole := by
  obtain ⟨p1, p2, p3, -⟩ := place_facts S a.chosen
  obtain ⟨c1, c2, c3⟩ := hc
  unfold copyOf
  by_cases ht : j < a.turns
  · have hw := width_pos S
    have hT : N47_2Fin.Turn (targetMap (-a.width)) := N47_2Fin.turn_target (neg_ne_zero.2 hw.ne')
    obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts c3 hT.cont.continuousOn
    have hsub : (c.map (targetMap (-a.width))).trace ⊆ closure half := by
      rw [m3]; rintro _ ⟨q, hq, rfl⟩; exact hT.maps' (c3 hq)
    obtain ⟨n1, n2, -⟩ := N7_3Fin.map_facts hsub p1
    rw [ite_eq_left ht, ite_eq_left ht, n1, n2, m1, m2, c1, c2, target_zero hw, target_pole]
    exact ⟨p2, p3⟩
  · obtain ⟨n1, n2, -⟩ := N7_3Fin.map_facts c3 p1
    rw [ite_eq_right ht, ite_eq_right ht, n1, n2, c1, c2]
    refine ⟨p2, ?_⟩
    have h1 : a.entry a.chosen pole = pole := by
      unfold Arrival.entry
      cases a.chosen <;> rfl
    show a.stem.hydroChart (a.entry a.chosen pole) = pole
    rw [h1]; exact S.f_pole

/-- **The end points.** -/
theorem endsStep : EndsStep := by
  intro a C S hC
  have h1 : ∀ j ≤ a.turns, _ := fun j hj => copy_ends S (j := j) (hC j hj)
  refine ⟨h1, ?_⟩
  -- the partial joins
  have key : ∀ n ≤ a.turns + 1, (((List.range n).map fun j => copyOf a j (C j)).foldl Curve.join a.stem).start = pt a.z ∧
      (((List.range n).map fun j => copyOf a j (C j)).foldl Curve.join a.stem).finish = if n ≤ a.turns then realPt a.x else pole := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨S.start, by rw [ite_eq_left (Nat.zero_le _)]; exact S.finish⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [ite_eq_left (by omega : n ≤ a.turns)] at i2
      obtain ⟨j1, j2⟩ := h1 n (by omega)
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      have h2 := i2.trans j1.symm
      rw [start_join h2, N8_4Fin.finish_join' h2, j2]
      exact ⟨i1, if_congr (by omega) rfl rfl⟩
  have h3 := key (a.turns + 1) le_rfl
  rw [ite_eq_right (by omega : ¬ a.turns + 1 ≤ a.turns)] at h3
  exact h3

/-- **The completed curve is simple** when there is one chord, which avoids the slit. -/
theorem joinStep : JoinStep := by
  intro a c S hs hc hcs hcl
  obtain ⟨p1, p2, p3, p4⟩ := place_facts S a.chosen
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨n1, n2, n3⟩ := N7_3Fin.map_facts c3 p1
  have hw := width_pos S
  have hm := S.mid
  have hab : a.stem.finish = (c.map (a.place a.chosen)).start := by rw [n1, c1, p2]; exact S.finish
  have hinj : InjOn (a.place a.chosen) c.trace := by
    refine p4 _ c3 (fun y hy => hcl y ⟨le_trans ?_ hy.1, hy.2⟩) (.inr (hcl _ ⟨le_rfl, by linarith⟩))
    have e1 : a.port .left = a.corners.1 := rfl
    have e2 : a.port .right = a.corners.2 := rfl
    rw [e1, e2] at hm
    unfold Arrival.width
    cases a.chosen
    · show -(a.corners.2 - a.corners.1) ≤ -1 * (a.seam - a.corners.1); linarith [hm.2]
    · show -(a.corners.2 - a.corners.1) ≤ 1 * (a.seam - a.corners.2); linarith [hm.1]
  have hsimple : (c.map (a.place a.chosen)).Simple := by
    have h1 : ContinuousOn c.run (Icc 0 1) := (N17_2Window.continuous_run c).continuousOn
    have h2 : ContinuousOn (fun u => a.place a.chosen (c.run u)) (Icc 0 1) := p1.comp h1 fun u hu => c3 ⟨u, hu, rfl⟩
    have h3 : c.map (a.place a.chosen) = Curve.ofFun fun u => a.place a.chosen (c.run u) := by
      conv_lhs => rw [← ofFun_run c]
      exact map_ofFun h1 h2
    obtain ⟨φ, hφ⟩ := exists_clocked h2
    rw [h3]
    exact hφ.simple fun u hu v hv huv => hcs hu hv (hinj ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv)
  refine N7_3Fin.simple_join hab hs hsimple fun p hp hp' => ?_
  rw [n1, c1, p2]
  rw [n3] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  rcases N7_3Fin.closed_cases (c3 hq) with h | rfl | ⟨y, rfl⟩
  · exfalso
    have h1 : a.entry a.chosen q ∈ half := by
      have := (turn_entry a a.chosen).image
      rw [← this]; exact ⟨q, h, rfl⟩
    obtain ⟨v, hv, hv'⟩ := h1
    have h2 : a.place a.chosen q = pt (hf a.stem v) := by
      show a.stem.hydroChart (a.entry a.chosen q) = _
      rw [← hv']; exact S.f_pt (le_of_lt hv)
    rw [h2] at hp
    exact (S.ext_sub_H (S.bij.mapsTo hv)).2 hp
  · exfalso
    have h1 : a.entry a.chosen pole = pole := by
      unfold Arrival.entry
      cases a.chosen <;> rfl
    have h2 : a.place a.chosen pole = pole := by
      show a.stem.hydroChart (a.entry a.chosen pole) = pole
      rw [h1]; exact S.f_pole
    rw [h2] at hp
    exact (S.trace_sub hp).2 rfl
  · by_cases hy0 : y = 0
    · rw [hy0]
      have : realPt 0 = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
      rw [this, p2]
    exfalso
    have h1 : ¬ y ∈ Ico (-a.width) 0 := fun h => hcl y h hq
    have h2 : a.port a.chosen + a.chosen.sign * y ∉ Icc (a.port .left) (a.port .right) := fun h => h1 (by
      have h3 : a.corners.1 ≤ a.port a.chosen + a.chosen.sign * y ∧ a.port a.chosen + a.chosen.sign * y ≤ a.corners.2 := h
      unfold Arrival.width
      revert h3
      generalize a.chosen = s
      intro h3
      cases s
      · have h4 : a.corners.1 ≤ a.corners.1 + -1 * y ∧ a.corners.1 + -1 * y ≤ a.corners.2 := h3
        exact ⟨by linarith [h4.2], lt_of_le_of_ne (by linarith [h4.1]) hy0⟩
      · have h4 : a.corners.1 ≤ a.corners.2 + 1 * y ∧ a.corners.2 + 1 * y ≤ a.corners.2 := h3
        exact ⟨by linarith [h4.1], lt_of_le_of_ne (by linarith [h4.2]) hy0⟩)
    obtain ⟨h3, h4⟩ := S.out_real h2
    have h5 : a.place a.chosen (realPt y) = pt (hf a.stem ((a.port a.chosen + a.chosen.sign * y : ℝ) : ℂ)) := by
      show a.stem.hydroChart (a.entry a.chosen (realPt y)) = _
      rw [entry_real]; exact S.f_real _
    rw [h5] at hp
    have h6 := S.trace_real hp (by rw [h4]; exact Complex.ofReal_im _)
    exact h3 (by rw [h6]; exact Complex.ofReal_re _)

end IGBlueprint.Lib.N62_5Fin
