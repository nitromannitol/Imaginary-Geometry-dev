import IGBlueprint.Lib.N79_1RulMovCrv
import IGBlueprint.Lib.N10_7FinVis

/-!
# Step 1b of 79.1, `MoveStep`: the line lands

`first_part`, `through_part`, `piece_part`: visits of an initial piece. `land`: if the lines up to all high levels have the same past `P` before
the entrance `x` of the last disk, and then are initial pieces of the chord `G` of that disk, then `P` followed by `G` up to the outer edge is a
graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N60_4Fin (sub_part part_all join_split join_adj part_start part_finish part_tr run_cont)

variable {A B : Curve} {c : ℝ} {x : Sph}

theorem first_part (hB : B.Simple) (hc : c ∈ Ioc (0 : ℝ) 1) (e : A = B.part 0 c) (hx : x ∈ A.trace) :
    B.firstTime {x} = c * A.firstTime {x} := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
  have h3 : A.run (A.firstTime {x}) = B.run (c * A.firstTime {x}) := by
    conv_lhs => rw [e]
    rw [N48_3Fin.part_run B ⟨hc.1.le, hc.2⟩ (e ▸ h1), ← e]
  rw [h2] at h3
  have := first_eq hB (t := c * A.firstTime {x}) ⟨mul_nonneg hc.1.le h1.1, (mul_le_of_le_one_right hc.1.le h1.2).trans hc.2⟩
  rwa [← h3] at this

theorem through_part (hB : B.Simple) (hc : c ∈ Ioc (0 : ℝ) 1) (e : A = B.part 0 c) (hx : x ∈ A.trace) :
    A.through {x} = B.through {x} := by
  have h1 := (N17_2Step.firstTime_spec hx).1
  unfold Curve.through
  rw [first_part hB hc e hx]
  conv_lhs => rw [e]
  rw [N50_2Fin.TailE.part_part B ⟨hc.1.le, hc.2⟩ i0 (e ▸ h1), mul_zero, ← e]

theorem piece_part {D : Chamber} (hB : B.Simple) (hc : c ∈ Ioc (0 : ℝ) 1) (e : A = B.part 0 c) (h1 : D.enter ∈ A.trace) (h2 : D.leave ∈ A.trace) :
    D.piece A = D.piece B := by
  have h3 := (N17_2Step.firstTime_spec h1).1
  have h4 := (N17_2Step.firstTime_spec h2).1
  show A.part (A.firstTime {D.enter}) (A.firstTime {D.leave}) = B.part (B.firstTime {D.enter}) (B.firstTime {D.leave})
  rw [first_part hB hc e h1, first_part hB hc e h2]
  conv_lhs => rw [e]
  rw [N50_2Fin.TailE.part_part B ⟨hc.1.le, hc.2⟩ (e ▸ h3) (e ▸ h4), ← e]

/-- A simple curve is not an initial piece of length zero. -/
theorem prefix_pos (hA : A.Simple) (h : A.Prefix B) : ∃ c ∈ Ioc (0 : ℝ) 1, A = B.part 0 c := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 fun h0 => ?_, hc.2⟩, e.symm⟩
  have h1 : A.run 0 = A.run 1 := by
    show A.start = A.finish
    rw [← e, part_start, part_finish, h0]
  exact zero_ne_one (hA i0 i1 h1)

/-- Two nested lines have the same past before a common point. -/
theorem through_nested (hA : A.Simple) (hB : B.Simple) (h : A.Prefix B ∨ B.Prefix A) (h1 : x ∈ A.trace) (h2 : x ∈ B.trace) :
    A.through {x} = B.through {x} := by
  rcases h with h | h
  · obtain ⟨c, hc, e⟩ := prefix_pos hA h
    exact through_part hB hc e h1
  · obtain ⟨c, hc, e⟩ := prefix_pos hB h
    exact (through_part hA hc e h2).symm

/-- The first visit of the outer edge by a curve which stays at finite places. -/
theorem edge_time {I : AnnularCut} {G : Curve} (hp : pole ∉ G.trace) (h : G.finish ∈ I.oneEdge) :
    G.run (G.firstTime I.oneEdge) ∈ I.oneEdge ∧ ∀ t ∈ Ico (0 : ℝ) (G.firstTime I.oneEdge), G.run t ∉ I.oneEdge := by
  have hT := N15_3G1Cut.firstTime_mem G I.oneEdge
  constructor
  · have e : {t ∈ unitInterval | G.run t ∈ I.oneEdge} = {t ∈ unitInterval | G.run t ∈ edge' I} := by
      ext t
      refine ⟨fun ht => ⟨ht.1, mem_insert_of_mem _ ht.2⟩, fun ht => ⟨ht.1, ht.2.resolve_left fun h0 => hp ?_⟩⟩
      rw [← h0]; exact ⟨t, ht.1, rfl⟩
    have e' : G.firstTime I.oneEdge = G.firstTime (edge' I) := by unfold Curve.firstTime; rw [e]
    rcases hT.2.eq_or_lt with h1 | h1
    · rw [h1]; exact h
    · have h2 := N27_4.run_firstTime_mem (isClosed_edge' I) (e' ▸ h1)
      rw [← e'] at h2
      exact h2.resolve_left fun h0 => hp ⟨_, hT, h0⟩
  · intro t ht h1
    exact absurd (csInf_le (N15_3G1Cut.firstTime_bdd G _) (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.le.trans hT.2⟩, h1⟩)) (not_le.2 ht.2)

/-- **The line lands.** -/
theorem land {p : PairParameters} {I : AnnularCut} {j : Bool} {h : Fld I.window} {L : ℕ → Curve} {N : ℕ} {P G : Curve} (hI : 0 < I.modulus)
    (hL : ∀ n, N ≤ n → I.lineBefore p h j (L n) ∧ (∃ w, (L n).finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧ x ∈ (L n).trace ∧
      (L n).through {x} = P ∧ ∃ c ∈ Ioc (0 : ℝ) 1, (L n).part ((L n).firstTime {x}) 1 = G.part 0 c)
    (hGs : G.start = x) (hGe : G.finish ∈ I.oneEdge)
    (hGr : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, G.run t = pt w ∧ 0 ≤ w.re ∧ w.re ≤ I.modulus) (hx : x ∉ I.oneEdge) :
    ∃ B, I.graphAt p h j B ∧ B.through {x} = P ∧ B.after (B.through {x}) = G.through I.oneEdge ∧
      ∀ n, N ≤ n → ∃ c ∈ Ioo (0 : ℝ) 1, L n = B.part 0 c := by
  have hpole : pole ∉ G.trace := by
    rintro ⟨t, ht, e⟩
    obtain ⟨w, hw, -⟩ := hGr t ht
    exact OnePoint.coe_ne_infty w (hw.symm.trans e)
  have hoff : ∀ n, N ≤ n → ∀ z ∈ (L n).trace, z ∉ I.oneEdge := by
    rintro n hn z hz ⟨w, hw, rfl⟩
    have hw' : w.re = I.modulus := hw
    rcases (hL n hn).1.2.2.2.1 hz with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · rw [OnePoint.coe_injective e] at hv; exact absurd hw' hv.2.ne
    · rw [OnePoint.coe_injective e] at hv
      have hv' : w.re = 0 := hv
      exact hI.ne (hv'.symm.trans hw')
  obtain ⟨hT1, hT2⟩ := edge_time hpole hGe
  have hT := N15_3G1Cut.firstTime_mem G I.oneEdge
  set T := G.firstTime I.oneEdge with hTd
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h0 => hx (by rw [← hGs]; show G.run 0 ∈ _; rwa [h0])
  have hG' : G.through I.oneEdge = G.part 0 T := rfl
  set G' := G.part 0 T with hGd
  have hG'r : ∀ s ∈ Icc (0 : ℝ) 1, G'.run s = G.run (T * s) := fun s hs => N48_3Fin.part_run G hT hs
  have hG's : G'.start = x := by rw [hGd, part_start]; exact hGs
  have hG'f : G'.finish ∈ I.oneEdge := by rw [hGd, part_finish]; exact hT1
  -- the pieces in the last disk
  have hcut : ∀ n, N ≤ n → ∃ c ∈ Icc (0 : ℝ) 1, (L n).part ((L n).firstTime {x}) 1 = G'.part 0 c := by
    intro n hn
    obtain ⟨h1, h2, h3, h4, c, hc, e⟩ := hL n hn
    have hf := (N17_2Step.firstTime_spec h3).1
    have hcT : c < T := by
      by_contra h5
      have h6 : G.run T ∈ ((L n).part ((L n).firstTime {x}) 1).trace := by
        rw [e, part_tr G le_rfl hc.1.le hc.2]; exact ⟨T, ⟨hT.1, not_lt.1 h5⟩, rfl⟩
      rw [part_tr _ hf.1 hf.2 le_rfl] at h6
      exact hoff n hn _ (image_mono (Icc_subset_Icc_left hf.1) h6) hT1
    have hq : c / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc.1.le hT.1, (div_le_one hT0).2 hcT.le⟩
    refine ⟨c / T, hq, ?_⟩
    rw [e, hGd, N50_2Fin.TailE.part_part G hT i0 hq, mul_zero, mul_div_cancel₀ _ hT0.ne']
  have hPf : P.finish = x := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hL N le_rfl
    rw [← h4, Curve.through, part_finish]; exact (N17_2Step.firstTime_spec h3).2
  have hPs : P.start = I.start j := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hL N le_rfl
    rw [← h4, Curve.through, part_start]; exact h1.2.1
  have hPt : P.trace ⊆ (L N).trace := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hL N le_rfl
    have hf := (N17_2Step.firstTime_spec h3).1
    rw [← h4, Curve.through, part_tr _ le_rfl hf.1 hf.2]; exact image_mono (Icc_subset_Icc_right hf.2)
  obtain ⟨θ, hθ, j1, j2⟩ := join_split (hPf.trans hG's.symm)
  set B := P.join G' with hBd
  have hBs : B.start = I.start j := by rw [← hPs, ← j1, part_start]; rfl
  have hBf : B.finish = G'.finish := by rw [← j2, part_finish]; rfl
  have hBo : B.finish ∈ I.oneEdge := hBf ▸ hG'f
  have hstart : I.start j ∉ I.oneEdge := by
    have := hoff N le_rfl (L N).start ⟨0, i0, rfl⟩
    rwa [(hL N le_rfl).1.2.1] at this
  have hne : B.start ≠ B.finish := fun e => hstart (hBs ▸ e ▸ hBo)
  -- the lines are initial pieces
  have hpre : ∀ n, N ≤ n → ∃ c ∈ Ioo (0 : ℝ) 1, L n = B.part 0 c := by
    intro n hn
    obtain ⟨c, hc, e⟩ := hcut n hn
    obtain ⟨h1, h2, h3, h4, -⟩ := hL n hn
    have hf := (N17_2Step.firstTime_spec h3).1
    obtain ⟨b, hb, e'⟩ := tail_part B hθ hc
    have h5 : L n = B.part 0 b := by
      rw [← part_all (L n), ← join_adj (L n) hf.1 hf.2, e, ← j2, e', show (L n).part 0 ((L n).firstTime {x}) = P from h4, ← j1,
        join_adj B hθ.1 hb.1]
    refine ⟨b, ⟨lt_of_le_of_ne (hθ.1.trans hb.1) fun h0 => ?_, lt_of_le_of_ne hb.2 fun h0 => ?_⟩, h5⟩
    · have h6 : (L n).run 0 = (L n).run 1 := by
        show (L n).start = (L n).finish
        rw [h5, part_start, part_finish, h0]
      exact zero_ne_one (h1.1 i0 i1 h6)
    · refine hoff n hn (L n).finish ⟨1, i1, rfl⟩ ?_
      rw [h5, h0, part_all]; exact hBo
  -- before the end the path is in the strip or on its inner edge
  have hr : ∀ t ∈ Ico (0 : ℝ) 1, ∃ w : ℂ, B.run t = pt w ∧ 0 ≤ w.re ∧ w.re < I.modulus := by
    intro t ht
    rcases le_total t θ with htθ | htθ
    · have h1 : B.run t ∈ (L N).trace := hPt (by rw [← j1, part_tr B le_rfl hθ.1 hθ.2]; exact ⟨t, ⟨ht.1, htθ⟩, rfl⟩)
      rcases (hL N le_rfl).1.2.2.2.1 h1 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · exact ⟨v, e.symm, hv.1.le, hv.2⟩
      · have hv' : v.re = 0 := hv
        exact ⟨v, e.symm, hv'.ge, by rw [hv']; exact hI⟩
    · have hθ1 : 0 < 1 - θ := by linarith [ht.2]
      obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun s => B.run (θ + (1 - θ) * s)) ((run_cont B).comp (by fun_prop)).continuousOn
      have hφr : ∀ u ∈ Icc (0 : ℝ) 1, G'.run (φ u) = B.run (θ + (1 - θ) * u) := fun u hu => by rw [← j2]; exact hφ.run u hu
      set a := (t - θ) / (1 - θ) with had
      have ha : a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hθ1.le, (div_le_one hθ1).2 (by linarith [ht.2])⟩
      have hta : ∀ u : ℝ, θ + (1 - θ) * ((u - θ) / (1 - θ)) = u := fun u => by rw [mul_div_cancel₀ _ hθ1.ne']; ring
      have h1 := hφr a ha
      rw [had, hta t, ← had] at h1
      have h2 : φ a ∈ Icc (0 : ℝ) 1 := hφ.maps ha
      have h3 : φ a < 1 := by
        refine lt_of_le_of_ne h2.2 fun h0 => ?_
        have hc : ∀ u ∈ Icc t 1, B.run u = G'.run 1 := fun u hu => by
          have hu' : (u - θ) / (1 - θ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hu.1]) hθ1.le, (div_le_one hθ1).2 (by linarith [hu.2])⟩
          have h4 := hφr _ hu'
          rw [hta u] at h4
          have h5 : φ a ≤ φ ((u - θ) / (1 - θ)) := hφ.mono ha hu' (div_le_div_of_nonneg_right (by linarith [hu.1]) hθ1.le)
          rw [← h4, le_antisymm (hφ.maps hu').2 (h0 ▸ h5)]
        obtain ⟨u, hu1, hu2, hu3⟩ := N38_1Fin.no_pause hne (s := ⟨t, ht.1, ht.2.le⟩) (t := 1) ht.2
        refine hu3 ?_
        have e1 : B.run u = B.rep u := N17_2Chart.run_coe B u
        have e2 : B.run t = B.rep ⟨t, ht.1, ht.2.le⟩ := N17_2Chart.run_coe B ⟨t, ht.1, ht.2.le⟩
        rw [← e1, ← e2, hc u ⟨hu1, hu2⟩, hc t ⟨le_rfl, ht.2.le⟩]
      have h4 : T * φ a < T := by nlinarith
      obtain ⟨w, hw, hw1, hw2⟩ := hGr (T * φ a) ⟨mul_nonneg hT.1 h2.1, h4.le.trans hT.2⟩
      have h5 : B.run t = pt w := by rw [← h1, hG'r _ h2, hw]
      refine ⟨w, h5, hw1, lt_of_le_of_ne hw2 fun h6 => ?_⟩
      exact hT2 _ ⟨mul_nonneg hT.1 h2.1, h4⟩ ⟨w, h6, hw.symm⟩
  have hgr : I.graphAt p h j B := graph_of_lines hBs hBo hr fun n hn => by
    obtain ⟨h1, h2, -⟩ := hL n hn
    exact ⟨L n, h1, h2, hpre n hn⟩
  have hthr : B.through {x} = P := by
    obtain ⟨c, hc, e⟩ := hpre N le_rfl
    rw [← through_part hgr.1 ⟨hc.1, hc.2.le⟩ e (hL N le_rfl).2.2.1]; exact (hL N le_rfl).2.2.2.1
  refine ⟨B, hgr, hthr, ?_, hpre⟩
  rw [hthr, ← j1, N10_7Fin.after_part hgr.1 hθ, j2, hG']

end IGBlueprint.Lib.N79_1RulMov
