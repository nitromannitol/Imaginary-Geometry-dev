import IGBlueprint.Lib.N78_BdsEdg
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N17_2Step

/-!
# 78.1, `boundary_steps`: the point where an auxiliary meets its path

This point lies on a free arc of the line. Near an angle which shows it the time on the line is one continuous function `τ` of the angle, strictly monotone
near every other angle; so `τ` takes the time of the point once only, and it is strictly monotone on both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3 N78_Dec

variable {e : Exp} {m : Curve × Curve}

theorem run_not (h : Fine e m) (hoff : ∀ j, Disjoint ((Datum.lineOf m j).run '' e.arc j) (Datum.lineOf m (!j)).trace) {i j : Bool}
    {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ e.arc j) (he : (Datum.lineOf m i).run s = (Datum.lineOf m j).run t) : i = j ∧ s = t := by
  by_cases hij : i = j
  · subst hij
    have h1 : s ∈ (Datum.lineOf m i).times ((Datum.lineOf m i).run t) := ⟨⟨hs.1, hs.2.le⟩, he⟩
    rw [h.once i t ht] at h1
    exact ⟨rfl, h1⟩
  · have : i = !j := by cases i <;> cases j <;> simp_all
    subst this
    exact absurd ⟨s, ⟨hs.1, hs.2.le⟩, he⟩ (Set.disjoint_left.1 (hoff j) (mem_image_of_mem _ ht))

/-- The time near a point of a free arc. -/
theorem time_near (h : Fine e m) (hoff : ∀ j, Disjoint ((Datum.lineOf m j).run '' e.arc j) (Datum.lineOf m (!j)).trace) {j : Bool} {y t : ℝ}
    (ht : t ∈ e.arc j) (hy : Datum.edge e m y = (Datum.lineOf m j).run t) :
    ∃ δ > 0, ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo (y - δ) (y + δ)) ∧ ∀ z ∈ Ioo (y - δ) (y + δ), τ z ∈ e.arc j ∧
      (Datum.lineOf m j).run (τ z) = Datum.edge e m z := by
  have hA : IsOpen (e.arc j) := isOpen_Ioo
  have hrun := N17_2Window.continuous_run (Datum.lineOf m j)
  have hcl : ∀ F : Set ℝ, IsClosed F → IsClosed ((Datum.lineOf m j).run '' (Icc 0 1 ∩ F)) := fun F hF =>
    ((isCompact_Icc.inter_right hF).image hrun).isClosed
  have htI : ∀ {s}, s ∈ e.arc j → s ∈ Ico (0 : ℝ) 1 := fun hs => Ioo_subset_Ico_self (h.arc j hs)
  -- the rest of the two lines is far
  set K : Set Sph := (Datum.lineOf m j).run '' (Icc 0 1 ∩ (e.arc j)ᶜ) ∪ (Datum.lineOf m (!j)).trace with hK
  have hKc : IsClosed K := (hcl _ hA.isClosed_compl).union (N77_4Cht.trace_compact _).isClosed
  have hyK : Datum.edge e m y ∉ K := by
    rw [hy]
    rintro (⟨s, ⟨hs, hsA⟩, he⟩ | hs)
    · have h1 : s ∈ (Datum.lineOf m j).times ((Datum.lineOf m j).run t) := ⟨hs, he⟩
      rw [h.once j t ht] at h1
      exact hsA (mem_singleton_iff.1 h1 ▸ ht)
    · exact Set.disjoint_left.1 (hoff j) (mem_image_of_mem _ ht) hs
  obtain ⟨δ, hδ, hD⟩ := Metric.mem_nhds_iff.1 ((cont_edge h).continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hyK))
  rw [Real.ball_eq_Ioo] at hD
  have hex : ∀ z, ∃ s, z ∈ Ioo (y - δ) (y + δ) → s ∈ e.arc j ∧ (Datum.lineOf m j).run s = Datum.edge e m z := by
    intro z
    by_cases hz : z ∈ Ioo (y - δ) (y + δ)
    · have h1 : Datum.edge e m z ∉ K := hD hz
      have h2 : Datum.edge e m z ∈ (Datum.lineOf m j).trace := by
        have h3 := edge_mem h z
        rw [hK] at h1
        cases j
        · exact h3.resolve_right fun q => h1 (Or.inr q)
        · exact h3.resolve_left fun q => h1 (Or.inr q)
      obtain ⟨s, hs, he⟩ := h2
      refine ⟨s, fun _ => ⟨?_, he⟩⟩
      by_contra hsA
      exact h1 (Or.inl ⟨s, ⟨hs, hsA⟩, he⟩)
    · exact ⟨0, fun h1 => absurd h1 hz⟩
  choose τ hτ using hex
  refine ⟨δ, hδ, τ, fun z hz => ?_, hτ⟩
  rw [ContinuousWithinAt, _root_.tendsto_nhds]
  intro N hN hzN
  have h1 : Datum.edge e m z ∉ (Datum.lineOf m j).run '' (Icc 0 1 ∩ Nᶜ) := by
    rintro ⟨s, ⟨hs, hsN⟩, he⟩
    have h2 : s ∈ (Datum.lineOf m j).times ((Datum.lineOf m j).run (τ z)) := ⟨hs, he.trans (hτ z hz).2.symm⟩
    rw [h.once j _ (hτ z hz).1] at h2
    exact hsN (mem_singleton_iff.1 h2 ▸ hzN)
  have h2 := (cont_edge h).continuousAt.preimage_mem_nhds ((hcl _ hN.isClosed_compl).isOpen_compl.mem_nhds h1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hw'
  by_contra hwN
  obtain ⟨g1, g2⟩ := hτ w hw'
  exact hw ⟨τ w, ⟨Ico_subset_Icc_self (htI g1), hwN⟩, g2⟩

/-- **A point of a free arc**, if the boundary does not turn at the other points of the arc. -/
theorem reads_at (h : Fine e m) (hoff : ∀ j, Disjoint ((Datum.lineOf m j).run '' e.arc j) (Datum.lineOf m (!j)).trace) {j : Bool} {y t : ℝ}
    (ht : t ∈ e.arc j) (hy : Datum.edge e m y = (Datum.lineOf m j).run t)
    (H : ∀ z, Datum.edge e m z ∈ (Datum.lineOf m j).run '' e.arc j → Datum.edge e m z ≠ Datum.edge e m y →
      ∃ ε > 0, Reads e m (Ioo (z - ε) (z + ε))) : SideReads e m y := by
  obtain ⟨δ, hδ, τ, hc, hτ⟩ := time_near h hoff ht hy
  have htI : ∀ {s}, s ∈ e.arc j → s ∈ Ico (0 : ℝ) 1 := fun hs => Ioo_subset_Ico_self (h.arc j hs)
  have hyD : y ∈ Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
  have hty : τ y = t := (run_not h hoff (htI (hτ y hyD).1) ht ((hτ y hyD).2.trans hy)).2
  -- strictly monotone near the other angles
  have hm : ∀ z ∈ Ioo (y - δ) (y + δ), τ z ≠ t → MonoNear τ z := by
    intro z hz hzt
    obtain ⟨g1, g2⟩ := hτ z hz
    obtain ⟨ε, hε, i, σ, -, hd, hr⟩ := H z (g2 ▸ mem_image_of_mem _ g1) fun he =>
      hzt (run_not h hoff (htI g1) ht (g2.trans (he.trans hy))).2
    obtain ⟨ε', hε', hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo z hz
    rw [Real.ball_eq_Ioo] at hsub
    have l1 : min ε ε' ≤ ε := min_le_left _ _
    have l2 : min ε ε' ≤ ε' := min_le_right _ _
    have s1 : Ioo (z - min ε ε') (z + min ε ε') ⊆ Ioo (z - ε) (z + ε) := Ioo_subset_Ioo (by linarith) (by linarith)
    have hEq : EqOn σ τ (Ioo (z - min ε ε') (z + min ε ε')) := fun w hw => by
      obtain ⟨q1, q2⟩ := hτ w (hsub ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      exact (run_not h hoff (hr w (s1 hw)).1 q1 ((hr w (s1 hw)).2.trans q2.symm)).2
    exact ⟨min ε ε', lt_min hε hε', hd.imp (fun q => (q.mono s1).congr hEq) fun q => (q.mono s1).congr hEq⟩
  -- the time `t` is taken once
  have hconst : ∀ a b, a < b → Icc a b ⊆ Ioo (y - δ) (y + δ) → τ a = t → τ b = t → False := by
    intro a b hab hs ha hb
    have hcab := hc.mono hs
    have hall : ∀ z ∈ Icc a b, τ z = t := by
      intro z hz
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨z, hz⟩ hcab
        have hwz : τ w ≤ τ z := hmin hz
        have hwt : τ w ≠ t := (hwz.trans_lt hlt).ne
        have hwo : w ∈ Ioo a b := ⟨lt_of_le_of_ne hw.1 fun q => hwt (q ▸ ha), lt_of_le_of_ne hw.2 fun q => hwt (q ▸ hb)⟩
        exact no_extr (hm w (hs hw) hwt) (Or.inl (hmin.isLocalMin (Icc_mem_nhds hwo.1 hwo.2)))
      · obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz⟩ hcab
        have hwz : τ z ≤ τ w := hmax hz
        have hwt : τ w ≠ t := (hlt.trans_le hwz).ne'
        have hwo : w ∈ Ioo a b := ⟨lt_of_le_of_ne hw.1 fun q => hwt (q ▸ ha), lt_of_le_of_ne hw.2 fun q => hwt (q ▸ hb)⟩
        exact no_extr (hm w (hs hw) hwt) (Or.inr (hmax.isLocalMax (Icc_mem_nhds hwo.1 hwo.2)))
    refine edge_not_const h (x := (a + b) / 2) (r := (b - a) / 2) (by linarith) (h.ne_pole j (htI ht)) fun s hs' => ?_
    have h1 : s ∈ Icc a b := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rw [← (hτ s (hs h1)).2, hall s h1]
  have hne : ∀ z ∈ Ioo (y - δ) (y + δ), z ≠ y → τ z ≠ t := by
    intro z hz hzy hzt
    rcases lt_or_gt_of_ne hzy with q | q
    · exact hconst z y q (Icc_subset_Ioo hz.1 hyD.2) hzt hty
    · exact hconst y z q (Icc_subset_Ioo hyD.1 hz.2) hty hzt
  have side : ∀ a b, Ioo a b ⊆ Ioo (y - δ) (y + δ) → y ∉ Ioo a b → Reads e m (Ioo a b) := fun a b hs hyn =>
    ⟨j, τ, hc.mono hs, mono_glue (hc.mono hs) fun z hz => hm z (hs hz) (hne z (hs hz) fun q => hyn (q ▸ hz)),
      fun z hz => ⟨htI (hτ z (hs hz)).1, (hτ z (hs hz)).2⟩⟩
  exact ⟨δ, hδ, side _ _ (Ioo_subset_Ioo le_rfl (by linarith)) fun q => lt_irrefl _ q.2,
    side _ _ (Ioo_subset_Ioo (by linarith) le_rfl) fun q => lt_irrefl _ q.1⟩

/-- The line of a pair on `Base` is the auxiliary and the tail of the path. -/
theorem line_trace {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (j : Bool) :
    (line e x γ j).trace = (aux e x γ j).trace ∪ ((pr x j).part (arrive e x γ j) 1).trace := by
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, hfin, -⟩ := hj j
  refine N42_1JoinGeometry.trace_join ?_
  rw [N1_1J.part_start]
  exact (N17_2Step.firstTime_spec hfin).2.symm

/-- **Every angle**, from the two parts. -/
theorem side_reads {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (h1 : ∀ (j : Bool) (y : ℝ), Datum.edge e (two e x γ) y ∈ (aux e x γ j).trace \ {(aux e x γ j).finish} → Good e (two e x γ) y)
    (h2 : ∀ (j : Bool) (y : ℝ), Datum.edge e (two e x γ) y ∈ ((pr x j).part (arrive e x γ j) 1).trace \ {(aux e x γ j).finish} →
      Good e (two e x γ) y) (y : ℝ) : SideReads e (two e x γ) y := by
  have hF : Fine e (two e x γ) := fine_of_base (q := (x, γ)) hB
  have hl : ∀ j, Datum.lineOf (two e x γ) j = line e x γ j := by rintro (_ | _) <;> rfl
  obtain ⟨j, hj⟩ : ∃ j, Datum.edge e (two e x γ) y ∈ (line e x γ j).trace := by
    rcases edge_mem hF y with q | q
    · exact ⟨false, q⟩
    · exact ⟨true, q⟩
  rw [line_trace hB] at hj
  by_cases hf : Datum.edge e (two e x γ) y = (aux e x γ j).finish
  swap
  · rcases hj with q | q
    · exact (h1 j y ⟨q, hf⟩).1
    · exact (h2 j y ⟨q, hf⟩).1
  have hb := hB
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := hb
  have hoff : ∀ i, Disjoint ((Datum.lineOf (two e x γ) i).run '' e.arc i) (Datum.lineOf (two e x γ) (!i)).trace := fun i => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3, -⟩ := hc i
    rw [hl, hl]; exact h3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨t, ht, hte⟩, -⟩ := hc j
  refine reads_at hF hoff ht (by rw [hf, hl]; exact hte.symm) fun z hz hzy => ?_
  have hz' : Datum.edge e (two e x γ) z ∈ (line e x γ j).trace := by
    obtain ⟨s, hs, he⟩ := hz
    rw [← he, hl]; exact ⟨s, Ioo_subset_Icc_self (hF.arc j hs), rfl⟩
  rw [line_trace hB] at hz'
  rw [hf] at hzy
  rcases hz' with q | q
  · exact (h1 j z ⟨q, hzy⟩).2 ⟨j, hz⟩
  · exact (h2 j z ⟨q, hzy⟩).2 ⟨j, hz⟩

end IGBlueprint.Lib.N78_Bds
