import IGBlueprint.Lib.N78_MwcDat
import IGBlueprint.Lib.N78_MudWid
import IGBlueprint.Lib.N65_4FinPCht
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 78.1, `ChamberStep`: the path after its exit from the region

`crossProp` gives the path after the start of its crossing as a join of the crossing and the outer line. If the outer line does not start at the end of the
crossing, this join is no path: then it is the fixed curve `junk`, which is almost surely not on the path (`Safe`, `ae_safe`). `tails`: so the path after its
exit is the outer line, as in `roles`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_Mwc (Runs runs_of)

attribute [-instance] IGBlueprint.curveTopology

/-- The value of an invalid path. -/
def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem join_junk {a b : Curve} (h : a.finish ≠ b.start) : a.join b = junk := by
  have h1 : (fun p : RawCurve => ∀ u, p u = (fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1)) u) = fun _ => False := by
    funext p
    refine eq_false fun hp => h ?_
    have cp : Continuous fun t : ℝ => p (projIcc 0 1 zero_le_one t) := p.continuous.comp continuous_projIcc
    have hv : ∀ t ∈ Icc (0:ℝ) 1, p (projIcc 0 1 zero_le_one t) = if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := fun t ht => by
      rw [hp, projIcc_of_mem _ ht]
    have e1 : p (projIcc 0 1 zero_le_one (1/2)) = a.run 1 := by
      rw [hv _ ⟨by norm_num, by norm_num⟩, ite_eq_left le_rfl]; norm_num
    have l1 : Tendsto (fun t : ℝ => p (projIcc 0 1 zero_le_one t)) (𝓝[>] (1/2)) (𝓝 (a.run 1)) := by
      rw [← e1]; exact cp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t : ℝ => b.run (2*t-1)) (𝓝[>] (1/2)) (𝓝 (b.run 0)) := by
      have hc : Continuous fun t : ℝ => b.run (2*t-1) := (N17_2Window.continuous_run b).comp (by fun_prop)
      have := (hc.continuousAt (x := 1/2)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1/2 : ℝ)))
      simpa using this
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (1/2 : ℝ) < 1 by norm_num)] with t ht
    rw [hv t ⟨by linarith [ht.1], ht.2.le⟩, ite_eq_right (not_le.2 ht.1)]
  unfold Curve.join Curve.ofFun junk
  rw [h1]

/-- The path does not hold the invalid curve. -/
def Safe (X : Curve) : Prop := pole ∈ junk.trace → (∃ w : ℂ, pt w ∈ junk.trace) → ¬ junk.trace ⊆ X.trace

theorem ae_safe {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) : ∀ᵐ x ∂P, Safe x.1 ∧ Safe x.2 := by
  by_cases h : ∃ z : ℂ, z ≠ 0 ∧ pt z ∈ junk.trace
  · obtain ⟨z, hz, h⟩ := h
    filter_upwards [N78_Mud.pair_miss hp hP hz] with x hx
    exact ⟨fun _ _ hs => hx.1 (hs h), fun _ _ hs => hx.2 (hs h)⟩
  · have key : ∀ X, Safe X := fun X h1 ⟨w, hw⟩ _ => by
      have hc : IsPreconnected junk.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run junk).continuousOn
      have hi := hc.infinite_of_nontrivial ⟨_, h1, _, hw, (OnePoint.coe_ne_infty w).symm⟩
      refine hi (((finite_singleton pole).insert (pt 0)).subset fun q hq => ?_)
      induction q using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe z =>
        by_cases hz : z = 0
        · exact Or.inl (by rw [hz]; rfl)
        · exact absurd ⟨z, hz, hq⟩ h
    exact Eventually.of_forall fun x => ⟨key _, key _⟩

/-- A path which is read on a proper line does not go back on itself. -/
theorem no_back {c : ℝ → ℂ} {X : Curve} {T : ℝ → ℝ} (hc : N29_1.ProperLine c) (cl : N78_OlfFin.Clock c X T) {t₁ t₂ e : ℝ} (h0 : 0 < t₁) (h2 : 0 ≤ t₂)
    (h21 : t₂ < t₁) (h1e : t₁ < e) (he : e ≤ 1) : X.part t₁ e ≠ X.part t₁ t₂ := by
  intro h
  have hrun := runs_of hc cl
  have mv : ∀ v : ℝ, v ∈ Icc (0:ℝ) 1 → v ≠ t₁ → N78_LshFin.Moves (fun r => X.run (t₁ + (v - t₁) * r)) := by
    intro v hv hne a b ha hab hb hc
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hd : 0 < t₁ - v := sub_pos.2 hlt
      have key : ∀ r ∈ Icc (t₁ + (v - t₁) * b) (t₁ + (v - t₁) * a), X.run r = X.run (t₁ + (v - t₁) * a) := fun r hr => by
        have e1 : t₁ + (v - t₁) * ((t₁ - r) / (t₁ - v)) = r := by field_simp; ring
        have := hc ((t₁ - r) / (t₁ - v)) ⟨by rw [le_div_iff₀ hd]; nlinarith [hr.2], by rw [div_le_iff₀ hd]; nlinarith [hr.1]⟩
        simp only [e1] at this
        exact this
      have hlt' : t₁ + (v - t₁) * b < t₁ + (v - t₁) * a := by nlinarith
      exact hrun (t₁ + (v - t₁) * b) (t₁ + (v - t₁) * a) (by nlinarith [hv.1]) hlt' (by nlinarith) fun r hr =>
        (key r hr).trans (key _ ⟨le_rfl, hlt'.le⟩).symm
    · have hd : 0 < v - t₁ := sub_pos.2 hlt
      refine hrun (t₁ + (v - t₁) * a) (t₁ + (v - t₁) * b) (by nlinarith) (by nlinarith) (by nlinarith [hv.2]) fun r hr => ?_
      have e1 : t₁ + (v - t₁) * ((r - t₁) / (v - t₁)) = r := by field_simp; ring
      have := hc ((r - t₁) / (v - t₁)) ⟨by rw [le_div_iff₀ hd]; nlinarith [hr.1], by rw [div_le_iff₀ hd]; nlinarith [hr.2]⟩
      simp only [e1] at this
      exact this
  obtain ⟨θ, a1, a2, a3, a4, a5, a6⟩ := N78_LshFin.common (N78_LshFin.part_cont X t₁ e) (N78_LshFin.part_cont X t₁ t₂)
    (mv e ⟨(h0.trans h1e).le, he⟩ h1e.ne') (mv t₂ ⟨h2, h21.le.trans (h1e.le.trans he)⟩ h21.ne) h
  choose! S hS using cl.surj
  have cS : ContinuousOn S (Ioo 0 1) := by
    rw [cl.embedding.continuousOn_iff]
    exact continuousOn_id.congr fun v hv => hS v hv
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have in1 : ∀ r ∈ Icc (0:ℝ) (1/2), t₁ + (e - t₁) * r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2, hr.1]⟩
  have in2 : ∀ r ∈ Icc (0:ℝ) (1/2), t₁ + (t₂ - t₁) * θ r ∈ Ioo (0:ℝ) 1 := fun r hr => by
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
    have b1 := (a3 hr').1
    have b2 : θ r < 1 := a5 ▸ a1 hr' m1 (by linarith [hr.2])
    exact ⟨by nlinarith, by nlinarith⟩
  have sub : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  obtain ⟨n, hn⟩ := N78_FlfFin.turns_const (S := Icc (0:ℝ) (1/2)) isPreconnected_Icc (x := fun r => c (S (t₁ + (e - t₁) * r)))
    (y := fun r => c (S (t₁ + (t₂ - t₁) * θ r)))
    (hc.cont.comp_continuousOn (cS.comp (by fun_prop) in1))
    (hc.cont.comp_continuousOn (cS.comp (continuousOn_const.add (continuousOn_const.mul (a2.mono sub))) in2)) fun r hr => by
      have := a6 r (sub hr)
      rw [← hS _ (in1 r hr), ← hS _ (in2 r hr), cl.run, cl.run] at this
      exact OnePoint.coe_injective this
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl, by norm_num⟩
  have mh : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨by norm_num, le_rfl⟩
  have n0 : n = 0 := by
    have := hn 0 m0
    simp only [a4, mul_zero] at this
    refine N78_FlfFin.deck_inj_int (w := c (S (t₁ + 0))) ?_
    rw [N78_FlfFin.deck_zero]; exact this.symm
  have := hn _ mh
  rw [n0, N78_FlfFin.deck_zero] at this
  have := congrArg T (hc.inj this)
  rw [hS _ (in1 _ mh), hS _ (in2 _ mh)] at this
  nlinarith [(a3 (sub mh)).1]

theorem no_point {c : ℝ → ℂ} {X : Curve} {T : ℝ → ℝ} (hc : N29_1.ProperLine c) (cl : N78_OlfFin.Clock c X T) {t₁ t₂ : ℝ} (h2 : 0 ≤ t₂)
    (h21 : t₂ < t₁) (h1 : t₁ ≤ 1) : X.part t₁ t₁ ≠ X.part t₁ t₂ := by
  intro h
  have h3 := congrArg Curve.trace h
  unfold Curve.part at h3
  have ct : ∀ v : ℝ, Continuous fun s : ℝ => X.run (t₁ + (v - t₁) * s) := fun v => (N17_2Window.continuous_run X).comp (by fun_prop)
  rw [N5_2.trace_ofFun (ct t₁).continuousOn, N5_2.trace_ofFun (ct t₂).continuousOn] at h3
  have key : ∀ r ∈ Icc t₂ t₁, X.run r = X.run t₁ := fun r hr => by
    have hd : 0 < t₁ - t₂ := sub_pos.2 h21
    have hm : X.run r ∈ (fun s : ℝ => X.run (t₁ + (t₂ - t₁) * s)) '' Icc 0 1 :=
      ⟨(t₁ - r) / (t₁ - t₂), ⟨div_nonneg (by linarith [hr.2]) hd.le, by rw [div_le_one hd]; linarith [hr.1]⟩, by
        show X.run _ = _
        congr 1; field_simp; ring⟩
    rw [← h3] at hm
    obtain ⟨s, -, e⟩ := hm
    rw [← e]; show X.run (t₁ + (t₁ - t₁) * s) = _
    rw [sub_self, zero_mul, add_zero]
  exact runs_of hc cl t₂ t₁ h2 h21 h1 fun r hr => (key r hr).trans (key _ ⟨le_rfl, h21.le⟩).symm

/-- **The path after its exit.** -/
theorem tail_of {c : ℝ → ℂ} {X Y : Curve} {T : ℝ → ℝ} (hX : X ∈ properCurves) (hc : N29_1.ProperLine c) (cl : N78_OlfFin.Clock c X T) (hz : Safe X)
    {t₁ t₂ : ℝ} (h1 : t₁ ∈ Icc (0:ℝ) 1) (h2 : t₂ ∈ Icc (0:ℝ) 1) (hs : X.run t₁ ≠ pole) (h0 : t₂ ≠ 0) (hY : Y.finish = pole)
    (h : (X.part t₁ t₂).join (Y.between (X.part t₁ t₂).finish pole) = X.after (X.part 0 t₁)) : X.part t₂ 1 = Y.between (X.run t₂) pole := by
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hY1 : Y.run (Y.firstTime {pole}) = pole := (N17_2Step.firstTime_spec (show pole ∈ Y.trace from ⟨1, m1, hY⟩)).2
  have hL : 0 < N1_1.Lc X := N1_1.Lc_pos_of_ne (by
    show X.start ≠ X.finish
    rw [hX.1, hX.2.1]; exact OnePoint.coe_ne_infty _)
  have t11 : t₁ < 1 := lt_of_le_of_ne h1.2 fun e => hs (by rw [e]; exact hX.2.1)
  rw [N1_1.after_part X h1 hL, N60_4Fin.part_finish] at h
  by_cases e2 : t₂ = 1
  · subst e2
    have : X.run 1 = pole := hX.2.1
    rw [this]
    unfold Curve.between Curve.part
    simp only [sub_self, zero_mul, add_zero, this, hY1]
  have hf : X.run t₂ ≠ pole := fun e => disjoint_left.1 hX.2.2 ⟨t₂, ⟨lt_of_le_of_ne h2.1 (Ne.symm h0), lt_of_le_of_ne h2.2 e2⟩, rfl⟩ (Or.inr e)
  have fY : (Y.between (X.run t₂) pole).finish = pole := by unfold Curve.between; rw [N60_4Fin.part_finish]; exact hY1
  by_cases hF : (X.part t₁ t₂).finish = (Y.between (X.run t₂) pole).start
  · have hj := hF
    rw [N60_4Fin.part_finish] at hj
    have ne : (Y.between (X.run t₂) pole).start ≠ (Y.between (X.run t₂) pole).finish := by rw [fY, ← hj]; exact hf
    rcases le_or_gt t₁ t₂ with h12 | h12
    · have a1 := N65_4Fin.after_join hF ne
      have a2 := N65_4Fin.after_join (P := X.part t₁ t₂) (Y := X.part t₂ 1) (by rw [N60_4Fin.part_finish, N60_4Fin.part_start])
        (by rw [N60_4Fin.part_finish, N60_4Fin.part_start]; exact fun e => hf (e.trans hX.2.1))
      rw [N60_4Fin.join_adj X h12 h2.2, ← h, a1] at a2
      exact a2.symm
    · obtain ⟨θ, hθ, e3, e4⟩ := N60_4Fin.join_split hF
      rw [h] at e3
      obtain ⟨e, he, e5⟩ := N72_7Fin.Fnr.part_head (c := X) hθ h1.2
      rw [e5] at e3
      rcases he.1.eq_or_lt with e6 | e6
      · exact absurd (show X.part t₁ t₁ = X.part t₁ t₂ by rw [← e6] at e3; exact e3) (no_point hc cl h2.1 h12 h1.2)
      · exact absurd e3 (no_back hc cl (lt_of_le_of_lt h2.1 h12) h2.1 h12 e6 he.2)
  · rw [join_junk hF] at h
    refine absurd (?_ : junk.trace ⊆ X.trace) (hz ?_ ?_)
    · rw [h, N15_1.trace_part X h1.1 h1.2 le_rfl]
      rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨h1.1.trans ht.1, ht.2⟩, rfl⟩
    · rw [h, N15_1.trace_part X h1.1 h1.2 le_rfl]; exact ⟨1, ⟨h1.2, le_rfl⟩, hX.2.1⟩
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hs
      refine ⟨w, ?_⟩
      show (w : Sph) ∈ _
      rw [hw, h, N15_1.trace_part X h1.1 h1.2 le_rfl]; exact ⟨t₁, ⟨le_rfl, h1.2⟩, rfl⟩

/-- One path of a crossing pair. -/
theorem tail_one {I : AnnularCut} (hI : I.marked) (hsm : I.stubMark) {s : Bool} {X Y B : Curve} (hX : X ∈ properCurves) {c : ℝ → ℂ}
    {T : ℝ → ℝ} (hc : N29_1.ProperLine c) (cl : N78_OlfFin.Clock c X T) (hz : Safe X) (g : N78_LshFin.Good I B) (hl : logCrossing I s X B)
    (hY : Y.finish = pole) (hYs : Y = I.outer.paths.1 ∨ Y = I.outer.paths.2)
    (h : (B.map (I.logPoint ∘ value)).join (Y.between (B.map (I.logPoint ∘ value)).finish pole) = X.after (X.through {(B.map (I.logPoint ∘ value)).start})) :
    X.part (X.firstTime (frontier I.outer.region)) 1 = Y.between (X.run (X.firstTime (frontier I.outer.region))) pole := by
  obtain ⟨el, st⟩ := hl
  set t₁ := X.firstTime {startPt I s} with ht₁
  set t₂ := X.firstTime (frontier I.outer.region) with ht₂
  have el : B.map (I.logPoint ∘ value) = X.part t₁ t₂ := el
  have u := fun (K : Set Sph) => N4_1.firstTime_mem X K
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hrg : I.stub.trace ⊆ I.outer.region := (N78_OlfFin.trace_fill I).trans hI.2.1
  have hYt : Disjoint I.outer.region Y.trace := disjoint_left.2 fun q hq hq' => connectedComponentIn_subset _ _ hq (by
    rcases hYs with rfl | rfl
    exacts [Or.inl hq', Or.inr hq'])
  have b0 : value (B.run 0) = (mark I s : ℂ) * Complex.I := by
    have : B.run 0 = I.start s := st
    rw [this]; cases s <;> rfl
  have start0 : I.logPoint (value (B.run 0)) = X.run t₁ := by
    obtain ⟨φ, -, -, -, p4, -, -, p7⟩ := N11_1FinFin.clock_exists (F := fun t => I.logPoint (value (B.run t))) (g.image_cont hI)
    obtain ⟨ψ, -, -, -, q4, -, -, q7⟩ := N11_1FinFin.clock_exists (F := fun r => X.run (t₁ + (t₂ - t₁) * r)) (N78_LshFin.part_cont X t₁ t₂)
    have h1 := p7 0 m0
    have h2 := q7 0 m0
    rw [p4] at h1
    rw [q4, mul_zero, add_zero] at h2
    rw [← h1, ← h2]
    exact congrArg (fun c : Curve => c.run 0) el
  have hst : X.run t₁ ∈ I.stub.trace := by rw [← start0, b0]; exact N78_OlfFin.edge_trace hsm (by simp)
  have hne : X.run t₁ ≠ pole := fun e => disjoint_left.1 hYt (hrg hst) (by rw [e, ← hY]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hft : X.firstTime {X.run t₁} = t₁ := by
    by_cases hm : startPt I s ∈ X.trace
    · rw [(N17_2Step.firstTime_spec hm).2]
    · exfalso
      have : t₁ = 1 := by
        rw [ht₁]; unfold Curve.firstTime
        rw [show {t ∈ unitInterval | X.run t ∈ ({startPt I s} : Set Sph)} = ∅ from eq_empty_iff_forall_notMem.2 fun t ht => hm ⟨t, ht.1, ht.2⟩]
        simp
      exact hne (by rw [this]; exact hX.2.1)
  rw [el, N60_4Fin.part_start] at h
  unfold Curve.through at h
  rw [hft] at h
  refine tail_of hX hc cl hz (u _) (u _) hne (fun h0 => ?_) hY h
  have hop : IsOpen I.outer.region := by
    refine IsOpen.connectedComponentIn (IsClosed.isOpen_compl (s := _ ∪ _) (self := ?_))
    exact ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).union (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  obtain ⟨e, he, hse, -⟩ := hI.2.2.2.2.2.2.2.1
  have z0 : X.run 0 ∈ I.outer.region := hrg (by
    rw [show X.run 0 = pt 0 from hX.1, ← N78_LshFin.stub_start he I.time, ← hse]; exact ⟨0, m0, rfl⟩)
  have hcl : IsClosed (insert (1:ℝ) {t ∈ unitInterval | X.run t ∈ frontier I.outer.region}) := by
    rw [insert_eq]
    exact isClosed_singleton.union (isClosed_Icc.inter (isClosed_frontier.preimage (N17_2Window.continuous_run X)))
  have hm := hcl.csInf_mem (insert_nonempty _ _) ⟨0, by rintro t (rfl | ht); exacts [zero_le_one, ht.1.1]⟩
  have h0 : sInf (insert (1:ℝ) {t ∈ unitInterval | X.run t ∈ frontier I.outer.region}) = 0 := h0
  rw [h0] at hm
  rcases hm with hm | hm
  · exact zero_ne_one hm
  · exact hm.2.2 (by rw [hop.interior_eq]; exact z0)

/-- **Both paths after their exit, as in `roles`.** -/
theorem tails {I : AnnularCut} (hI : I.marked) (hsm : I.stubMark) {x B : DirectedPair} (hx1 : x.1 ∈ properCurves) (hx2 : x.2 ∈ properCurves)
    {a b : Passage} (hab : orderedLifts a b x) (hc : crossProp I x B) (z1 : Safe x.1) (z2 : Safe x.2) :
    x.1.part (x.1.firstTime (frontier I.outer.region)) 1 = I.outer.paths.1.between (x.1.run (x.1.firstTime (frontier I.outer.region))) pole ∧
      x.2.part (x.2.firstTime (frontier I.outer.region)) 1 = I.outer.paths.2.between (x.2.run (x.2.firstTime (frontier I.outer.region))) pole := by
  obtain ⟨ca, cb⟩ := cuts_of_ordered hab
  obtain ⟨-, o, -, clA⟩ := N78_OlfFin.clock_of ca hab.1
  obtain ⟨-, o', -, clB⟩ := N78_OlfFin.clock_of cb hab.2.1
  obtain ⟨g1, g2⟩ := N78_LshFin.good_of hc
  obtain ⟨-, -, -, l1, l2, e1, e2⟩ := hc
  exact ⟨tail_one hI hsm hx1 ca.line clA z1 g1 l1 hI.1.1 (Or.inl rfl) e1, tail_one hI hsm hx2 cb.line clB z2 g2 l2 hI.1.2.1 (Or.inr rfl) e2⟩

end IGBlueprint.Lib.N78_Mxh
