import IGBlueprint.Lib.N78_MhdMis

/-!
# Node 78.1, the moving path on the bank: where its points are

`locate_lt` is `N78_Mhd.Seat.locate` for all points before the outer edge, so also for the points of the bank (the same proof). `hit_contact`: the moving
path visits every contact of the two walls. `miss_last_lt` is `N78_Mhd.miss_last` for the same points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhs

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm Tame dev)
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

/-- **Where the points of the moving path are**, for each point before the outer edge. -/
theorem locate_lt (S : Seat I A second B f g e e' s₀ s₀' H Y Y' ρ σ) {D₀ : Chamber} (hD₀ : IsLast I A second D₀) {ζ : ℂ} (hζ : ζ.re < I.modulus) (h : pt ζ ∈ B.trace) :
    pt ζ ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace ∨ (∃ D ∈ complete I A second, pt ζ ∈ (D.piece B).trace) ∨
      pt ζ ∈ (B.after (B.through {D₀.enter})).trace := by
  obtain ⟨y, P⟩ := S.arm
  have T := S.stage.two
  obtain ⟨t, ht, he⟩ := h
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => by
    rw [h1, show B.run 1 = _ from P.finish] at he
    have h2 := congrArg Complex.re (N79_1RulHld.pt_emb.injective he)
    simp at h2; linarith
  -- a time close to the end
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ : ∃ u ∈ Ioo t 1, ρ < (value (B.run u)).re := by
    have h1 : ContinuousAt (fun u => (ext B u).re) 1 := (Complex.continuous_re.comp P.proper.cont).continuousAt
    have h2 : ∀ᶠ u in 𝓝 (1 : ℝ), ρ < (ext B u).re := h1.eventually (lt_mem_nhds (by
      show ρ < (ext B 1).re; rw [P.ext_right le_rfl]; simpa using T.ρM))
    obtain ⟨a, ha, h3⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds h2 : ∀ᶠ u in 𝓝[≤] (1 : ℝ), ρ < (ext B u).re)
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt ht1 ha)
    refine ⟨u, ⟨(le_max_left _ _).trans_lt hu, hu'⟩, ?_⟩
    have h4 := h3 ⟨(le_max_right _ _).trans_lt hu, hu'.le⟩
    have h5 : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans ((le_max_left _ _).trans hu.le), hu'.le⟩
    rwa [mem_ofPred_eq, N79_1RulHld.Arm.ext_mid h5] at h4
  have hu0 : 0 < u := ht.1.trans_lt hu1
  have hL := S.walk hu0 hu2
  have hLf : (B.part 0 u).run 1 = B.run u := N1_1J.part_finish B 0 u
  have hfar : ρ < (value ((B.part 0 u).run 1)).re := by rw [hLf]; exact hu3
  obtain ⟨hit, ord⟩ := S.stage.visit hL (Or.inl hfar)
  -- the same in the times of `B`
  have hsub : (B.part 0 u).trace = B.run '' Icc 0 u := N60_4Fin.part_tr B le_rfl hu0.le hu2.le
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, (B.part 0 u).run v = B.run (u * v) := fun v hv => by
    exact N1_1.part_run B ⟨hu0.le, hu2.le⟩ hv
  set F := dev f s₀ H
  set K := dev g s₀' H
  set τ : Sph → ℝ := fun x => B.firstTime {x}
  have hitB : ∀ s, 0 ≤ s → F s ∈ range K → τ (pt (F s)) ∈ Icc 0 u ∧ B.run (τ (pt (F s))) = pt (F s) := fun s hs hK => by
    have h1 := hit s hs hK
    rw [hsub] at h1
    obtain ⟨v, hv, h2⟩ := h1
    have h3 : τ (pt (F s)) = v := by rw [← h2]; exact N79_1RulMov.first_eq P.simple ⟨hv.1, hv.2.trans hu2.le⟩
    rw [h3]; exact ⟨hv, h2⟩
  have ordB : ∀ s s', 0 ≤ s → s < s' → F s ∈ range K → F s' ∈ range K → τ (pt (F s)) < τ (pt (F s')) := fun s s' h1 h2 h3 h4 => by
    have h5 := ord s s' h1 h2 h3 h4
    have back : ∀ r, 0 ≤ r → F r ∈ range K → τ (pt (F r)) = u * (B.part 0 u).firstTime {pt (F r)} := fun r hr hrK => by
      obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec (hit r hr hrK)
      rw [hrun _ v1] at v2
      have h6 : u * (B.part 0 u).firstTime {pt (F r)} ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu0.le v1.1, (mul_le_of_le_one_right hu0.le v1.2).trans hu2.le⟩
      exact P.simple (Icc_subset_Icc_right hu2.le (hitB r hr hrK).1) h6 ((hitB r hr hrK).2.trans v2.symm)
    rw [back s h1 h3, back s' (h1.trans h2.le) h4]
    exact mul_lt_mul_of_pos_left h5 hu0
  -- the contact times
  set Z : Set ℝ := Icc (0 : ℝ) u ∩ (fun t => value (B.run t)) ⁻¹' (range F ∩ range K) with hZ
  have hcB : ContinuousOn (fun t => value (B.run t)) (Icc 0 u) := by
    refine P.proper.cont.continuousOn.congr fun v hv => ?_
    exact (N79_1RulHld.Arm.ext_mid ⟨hv.1, hv.2.trans hu2.le⟩).symm
  have hZc : IsClosed Z := hcB.preimage_isClosed_of_isClosed isClosed_Icc ((N79_1RulPas.closed_line T.pF).inter (N79_1RulPas.closed_line T.pK))
  have at_ : ∀ x ∈ Z, ∃ s, 0 ≤ s ∧ F s ∈ range K ∧ B.run x = pt (F s) ∧ τ (pt (F s)) = x := by
    rintro x ⟨hx, ⟨s, hs⟩, hK⟩
    have hs : F s = value (B.run x) := hs
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hu2.le⟩
    have hr : B.run x = pt (F s) := by rw [P.run_pt hxI, hs]
    refine ⟨s, ?_, by rw [hs]; exact hK, hr, by rw [← hr]; exact N79_1RulMov.first_eq P.simple hxI⟩
    by_contra h1
    have h2 := T.neg s (not_le.1 h1)
    rw [hs] at h2
    exact absurd (P.re x hxI).1 (not_le.2 h2)
  have mem : ∀ s, 0 ≤ s → F s ∈ range K → τ (pt (F s)) ∈ Z := fun s hs hsK => by
    obtain ⟨h1, h2⟩ := hitB s hs hsK
    exact ⟨h1, by rw [mem_preimage, h2]; exact ⟨⟨s, rfl⟩, hsK⟩⟩
  by_cases htZ : t ∈ Z
  · obtain ⟨s, hs, hsK, hr, -⟩ := at_ t htZ
    left; rw [← he, hr]; exact S.stage.contact_mem hs hsK
  right
  have z0 : (0 : ℝ) ∈ Z := by
    have h1 : F 0 = value (B.run 0) := by
      rw [show B.run 0 = (B.part 0 u).start from (N1_1J.part_start B 0 u).symm, hL.2.1, S.stage.start]
      show dev f s₀ H 0 = _; rw [N79_1RulHld.dev_left le_rfl]; simp [value, pt]
    exact ⟨⟨le_rfl, hu0.le⟩, ⟨0, h1⟩, ⟨0, (T.same 0 le_rfl).symm.trans h1⟩⟩
  have b1 : BddAbove (Z ∩ Iic t) := ⟨t, fun x hx => hx.2⟩
  have b2 : BddBelow (Z ∩ Ici t) := ⟨t, fun x hx => hx.2⟩
  have hu' := (hZc.inter isClosed_Iic).csSup_mem ⟨0, z0, ht.1⟩ b1
  have hu : ∀ x ∈ Z ∩ Iic t, x ≤ sSup (Z ∩ Iic t) := fun x hx => le_csSup b1 hx
  have hv : ∀ x ∈ Z ∩ Ici t, sInf (Z ∩ Ici t) ≤ x := fun x hx => csInf_le b2 hx
  by_cases hne : (Z ∩ Ici t).Nonempty
  · left
    have v := (hZc.inter isClosed_Ici).csInf_mem hne b2
    set x := sSup (Z ∩ Iic t)
    set z := sInf (Z ∩ Ici t)
    obtain ⟨a, ha, haK, -, ha'⟩ := at_ x hu'.1
    obtain ⟨b, hb, hbK, -, hb'⟩ := at_ z v.1
    have hxt : x < t := lt_of_le_of_ne hu'.2 fun h => htZ (h ▸ hu'.1)
    have hty : t < z := lt_of_le_of_ne v.2 fun h => htZ (h ▸ v.1)
    have hab : a < b := by
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · rw [h, hb'] at ha'; linarith
      · have := ordB b a hb h hbK haK; rw [ha', hb'] at this; linarith
    obtain ⟨D, hD, d1, d2⟩ := S.stage.complete_exists ha hab haK hbK (fun c hcI hcK => by
      have hc0 := ha.trans hcI.1.le
      have o1 := ordB a c ha hcI.1 haK hcK
      have o2 := ordB c b hc0 hcI.2 hcK hbK
      rw [ha'] at o1
      rw [hb'] at o2
      rcases le_total (τ (pt (F c))) t with h | h
      · exact absurd (hu _ ⟨mem c hc0 hcK, h⟩) (not_le.2 o1)
      · exact absurd (hv _ ⟨mem c hc0 hcK, h⟩) (not_le.2 o2))
    refine ⟨D, hD, ?_⟩
    show _ ∈ (B.part (B.firstTime {D.enter}) (B.firstTime {D.leave})).trace
    rw [d1, d2, show B.firstTime {pt (dev f s₀ H a)} = x from ha', show B.firstTime {pt (dev f s₀ H b)} = z from hb',
      N60_4Fin.part_tr B hu'.1.1.1 (hxt.trans hty).le (v.1.1.2.trans hu2.le)]
    exact ⟨t, ⟨hxt.le, hty.le⟩, he⟩
  · right
    have hσ := mem σ T.pos T.meet
    have h1 : τ (pt (F σ)) < t := not_le.1 fun h => hne ⟨_, hσ, h⟩
    rw [N14_1.after_through_simple P.simple, (S.stage.last_spec hD₀).1, N60_4Fin.part_tr B hσ.1.1 (hσ.1.2.trans hu2.le) le_rfl]
    exact ⟨t, ⟨h1.le, ht1.le⟩, he⟩

/-- **The moving path visits every contact of the two walls.** -/
theorem hit_contact (S : Seat I A second B f g e e' s₀ s₀' H Y Y' ρ σ) {x : Sph} (hx : x ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace) :
    x ∈ B.trace := by
  obtain ⟨y, P⟩ := S.arm
  have T := S.stage.two
  obtain ⟨u, ⟨hu0, hu2⟩, hu3⟩ : ∃ u ∈ Ioo (0 : ℝ) 1, ρ < (value (B.run u)).re := by
    have h1 : ContinuousAt (fun u => (ext B u).re) 1 := (Complex.continuous_re.comp P.proper.cont).continuousAt
    have h2 : ∀ᶠ u in 𝓝 (1 : ℝ), ρ < (ext B u).re := h1.eventually (lt_mem_nhds (by
      show ρ < (ext B 1).re; rw [P.ext_right le_rfl]; simpa using T.ρM))
    have h2' : ∀ᶠ u in 𝓝[<] (1 : ℝ), ρ < (ext B u).re := nhdsWithin_le_nhds h2
    have h5 : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨u, h3, h4⟩ := (h2'.and h5).exists
    exact ⟨u, h4, by rwa [N79_1RulHld.Arm.ext_mid ⟨h4.1.le, h4.2.le⟩] at h3⟩
  have hfar : ρ < (value ((B.part 0 u).run 1)).re := by rw [show (B.part 0 u).run 1 = B.run u from N1_1J.part_finish B 0 u]; exact hu3
  obtain ⟨s, hs, hsK, rfl⟩ := S.stage.contact hx
  have h1 := (S.stage.visit (S.walk hu0 hu2) (Or.inl hfar)).1 s hs hsK
  rw [N60_4Fin.part_tr B le_rfl hu0.le hu2.le] at h1
  exact image_mono (Icc_subset_Icc_right hu2.le) h1

/-- The end of the moving path misses each given point before the outer edge but the entrance of the last disk. -/
theorem miss_last_lt (hp : p.good) {ν : Measure Curve} [IsProbabilityMeasure ν] (hD : IsLast I A second D) (hpole : pole ∉ closure D.U) {w : Word}
    (hw : I.terminalWord p second A D w)
    (hg : Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter}))
        (fun _ => (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)))
    {ζ : ℂ} (hζ : ζ.re < I.modulus) (h1 : pt ζ ≠ D.enter) : ∀ᵐ B ∂ν, pt ζ ∉ (B.after (B.through {D.enter})).trace := by
  have hdm : D.marked := hD.1.2.1
  have hoff : pt ζ ∉ I.oneEdge := by
    rintro ⟨z, hz, h⟩
    have hz : z.re = I.modulus := hz
    rw [N79_1RulHld.pt_emb.injective h] at hz
    linarith
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hr := hw.1
  have hm : MeasurableSet {c : Curve | pt ζ ∉ c.trace} := (N15_3.measurableSet_mem_trace' (pt ζ)).compl
  -- the chord
  have h2 : ∀ᵐ c ∂(inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge), pt ζ ∉ c.trace := by
    rw [N79_1Rul.last_law hdm hpole hp.1.1 hr.1]
    have hmm := (N79_1Rul.measurable_edge I).comp (N17_2Layout.measurable_mapK (N79_1Rul.chart_cont hdm))
    refine (ae_map_iff hmm.aemeasurable hm).2 ?_
    have h3 : ∀ᵐ c ∂chordal p.q w, ∀ q ∈ closure half, D.chart q = pt ζ → q ∉ c.trace := by
      by_cases hx : pt ζ ∈ closure D.U
      swap
      · refine Eventually.of_forall fun c q hq h => absurd (h ▸ ?_) hx
        exact N79_1Rul.chart_image hdm ⟨q, hq, rfl⟩
      obtain ⟨q, hq, hqx, -, q0, q1⟩ := place hdm hx
      have h4 := chordal_miss hk hr hq (fun h => h1 (q0 h)) (fun h => hoff (by rw [q1 h]; exact hD.2)) fun s r h0 h5 => by
        rw [hw.2.1 s r h0 (by rw [← h5, hqx]; exact hoff)]
        exact N79_1RulMov.cum_word hp s h0
      filter_upwards [h4] with c c1 q' hq' h5
      rwa [N79_1Rul.chart_inj hdm hq' hq (h5.trans hqx.symm)]
    filter_upwards [h3, N3_2.ae_trace hp.1.1 hr.1] with c c1 c2 h4
    have h5 := N17_2Layout.mapK_of (f := D.chart) c2
    simp only [Function.comp_apply] at h4
    rw [h5] at h4
    have h6 : pt ζ ∈ (c.map D.chart).trace := by
      have h0 := N15_3G1Cut.firstTime_mem (c.map D.chart) (N79_1Rul.edge' I)
      rw [Curve.through, N60_4Fin.part_tr _ le_rfl h0.1 h0.2] at h4
      exact image_mono (Icc_subset_Icc_right h0.2) h4
    rw [N61_3Fin.map_trace ((N79_1Rul.chart_cont hdm).mono c2)] at h6
    obtain ⟨q, hq, hq'⟩ := h6
    exact c1 q (c2 hq) hq' hq
  -- the rest of the path has this law
  have h3 := hg.2.2.2.2 univ {c : Curve | pt ζ ∉ c.trace}ᶜ MeasurableSet.univ hm.compl
  have h4 : ((inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)) {c : Curve | pt ζ ∉ c.trace}ᶜ = 0 := h2
  simp only [h4, mem_univ, true_and, preimage_univ, lintegral_const, zero_mul] at h3
  exact h3

end IGBlueprint.Lib.N78_Mhs
