import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N60_3FinPer

/-!
# Node 60.4: one walk of the limit band is the lap followed by its tail (`lapStep`)

`late_cut`: the boundary of the cell is not covered by an earlier path (else the earlier path would cut the cell off from the free boundary). So the
comparisons of 60.3 for shorter and shorter tails are late, and `key_core`, `lap_core` apply.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_inj up_ne)
open IGBlueprint.Lib.N60_2Fin (gam cover_up toH_inj)
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered trace_closed walk_closed rim_trace)
open IGBlueprint.Lib.N60_3Fin (Late)

variable {d : Fusion} {c : Candidate} {t : ℝ≥0} {Z : BankPair} {s : Side} {T : Curve} {E : ℝ → ℂ} {φ : ℝ → ℝ} {χ : ℝ≥0 → ℝ}

theorem coverIn_cont (hu : d.u ∈ H) {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (coverIn d.u) x :=
  (N59_2Fin.continuous_diskToHalf d.u hu).continuousAt.comp (cover_cont d.u hx)

namespace Lg

variable (L : Lg d E φ)
include L

theorem old_pt (hF : Fused d) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ v ∈ Icc (0 : ℝ) 1, φ v = x ∧ (old d).run x = up (E v) := by
  obtain ⟨v, hv, rfl⟩ := L.clk.surj hx
  exact ⟨v, hv, rfl, L.run_old hF hv⟩

theorem old_ne (hF : Fused d) : pt 0 ∉ (old d).trace := by
  rintro ⟨x, hx, e⟩
  obtain ⟨v, -, -, h⟩ := L.old_pt hF hx
  exact up_ne _ (h.symm.trans e)

/-- Before the end a point of the path has one lift. -/
theorem cover_inj (hF : Fused d) : InjOn (coverIn d.u) ((old d).run '' Ico 0 1) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  obtain ⟨v, hv, rfl, ev⟩ := L.old_pt hF ⟨hx.1, hx.2.le⟩
  obtain ⟨w, hw, rfl, ew⟩ := L.old_pt hF ⟨hy.1, hy.2.le⟩
  have hlt : ∀ v ∈ Icc (0 : ℝ) 1, φ v < 1 → v ∈ Ico (0 : ℝ) 1 := fun v hv h =>
    ⟨hv.1, lt_of_le_of_ne hv.2 fun h1 => by rw [h1, L.clk.one] at h; exact lt_irrefl _ h⟩
  have hd : ∀ v ∈ Icc (0 : ℝ) 1, coverIn d.u (up (E v)) = N49_3Fin.toH d.u (gam d v) := fun v hv => by
    show diskToHalf d.u (coverDisk d.u (up (E v))) = _
    rw [cover_up, L.exp v hv]; rfl
  rw [ev, ew, hd v hv, hd w hw] at e
  rw [ev, ew, L.same v (hlt v hv hx.2) w (hlt w hw hy.2) (toH_inj hF.pos (hF.disc _) (hF.disc _) e)]

end Lg

theorem prefix_map {X Y : Curve} {f : SphereMap} (h : X.Prefix Y) (hf : ContinuousOn f Y.trace) : (X.map f).Prefix (Y.map f) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun v => f (Y.run v)) (hf.comp (run_cont Y).continuousOn fun v hv => ⟨v, hv, rfl⟩)
  have hs : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ.2
  have := N47_2Fin.part_of (d := Y.map f) (G := fun v => f (Y.run v)) hτ.1 (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)
  rw [hκ.zero] at this
  exact ⟨κ τ, hκ.maps hτ, this.trans (part_map le_rfl hτ.1 hτ.2 hf).symm⟩

/-- The lifted walk before the time `χ t`. -/
theorem lifted_walk (hS : Stops d χ) {W : BankPair} (ht : t ≤ Fusion.time d) (h : Lifted d c t W) (s : Side) :
    (W s).trace ⊆ (old d).run '' Icc 0 (χ t) := by
  have h1 := rim_trace (pre_of_ordered h.enc.1)
  have h0 : 0 ≤ χ t := hS.zero ▸ hS.mono (zero_le (a := t))
  have h2 : χ t ≤ 1 := hS.one ▸ hS.mono ht
  rw [hS.stop t ht, part_tr _ le_rfl h0 h2] at h1
  exact (show (W s).trace ⊆ W.rim by cases s; exacts [subset_union_left, subset_union_right]).trans h1

/-- **The boundary of the cell is not covered earlier.** -/
theorem late_cut (hF : Fused d) (hv : Fusion.valid d) {r : ℝ≥0} (hr : r < Fusion.time d) :
    ∃ x ∈ frontier (Fusion.cell d), x ∉ (((Fusion.r d).arc r).map (diskToHalf d.u)).trace := by
  by_contra hn
  push Not at hn
  obtain ⟨-, -, hu, -, hcol⟩ := hv
  set B := ((Fusion.r d).arc r).map (diskToHalf d.u) with hB
  have hdc := N59_2Fin.continuous_diskToHalf d.u hF.pos
  have hfin : ∀ t, (((Fusion.r d).arc t).map (diskToHalf d.u)).trace = diskToHalf d.u '' ((Fusion.r d).arc t).trace := fun t =>
    (N7_4Fin.map_facts' hdc.continuousOn).2.2
  have harc : ∀ t, ((Fusion.r d).arc t).trace ⊆ closure disc := fun t => by
    rw [N47_2Fin.arc_def]
    obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (hF.whole.cont_arc t)
    rw [hκ.trace]; rintro _ ⟨x, -, rfl⟩; exact N47_2Fin.mem_cdisc.2 (hF.disc _)
  have hsub : B.StrictPrefix (Fusion.past d) := by
    refine ⟨?_, fun e => ?_⟩
    · exact prefix_map (hF.whole.arc_prefix hr.le) hdc.continuousOn
    · have h1 : (Fusion.r d).arc r = (Fusion.r d).arc (Fusion.time d) := by
        have hk : ∀ t, (((Fusion.r d).arc t).map (diskToHalf d.u)).map (roundIn d.u) = (Fusion.r d).arc t := fun t => by
          rw [map_comp hdc.continuousOn ((N47_2Fin.continuousOn_roundIn hF.pos).mono (by
            rw [← N47_2Fin.image_dth hF.pos]; exact image_mono (harc t)))]
          exact map_self fun x hx => N47_2Fin.roundIn_dth hF.pos (harc t hx)
        rw [← hk r, ← hk (Fusion.time d)]; exact congrArg (Curve.map · _) e
      obtain ⟨E, φ, L⟩ := exists_lg hF
      have S := L.stops hF
      have h2 := S.stop r hr.le
      have h3 := S.stop _ le_rfl
      rw [h1, h3, S.one] at h2
      have h4 := congrArg Curve.finish h2
      rw [part_finish, part_finish] at h4
      obtain ⟨v, hv, e1, e2⟩ := L.old_pt hF i1
      obtain ⟨w, hw, e3, e4⟩ := L.old_pt hF (x := φ (min ((r : ℝ) / Fusion.time d) 1)) ⟨S.zero ▸ S.mono (zero_le (a := r)), (S.lt r hr).le⟩
      have h5 : E 1 = E w := by
        have := L.run_old hF i1
        rw [L.clk.one, h4, e4] at this; exact (up_inj this).symm
      refine L.fresh ⟨hw.1, lt_of_le_of_ne hw.2 fun h => ?_⟩ h5.symm
      have := S.lt r hr
      rw [← e3, h, L.clk.one] at this; exact lt_irrefl _ this
  obtain ⟨z, ⟨hz, hzB⟩, hzc⟩ := hcol B hsub
  have hBP : B.trace ⊆ (Fusion.past d).trace := by obtain ⟨τ, hτ, e⟩ := hsub.1; rw [← e, part_tr _ le_rfl hτ.1 hτ.2]; exact image_mono (Icc_subset_Icc_right hτ.2)
  have hPc : IsClosed (Fusion.past d).trace := (N37_3.isCompact_trace _).isClosed
  have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
  have hop : IsOpen (Fusion.cell d) := (hho.sdiff hPc).connectedComponentIn
  have huc : pt d.u ∈ half \ (Fusion.past d).trace := connectedComponentIn_subset _ _ hu
  have hOc : B.atPoint d.u ⊆ Fusion.cell d := by
    refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn hop (fun x hx h => (connectedComponentIn_subset _ _ hx).2 (hn x h))
      ⟨_, mem_connectedComponentIn ⟨huc.1, fun h => huc.2 (hBP h)⟩, hu⟩
  have h1 := closure_mono hOc hzc
  by_cases h2 : z ∈ Fusion.cell d
  · rw [hho.frontier_eq] at hz; exact hz.2 (connectedComponentIn_subset _ _ h2).1
  · exact hzB (hn z (by rw [hop.frontier_eq]; exact ⟨h1, h2⟩))

/-- **One walk of the limit band is the lap followed by its tail.** -/
theorem lapStep (hF : Fused d) (h3 : N60_3Fin.Fused d) (hZ : oldShape d Z) (hL : LateTails d Z) (hw : perimeterWord d s T)
    (hC : ∀ c ∈ radialComparisons d.K d.w d.u, ∀ t < Fusion.time d, represents c d.K d.w d.u d.g t → Late d c t) :
    ∃ I T' : Curve, T'.map (coverIn d.u) = T ∧ I.start = rPlus d ∧ I.finish = rMinus d ∧ T'.start = rMinus d ∧ T'.finish = pole ∧
      I.map (coverIn d.u) = perimeter d s ∧ Z s = I.join T' ∧ I.Simple ∧ (old d).trace ∩ Γ d = I.trace := by
  obtain ⟨E, φ, L⟩ := exists_lg hF
  have S := L.stops hF
  obtain ⟨⟨-, o2, -, -, o5, o6, -⟩, ⟨hord, -, hhalf, -⟩, hends, hcont⟩ := hZ
  obtain ⟨hmark, -, -, w4, w5, -, w7, -, w9, -⟩ := hw
  have hpre := pre_of_ordered hord
  set A := Z s with hA
  have hAcl : A.trace ⊆ Z.closed := walk_closed s
  have hAs : A.Simple := (hord.1 s).1
  have hAΦ : ContinuousOn (coverIn d.u) A.trace := hcont.mono hAcl
  have hAold : A.trace ⊆ (old d).trace := (show (Z s).trace ⊆ Z.rim by cases s; exacts [subset_union_left, subset_union_right]).trans (rim_trace hpre)
  set N := (old d).run '' Ico 0 1 with hN
  have hU : InjOn (coverIn d.u) N := L.cover_inj hF
  have hAN : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v ∈ N := fun v hv => by
    obtain ⟨x, hx, e⟩ := hAold ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
    refine ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun h1 => hv.1.ne' (hAs ⟨hv.1.le, hv.2⟩ i0 ?_)⟩, e⟩
    rw [← e, h1]; exact (hends s).1.symm
  have holdc : ContinuousOn (coverIn d.u) (old d).trace := hcont.mono (trace_closed hpre)
  have hq : coverIn d.u A.start = (Fusion.past d).finish := by
    rw [(hends s).1, ← o2]; exact (N7_4Fin.map_facts' holdc).2.1.symm
  -- the only point over the root before the end
  have hroot : ∀ y ∈ N, coverIn d.u y = (Fusion.past d).finish → y = rMinus d := by
    rintro _ ⟨x, hx, rfl⟩ e
    have : (old d).run x ∈ (old d).run '' birthTimes d := ⟨x, ⟨hx, e⟩, rfl⟩
    rwa [o5] at this
  -- the perimeter
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (N60_3Fin.per_cont h3 s)
  have hP0 : (perimeter d s).run 0 = (Fusion.past d).finish := hκ.start.trans (N60_3Fin.per_zero d s)
  have hP1 : (perimeter d s).run 1 = (Fusion.past d).finish := hκ.finish.trans (N60_3Fin.per_one d s)
  have hJ : (perimeter d s).finish = T.start := hP1.trans w7.symm
  have harm : ∀ c t W, t < Fusion.time d → Lifted d c t W → (W s).trace ⊆ N ∧ ContinuousOn (coverIn d.u) (W s).trace := fun c t W ht hWl => by
    have h1 := lifted_walk S ht.le hWl s
    refine ⟨h1.trans (image_mono fun x hx => ⟨hx.1, hx.2.trans_lt (S.lt t ht)⟩), fun x hx => (coverIn_cont hF.pos fun e => L.old_ne hF ?_).continuousWithinAt⟩
    obtain ⟨y, hy, e1⟩ := h1 hx
    exact e ▸ e1 ▸ ⟨y, ⟨hy.1, hy.2.trans (S.lt t ht).le⟩, rfl⟩
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ α ∈ Icc (0 : ℝ) 1, (A.part α 1).map (coverIn d.u) = ((perimeter d s).part t 1).join T := by
    intro t ht
    obtain ⟨c₀, hc₀, ⟨r₀, hr₀, hrep₀⟩, hsuf₀⟩ := w9 t ht
    obtain ⟨W₀, hW₀⟩ := lifted hF (hC c₀ hc₀ r₀ hr₀ hrep₀)
    have hχ : IsClosed ((old d).run '' Icc 0 (φ (min ((r₀ : ℝ) / Fusion.time d) 1))) := (isCompact_Icc.image (run_cont _)).isClosed
    refine key_core hAN hU hχ (image_mono fun x hx => ⟨hx.1, hx.2.trans_lt (S.lt r₀ hr₀)⟩) ?_ ?_ fun θ hθ => ?_
    · rintro ⟨x, hx, e⟩
      have h1 : x ∈ (old d).times (rPlus d) := ⟨⟨hx.1, (hx.2.trans_lt (S.lt r₀ hr₀)).le⟩, e.trans (hends s).1⟩
      rw [o6] at h1
      have h2 := hx.2.trans_lt (S.lt r₀ hr₀)
      rw [show x = 1 from h1] at h2; exact lt_irrefl _ h2
    · obtain ⟨p, hp, e⟩ := hsuf₀
      rw [← e, part_tr _ hp.1 hp.2 le_rfl, hW₀.arm s]
      refine (image_mono (Icc_subset_Icc_left hp.1)).trans ?_
      show ((W₀ s).map (coverIn d.u)).trace ⊆ _
      rw [(N7_4Fin.map_facts' (harm c₀ r₀ W₀ hr₀ hW₀).2).2.2]
      exact image_mono (lifted_walk S hr₀.le hW₀ s)
    · obtain ⟨t₀, ht₀, hlate⟩ := hL s θ hθ
      obtain ⟨x, hx, hxB⟩ := late_cut hF hmark.1 ht₀
      rw [← w4] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      -- a point of the perimeter off the root, not covered up to `t₀`
      obtain ⟨v', hv', hv'B⟩ : ∃ v' ∈ Ioo (0 : ℝ) 1, (perimeter d s).run v' ∉ (((Fusion.r d).arc t₀).map (diskToHalf d.u)).trace := by
        have ho : IsOpen ((perimeter d s).run ⁻¹' (((Fusion.r d).arc t₀).map (diskToHalf d.u)).traceᶜ) :=
          (N37_3.isCompact_trace _).isClosed.isOpen_compl.preimage (run_cont _)
        have hcl : v ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hv
        obtain ⟨y, h1, h2⟩ := _root_.mem_closure_iff.1 hcl _ ho hxB
        exact ⟨y, h2, h1⟩
      obtain ⟨c, hc, ⟨r, hr, hrep⟩, hsuf⟩ := w9 (min t v') ⟨lt_min ht.1 hv'.1, (min_le_left _ _).trans_lt ht.2⟩
      obtain ⟨W, hW⟩ := lifted hF (hC c hc r hr hrep)
      obtain ⟨hWN, hWc⟩ := harm c r W hr hW
      have hrt : t₀ < r := by
        by_contra hle
        refine hv'B ?_
        have h1 : (perimeter d s).run v' ∈ (((perimeter d s).part (min t v') 1).join T).trace := by
          obtain ⟨ϑ, hϑ, j1, -⟩ := join_split (X := (perimeter d s).part (min t v') 1) (Y := T) (by rw [part_finish]; exact hJ)
          have h2 : (perimeter d s).run v' ∈ ((perimeter d s).part (min t v') 1).trace := by
            rw [part_tr _ (lt_min ht.1 hv'.1).le ((min_le_right _ _).trans hv'.2.le) le_rfl]
            exact ⟨v', ⟨min_le_right _ _, hv'.2.le⟩, rfl⟩
          rw [← j1, part_tr _ le_rfl hϑ.1 hϑ.2] at h2
          exact image_mono (Icc_subset_Icc_right hϑ.2) h2
        obtain ⟨p, hp, e⟩ := hsuf
        rw [← e, part_tr _ hp.1 hp.2 le_rfl, hW.arm s] at h1
        have h2 : (perimeter d s).run v' ∈ ((W s).map (coverIn d.u)).trace := image_mono (Icc_subset_Icc_left hp.1) h1
        rw [(N7_4Fin.map_facts' hWc).2.2] at h2
        obtain ⟨y, hy, e2⟩ := h2
        have h3 := (show (W s).trace ⊆ W.rim by cases s; exacts [subset_union_left, subset_union_right]).trans (rim_trace (pre_of_ordered hW.enc.1)) hy
        have h4 : coverDisk d.u y ∈ ((Fusion.r d).arc r).trace := by
          have h5 := S.lift r hr.le
          rw [← h5.2.2.2.2.2, (N7_4Fin.map_facts' h5.2.2.2.2.1).2.2]; exact ⟨y, h3, rfl⟩
        rw [(N7_4Fin.map_facts' (N59_2Fin.continuous_diskToHalf d.u hF.pos).continuousOn).2.2]
        refine ⟨coverDisk d.u y, ?_, e2⟩
        obtain ⟨τ, hτ, e3⟩ := hF.whole.arc_prefix (not_lt.1 hle)
        rw [← e3, part_tr _ le_rfl hτ.1 hτ.2] at h4
        exact image_mono (Icc_subset_Icc_right hτ.2) h4
      refine ⟨W s, hWN, hWc, hlate r ⟨hrt, hr⟩ c W hrep hW, ?_⟩
      rw [← hW.arm s]
      exact suffix_trans (join_suffix hJ (min_le_left _ _) ht.2.le) hsuf
  obtain ⟨a, ha, haq, haT, haP⟩ := lap_core hAs hAΦ hAN hU hq hP0 hP1 w5 w7 key
  have ham : A.run a = rMinus d := hroot _ (hAN a ha) haq
  refine ⟨A.part 0 a, A.part a 1, haT, (part_start A _ _).trans (hends s).1, (part_finish A _ _).trans ham, (part_start A _ _).trans ham,
    (part_finish A _ _).trans (hends s).2, haP, ?_, ?_, ?_⟩
  · rw [join_adj A ha.1.le ha.2, part_all]
  · refine (N62_7Fin.exists_clocked (F := fun v => A.run (0 + (a - 0) * v)) ((run_cont A).comp (by fun_prop)).continuousOn).choose_spec.simple ?_
    intro x hx y hy e
    have h1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 + (a - 0) * x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨by nlinarith [ha.1, hx.1], by nlinarith [ha.1, ha.2, hx.1, hx.2]⟩
    have h2 := hAs (h1 x hx) (h1 y hy) e
    have h3 := ha.1.ne'
    simp only [zero_add, sub_zero] at h2
    exact mul_left_cancel₀ h3 h2
  · have hPt : coverIn d.u '' (A.run '' Icc 0 a) = frontier (Fusion.cell d) := by
      rw [← w4, ← haP, (N7_4Fin.map_facts' (hAΦ.mono (by rw [part_tr A le_rfl ha.1.le ha.2]; exact image_mono (Icc_subset_Icc_right ha.2)))).2.2,
        part_tr A le_rfl ha.1.le ha.2]
    rw [part_tr A le_rfl ha.1.le ha.2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, -, hy⟩
      rcases hx.2.eq_or_lt with h1 | h1
      · rw [h1]; exact ⟨0, ⟨le_rfl, ha.1.le⟩, (hends s).1⟩
      · rw [← hPt] at hy
        obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hy
        have hyN : (old d).run x ∈ N := ⟨x, ⟨hx.1, h1⟩, rfl⟩
        rcases hv.1.eq_or_lt with h0 | h0
        · subst h0
          rw [hroot _ hyN (e.symm.trans hq), ← ham]; exact ⟨a, ⟨ha.1.le, le_rfl⟩, rfl⟩
        · exact ⟨v, hv, hU (hAN v ⟨h0, hv.2.trans ha.2⟩) hyN e⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hm : A.run v ∈ A.trace := ⟨v, ⟨hv.1, hv.2.trans ha.2⟩, rfl⟩
      exact ⟨hAold hm, ⟨hhalf (hAcl hm), fun e => L.old_ne hF (e ▸ hAold hm)⟩, hPt ▸ ⟨_, ⟨v, hv, rfl⟩, rfl⟩⟩

end IGBlueprint.Lib.N60_4Fin
