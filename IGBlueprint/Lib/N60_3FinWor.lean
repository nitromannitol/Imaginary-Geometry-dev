import IGBlueprint.Lib.N60_3FinFsh

/-!
# Node 60.3: the perimeter word (`FinishStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked part_ofFun)
open IGBlueprint.Lib.HydroBdry (T T_image_half)

theorem jordan_cell {d : Fusion} (hF : Fused d) (hi : InjOn (Fusion.chart d) (closure half)) : JordanDisk (Fusion.cell d) := by
  refine ⟨Fusion.chart d ∘ T.symm, N46_2Fin.disc_ext hF.marked.2.1, fun p hp q hq e => ?_⟩
  have h : ∀ {p : Sph}, p ∈ closure disc → T.symm p ∈ closure half := fun {p} hp => by
    rw [← T_image_half, ← T.image_closure] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    rw [T.symm_apply_apply]; exact hw
  exact T.symm.injective (hi (h hp) (h hq) e)

theorem per_trace {d : Fusion} (hF : Fused d) (s : Side) : per d s '' Icc 0 1 = frontier (Fusion.cell d) := by
  have hext := hF.marked.2.1
  have hUh : Fusion.cell d ⊆ half := (cell_half d).trans sdiff_subset
  rw [hext.1.2.1.1.frontier_eq, N77_3Fin.closure_eq hext]
  have hreal : ∀ y : ℝ, Fusion.chart d (realPt y) ∉ Fusion.cell d := fun y h =>
    (N4_5B.realPt_mem_frontier y).2 (N49_2Fin.half_of_img hext hUh (N9_8.realPt_mem_closure_half y) h)
  have hroot : (Fusion.past d).finish ∈ Fusion.chart d '' closure half \ Fusion.cell d :=
    ⟨⟨pole, N1_1.pole_mem_closure_half, hF.marked.2.2.1⟩, fun h => (cell_half d h).2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · rw [per_in h]; exact ⟨mem_image_of_mem _ (N9_8.realPt_mem_closure_half _), hreal _⟩
    · rw [show per d s t = (Fusion.past d).finish from ite_eq_right h]; exact hroot
  · rintro _ ⟨⟨p, hp, rfl⟩, h⟩
    rcases N5_2Fin.closure_half_cases' hp with h1 | rfl | ⟨y, rfl⟩
    · exact absurd (hext.1.2.2.1.mapsTo h1) h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [per_zero, hF.marked.2.2.1]⟩
    · obtain ⟨t, ht, e⟩ := yy_surj s y
      exact ⟨t, Ioo_subset_Icc_self ht, by rw [per_in ht, e]⟩

theorem per_inj {d : Fusion} (s : Side) (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish)
    (hi : ∀ x y : ℝ, Fusion.chart d (realPt x) = Fusion.chart d (realPt y) → x = y) : InjOn (per d s) (Ico 0 1) := fun p hp q hq e => by
  rcases hp.1.eq_or_lt with h | h <;> rcases hq.1.eq_or_lt with h' | h'
  · rw [← h, ← h']
  · subst h; rw [per_zero, per_in ⟨h', hq.2⟩] at e; exact absurd e.symm (hr _)
  · subst h'; rw [per_zero, per_in ⟨h, hp.2⟩] at e; exact absurd e (hr _)
  · rw [per_in ⟨h, hp.2⟩, per_in ⟨h', hq.2⟩] at e
    exact yy_inj s ⟨h, hp.2⟩ ⟨h', hq.2⟩ (hi _ _ e)

theorem finishStep : FinishStep := by
  intro d B hF hlate h59 hhalf hr
  obtain ⟨hi, h0⟩ := bdry_inj hF hlate hr
  obtain ⟨s, hs⟩ := one_col hF hlate hr
  have hci := chart_inj hF hr hi
  have hpc := per_cont hF s
  have hpi := per_inj s hr hi
  obtain ⟨φ, hφ⟩ := exists_clocked hpc
  have hφs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    obtain ⟨m, h1, h2⟩ := exists_between hab
    exact ⟨m, ⟨h1.le, h2.le⟩, fun e => h1.ne' (hpi ⟨ha.trans h1.le, h2.trans_le hb⟩ ⟨ha, hab.trans_le hb⟩ e)⟩
  have hinv : ∀ p ∈ Icc (0:ℝ) 1, ∃ a ∈ Icc (0:ℝ) 1, φ a = p ∧ (0 < p → 0 < a) ∧ (p < 1 → a < 1) := fun p hp => by
    obtain ⟨a, ha, e⟩ := hφ.surj hp
    refine ⟨a, ha, e, fun h => lt_of_le_of_ne ha.1 fun h1 => ?_, fun h => lt_of_le_of_ne ha.2 fun h1 => ?_⟩
    · rw [← h1, hφ.zero] at e; exact h.ne e
    · rw [h1, hφ.one] at e; exact h.ne' e
  have hav : ∀ c ∈ B, ∀ t, Late d c t → c.available d.K d.w d.g := fun c _ t hL => hL.rep.1
  -- one colour in the parameter of the perimeter
  have hcol : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∃ c ∈ B, ∃ t, Late d c t ∧ Along (arm d c s) (per d s) (Icc a b) := fun a b ha hab hb => by
    have hsub : Icc a b ⊆ Ioo (0:ℝ) 1 := fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
    have hK := isCompact_Icc.image_of_continuousOn ((yy_cont s).mono hsub)
    obtain ⟨c, hc, t, hL, h⟩ := hs (sInf (yy s '' Icc a b)) (sSup (yy s '' Icc a b))
    exact ⟨c, hc, t, hL, runs_along (arm_simple hL s) h hsub fun r hr =>
      ⟨csInf_le hK.bddBelow (mem_image_of_mem _ hr), le_csSup hK.bddAbove (mem_image_of_mem _ hr)⟩⟩
  -- a piece in the open half-plane
  obtain ⟨r₀, hr₀, hr₀h⟩ := half_piece (d := d) s hhalf le_rfl zero_lt_one le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds hr₀.1 hr₀.2)
    ((hpc.continuousAt (Icc_mem_nhds hr₀.1 hr₀.2)).preimage_mem_nhds (half_open.mem_nhds hr₀h)))
  have hIb : ∀ r ∈ Icc r₀ (r₀ + ε/2), r ∈ Ioo (0:ℝ) 1 ∧ per d s r ∈ half := fun r hr => hball (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hrb : r₀ < r₀ + ε/2 := by linarith
  obtain ⟨T, hT1, hT2, hT3⟩ := tail_word hF hcol (fun c hc t hL e he t' hL' => h59 c hc (hav c hc t hL) e he (hav e he t' hL') s)
    hr₀.1 hrb (hIb _ ⟨hrb.le, le_rfl⟩).1.2 fun r hr => (hIb r hr).2
  refine ⟨s, T, hF.marked, jordan_cell hF hci, hci, ?_, ?_, ?_, hT1, hT2, fun t ht => ?_, fun p hp q hq => ?_⟩
  · exact hφ.trace.trans (per_trace hF s)
  · intro p hp q hq e
    obtain ⟨a, ha, rfl, -, ha1⟩ := hinv p ⟨hp.1, hp.2.le⟩
    obtain ⟨b, hb, rfl, -, hb1⟩ := hinv q ⟨hq.1, hq.2.le⟩
    have e' : (Curve.ofFun (per d s)).run (φ a) = (Curve.ofFun (per d s)).run (φ b) := e
    rw [hφ.run a ha, hφ.run b hb] at e'
    rw [hpi ⟨ha.1, ha1 hp.2⟩ ⟨hb.1, hb1 hq.2⟩ e']
  · intro h
    have h' : pt 0 ∈ (Curve.ofFun (per d s)).trace := h
    rw [hφ.trace] at h'
    obtain ⟨t, ht, e⟩ := h'
    by_cases h1 : t ∈ Ioo (0:ℝ) 1
    · rw [per_in h1] at e; exact absurd e (h0 _)
    · rw [← e]; exact (ite_eq_right h1).symm
  · obtain ⟨a, ha, rfl, ha0, ha1⟩ := hinv t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨c, hc, t', hL, h⟩ := hT3 a ⟨ha0 ht.1, ha1 ht.2⟩
    refine ⟨c, hc, ⟨t', hL.lt, hL.rep⟩, ?_⟩
    obtain ⟨-, h2⟩ := part_ofFun hφ hφs ⟨ha.1, ha1 ht.2⟩
    show (((Curve.ofFun (per d s)).part (φ a) 1).join T).suffixOf _
    rw [h2]; exact h
  · have hq0 : 0 < q := hp.1.trans hq.1
    obtain ⟨a, ha, rfl, ha0, -⟩ := hinv p ⟨hp.1.le, hp.2.le⟩
    obtain ⟨b, hb, rfl, -, hb1⟩ := hinv q ⟨hq0.le, hq.2.le⟩
    have hab : a < b := (hφs.lt_iff_lt ha hb).1 hq.1
    obtain ⟨r, hr, hrh⟩ := half_piece (d := d) s hhalf ha.1 hab hb.2
    have hrI : r ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩
    have hd : 0 < φ b - φ a := sub_pos.2 hq.1
    set G : ℝ → Sph := fun x => (Curve.ofFun (per d s)).run (φ a + (φ b - φ a) * x) with hG
    obtain ⟨ψ, hψ⟩ := exists_clocked (F := G) ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
    have hGv : ∀ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc a b, φ y = φ a + (φ b - φ a) * x ∧ G x = per d s y := fun x hx => by
      have h1 : φ a + (φ b - φ a) * x ∈ Icc (φ a) (φ b) := lin_mem hq.1.le hx
      obtain ⟨y, hy, e⟩ := hφ.surj (show _ ∈ Icc (0:ℝ) 1 from ⟨hp.1.le.trans h1.1, h1.2.trans hq.2.le⟩)
      refine ⟨y, ⟨(hφs.le_iff_le ha hy).1 (e ▸ h1.1), (hφs.le_iff_le hy hb).1 (e ▸ h1.2)⟩, e, ?_⟩
      simp only [hG]; rw [← e, hφ.run y hy]
    have hψs : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun x y hx hxy hy => ⟨y, ⟨hxy.le, le_rfl⟩, fun e => by
      obtain ⟨u, hu, e1, e2⟩ := hGv x ⟨hx, hxy.le.trans hy⟩
      obtain ⟨v, hv, e3, e4⟩ := hGv y ⟨hx.trans hxy.le, hy⟩
      have huv := hpi ⟨ha.1.trans hv.1, hv.2.trans_lt (hb1 hq.2)⟩ ⟨ha.1.trans hu.1, hu.2.trans_lt (hb1 hq.2)⟩ (e4.symm.trans (e.trans e2))
      rw [huv, e1] at e3
      exact hxy.ne (mul_left_cancel₀ hd.ne' (add_left_cancel e3))⟩
    have h1 := hφs ha hrI hr.1
    have h2 := hφs hrI hb hr.2
    have hx : (φ r - φ a)/(φ b - φ a) ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
    have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hxI := Ioo_subset_Icc_self hx
    refine Nonempty.ne_empty ⟨per d s r, ⟨ψ ((φ r - φ a)/(φ b - φ a)), ⟨?_, ?_⟩, ?_⟩, hrh⟩
    · have := hψs m0 hxI hx.1; rwa [hψ.zero] at this
    · have := hψs hxI m1 hx.2; rwa [hψ.one] at this
    · refine (hψ.run _ hxI).trans ?_
      simp only [hG]
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, hφ.run r hrI]

end IGBlueprint.Lib.N60_3Fin
