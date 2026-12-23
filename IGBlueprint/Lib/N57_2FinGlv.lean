import IGBlueprint.Lib.N57_2FinGlu

/-!
# Node 57.2: the glued band

`pre_glue`: if the banks are good after times arbitrarily close to zero, then they are banks of the whole curve, and each disk is a disk of the
cut banks for some good time.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {a a' : ℝ} {w z : Sph} {C B : Chamber} {s : Side}

/-- The disks of all cut banks. -/
def gdisks (Z : BankPair) (X : Curve) : Set Chamber := {C | ∃ a, Good Z X a ∧ C ∈ (Tb Z X a).disks}

variable (h : Ends Z X)
include h

theorem run_zero {t : ℝ} (ht : t ∈ I) (e : X.run t = X.start) : t = 0 := by
  have h1 : t ∈ X.times X.start := ⟨ht, e⟩
  rw [h.leave] at h1; exact h1

theorem first_start : X.firstTime {X.start} = 0 :=
  run_zero h (fmem _ _) (first_run ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

theorem first_pos (hw : w ∈ X.trace) (hn : w ≠ X.start) : 0 < X.firstTime {w} :=
  (fmem _ _).1.lt_of_ne fun e => hn (by rw [← first_run hw, ← e]; rfl)

/-- A part of a bank which avoids the start is on the cut banks for all early good times. -/
theorem reach (s : Side) {t₀ : ℝ} (ht : t₀ < 1) : ∃ δ > 0, ∀ a, Good Z X a → a < δ → (Z s).run '' Icc 0 t₀ ⊆ (Tb Z X a s).trace := by
  rcases lt_or_ge t₀ 0 with h0 | h0
  · exact ⟨1, one_pos, fun a _ _ => by rw [Icc_eq_empty (not_le.2 h0), image_empty]; exact empty_subset _⟩
  have hK : IsClosed ((Z s).run '' Icc 0 t₀) := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have hn : X.run 0 ∉ (Z s).run '' Icc 0 t₀ := by
    rintro ⟨u, hu, e⟩
    have h1 : (Z s).run u = (Z s).run 1 := e.trans (h.walk s).2.2.symm
    have := (h.walk s).1 ⟨hu.1, hu.2.trans ht.le⟩ ⟨zero_le_one, le_rfl⟩ h1
    linarith [hu.2]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage (N17_2Window.continuous_run X)) 0 hn
  refine ⟨δ, hδ, fun a g ha => ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu' : u ∈ I := ⟨hu.1, hu.2.trans ht.le⟩
  rw [tb_mem h g (run_mem _ hu'), N15_1.firstTime_run (h.walk s).1 hu']
  refine hu.2.trans (le_of_not_gt fun h1 => ?_)
  refine hb (show a ∈ Metric.ball 0 δ by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos g.cut.1.1]; exact ha) ?_
  exact ⟨_, ⟨(fmem _ _).1, h1.le⟩, first_run (g.mem s)⟩

theorem reach_pt (hw : w ∈ (Z s).trace) (hn : w ≠ X.start) : ∃ δ > 0, ∀ a, Good Z X a → a < δ → w ∈ (Tb Z X a s).trace := by
  obtain ⟨t, ht, rfl⟩ := hw
  have h1 : t < 1 := ht.2.lt_of_ne fun e => hn (by rw [e]; exact (h.walk s).2.2)
  obtain ⟨δ, hδ, hb⟩ := reach h s h1
  exact ⟨δ, hδ, fun a g ha => hb a g ha ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩⟩

theorem reach_con (hw : w ∈ Z.contacts) (hn : w ≠ X.start) : ∃ δ > 0, ∀ a, Good Z X a → a < δ → w ∈ (Tb Z X a).contacts := by
  obtain ⟨δ, hδ, h1⟩ := reach_pt h hw.1 hn
  obtain ⟨δ', hδ', h2⟩ := reach_pt h hw.2 hn
  exact ⟨min δ δ', lt_min hδ hδ', fun a g ha => ⟨h1 a g (ha.trans_le (min_le_left _ _)), h2 a g (ha.trans_le (min_le_right _ _))⟩⟩

/-- The start is the last point of each bank. -/
theorem last_start (s : Side) (hw : w ∈ (Z s).trace) : (Z s).precedes w X.start ∧ ((Z s).precedes X.start w → w = X.start) := by
  have e : (Z s).firstTime {X.start} = 1 := by
    rw [← (h.walk s).2.2]; exact N15_1.firstTime_run (h.walk s).1 ⟨zero_le_one, le_rfl⟩
  have hm : X.start ∈ (Z s).trace := by rw [← (h.walk s).2.2]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨⟨hw, hm, by rw [e]; exact (fmem _ _).2⟩, fun h1 => first_inj hw hm (le_antisymm (by rw [e]; exact (fmem _ _).2) h1.2.2)⟩

theorem start_con : X.start ∈ Z.contacts := by
  have hm : ∀ s, X.start ∈ (Z s).trace := fun s => by rw [← (h.walk s).2.2]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact ⟨hm _, hm _⟩

/-- First times on the future. -/
theorem tail_first (g : Good Z X a) (hw : w ∈ (X.part a 1).trace) : w ∈ X.trace ∧ X.firstTime {w} ∈ Icc a 1 := by
  obtain ⟨τ, hτ⟩ := (g.tr h).tail
  refine ⟨hτ.trace_sub hw, ?_, (fmem _ _).2⟩
  rw [hτ.trace] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact cut_later g.cut hu

theorem tb_on (g : Good Z X a) (hw : w ∈ (Tb Z X a s).trace) : w ∈ X.trace ∧ X.firstTime {w} ∈ Icc a 1 := tail_first h g ((g.pre.back s).1 hw)

theorem ne_start (g : Good Z X a) (hw : w ∈ (X.part a 1).trace) : w ≠ X.start := fun e => by
  have := (tail_first h g hw).2.1
  rw [e, first_start h] at this
  exact this.not_gt g.cut.1.1

theorem disk_times (g : Good Z X a) (hC : C ∈ (Tb Z X a).disks) {τ : ℝ → ℝ} (hτ : Rest X (X.part a 1) a 1 τ) :
    C.piece (X.part a 1) = C.piece X ∧ C.first (X.part a 1) = τ (C.first X) ∧ C.last (X.part a 1) = τ (C.last X) ∧
      C.first X ∈ Icc a 1 ∧ C.last X ∈ Icc a 1 ∧ C.enter ∈ X.trace ∧ C.leave ∈ X.trace ∧ C.first X < C.last X := by
  obtain ⟨he, h1⟩ := tb_on h g hC.1.1
  obtain ⟨hl, h2⟩ := tb_on h g hC.2.1.1
  have e1 := hτ.first he h1
  have e2 := hτ.first hl h2
  have h3 : C.first X < C.last X := by
    have h4 := (g.pre.tiled.1 C hC).2.2.2.1
    unfold Chamber.first Chamber.last at h4 ⊢
    rwa [e1, e2, hτ.lt_iff h1 h2] at h4
  exact ⟨hτ.between he h1 hl h2 h3.le, e1, e2, h1, h2, he, hl, h3⟩

/-- Two disks are disks for one good time. -/
theorem two (hC : C ∈ gdisks Z X) (hB : B ∈ gdisks Z X) : ∃ a, Good Z X a ∧ C ∈ (Tb Z X a).disks ∧ B ∈ (Tb Z X a).disks := by
  obtain ⟨a, g, h1⟩ := hC
  obtain ⟨b, g', h2⟩ := hB
  rcases le_total a b with h3 | h3
  · exact ⟨a, g, h1, nest h g' g h3 h2⟩
  · exact ⟨b, g', nest h g g' h3 h1, h2⟩

/-- **The glued band.** -/
theorem pre_glue (hg : ∀ ε > 0, ∃ a < ε, Good Z X a) : Pre Z (gdisks Z X) X := by
  have ends : ∀ s, (Z s).firstTime {X.start} = 1 := fun s => by
    rw [← (h.walk s).2.2]; exact N15_1.firstTime_run (h.walk s).1 ⟨zero_le_one, le_rfl⟩
  have xs : X.start ∈ X.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have onX : ∀ s, (Z s).trace ⊆ X.trace := fun s w hw => by
    by_cases hn : w = X.start
    · rw [hn]; exact xs
    · obtain ⟨δ, hδ, h1⟩ := reach_pt h hw hn
      obtain ⟨a, ha, g⟩ := hg δ hδ
      exact (tb_on h g (h1 a g ha)).1
  have early : ∀ {C B}, C ∈ gdisks Z X → B ∈ gdisks Z X → ∀ a, Good Z X a → ∃ b, Good Z X b ∧ b ≤ a ∧ C ∈ (Tb Z X b).disks ∧ B ∈ (Tb Z X b).disks := by
    intro C B hC hB a g
    obtain ⟨b, g', h1, h2⟩ := two h hC hB
    rcases le_total a b with h3 | h3
    · exact ⟨a, g, le_rfl, nest h g' g h3 h1, nest h g' g h3 h2⟩
    · exact ⟨b, g', h3, h1, h2⟩
  have mono : ∀ {a b s w}, Good Z X a → Good Z X b → b ≤ a → w ∈ (Tb Z X a s).trace → w ∈ (Tb Z X b s).trace := by
    intro a b s w g g' hba hw
    have hw' := tb_sub h g hw
    rw [tb_mem h g hw'] at hw
    rw [tb_mem h g' hw']
    refine hw.trans ?_
    by_contra hn
    push Not at hn
    -- the point of the larger time is before the point of the smaller time
    have h1 : X.run b ∈ (Tb Z X a s).trace := (tb_mem h g (g'.mem s)).2 hn.le
    have h2 := (tb_on h g h1).2.1
    rw [cut_first g'.cut] at h2
    have h3 : a = b := le_antisymm h2 hba
    rw [h3] at hn; exact lt_irrefl _ hn
  refine ⟨h.walk, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun s => ⟨onX s, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    by_cases hxs : x = X.start
    · subst hxs
      constructor
      · intro h1; rw [(last_start h .left hy.1).2 h1]; exact (last_start h .right hx.2).1
      · intro h1; rw [(last_start h .right hy.2).2 h1]; exact (last_start h .left hx.1).1
    by_cases hys : y = X.start
    · subst hys
      exact ⟨fun _ => (last_start h .right hx.2).1, fun _ => (last_start h .left hx.1).1⟩
    obtain ⟨δ, hδ, h1⟩ := reach_con h hx hxs
    obtain ⟨δ', hδ', h2⟩ := reach_con h hy hys
    obtain ⟨a, ha, g⟩ := hg _ (lt_min hδ hδ')
    have c1 := h1 a g (ha.trans_le (min_le_left _ _))
    have c2 := h2 a g (ha.trans_le (min_le_right _ _))
    rw [← tb_prec h g c1.1 c2.1, ← tb_prec h g c1.2 c2.2]
    exact g.pre.order x c1 y c2
  · intro c hc hsub
    -- a part of `c` which avoids the start
    obtain ⟨l, hl, e, he, hle, hav⟩ : ∃ l ∈ I, ∃ e ∈ I, l < e ∧ X.start ∉ c.run '' Icc l e := by
      by_cases h1 : X.start ∈ c.run '' Icc 0 (1/3)
      · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
        rintro ⟨u, hu, e1⟩
        obtain ⟨v, hv, e2⟩ := h1
        have := hc ⟨by linarith [hu.1], hu.2⟩ ⟨hv.1, by linarith [hv.2]⟩ (e1.trans e2.symm)
        linarith [hu.1, hv.2]
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1/3, ⟨by norm_num, by norm_num⟩, by norm_num, h1⟩
    have hKc : IsCompact (c.run '' Icc l e) := isCompact_Icc.image (N17_2Window.continuous_run _)
    have hcs : c.run '' Icc l e ⊆ Z.contacts := (image_mono (Icc_subset_Icc hl.1 he.2)).trans hsub
    have hb : ∀ s, ∃ t₀ < 1, c.run '' Icc l e ⊆ (Z s).run '' Icc 0 t₀ := fun s => by
      have h1 : IsCompact (I ∩ (Z s).run ⁻¹' (c.run '' Icc l e)) := isCompact_Icc.inter_right (hKc.isClosed.preimage (N17_2Window.continuous_run _))
      have h2 : (I ∩ (Z s).run ⁻¹' (c.run '' Icc l e)).Nonempty := by
        obtain ⟨t, ht, e1⟩ := contact_on s (hcs ⟨l, ⟨le_rfl, hle.le⟩, rfl⟩)
        exact ⟨t, ht, ⟨l, ⟨le_rfl, hle.le⟩, e1.symm⟩⟩
      obtain ⟨t₀, ht₀, hmax⟩ := h1.exists_isMaxOn h2 continuousOn_id
      refine ⟨t₀, ht₀.1.2.lt_of_ne fun e1 => hav ?_, fun w hw => ?_⟩
      · have := ht₀.2; rw [e1] at this; rw [← (h.walk s).2.2]; exact this
      · obtain ⟨t, ht, rfl⟩ := contact_on s (hcs hw)
        exact ⟨t, ⟨ht.1, hmax ⟨ht, hw⟩⟩, rfl⟩
    choose t₀ h1 h2 using hb
    obtain ⟨δ, hδ, h3⟩ := reach h .left (h1 _)
    obtain ⟨δ', hδ', h4⟩ := reach h .right (h1 _)
    obtain ⟨a, ha, g⟩ := hg _ (lt_min hδ hδ')
    refine g.pre.thin (c.part l e) (part_arc hc hl he hle).simple ?_
    rw [N15_1.trace_part c hl.1 hle.le he.2]
    exact fun w hw => ⟨h3 a g (ha.trans_le (min_le_left _ _)) (h2 _ hw), h4 a g (ha.trans_le (min_le_right _ _)) (h2 _ hw)⟩
  · rintro s w ⟨hw, hn⟩
    obtain ⟨δ, hδ, h1⟩ := reach_pt h hw fun e => hn (e ▸ start_con h)
    obtain ⟨a, ha, g⟩ := hg δ hδ
    have hwa := h1 a g ha
    obtain ⟨C, ⟨hC, h2⟩, -⟩ := g.pre.edge s w ⟨hwa, fun hc => hn (tb_contact h g hc)⟩
    refine ⟨C, ⟨⟨a, g, hC⟩, by rw [← tb_across h g hC]; exact h2⟩, ?_⟩
    rintro B ⟨hB, h3⟩
    obtain ⟨b, g', hba, h4, h5⟩ := early hB ⟨a, g, hC⟩ a g
    rw [← tb_across h g' h4] at h3
    rw [tb_across h g hC, ← tb_across h g' h5] at h2
    exact (g'.pre.edge s w ⟨mono g g' hba hwa, fun hc => hn (tb_contact h g' hc)⟩).unique ⟨h4, h3⟩ ⟨h5, h2⟩
  · intro C hC B hB hne
    obtain ⟨a, g, h1, h2⟩ := two h hC hB
    exact g.pre.apart C h1 B h2 hne
  · rintro C ⟨a, g, hC⟩
    obtain ⟨τ, hτ⟩ := (g.tr h).tail
    obtain ⟨e1, e2, e3, h1, h2, h3, h4, h5⟩ := disk_times h g hC hτ
    obtain ⟨hm, -, -, -, h6, h7⟩ := g.pre.tiled.1 C hC
    exact ⟨hm, h3, h4, h5, by rw [← e1]; exact h6, by rw [← e1]; exact h7⟩
  · intro C hC B hB hne
    obtain ⟨a, g, hC, hB⟩ := two h hC hB
    obtain ⟨τ, hτ⟩ := (g.tr h).tail
    obtain ⟨-, e2, e3, h1, h2, -⟩ := disk_times h g hC hτ
    obtain ⟨-, e2', e3', h1', h2', -⟩ := disk_times h g hB hτ
    have h3 := g.pre.tiled.2.1 C hC B hB hne
    unfold Chamber.prior at h3 ⊢
    rwa [e2, e3, e2', e3', hτ.le_iff h2 h1', hτ.le_iff h2' h1] at h3
  · intro p q hp hpq hq
    obtain ⟨a, ha, g⟩ := hg q (hp.trans_lt hpq)
    obtain ⟨τ, hτ⟩ := (g.tr h).tail
    have hu : max p a ∈ Icc a 1 := ⟨le_max_right _ _, max_le (hpq.le.trans hq) g.cut.1.2.le⟩
    have hv : q ∈ Icc a 1 := ⟨ha.le, hq⟩
    obtain ⟨C, hC, r, hr, hr'⟩ := g.pre.tiled.2.2 _ _ (hτ.mem hu).1 (hτ.mono hu hv (max_lt hpq ha)) (hτ.mem hv).2
    obtain ⟨-, e2, e3, h1, h2, -⟩ := disk_times h g hC hτ
    obtain ⟨u, hu', rfl⟩ := hτ.surj ⟨(hτ.mem hu).1.trans hr.1.le, hr.2.le.trans (hτ.mem hv).2⟩
    refine ⟨C, ⟨a, g, hC⟩, u, ⟨(le_max_left _ _).trans_lt ((hτ.lt_iff hu hu').1 hr.1), (hτ.lt_iff hu' hv).1 hr.2⟩, ?_⟩
    have h3 : τ u ∈ Ioo (C.first (X.part a 1)) (C.last (X.part a 1)) := hr'
    rw [e2, e3] at h3
    exact ⟨(hτ.lt_iff h1 hu').1 h3.1, (hτ.lt_iff hu' h2).1 h3.2⟩
  · intro x hx y hy
    by_cases hys : y = X.start
    · subst hys
      exact ⟨fun _ => ⟨xs, onX s hx, by rw [first_start h]; exact (fmem _ _).1⟩, fun _ => (last_start h s hx).1⟩
    by_cases hxs : x = X.start
    · subst hxs
      constructor
      · intro h1; exact absurd ((last_start h s hy).2 h1) hys
      · intro h1
        have h2 := h1.2.2
        rw [first_start h] at h2
        exact absurd h2 (first_pos h (onX s hy) hys).not_ge
    obtain ⟨δ, hδ, h1⟩ := reach_pt h hx hxs
    obtain ⟨δ', hδ', h2⟩ := reach_pt h hy hys
    obtain ⟨a, ha, g⟩ := hg _ (lt_min hδ hδ')
    have c1 := h1 a g (ha.trans_le (min_le_left _ _))
    have c2 := h2 a g (ha.trans_le (min_le_right _ _))
    obtain ⟨τ, hτ⟩ := (g.tr h).tail
    obtain ⟨d1, d2⟩ := tb_on h g c1
    obtain ⟨d3, d4⟩ := tb_on h g c2
    rw [← tb_prec h g c1 c2, ← hτ.prec d3 d4 d1 d2]
    exact (g.pre.back s).2 x c1 y c2
  · intro C hC B hB hne
    obtain ⟨a, g, hC, hB⟩ := two h hC hB
    obtain ⟨τ, hτ⟩ := (g.tr h).tail
    obtain ⟨-, e2, e3, h1, h2, -⟩ := disk_times h g hC hτ
    obtain ⟨-, e2', e3', h1', h2', -⟩ := disk_times h g hB hτ
    have h3 := g.pre.prior C hC B hB hne
    rw [← tb_prec h g hB.1.1 hC.2.1.1, ← h3]
    unfold Chamber.prior
    rw [e3, e2', hτ.le_iff h2 h1']
  · intro w hw
    by_cases hs : w = X.start
    · unfold Curve.visits; rw [hs, h.leave, encard_singleton]
    obtain ⟨δ, hδ, h1⟩ := reach_con h hw hs
    obtain ⟨a, ha, g⟩ := hg δ hδ
    have hwa := h1 a g ha
    obtain ⟨τ, hτ⟩ := (g.tr h).tail
    have h2 := g.pre.once w hwa
    have hall : X.times w ⊆ Icc a 1 := fun u hu => ⟨by
      have := cut_times g.cut hu.1 (by rw [hu.2]; exact (tb_on h g hwa.1).2.1); exact this, hu.1.2⟩
    unfold Curve.visits at h2 ⊢
    rw [hτ.times, inter_eq_left.2 hall, (hτ.mono.injOn.mono hall).encard_image] at h2
    exact h2
  · rintro w ⟨hw, hn⟩
    have hs : w ≠ X.start := fun e => hn (e ▸ start_con h)
    obtain ⟨a, ha, g⟩ := hg _ (first_pos h hw hs)
    have key : ∀ {b}, Good Z X b → b ≤ a → w ∈ (X.part b 1).trace \ (Tb Z X b).contacts ∧
        ∀ C ∈ (Tb Z X b).disks, ((X.part b 1).times w ⊆ C.interval (X.part b 1) ↔ X.times w ⊆ C.interval X) := by
      intro b g' hba
      obtain ⟨τ, hτ⟩ := (g'.tr h).tail
      have h1 : b ≤ X.firstTime {w} := hba.trans ha.le
      have hall : X.times w ⊆ Icc b 1 := fun u hu => ⟨by
        have := cut_times g'.cut hu.1 (by rw [hu.2]; exact h1); exact this, hu.1.2⟩
      refine ⟨⟨hτ.mem_trace hw ⟨h1, (fmem _ _).2⟩, fun hc => hn (tb_contact h g' hc)⟩, fun C hC => ?_⟩
      obtain ⟨-, e2, e3, h3, h4, -⟩ := disk_times h g' hC hτ
      unfold Chamber.interval
      rw [e2, e3, hτ.times, inter_eq_left.2 hall]
      constructor
      · intro h1 u hu
        have h4' := h1 (mem_image_of_mem τ hu)
        exact ⟨(hτ.le_iff h3 (hall hu)).1 h4'.1, (hτ.le_iff (hall hu) h4).1 h4'.2⟩
      · rintro h1 _ ⟨u, hu, rfl⟩
        exact ⟨(hτ.le_iff h3 (hall hu)).2 (h1 hu).1, (hτ.le_iff (hall hu) h4).2 (h1 hu).2⟩
    obtain ⟨C, ⟨hC, h1, h2⟩, -⟩ := g.pre.inside w (key g le_rfl).1
    have h2' := ((key g le_rfl).2 C hC).1 h2
    refine ⟨C, ⟨⟨a, g, hC⟩, h1, h2'⟩, ?_⟩
    rintro B ⟨hB, h3, h4⟩
    obtain ⟨b, g', hba, h5, h6⟩ := early hB ⟨a, g, hC⟩ a g
    exact (g'.pre.inside w (key g' hba).1).unique ⟨h5, h3, ((key g' hba).2 B h5).2 h4⟩ ⟨h6, h1, ((key g' hba).2 C h6).2 h2'⟩
  · rintro C ⟨a, g, hC⟩; exact tb_disk h g hC

end IGBlueprint.Lib.N57_2Fin
