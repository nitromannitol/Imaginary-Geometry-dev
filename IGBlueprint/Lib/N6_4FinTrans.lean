import IGBlueprint.Lib.N6_4FinPull
import IGBlueprint.Lib.N6_4FinCleft

/-!
# Node 6.4: the transition between the two special disks

The special disks of two holders with the same ends have the same base, and their arcs agree near
both ends. A thin lens `L` maps the half-plane into the common part of the two disks, and the
transition `F` from the first chart to the second one, on that lens, is an inclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE N6_6Region N5_3Fin
open N3_2 (heightOf height_cont)

variable {σ : Side} {c d : Curve} {p q : Pocket} {a b u v α β α' β' : ℝ}

/-- The end pieces of the two chords agree, with the common times `a ↔ u`, `b ↔ v`. -/
structure Mid (c d : Curve) (α β α' β' a b u v : ℝ) : Prop where
  ha : α < a
  hab : a ≤ b
  hb : b < β
  hu : α' < u
  huv : u ≤ v
  hv : v < β'
  lo : c.run '' Icc 0 a = d.run '' Icc 0 u
  hi : c.run '' Icc b 1 = d.run '' Icc v 1
  ea : c.run a = d.run u
  eb : c.run b = d.run v

section

variable (h : Cleft σ c d α β α' β') (m : Mid c d α β α' β' a b u v)

include h m in
theorem run_off {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : t < a ∨ b < t) :
    c.run t ∈ d.trace ∧ c.run t ∉ d.run '' Icc u v := by
  have hα0 := h.cα.1.1
  have hβ1 := h.cβ.1.2
  have hα0' := h.dα.1.1
  have hβ1' := h.dβ.1.2
  have := m.ha; have := m.hab; have := m.hb; have := m.hu; have := m.huv; have := m.hv
  have hM : ∀ s ∈ Icc u v, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases h1 with h1 | h1
  · obtain ⟨s, hs, he⟩ := m.lo.le ⟨t, ⟨ht.1, h1.le⟩, rfl⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    refine ⟨⟨s, hsI, he⟩, ?_⟩
    rintro ⟨r, hr, hre⟩
    have h2 := h.hd.1 (hM r hr) hsI (hre.trans he.symm)
    have h3 : s = u := le_antisymm hs.2 (h2 ▸ hr.1)
    have h4 := h.hc.1 ht ⟨by linarith, by linarith⟩ (he.symm.trans ((congrArg d.run h3).trans m.ea.symm))
    exact h1.ne h4
  · obtain ⟨s, hs, he⟩ := m.hi.le ⟨t, ⟨h1.le, ht.2⟩, rfl⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    refine ⟨⟨s, hsI, he⟩, ?_⟩
    rintro ⟨r, hr, hre⟩
    have h2 := h.hd.1 (hM r hr) hsI (hre.trans he.symm)
    have h3 : s = v := le_antisymm (h2 ▸ hr.2) hs.1
    have h4 := h.hc.1 ht ⟨by linarith, by linarith⟩ (he.symm.trans ((congrArg d.run h3).trans m.eb.symm))
    exact h1.ne h4.symm

include h m in
theorem trace_off {z : Sph} (hz : z ∈ d.trace) (hM : z ∉ d.run '' Icc u v) : z ∈ c.trace := by
  have hα0 := h.cα.1.1
  have hβ1 := h.cβ.1.2
  have := m.ha; have := m.hab; have := m.hb
  obtain ⟨t, ht, rfl⟩ := hz
  by_cases h1 : t ≤ u
  · obtain ⟨s, hs, he⟩ := m.lo.ge ⟨t, ⟨ht.1, h1⟩, rfl⟩
    exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, he⟩
  by_cases h2 : v ≤ t
  · obtain ⟨s, hs, he⟩ := m.hi.ge ⟨t, ⟨h2, ht.2⟩, rfl⟩
    exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, he⟩
  exact (hM ⟨t, ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩, rfl⟩).elim

include h in
theorem special_base (hp : p.ofChord c) (hs : p.side = σ) (hf : p.first = α) (hl : p.last = β)
    (hq : q.ofChord d) (hqs : q.side = σ) (hf' : q.first = α') (hl' : q.last = β') :
    p.base = q.base := by
  have h1 := height_base h.hc hp hs
  have h2 := height_base h.hd hq hqs
  rw [hf, hl, h.eα, h.eβ, ← hf', ← hl', ← h2] at h1
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨z', hz', he⟩ := h1.le ⟨z, hz, rfl⟩
    rwa [← height_inj (left_base hq hqs hz') (left_base hp hs hz) he]
  · obtain ⟨z', hz', he⟩ := h1.ge ⟨z, hz, rfl⟩
    rwa [← height_inj (left_base hp hs hz') (left_base hq hqs hz) he]

/-- A point of the ray opposite to the base goes to the open arc. -/
theorem opp_arc (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.opp.ray) :
    ∃ t ∈ Ioo p.first p.last, p.chart (realPt x) = c.run t := by
  have h1 : p.chart (realPt x) ∈ (p.arc c).openTrace := by
    rw [← hp.2.2.2.2.2.2.2.1]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have h2 : p.chart (realPt x) ∈ c.run '' Icc p.first p.last := by
    rw [← N15_1.trace_part c hp.1 hp.2.1.le hp.2.2.1]
    exact image_mono Ioo_subset_Icc_self h1
  obtain ⟨t, ht, he⟩ := h2
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, he.symm⟩
  · rw [← h, ← chart_zero hp] at he
    have := chart_inj hp N17_2Chart.pt_zero_mem (realPt_mem x) he
    exact hx0 (OnePoint.coe_injective this |> fun e => by exact_mod_cast e.symm)
  · rw [h, ← chart_pole hp] at he
    exact OnePoint.coe_ne_infty _ (chart_inj hp pole_mem (realPt_mem x) he).symm

theorem fl_ray (hs : p.side = σ) {y : ℝ} (hy : 0 < y) : -σ.sign * y ∈ p.side.opp.ray := by
  rw [hs]
  show 0 < σ.opp.sign * (-σ.sign * y)
  cases σ <;> simpa [Side.opp, Side.sign] using hy

theorem fl_ray' (hs : p.side = σ) {y : ℝ} (hy : y < 0) : -σ.sign * y ∈ p.side.ray := by
  rw [hs]
  show 0 < σ.sign * (-σ.sign * y)
  cases σ <;> simpa [Side.sign] using hy

theorem abs_fl (σ : Side) (y : ℝ) : |-σ.sign * y| = |y| := by
  cases σ <;> simp [Side.sign]

include h m in
/-- The real axis of the chart outside a middle interval goes to the base and the common ends. -/
theorem exists_axis (hp : p.ofChord c) (hs : p.side = σ) (hf : p.first = α) (hl : p.last = β) :
    ∃ a₁ b₁ : ℝ, 0 < a₁ ∧ a₁ < b₁ ∧ ∀ y ∉ Ioo a₁ b₁,
      p.chart (fl σ (realPt y)) ∈ p.base ∨
        ∃ t ∈ Icc (0 : ℝ) 1, (t < a ∨ b < t) ∧ p.chart (fl σ (realPt y)) = c.run t := by
  have := m.ha; have := m.hab; have := m.hb
  have hα0 := h.cα.1.1
  have hβ1 := h.cβ.1.2
  have hta : (α + a) / 2 ∈ Ioo p.first p.last := by rw [hf, hl]; constructor <;> linarith
  have htb : (b + β) / 2 ∈ Ioo p.first p.last := by rw [hf, hl]; constructor <;> linarith
  obtain ⟨xa, hxa, exa, -⟩ := arc_real h.hc hp hta
  obtain ⟨xb, hxb, exb, -⟩ := arc_real h.hc hp htb
  have hne : xa ≠ 0 := by rintro rfl; simp [Side.ray] at hxa
  refine ⟨|xa|, |xb|, abs_pos.2 hne,
    arc_real_lt h.hc hp hta htb (by linarith) hxa hxb exa exb, fun y hy => ?_⟩
  rw [fl_real]
  rcases lt_trichotomy y 0 with h0 | rfl | h0
  · exact Or.inl ⟨_, ⟨_, fl_ray' hs h0, rfl⟩, rfl⟩
  · refine Or.inr ⟨α, h.cα.1, Or.inl m.ha, ?_⟩
    rw [mul_zero, show realPt 0 = pt 0 by simp [realPt], chart_zero hp, hf]
  · obtain ⟨t, ht, he⟩ := opp_arc hp (fl_ray hs h0)
    refine Or.inr ⟨t, ⟨by rw [hf] at ht; linarith [ht.1], by rw [hl] at ht; linarith [ht.2]⟩, ?_, he⟩
    by_contra! hcon
    refine hy ⟨?_, ?_⟩
    · have := arc_real_lt h.hc hp hta ht (by linarith [hcon.1]) hxa (fl_ray hs h0) exa he
      rwa [abs_fl, abs_of_pos h0] at this
    · have := arc_real_lt h.hc hp ht htb (by linarith [hcon.2]) (fl_ray hs h0) hxb he exb
      rwa [abs_fl, abs_of_pos h0] at this

include h m in
/-- **The lens.** The image of the closed half-plane avoids the middle piece of the second chord. -/
theorem exists_lens (hp : p.ofChord c) (hs : p.side = σ) (hf : p.first = α) (hl : p.last = β) :
    ∃ (L : SphereMap) (a₁ q₁ : ℝ), Incl L a₁ q₁ ∧
      (∀ x ∈ closure half, p.chart (fl σ (L x)) ∉ d.run '' Icc u v) ∧
      ∀ x ∉ Icc a₁ q₁, p.chart (fl σ (L (realPt x))) ∈ p.base ∨
        p.chart (fl σ (L (realPt x))) ∈ d.trace := by
  obtain ⟨a₁, b₁, ha₁, hab₁, hax⟩ := exists_axis h m hp hs hf hl
  have hMc : IsClosed (d.run '' Icc u v) :=
    (isCompact_Icc.image (N17_2Window.continuous_run d)).isClosed
  have hMd : d.run '' Icc u v ⊆ d.trace := by
    rintro _ ⟨t, -, rfl⟩
    exact N9_8.run_mem_trace d t
  set B := closure half ∩ (fun x => p.chart (fl σ x)) ⁻¹' (d.run '' Icc u v) with hB
  have hPc : ContinuousOn (fun x => p.chart (fl σ x)) (closure half) :=
    (chart_cont hp).comp (fl_cont σ).continuousOn (fl_closed σ)
  have hBc : IsClosed B := hPc.preimage_isClosed_of_isClosed isClosed_closure hMc
  have hreal : ∀ y ∉ Ioo a₁ b₁, realPt y ∉ B := by
    rintro y hy ⟨-, hyM⟩
    rcases hax y hy with h1 | ⟨t, ht, h1, he⟩
    · exact disjoint_left.1 hp.2.2.2.2.2.2.1 h1 (shore_trace h (left_base hp hs h1) (hMd hyM))
    · refine (run_off h m ht h1).2 ?_
      rw [← he]; exact hyM
  have hpole : pole ∉ B := by
    rintro ⟨-, h1⟩
    change p.chart (fl σ pole) ∈ d.run '' Icc u v at h1
    rw [fl_pole, chart_pole hp, hl] at h1
    exact (run_off h m h.cβ.1 (Or.inr m.hb)).2 h1
  obtain ⟨s₀, hs₀, hthin⟩ := lens_thin ha₁ hab₁ hBc.isOpen_compl hpole hreal
  obtain ⟨s, h0, h1⟩ := exists_between (lt_min hs₀ zero_lt_one)
  have hs1 := h1.trans_le (min_le_right _ _)
  have hsub := hthin s ⟨h0, h1.trans_le (min_le_left _ _)⟩ hs1
  have IL := lens_incl ha₁ hab₁ h0 hs1
  refine ⟨lens a₁ b₁ s, a₁, lensQ a₁ b₁ s, IL, fun x hx hM => ?_, fun x hx => ?_⟩
  · exact hsub ⟨x, hx, rfl⟩ ⟨IL.mapsCl hx, hM⟩
  · obtain ⟨y, hy, he⟩ := lens_real ha₁ hab₁ h0 hx
    rw [he]
    refine (hax y fun h' => hy (Ioo_subset_Icc_self h')).imp id ?_
    rintro ⟨t, ht, h1, he'⟩
    rw [he']
    exact (run_off h m ht h1).1

end

end IGBlueprint.Lib.N6_4Fin
