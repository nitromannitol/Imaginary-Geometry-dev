import IGBlueprint.Lib.N67_1FinWek

/-!
# Node 67.1: the first stops of the two sheets correspond

`Two.reach`: the two banks go on together up to a weak stop (they cannot go on to an end: the end of one bank lies over the point `0` of the other outward plane, which the
other bank misses). `Two.first_stop`: the first visits of the stop sets of the two sheets correspond, and the pieces before them are translates of each other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Loaded arc_all arc_glue arc_cut arc_run arc_image)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N56_9Fin (stopSet)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side} {c c' : Curve} {x : Sph} {t : ℝ} {ζ y : ℝ}

/-- A weak stop which is not a mark is a stop. -/
theorem stop_mem (h : Weak u s x) (hm : ∀ y, coverOut u x = realPt y → y ∉ (w.outerSteps K).changes) : x ∈ stopSet w s.opp (s.select 0 (-1)) u := by
  obtain ⟨ζ, y, h1, h2, h3, h4⟩ := h
  have h0 := ray_ne' h3
  refine ⟨⟨-y⁻¹, ⟨inv_ray h3, fun hb => hm y h2 ((outer_changes h0).2 hb)⟩, ?_⟩, by rw [h1, N65_2Fin.lapOf_wp]; exact h4⟩
  rw [← ex_real h0, ← h2]
  exact N3_2.exchange_exchange _

/-- A stop is a weak stop. -/
theorem weak_of (hu : u ∈ H) (hx : x ∈ closure half) (h0 : x ≠ pt 0) (h : x ∈ stopSet w s.opp (s.select 0 (-1)) u) : Weak u s x := by
  obtain ⟨⟨a, ⟨h1, -⟩, h2⟩, h3⟩ := h
  have h4 : coverOut u x = realPt (-a⁻¹) := by
    show exchange (coverIn u x) = _
    rw [← h2, ex_real (N56_9Fin.ray_ne h1)]
  obtain ⟨ζ, h5⟩ := cover_real hu hx h0 h4
  have h6 := inv_ray h1
  rw [N9_4Fin.opp_opp'] at h6
  exact ⟨ζ, _, h5, h4, h6, by rw [h5, N65_2Fin.lapOf_wp] at h3; exact h3⟩

namespace Two

variable (h : Two C K w z u g s c c')
include h

/-- **The two banks go on together up to a weak stop.** -/
theorem reach {G Q E} (hC : Loaded (dual K) C G Q E) {φ η κ ψ φ' : ℝ → ℝ} (q : Sq u (s.select 0 1) c φ η κ ψ) (p' : Pic (coverOut (-u⁻¹)) c' φ')
    (s' : StrictMonoOn φ' (Icc 0 1)) {t₀ v₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1)
    (he : (c.map (tr (gap u (s.select 0 1)))).part 0 (η t₀) = c'.part 0 v₀) : ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ v₁ ∈ Ioo (0 : ℝ) 1,
      (c.map (tr (gap u (s.select 0 1)))).part 0 (η t₁) = c'.part 0 v₁ ∧ Weak u s (c.run t₁) := by
  set T := tr (gap u (s.select 0 1)) with hT
  by_contra hn
  have it₀ := q.pη.inner q.sη ht₀
  -- each time of the translated bank
  have back : ∀ p ∈ Icc (η t₀) 1, ∃ t ∈ Icc t₀ 1, η t = p := fun p hp => q.pη.surj ht₀.1.le ht₀.2.le le_rfl ⟨hp.1, hp.2.trans q.pη.one.ge⟩
  obtain ⟨p, hp, r, hr, e, hpr⟩ := arc_all (h.one.copy_simple _) h.two.simple le_rfl it₀.1 it₀.2.le le_rfl hv₀.1 hv₀.2.le he fun p hp r hr e => by
    obtain ⟨t, ht, rfl⟩ := back p ⟨hp.1, hp.2.le⟩
    have mt : t ∈ Ioo (0 : ℝ) 1 := ⟨ht₀.1.trans_le ht.1, lt_of_le_of_ne ht.2 fun e0 => by
      have := hp.2; rw [e0, q.pη.one] at this; exact lt_irrefl _ this⟩
    have mr : r ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans_le hr.1, hr.2⟩
    have mp := q.pη.inner q.sη mt
    have hm : Meet (c.map T) c' (η t) r := ⟨0, ⟨le_rfl, mp.1⟩, 0, ⟨le_rfl, mr.1⟩, e⟩
    have ha : Ahead (c.map T) c' (η t) r := by
      rcases h.one.cases mt with h1 | ⟨ζ, y, h1, h2⟩
      · exact h.one.step_half h.two h.rays q mt mr hm h1
      · rcases h.real_go hC q p' s' mt mr hm h1 h2 with h3 | h3
        · exact h3
        · exact absurd ⟨t, mt, r, mr, e, ζ, y, h1, h2, h3⟩ hn
    obtain ⟨a, ha1, b, hb1, e1⟩ := ha
    exact ⟨a, ha1, b, hb1, arc_glue (h.one.copy_simple _) h.two.simple le_rfl mp.1 ha1.1.le ha1.2 le_rfl mr.1 hb1.1.le hb1.2 e e1⟩
  -- an end of one bank is not on the other
  obtain ⟨t, ht, rfl⟩ := back p hp
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht.1, ht.2⟩
  have mr : r ∈ Icc (0 : ℝ) 1 := ⟨hv₀.1.le.trans hr.1, hr.2⟩
  have e1 : exchange (coverOut u (c.run t)) = coverOut (-u⁻¹) (c'.run r) := by
    rw [← (arc_run e).2, q.pη.run t mt, cover_tr' h.one.up]
  rcases hpr with h1 | h1
  · have h2 : t = 1 := q.sη.injOn mt ⟨zero_le_one, le_rfl⟩ (h1.trans q.pη.one.symm)
    rw [h2, h.one.fin, N65_4Fin.out_pole h.one.up, N17_2Ends.exchange_pole] at e1
    exact h.two.miss r mr e1.symm
  · rw [h1, h.two.fin, N65_4Fin.out_pole h.two.up] at e1
    refine h.one.miss t mt ?_
    rw [← N3_2.exchange_exchange (coverOut u (c.run t)), e1, N17_2Ends.exchange_pole]

/-- **The first stops of the two sheets correspond.** -/
theorem first_stop {G Q E} (hC : Loaded (dual K) C G Q E) : ∃ T ∈ Ioo (0 : ℝ) 1, ∃ T' ∈ Ioo (0 : ℝ) 1,
    c.run T ∈ stopSet w s.opp (s.select 0 (-1)) u ∧ (∀ t ∈ Ioo (0 : ℝ) 1, c.run t ∈ stopSet w s.opp (s.select 0 (-1)) u → T ≤ t) ∧
    c'.run T' ∈ stopSet (w.complement K) s.opp.opp (s.opp.select 0 (-1)) (-u⁻¹) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, c'.run t ∈ stopSet (w.complement K) s.opp.opp (s.opp.select 0 (-1)) (-u⁻¹) → T' ≤ t) ∧
    c'.part 0 T' = (c.part 0 T).map (tr (gap u (s.select 0 1))) := by
  obtain ⟨φ, η, κ, ψ, φ', q, p', s', t₀, ht₀, v₀, hv₀, hh, he⟩ := h.start_common
  obtain ⟨t₁, ht₁, v₁, hv₁, e₁, hw₁⟩ := h.reach hC q p' s' ht₀ hv₀ he
  obtain ⟨T, hT, hTt, hTw, hTf, a, ha, hah⟩ := h.one.first_weak ht₀ hh ht₁ hw₁
  have mT : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have iT := q.pη.inner q.sη hT
  have i₁ := q.pη.inner q.sη ht₁
  have cS := h.one.copy_simple (s.select 0 1)
  -- the time of the other bank
  obtain ⟨T', hT', eT⟩ : ∃ T' ∈ Ioo (0 : ℝ) 1, c'.part 0 T' = (c.map (tr (gap u (s.select 0 1)))).part 0 (η T) := by
    rcases hTt.eq_or_lt with h1 | h1
    · exact ⟨v₁, hv₁, by rw [h1, e₁]⟩
    · have h2 : η T < η t₁ := q.sη mT ⟨ht₁.1.le, ht₁.2.le⟩ h1
      obtain ⟨T', h3, -, -, h4⟩ := arc_cut h.two.simple cS le_rfl hv₁.1 hv₁.2.le le_rfl i₁.1 i₁.2.le e₁.symm (c := η T) ⟨iT.1.le, h2⟩
      exact ⟨T', ⟨(h4 iT.1).1, h3.2.trans hv₁.2⟩, (h4 iT.1).2⟩
  have epart : (c.map (tr (gap u (s.select 0 1)))).part 0 (η T) = (c.part 0 T).map (tr (gap u (s.select 0 1))) := by
    have := q.pη.part 0 T le_rfl hT.1.le hT.2.le
    rwa [q.pη.zero] at this
  -- times before the stop
  have pts : ∀ v ∈ Ioo 0 T', ∃ t ∈ Ioo 0 T, c'.run v = tr (gap u (s.select 0 1)) (c.run t) := fun v hv => by
    have h1 : c'.run v ∈ c'.run '' Icc 0 T' := mem_image_of_mem _ ⟨hv.1.le, hv.2.le⟩
    rw [arc_image le_rfl hT'.1.le hT'.2.le le_rfl iT.1.le iT.2.le eT] at h1
    obtain ⟨r, hr, h2⟩ := h1
    obtain ⟨t, ht, rfl⟩ := q.pη.surj le_rfl mT.1 mT.2 (x := r) (by rw [q.pη.zero]; exact hr)
    have mt : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans mT.2⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩, by rw [← h2, q.pη.run t mt]⟩
    · rw [← e, q.pη.zero, (map_ends (tr_cont _).continuousOn).1, h.one.start, tr_zero] at h2
      exact h.two.nz v ⟨hv.1, hv.2.le.trans hT'.2.le⟩ h2.symm
    · rw [e, ← (arc_run eT).2] at h2
      exact hv.2.ne' (h.two.simple ⟨hT'.1.le, hT'.2.le⟩ ⟨hv.1.le, hv.2.le.trans hT'.2.le⟩ h2)
  have runT : c'.run T' = tr (gap u (s.select 0 1)) (c.run T) := by rw [(arc_run eT).2, q.pη.run T mT]
  have nzT := h.one.nz T ⟨hT.1, hT.2.le⟩
  have clos : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → c.run t ∈ closure half := fun {t} ht => h.one.sub (run_trace c ⟨ht.1.le, ht.2.le⟩)
  -- the first stop is not a mark
  have hmark : ∀ y, coverOut u (c.run T) = realPt y → y ∉ (w.outerSteps K).changes := fun y hy =>
    h.one.unmarked hT ha hah hy fun e => h.one.miss T mT (by rw [hy, e, N7_3Fin.realPt_zero])
  have hTw' : Weak (-u⁻¹) s.opp (c'.run T') := by rw [runT]; exact (weak_tr h.one.up nzT).2 hTw
  have hmark' : ∀ y, coverOut (-u⁻¹) (c'.run T') = realPt y → y ∉ ((w.complement K).outerSteps K).changes := fun y hy => by
    obtain ⟨ζ, y₀, -, h2, h3, -⟩ := hTw
    rw [runT, cover_tr' h.one.up, h2, ex_real (ray_ne' h3)] at hy
    rw [← N7_3Fin.realPt_inj hy, outer_compl (ray_ne' h3)]
    exact hmark y₀ h2
  refine ⟨T, hT, T', hT', stop_mem hTw hmark, fun t ht h1 => ?_, stop_mem hTw' hmark', fun v hv h1 => ?_, eT.trans epart⟩
  · by_contra h2
    exact hTf t ⟨ht.1, not_le.1 h2⟩ (weak_of h.one.up (clos ht) (h.one.nz t ⟨ht.1, ht.2.le⟩) h1)
  · by_contra h2
    have h3 := weak_of h.two.up (h.two.sub (run_trace c' ⟨hv.1.le, hv.2.le⟩)) (h.two.nz v ⟨hv.1, hv.2.le⟩) h1
    obtain ⟨t, ht, e⟩ := pts v ⟨hv.1, not_le.1 h2⟩
    rw [e] at h3
    exact hTf t ht ((weak_tr h.one.up (h.one.nz t ⟨ht.1, ht.2.le.trans mT.2⟩)).1 h3)

end Two

end IGBlueprint.Lib.N67_1Fin
