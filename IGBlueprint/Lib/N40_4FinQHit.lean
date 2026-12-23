import IGBlueprint.Lib.N42_4FinFlw
import IGBlueprint.Lib.N40_4FinSwd

/-!
# Node 40.4: a held strand which runs through an arc

The state `c` has the past `Γ [S, s₀]`, and holding the angle `θ` gives the whole arc `Γ [S, S']`. `held_runs`: the strand runs.
`strand_at`: at a time before the lifetime the past is `Γ [S, V]` with `V < S'`. `strand_hit`: each `V` between `s₀` and `S'` is reached.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_4Fin

/-- The held path runs through the arc. -/
structure Hld (k : ℝ) (c : SwitchState) (θ : ℝ) (Γ : ℝ → Sph) (S S' s₀ : ℝ) : Prop where
  cont : ContinuousOn Γ (Icc S S')
  inj : InjOn Γ (Icc S S')
  mem : s₀ ∈ Ico S S'
  live : c.done = false
  sound : Sound k c θ
  past : c.past.trace = Γ '' Icc S s₀
  held : (c.step k (hold θ)).past.trace = Γ '' Icc S S'

variable {k : ℝ} {c : SwitchState} {θ : ℝ} {Γ : ℝ → Sph} {S S' s₀ : ℝ}

theorem Hld.runs (H : Hld k c θ Γ S S' s₀) : c.runs k θ := by
  by_contra hr
  have e : (c.step k (hold θ)).past = c.past := by
    unfold SwitchState.step; rw [ite_eq_right (show ¬ c.runs k (hold θ).1 from hr)]
  have h := H.held
  rw [e, H.past] at h
  exact H.mem.2.ne (image_top H.inj ⟨H.mem.1, H.mem.2.le⟩ ⟨H.mem.1.trans H.mem.2.le, le_rfl⟩ h)

theorem Hld.good (H : Hld k c θ Γ S S' s₀) : N42_1Fin.Good k (c.turn k θ) (c.strand k θ) := H.sound.2 H.runs

theorem Hld.sub (H : Hld k c θ Γ S S' s₀) {r : ℝ≥0} (hr : (r : ℝ≥0∞) < (c.strand k θ).life) : pnt k c θ r ∈ Γ '' Icc S S' := by
  rw [← H.held]
  have hd : (c.step k (hold θ)).done = true := by
    by_contra h
    have h1 := (live_step (i := hold θ) H.sound (by simpa using h)).2.1
    exact absurd h1 (not_lt.2 le_top)
  exact dead_step (i := hold θ) H.sound hd H.runs r hr

theorem Hld.core (H : Hld k c θ Γ S S' s₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < (c.strand k θ).life) :
    ∃ ρ : ℝ≥0 → ℝ, StrictMonoOn ρ (Iic T) ∧ ContinuousOn ρ (Iic T) ∧ (∀ r ≤ T, ρ r ∈ Icc S S' ∧ Γ (ρ r) = pnt k c θ r) ∧
      ρ 0 ≤ s₀ ∧ ∀ r ≤ T, 0 < r → s₀ < ρ r ∧ c.past.trace ∪ pnt k c θ '' Iic r = Γ '' Icc S (ρ r) :=
  strand_core H.cont H.inj ⟨H.mem.1, H.mem.2.le⟩ H.sound.1 H.good.ok.reg hT.le H.past fun _ hr =>
    H.sub ((ENNReal.coe_le_coe.2 hr).trans_lt hT)

/-- **The past at a time before the lifetime.** -/
theorem Hld.strand_at (H : Hld k c θ Γ S S' s₀) {t : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) < (c.strand k θ).life) :
    ∃ V ∈ Ioo s₀ S', pnt k c θ t = Γ V ∧ c.past.trace ∪ pnt k c θ '' Iic t = Γ '' Icc S V := by
  obtain ⟨T, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have h1' : t < T := ENNReal.coe_lt_coe.1 h1
  obtain ⟨ρ, a1, -, a3, -, a5⟩ := H.core h2
  obtain ⟨b1, b2⟩ := a5 t h1'.le h0
  exact ⟨ρ t, ⟨b1, (a1 (mem_Iic.2 h1'.le) (mem_Iic.2 le_rfl) h1').trans_le (a3 T le_rfl).1.2⟩, (a3 t h1'.le).2.symm, b2⟩

/-- The time of a point is unique. -/
theorem Hld.time_eq (H : Hld k c θ Γ S S' s₀) {t t' : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) < (c.strand k θ).life) (h0' : 0 < t')
    (ht' : (t' : ℝ≥0∞) < (c.strand k θ).life) (h : pnt k c θ t = pnt k c θ t') : t = t' := by
  obtain ⟨V, a1, a2, a3⟩ := H.strand_at h0 ht
  obtain ⟨V', b1, b2, b3⟩ := H.strand_at h0' ht'
  have hV : V = V' := H.inj ⟨H.mem.1.trans a1.1.le, a1.2.le⟩ ⟨H.mem.1.trans b1.1.le, b1.2.le⟩ (a2.symm.trans (h.trans b2))
  exact time_inj H.sound H.runs ht.le ht'.le (by rw [a3, b3, hV])

/-- **Each point of the arc is reached.** -/
theorem Hld.strand_hit (H : Hld k c θ Γ S S' s₀) {V : ℝ} (hV : V ∈ Ioo s₀ S') :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < (c.strand k θ).life ∧ pnt k c θ t = Γ V ∧ c.past.trace ∪ pnt k c θ '' Iic t = Γ '' Icc S V := by
  have hreg := H.good.ok.reg
  have hSV : S ≤ V := H.mem.1.trans hV.1.le
  have h1 : ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < (c.strand k θ).life ∧ pnt k c θ t = Γ V := by
    by_contra hno
    -- all points of the strand lie in the first part of the arc
    have h2 : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < (c.strand k θ).life → pnt k c θ t ∈ Γ '' Icc S V := by
      intro t h0 ht
      obtain ⟨ρ, a1, a2, a3, a4, -⟩ := H.core ht
      have h3 : ρ t ≤ V := by
        by_contra hlt
        obtain ⟨r, hr, hrV⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ t) (a2.mono fun r hr => hr.2)
          (show V ∈ Icc (ρ 0) (ρ t) from ⟨a4.trans hV.1.le, (not_le.1 hlt).le⟩)
        have hr0 : 0 < r := by
          refine lt_of_le_of_ne hr.1 fun h => ?_
          rw [← h] at hrV; rw [hrV] at a4; exact absurd hV.1 (not_lt.2 a4)
        exact hno ⟨r, hr0, (ENNReal.coe_le_coe.2 hr.2).trans_lt ht, by rw [← hrV]; exact ((a3 r hr.2).2).symm⟩
      exact ⟨ρ t, ⟨(a3 t le_rfl).1.1, h3⟩, (a3 t le_rfl).2⟩
    have hZ : IsClosed (Γ '' Icc S V) :=
      (isCompact_Icc.image_of_continuousOn (H.cont.mono (Icc_subset_Icc_right hV.2.le))).isClosed
    obtain ⟨e, he, h4, -⟩ := N40_1Fin.step_past (i := hold θ) H.runs hreg H.good.ok.pos
    have h5 : (c.step k (hold θ)).past.trace ⊆ Γ '' Icc S V := by
      rw [h4, (N40_1Fin.inc_join (Geo.inc H.sound.1) he).1]
      refine union_subset (by rw [H.past]; exact image_mono (Icc_subset_Icc_right hV.1.le))
        ((he.image hreg H.sound.1.cont).trans (closure_minimal ?_ hZ))
      rintro _ ⟨_, ⟨n, n1, n2, n3, rfl⟩, rfl⟩
      exact h2 _ n1 n2
    rw [H.held] at h5
    obtain ⟨x, hx, he⟩ := h5 ⟨S', ⟨hSV.trans hV.2.le, le_rfl⟩, rfl⟩
    have := H.inj ⟨hx.1, hx.2.trans hV.2.le⟩ ⟨hSV.trans hV.2.le, le_rfl⟩ he
    exact absurd hV.2 (not_lt.2 (this ▸ hx.2))
  obtain ⟨t, h0, ht, h2⟩ := h1
  refine ⟨t, h0, ht, h2, ?_⟩
  obtain ⟨V', b1, b2, b3⟩ := H.strand_at h0 ht
  rw [b3, H.inj ⟨hSV, hV.2.le⟩ ⟨H.mem.1.trans b1.1.le, b1.2.le⟩ (h2.symm.trans b2)]

end IGBlueprint.Lib.N40_4Fin
