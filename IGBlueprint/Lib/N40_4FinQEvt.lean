import IGBlueprint.Lib.N40_4FinQTim

/-!
# Node 40.4: the event of a next change in terms of measurable data

`evt_iff`: for a good field the event `i < length ∧ Reached i ∧ Held i` is an equality of measurable curves. `Hld.first`: the time of the next
change is the first time at its point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N42_1Fin (Geo)
open IGBlueprint.Lib.N42_4Fin (crs_of Fair Sound sta ins pnt step_live point_new)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h : PlaneField} {d : Walls} {i : ℕ} {T : ℕ → OwnTest} {k : ℝ} {c : SwitchState} {θ : ℝ}

theorem hold_done (k : ℝ) (c : SwitchState) (θ : ℝ) : (c.step k (hold θ)).done = true := by
  by_contra hn
  exact absurd (step_live (i := hold θ) (by simpa using hn)).2 (not_lt.2 le_top)

theorem Hld.first {Γ : ℝ → Sph} {S S' s₀ : ℝ} (H : Hld k c θ Γ S S' s₀) {τ t : ℝ≥0} (hτ : (τ : ℝ≥0∞) < (c.strand k θ).life)
    (h : pnt k c θ t = pnt k c θ τ) : τ ≤ t := by
  by_contra hlt
  have hlt' : t < τ := not_le.1 hlt
  obtain ⟨ρ, a1, -, a3, -, -⟩ := H.core hτ
  have h1 := H.inj (a3 t hlt'.le).1 (a3 τ le_rfl).1 ((a3 t hlt'.le).2.trans (h.trans (a3 τ le_rfl).2.symm))
  exact (a1 (mem_Iic.2 hlt'.le) (mem_Iic.2 le_rfl) hlt').ne h1

theorem chart_half {f : SphereMap} {q : Curve} (hg : Geo f q) : MapsTo f (closure half) (closure half) :=
  (hg.up.mono_right sdiff_subset).closure_of_continuousOn hg.cont

theorem held_sub (hs : Sound k c θ) (hr : c.runs k θ) : (c.step k (hold θ)).past.trace ⊆ closure half := by
  have hg := (hs.2 hr).ok
  obtain ⟨e, he, h4, -⟩ := N40_1Fin.step_past (i := hold θ) hr hg.reg hg.pos
  rw [h4, (N40_1Fin.inc_join (N42_4Fin.Geo.inc hs.1) he).1]
  refine union_subset hs.1.sub ?_
  rintro _ ⟨x, hx, rfl⟩
  exact chart_half hs.1 (he.hf hx)

/-- The measurable description of the event. -/
def Evt (u : StrictPlan) (p : Seed) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (h : PlaneField) : Prop :=
  l.field p 0 h ∈ Rns p.q (ins u T n) i ∧
  (n + i < (run u p h).stages.length ∧ wpt u p (n + i) h ∈ closure l.room ∧ wpt u p (n + i) h ≠ l.exit) ∧
  (i = 0 ∨ (sta p.q (ins u T n) (l.field p 0 h) i).past.map l.chart = (line u p h).packedLine.between l.entry (wpt u p (n + (i - 1)) h)) ∧
  ((sta p.q (ins u T n) (l.field p 0 h) i).step p.q (hold (u.angle (n + i)))).past.map l.chart =
    (line (cut u (n + i)) p h).packedLine.between l.entry l.exit

theorem evt_iff (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h)) :
    (i < (marks u p l h).length ∧ Reached u p l h T i ∧ Held u p l h T i) ↔ Evt u p l T (before u p l h) i h := by
  have Bu : Btw u p d h := by have := N.btw u.changes.length; rwa [cut_full u le_rfl] at this
  have Xu : l.crosses (line u p h).packedLine := by have := N.crs u.changes.length; rwa [cut_full u le_rfl] at this
  obtain ⟨S, S', C⟩ := crs_of hv Bu.hb Xu
  obtain ⟨S₁, R', C'⟩ := crs_of hv (N.btw (before u p l h + i)).hb (N.crs (before u p l h + i))
  have h0 := lt_marks (i := i) hu Bu.hb C
  have hsub' : ((line (cut u (before u p l h + i)) p h).packedLine.between l.entry l.exit).trace ⊆ closure l.room := by
    rw [C'.exit]; exact piece_sub (N.btw _).hb C' ⟨C'.lt, le_rfl⟩
  have hsub : ∀ j < (marks u p l h).length,
      ((line u p h).packedLine.between l.entry (wpt u p (before u p l h + j) h)).trace ⊆ closure l.room := fun j hj => by
    obtain ⟨hj', -, b2⟩ := (chg hu Bu.hb C).2.1 j hj
    rw [wpt_eq hj']; exact piece_sub Bu.hb C ⟨b2.1, b2.2.le⟩
  constructor
  · rintro ⟨hi, h1, h2⟩
    obtain ⟨S₂, S₂', R, R₂', L⟩ := loc_of hu hv N.btw N.crs hi.le
    obtain ⟨s₀, -, H⟩ := L.hld hv N.btw hF h1 h2
    refine ⟨H.runs, h0.1 hi, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h3 | h3
      · exact Or.inl h3
      · obtain ⟨-, a2⟩ := h1.resolve_left h3.ne'
        refine Or.inr ((back_eq hv H.sound.1.sub (hsub (i-1) (by omega))).1 ?_)
        rw [← marks_wpt hu Bu.hb C (by omega)]
        exact a2
    · exact (back_eq hv (held_sub H.sound H.runs) hsub').1 h2.2
  · rintro ⟨a1, a2, a3, a4⟩
    have hi := h0.2 a2
    have hs := hF.sound a1.1
    refine ⟨hi, ?_, hold_done _ _ _, (back_eq hv (held_sub hs a1) hsub').2 a4⟩
    rcases Nat.eq_zero_or_pos i with h3 | h3
    · exact Or.inl h3
    · refine Or.inr ⟨a1.1, ?_⟩
      rw [marks_wpt hu Bu.hb C (by omega)]
      exact (back_eq hv hs.1.sub (hsub (i-1) (by omega))).2 (a3.resolve_left h3.ne')

end IGBlueprint.Lib.N40_4Fin
