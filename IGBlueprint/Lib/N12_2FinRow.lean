import IGBlueprint.Lib.N12_2FinUni
import IGBlueprint.Lib.N10_9MsFinC
import IGBlueprint.Lib.N10_9FinGeo
import IGBlueprint.Lib.N13_3FinGeo

/-!
# Node 12.2: the rows of a strip chain

* `ok_of`: the standing facts of the side runs hold almost surely for random data, so in each row of a strip chain;
* `row_facts`: in each row the walks are proper, both middle paths are central, and hidden ends are uninterrupted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_9Fin (Dat rn uD dat_of)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- A pass without a complete piece ends on the bank. -/
theorem near_bank {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} (h0 : (p.cursor n).done = false)
    (h1 : (p.cursor (n + 1)).done = true) (hn : ∀ m, Act p m → (stg p m).life ≠ ⊤) :
    N12_1Fin.Near pole p.arc.trace (alongRay p.side).trace := by
  have hr : ¬ (p.cursor n).w.ready := fun hr => by
    have hl := last_of_done hk hu hR h0 h1
    unfold isLast at hl
    rw [ite_eq_left hr] at hl
    exact hn n ⟨h0, hr⟩ hl
  obtain ⟨t, ht, -⟩ := exists_pos hk hu hR n h0
  refine (N12_1Fin.near_pole hk hu hR h0 h1).trans ?_
  rw [conn_end hk hu hR h0 h1 hr ht, rim_trace]
  have h2 := (isClosed_lowC t).isOpen_compl.mem_nhds (pole_lowC t)
  filter_upwards [h2] with x hx
  constructor
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact rim_real (by rw [sgn]; exact ht.nn.trans hy)
  · intro h
    rcases rim_cases h with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨p.side.sign * y, ?_, by show realPt _ = _; rw [sgn]⟩
      by_contra h3
      refine hx ?_
      have h4 := (real_low (s := p.side) (x := p.side.sign * y) (r := t) hy).2 (not_le.1 h3).le
      rwa [sgn] at h4

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ} {s : Side} {Y : Ω → 𝒴} {u : Wall} {M : Ω → Curve} {H : Ω → HField}

/-- **The standing facts hold almost surely for random data.** -/
theorem ok_of (D : Dat P k s Y u M H) (e : End) : ∀ᵐ ω ∂P, RunOK (rn k s u M ω) e (H ω) := by
  set b := u.bottom
  set js := u.steps.map Prod.snd
  have hk := D.ord
  have hdr : ∀ ω, Middle (M ω) → Drn k s b js (rn k s u M ω) := fun ω h => ⟨rfl, rfl, D.val, h, rfl, rfl⟩
  have F1 : Pass.fresh P k Y (fun ω => psg (rn k s u M ω) (H ω) false) := pass_fresh hk D.vU D.law
  have F2 : Pass.fresh P k _ (fun ω => psg (rn k s u M ω) (H ω) true) := fresh_two hk D.vU D.law
  obtain ⟨B, hB0, hB⟩ := dat_bound (finite_Av b js)
  have hreg : ∀ᵐ ω ∂P, Middle (M ω) ∧ ∀ c, Regular (psg (rn k s u M ω) (H ω) c) := by
    filter_upwards [D.mid, ae_regular' hk D.vU D.law, ae_regular' hk (ae_flip_valid hk D.vU D.law) (second hk D.vU D.law)]
      with ω h1 h2 h3
    exact ⟨h1, fun c => by cases c; exacts [h2, h3]⟩
  have hn0 : b + js.sum ≤ 0 → ∀ᵐ ω ∂P, ∀ m, Act (psg (rn k s u M ω) (H ω) false) m → (stg (psg (rn k s u M ω) (H ω) false) m).life ≠ ⊤ := by
    intro hle
    refine never_complete (s := s) (F := fun ω => psg (rn k s u M ω) (H ω) false) hk F1 (fun _ => rfl) (fun _ => rfl) hB0 ?_ ?_
    · filter_upwards [hreg] with ω hh
      obtain ⟨w1, w2, w3⟩ := (hdr ω hh.1).wall
      have hup : WData (A0 b js) js.length (psg (rn k s u M ω) (H ω) false).data := dat_up w1 w2 w3
      exact ⟨hh.2 _, w1, hB (dat_mono (N' := Nv js) hup subset_union_left (by unfold Nv; omega))⟩
    · filter_upwards [hreg] with ω hh
      obtain ⟨w1, w2, w3⟩ := (hdr ω hh.1).wall
      have : (psg (rn k s u M ω) (H ω) false).data.top = b + js.sum :=
        (N8_1Fin.top_eq _).trans (by rw [show (psg (rn k s u M ω) (H ω) false).data.bottom = b from w2,
          show (psg (rn k s u M ω) (H ω) false).data.steps.map Prod.snd = js from w3])
      rw [this]; exact hle
  have hae : ∀ᵐ ω ∂P, RunAE b js (rn k s u M ω) (H ω) := by
    have hn : ∀ᵐ ω ∂P, b + js.sum ≤ 0 → ∀ m, Act (psg (rn k s u M ω) (H ω) false) m → (stg (psg (rn k s u M ω) (H ω) false) m).life ≠ ⊤ := by
      by_cases hle : b + js.sum ≤ 0
      · exact (hn0 hle).mono fun ω h _ => h
      · exact .of_forall fun ω h => absurd h hle
    filter_upwards [hreg, hn] with ω ⟨h0, hR⟩ h3
    have hr := hdr ω h0
    obtain ⟨w1, w2, w3⟩ := hr.wall
    have hup : WData (A0 b js) js.length (psg (rn k s u M ω) (H ω) false).data := dat_up w1 w2 w3
    obtain ⟨m, a0, a1⟩ := exists_end (p := psg (rn k s u M ω) (H ω) false) hk w1 (hR false)
    have hg := (end_at (p := psg (rn k s u M ω) (H ω) false) hk w1 (hR false) a0 a1).1
    have hdn := dat_dn (p := psg (rn k s u M ω) (H ω) false) hk (hR false) hg (Or.inl rfl) hup
    have hv := (data_of_remaining hg).1
    have htop : (psg (rn k s u M ω) (H ω) false).data.top = b + js.sum :=
      (N8_1Fin.top_eq _).trans (by rw [show (psg (rn k s u M ω) (H ω) false).data.bottom = b from w2,
        show (psg (rn k s u M ω) (H ω) false).data.steps.map Prod.snd = js from w3])
    have h4 := N12_1Fin.rem_ends (p := psg (rn k s u M ω) (H ω) false) hk w1 (hR false) a0 a1 fun ht =>
      near_bank (p := psg (rn k s u M ω) (H ω) false) hk w1 (hR false) a0 a1 (h3 (htop ▸ ht))
    refine ⟨hr.side, hR, fun c => ?_, w2, htop, ?_, ?_⟩
    · cases c
      · exact dat_mono hup subset_union_left (by unfold Nv; omega)
      · exact dat_mono hdn subset_union_right le_rfl
    · show (psg (rn k s u M ω) (H ω) false).remaining.flip.bottom = _
      rw [← htop, ← h4.2]; exact (flip_ends hv).1
    · show (psg (rn k s u M ω) (H ω) false).remaining.flip.top = _
      have w2 : (psg (rn k s u M ω) (H ω) false).data.bottom = b := w2
      rw [← w2, ← h4.1]; exact (flip_ends hv).2
  have hn1 : 0 ≤ b → ∀ᵐ ω ∂P, ∀ m, Act (psg (rn k s u M ω) (H ω) true) m → (stg (psg (rn k s u M ω) (H ω) true) m).life ≠ ⊤ :=
    fun hle => never_complete (s := s.opp) (F := fun ω => psg (rn k s u M ω) (H ω) true) hk F2 (fun _ => rfl) (fun _ => rfl) hB0
      (hae.mono fun h hh => ⟨hh.reg _, (hh.dat _).valid, hB (hh.dat _)⟩)
      (hae.mono fun h hh => by rw [hh.dt, min_eq_right hle, neg_zero])
  have hn : ∀ᵐ ω ∂P, ∀ c, (psg (rn k s u M ω) (H ω) c).data.top ≤ 0 → ∀ m, Act (psg (rn k s u M ω) (H ω) c) m →
      (stg (psg (rn k s u M ω) (H ω) c) m).life ≠ ⊤ := by
    refine ae_all_iff.2 fun c => ?_
    cases c
    · by_cases hle : b + js.sum ≤ 0
      · exact (hn0 hle).mono fun h hh _ => hh
      · exact hae.mono fun h hh h2 => absurd (hh.ut ▸ h2) hle
    · by_cases hle : 0 ≤ b
      · exact (hn1 hle).mono fun h hh _ => hh
      · refine hae.mono fun h hh h2 => absurd h2 ?_
        rw [hh.dt, min_eq_left (not_le.1 hle).le]
        linarith [not_le.1 hle]
  filter_upwards [hreg, hae, hn] with ω h0 hh hnn
  have hr := hdr ω h0.1
  refine ⟨hk, hh.mid, hh.reg, fun c => (hh.dat c).valid, ⟨B, hB0, fun c => hB (hh.dat c)⟩, hnn, ?_, ?_⟩
  · rw [displacement_eq hr]
    cases e
    · show 0 < (psg (rn k s u M ω) (H ω) false).data.bottom ↔ _; rw [hh.ub]; rfl
    · show 0 < (psg (rn k s u M ω) (H ω) true).data.bottom ↔ 0 < -(b + js.sum)
      rw [hh.db]
      rcases min_cases (b + js.sum) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;> intro h3 <;> linarith
  · rw [displacement_eq hr]
    cases e
    · show 0 < (psg (rn k s u M ω) (H ω) true).data.top ↔ b < 0
      rw [hh.dt]
      rcases min_cases b 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;> intro h3 <;> linarith
    · show 0 < (psg (rn k s u M ω) (H ω) false).data.top ↔ -(b + js.sum) < 0
      rw [hh.ut]; constructor <;> intro h3 <;> linarith

/-- **The facts of a row.** -/
theorem row_facts {p : Profile} {P : Measure Chain} (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) (j : ℤ) :
    ∀ᵐ X ∂P, ((X j).walks p k).proper ∧ central (X.old j) (shields ((X j).walks p k)) ∧
      central (X.old (j + 1)) (shields ((X j).walks p k)) ∧
      ∀ e d, X.hidden p k j e d → ((X j).walks p k).uninterrupted p e d := by
  have hPp := hP.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 : ∀ᵐ X ∂P, ∀ s : Side, ∀ e, RunOK (p.run k s (X.old j)) e (s.select (X j).2.1 (X j).2.2) := by
    have h2 : ∀ (s : Side) (e : End), ∀ᵐ X ∂P, RunOK (p.run k s (X.old j)) e (s.select (X j).2.1 (X j).2.2) :=
      fun s e => ok_of (dat_of hp hk hP j s) e
    filter_upwards [h2 .left .bottom, h2 .left .top, h2 .right .bottom, h2 .right .top] with X a b c d
    intro s e; cases s <;> cases e <;> assumption
  filter_upwards [h1, N10_9Fin.row_gp hp hw hk hP j, N10_9Fin.mid_gp hp hw hk hP j] with X a1 a2 a3
  have hM : Middle (X.old j) := N13_3Fin.gp_middle a2
  have hW : ∀ s, WalkSide s ((X j).walks p k) = (p.run k s (X.old j)).all (s.select (X j).2.1 (X j).2.2) := fun s => by cases s <;> rfl
  refine ⟨⟨N13_3Fin.gp_usable a2, fun s i => ?_⟩, ⟨hM, N13_3Fin.gp_sub a2⟩, ⟨N13_3Fin.gp_middle a3, N13_3Fin.gp_sub a3⟩, fun e d hd s => ?_⟩
  · obtain ⟨g1, g2, g3, g4⟩ := safe_run (a1 s .bottom) hM
    unfold walkArc
    rw [hW]
    cases i
    · exact ⟨g4, g2⟩
    · exact ⟨g3, g1⟩
  · have h3 := uni (a1 s e) hM (hd s)
    have e1 : walkArc ((X j).walks p k) s true = ((p.run k s (X.old j)).all (s.select (X j).2.1 (X j).2.2)).1 := by
      unfold walkArc; rw [hW]; rfl
    have e2 : walkArc ((X j).walks p k) s false = shield ((p.run k s (X.old j)).all (s.select (X j).2.1 (X j).2.2)) := by
      unfold walkArc; rw [hW]; rfl
    show Clauses (e.near d) s (e.wallValue (p.wall s)) (e.outward (walkArc _ s true)) (e.outward (walkArc _ s false))
    rw [e1, e2]; exact h3

end IGBlueprint.Lib.N12_2Fin
