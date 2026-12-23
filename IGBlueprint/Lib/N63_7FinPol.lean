import IGBlueprint.Lib.N63_7FinLim
import IGBlueprint.Lib.N63_6FinAsm

/-!
# Node 63.7: the visits of the pole

`bank_pole`: an outward bank visits the pole only at its end. `done_pole`: the completed arrival visits the pole only at its end, when the chords
to the far corner miss the images of the pole.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Clocked exists_clocked map_ofFun)
open IGBlueprint.Lib.N63_6Fin (chd cpy slt Pcs Plain joined joined_succ joined_completed copy_ends)
open IGBlueprint.Lib.N57_2Fin (Is Rcut Kap liftC wp lc lc_exp cover_wp)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The curve visits the pole only at its end. -/
def Eo (c : Curve) : Prop := ∀ t ∈ Icc (0:ℝ) 1, c.run t = pole → t = 1

theorem eo_fun {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (h : ∀ s ∈ Icc (0:ℝ) 1, F s = pole → s = 1) : Eo (Curve.ofFun F) := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  intro t ht he
  obtain ⟨s, hs, rfl⟩ := hφ.surj ht
  rw [hφ.run s hs] at he
  rw [h s hs he, hφ.one]

theorem eo_map {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) (h : ∀ s ∈ Icc (0:ℝ) 1, f (c.run s) = pole → s = 1) : Eo (c.map f) :=
  eo_fun (hf.comp (N17_2Window.continuous_run c).continuousOn fun s hs => ⟨s, hs, rfl⟩) h

theorem eo_join {a b : Curve} (hab : a.finish = b.start) (ha : pole ∉ a.trace) (hb : Eo b) : Eo (a.join b) := by
  refine eo_fun ?_ fun s hs h => ?_
  · refine (Continuous.if_le ((N17_2Window.continuous_run a).comp (by fun_prop)) ((N17_2Window.continuous_run b).comp (by fun_prop)) (by fun_prop)
      (by fun_prop) fun t ht => ?_).continuousOn
    show a.run (2 * t) = b.run (2 * t - 1)
    rw [ht, show 2 * (1/2 : ℝ) = 1 by norm_num, sub_self]; exact hab
  · split_ifs at h with h1
    · exact absurd ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, h⟩ ha
    · have := hb (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ h
      linarith

/-! ### The bank -/

/-- The base point of the disk goes to the pole. -/
theorem out_base {u : ℂ} (hu : u ∈ H) : toOut u (pt (cis (2 * u.arg))) = pole := by
  have h1 := N56_9Fin.coverIn_pole hu
  have h2 : coverDisk u pole = pt (cis (2 * u.arg)) := by
    rw [← N57_2Fin.wp_zero, cover_wp, mul_zero, Complex.exp_zero, mul_one]
  have h3 : diskToHalf u (coverDisk u pole) = pt 0 := h1
  show exchange (diskToHalf u _) = _
  rw [← h2, h3]; exact N33_1Fin.exchange_zero

variable {r : Radial} {u : ℂ} {Z : BankPair}

/-- **An outward bank visits the pole only at its end.** -/
theorem bank_pole (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H) (h0 : r.W 0 = 2 * u.arg) (hc : ∀ ε > 0, ∃ t < ε, Rcut r t) (hZ : Is Z (liftC r))
    (hO : ContinuousOn (coverDisk u) Z.closed) (e : Side) : Eo ((Z e).map (coverOut u)) := by
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
  have ht0 : (r.tip 0 : ℂ) = cis (2 * u.arg) := by
    rw [← lc_exp hA u h0, N57_2Fin.lc_zero hA, mul_zero, Complex.exp_zero, mul_one]
  have hP := N47_2Fin.pre_of_ordered hZ.ord
  refine eo_map (out_cont hu hO e) fun s hs he => ?_
  have h1 : (Z e).run s ∈ (liftC r).trace := N47_2Fin.rim_trace hP (N57_2Fin.rim_of ⟨s, hs, rfl⟩)
  obtain ⟨q, hq, h2⟩ := h1
  rcases hq.2.eq_or_lt with h3 | h3
  · exfalso
    rw [← h2, h3, N57_2Fin.lift_end hA hw] at he
    have hd0 : diskToHalf u (pt 0) = pt u := by simp [diskToHalf, pt]
    have h4 : coverOut u (pt 0) = pt (-u⁻¹) := by
      show exchange (diskToHalf u (coverDisk u (pt 0))) = _
      rw [N57_2Fin.cov_zero, hd0]
      exact N33_1Fin.exchange_pt fun h0 => by rw [h0] at hu; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hu)
    rw [h4] at he; exact OnePoint.coe_ne_infty _ he
  · obtain ⟨t, rfl⟩ := k.surj q ⟨hq.1, h3⟩
    rw [k.run] at h2
    have h4 : toOut u (pt (r.tip t)) = toOut u (pt (r.tip 0)) := by
      rw [ht0, out_base hu, ← he, ← h2]
      show _ = toOut u (coverDisk u _)
      rw [cover_wp, lc_exp hA u h0]
    have hn : ∀ t, wp (lc r t) ∈ closure half → ‖(r.tip t : ℂ)‖ ≤ 1 := fun t ht => by
      obtain ⟨p, hp, h6⟩ := cov_le u ht
      rw [cover_wp, lc_exp hA u h0] at h6
      rw [OnePoint.coe_injective h6]; exact hp
    have hcl : ∀ s ∈ Icc (0:ℝ) 1, (Z e).run s ∈ closure half := fun s hs => hZ.sub (N47_2Fin.walk_closed e ⟨s, hs, rfl⟩)
    have h9 : (Z e).run 1 = wp (lc r 0) := by
      have h9 := k.run 0
      rw [k.zero] at h9
      exact ((hZ.ord.1 e).2.2 : (Z e).run 1 = (liftC r).start).trans h9
    have h5 : r.tip t = r.tip 0 :=
      out_inj hu (hn t (h2 ▸ hcl s hs)) (hn 0 (h9 ▸ hcl 1 ⟨zero_le_one, le_rfl⟩)) h4
    have h6 : t = 0 := by
      by_contra hn
      obtain ⟨t', h7, h8⟩ := hc t (pos_iff_ne_zero.2 hn)
      have := (h8.2 0 bot_le t h7.le h5.symm).1
      exact h8.1.ne this
    have h7 : (Z e).run s = (Z e).run 1 := by rw [← h2, h6, h9]
    exact (hZ.ord.1 e).1 hs ⟨zero_le_one, le_rfl⟩ h7

/-! ### The completed arrival -/

variable {a : Arrival}

/-- What is used about the pieces of a completed arrival. -/
structure Pcp (a : Arrival) : Prop extends Pcs a where
  far : ∀ j < a.turns, realPt a.width ∉ (chd a j).trace

theorem place_pole (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) {q : Sph} (hq : q ∈ closure half) (h : a.place s q = pole) : q = pole := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe v =>
    exfalso
    have h1 : ∃ w : ℂ, a.entry s (pt v) = pt w := by
      cases s
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨w, h1⟩ := h1
    have h2 : a.entry s (pt v) ∈ closure half := (N62_7Fin.turn_entry a s).maps' hq
    have h3 : a.stem.hydroChart (a.entry s (pt v)) = pole := h
    rw [h1] at h2 h3
    rw [S.f_pt (N47_2Fin.mem_chalf.1 h2)] at h3
    exact OnePoint.coe_ne_infty _ h3

/-- **The completed arrival visits the pole only at its end.** -/
theorem done_pole (h : Pcp a) : Eo (joined a (a.turns + 1)) := by
  have hp := N62_7Fin.place_facts h.slit a.chosen
  have hw := N62_7Fin.width_pos h.slit
  have key : ∀ j ≤ a.turns, pole ∉ (joined a j).trace := by
    intro j hj
    induction j with
    | zero => exact fun h1 => (h.slit.trace_sub h1).2 rfl
    | succ j ih =>
      rw [joined_succ, N7_3Fin.trace_join (h.toPcs.glue (by omega))]
      rintro (h1 | h1)
      · exact ih (by omega) h1
      · have h2 := N63_6Fin.slt_ends h.slit (h.plain j (by omega))
        have e : cpy a j = (slt a j).map (a.place a.chosen) := rfl
        rw [e, N19_2.trace_map_eq h2.2.2.1 hp.1, h2.2.2.2, ite_eq_left (by omega : j < a.turns)] at h1
        obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := h1
        have hT := N47_2Fin.turn_target (neg_ne_zero.2 hw.ne')
        have h4 := place_pole h.slit _ (hT.maps' ((h.plain j (by omega)).sub hq)) h3
        have h5 : q = realPt a.width := by
          induction q using OnePoint.rec with
          | infty => exact absurd h4 (OnePoint.coe_ne_infty _)
          | coe v =>
            have h6 : (if v = -((-a.width : ℝ) : ℂ) then pole else pt ((-a.width : ℝ) * v / ((-a.width : ℝ) + v))) = pole := h4
            split_ifs at h6 with h7
            · rw [h7]; show pt _ = pt _; push_cast; rw [neg_neg]
            · exact absurd h6 (OnePoint.coe_ne_infty _)
        exact h.far j (by omega) (h5 ▸ hq)
  rw [joined_succ]
  refine eo_join (h.toPcs.glue le_rfl) (key _ le_rfl) ?_
  have e : cpy a a.turns = (chd a a.turns).map (a.place a.chosen) := by
    show (if a.turns < a.turns then _ else _ : Curve).map _ = _
    rw [ite_eq_right (lt_irrefl _)]
  have hp' := h.plain a.turns le_rfl
  rw [e]
  refine eo_map (hp.1.mono hp'.sub) fun s hs h1 => ?_
  have h2 := place_pole h.slit _ (hp'.sub ⟨s, hs, rfl⟩) h1
  exact hp'.simple hs ⟨zero_le_one, le_rfl⟩ (h2.trans hp'.finish.symm)

end IGBlueprint.Lib.N63_7Fin
