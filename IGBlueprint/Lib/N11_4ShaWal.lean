import IGBlueprint.Lib.N11_4SchLeg
import IGBlueprint.Lib.N11_4ScaLan
import IGBlueprint.Lib.N7_4FinAN

/-! # Node 11.4, a state is ready: the wall of the pass

`fill`, `pos_jump`: a wall is right continuous, and jumps at its marks. `val_read`: where the wall is constant near a point, the flank tells its value (also at a
position of weight zero). `win_cst`: in the windows of both ends the wall is locally constant. `ray_wal`: in the window of an end without a box, or of
a boxed one, the flank is the ray (unless the walk repeats the first one). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N12_2Fin (bp)
open Strand (Based)

/-! ### One wall -/

section
variable {w : Wall} {q C : ℝ}

theorem off_pos (w : Wall) (q : ℝ) : ∀ᶠ r in 𝓝[≠] q, ∀ i, r ≠ w.pos i := by
  rw [eventually_all]
  intro i
  by_cases h : w.pos i = q
  · filter_upwards [self_mem_nhdsWithin] with r hr using fun e => hr (e.trans h)
  · exact (eventually_ne_nhds (Ne.symm h)).filter_mono nhdsWithin_le_nhds

theorem right_ev (w : Wall) (q : ℝ) : ∀ᶠ r in 𝓝[>] q, w.val r = w.val q := N7_3Fin.val_right w q

theorem fill (h : ∀ᶠ r in 𝓝[≠] q, w.val r = C) : ∀ᶠ r in 𝓝 q, w.val r = C := by
  have h1 : w.val q = C := by
    obtain ⟨r, h2, h3⟩ := ((h.filter_mono (nhdsWithin_mono q (show Ioi q ⊆ {q}ᶜ from fun r hr => ne_of_gt hr))).and (right_ev w q)).exists
    exact h3.symm.trans h2
  have := eventually_nhdsWithin_iff.1 h
  filter_upwards [this] with r hr
  by_cases e : r = q
  · rw [e, h1]
  · exact hr e

/-- A wall which is constant near a position has no weight there. -/
theorem pos_jump (hw : w.valid) (i : w.Idx) (h : ∀ᶠ r in 𝓝 (w.pos i), w.val r = w.val (w.pos i)) : w.diff i = 0 := by
  have h1 : ∀ᶠ r in 𝓝[<] (w.pos i), w.val r = w.prior (w.pos i) := by
    have h2 : ∀ᶠ r in 𝓝[<] (w.pos i), ∀ j, (w.pos j ≤ r ↔ w.pos j < w.pos i) := by
      rw [eventually_all]
      intro j
      by_cases hj : w.pos j < w.pos i
      · filter_upwards [(lt_mem_nhds hj).filter_mono nhdsWithin_le_nhds] with r hr using iff_of_true hr.le hj
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact iff_of_false (not_le.2 (lt_of_lt_of_le hr (not_lt.1 hj))) hj
    filter_upwards [h2] with r hr
    unfold Wall.val Wall.prior
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [if_congr (hr j) rfl rfl]
  obtain ⟨r, h2, h3⟩ := (h1.and (h.filter_mono nhdsWithin_le_nhds)).exists
  rw [← N7_2Algebra.Wall.val_sub_prior_pos hw i, ← h2, h3, sub_self]

end

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ}

/-! ### The flank tells the wall -/

theorem sd_up (hi : Φ.i = true) : sd Φ = Φ.s := by unfold sd; rw [hi]; rfl
theorem sd_down (hi : Φ.i = false) : sd Φ = Φ.s.opp := by unfold sd; rw [hi]; rfl

/-- The first walk: every value of the wall is read. -/
theorem read_up (hi : Φ.i = true) (hp : Φ.p.valid) (hx : Middle x) (b : BedOf Φ x y w φ) {r : ℝ} (hr : 0 < r) :
    w.val r = rdg Φ (fp (sd Φ) φ r) + 2 := by
  obtain ⟨rfl, rfl⟩ := b.up hi
  obtain ⟨T, hT, hw⟩ := N10_7Fin.exists_disk hx Φ.s
  have h1 : (incident x Φ.s.sign).chart (bp Φ.s r) = bp Φ.s (T.symm r) := (hT.of hr.le).2
  have h2 : fp (sd Φ) (pch Φ.s x) r = bp Φ.s (T.symm r) := by rw [sd_up hi]; exact h1
  have h3 : ‖value (bp Φ.s (T.symm r))‖ = T.symm r := by
    show ‖((Φ.s.sign * T.symm r : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, N10_7Fin.abs_sgn, abs_of_nonneg (hT.of hr.le).1]
  rw [h2]; unfold rdg
  rw [ite_eq_left hi, h3, hw Φ.u (hp.1 _), ← N8_1Fin.mvU_val T _ (T.symm r), T.apply_symm_apply]
  ring

/-- Where the wall is constant near a point, the flank tells its value. -/
theorem val_read (hp : Φ.p.valid) (hx : Middle x) (b : Bd Φ w φ n B x y) {r : ℝ} (hr : 0 < r) (h : ∀ᶠ r' in 𝓝 r, w.val r' = w.val r) :
    w.val r = rdg Φ (fp (sd Φ) φ r) + 2 := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · exact read_up hi hp hx b.bed hr
  · refine b.read r hr fun i e => ?_
    subst e
    have h1 := pos_jump b.bed.valid i h
    obtain ⟨a, v, hB, e, -⟩ := b.bed.down hi
    subst e
    exact N7_4Fin.flip_nz hB.valid hB.steps i h1

/-! ### The windows -/

theorem deep_h (G : Geo Φ) (e : End) : Φ.D ≤ Φ.h e := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) G.pos.le)).trans (le_max_left _ _)

theorem clear_h (G : Geo Φ) (ok : Φ.OK Dm) (e : End) : Φ.p.clearEnds (Φ.h e - 40 * Φ.L) :=
  N11_4Sdj.clear_mono ok.clear (sub_le_sub_right (deep_h G e) _)

theorem wal_up (hi : Φ.i = true) (y : Curve) : wal Φ y = closure Φ.s.physicalRay := by
  unfold wal; rw [N11_4Sdo.flk_up hi, N11_4Sdy.ray_tr]

theorem wal_down (hi : Φ.i = false) (y : Curve) : wal Φ y = y.trace := by unfold wal; rw [N11_4Sdo.flk_down hi]

theorem out_tr (e : End) (y : Curve) : (e.outward y).trace = y.trace := by
  cases e
  · rfl
  · exact N14_1.trace_rev_eq y

/-- In the window of an end at which the first walk does not leave the wall the flank is the ray. -/
theorem ray_wal (hy : Before Φ y) {e : End} (h : Φ.i = false → e.wallValue Φ.u ≤ 0) : wal Φ y ∩ wnd Φ e = closure Φ.s.physicalRay ∩ wnd Φ e := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [wal_up hi]
  · rw [wal_down hi]
    have f := hy hi
    have h1 := (f.2.2.1 e (h hi)).1
    have h2 := N11_4Rdn.outward_ends (e := e) f.2.1
    have := N11_4Sdj.flat_eq (e := e) (d := Φ.h e - 40 * Φ.L) (σ := Φ.s) (h2.1.trans (N11_4Sdj.turn_zero e)) (by rw [h2.2]; exact N11_4Sdj.pole_far e _)
      (fun u hu hz => h1 ⟨⟨u, hu, rfl⟩, hz⟩) (N12_2Fin.out_simple (e := e) f.1)
    rwa [out_tr] at this

/-- The value of the profile wall at a point of the ray in the window. -/
theorem prof_val (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) {e : End} {q : Sph} (h : q ∈ closure Φ.s.physicalRay) (hn : q ∈ wnd Φ e) (h0 : q ≠ pt 0)
    (h1 : q ≠ pole) : Φ.u.val ‖value q‖ = e.wallValue Φ.u := by
  rw [N10_7Fin.closure_ray] at h
  rcases N9_3Fin.rim_cases h with h | ⟨t', ht, rfl⟩
  · exact absurd h h1
  obtain ⟨t, rfl⟩ : ∃ t, t' = Φ.s.sign * t := ⟨Φ.s.sign * t', by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]⟩
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at ht
  have h2 : ‖value (realPt (Φ.s.sign * t))‖ = t := by
    show ‖((Φ.s.sign * t : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, N10_7Fin.abs_sgn, abs_of_nonneg ht]
  have h3 : 0 < t := lt_of_le_of_ne ht fun e => h0 (by rw [← e, mul_zero]; exact N7_3Fin.realPt_zero)
  rw [h2]
  exact N11_4Sdj.val_near hp (clear_h G ok e) h3 hn

/-- In a window the reading along the flank is constant. -/
theorem rdg_win (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) (hy : Before Φ y) (e : End) :
    ∃ C : ℝ, ∀ q ∈ wal Φ y, q ∈ wnd Φ e → q ≠ pt 0 → q ≠ pole → rdg Φ q = C := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · refine ⟨-2 + e.wallValue Φ.u, fun q hq hn h0 h1 => ?_⟩
    rw [wal_up hi] at hq
    unfold rdg; rw [ite_eq_left hi, prof_val hp G ok hq hn h0 h1]
  · refine ⟨-2 + max 0 (-e.wallValue Φ.u), fun q hq hn h0 h1 => ?_⟩
    unfold rdg; rw [hi, ite_eq_right Bool.false_ne_true]
    by_cases hr : q ∈ closure Φ.s.physicalRay
    · rw [ite_eq_left hr, prof_val hp G ok hr hn h0 h1]
    · rw [ite_eq_right hr]
      rcases le_or_gt (e.wallValue Φ.u) 0 with h | h
      · exact absurd (((ray_wal hy fun _ => h).subset ⟨hq, hn⟩).1) hr
      · rw [max_eq_left (by linarith), add_zero]

theorem fp_cont (hx : Middle x) (b : BedOf Φ x y w φ) : Continuous fun q : ℝ => fp (sd Φ) φ q :=
  (lane_of hx b).chart.2.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    fun _ => N7_3Fin.realPt_mem _

theorem ends_two (e : End) : (e.turn (pt 0) = pt 0 ∧ (N11_4Sdj.oth e).turn (pt 0) = pole) ∨ (e.turn (pt 0) = pole ∧ (N11_4Sdj.oth e).turn (pt 0) = pt 0) :=
  N11_4Sdo.ends_two e

theorem fp_ends (hx : Middle x) (b : BedOf Φ x y w φ) {r : ℝ} (hr : 0 < r) : fp (sd Φ) φ r ≠ pt 0 ∧ fp (sd Φ) φ r ≠ pole := by
  have L := lane_of hx b
  have h1 : fp (sd Φ) φ r ≠ Φ.a.turn (pt 0) := fun e => by
    have := L.inj (N7_3Fin.realPt_mem _) (by rw [← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_mem 0) (e.trans L.base.symm)
    rw [← N7_3Fin.realPt_zero] at this
    exact hr.ne' ((mul_eq_zero.1 (N7_3Fin.realPt_inj this)).resolve_left (N7_3Fin.sign_ne _))
  have h2 : fp (sd Φ) φ r ≠ Φ.b.turn (pt 0) := fun e =>
    OnePoint.coe_ne_infty _ (L.inj (N7_3Fin.realPt_mem _) N17_2Chart.pole_mem (e.trans L.goal.symm))
  rcases ends_two Φ.a with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1; rw [show Φ.b = N11_4Sdj.oth Φ.a from (N11_4Sdj.oth_A _).symm, e2] at h2; exact ⟨h1, h2⟩
  · rw [e1] at h1; rw [show Φ.b = N11_4Sdj.oth Φ.a from (N11_4Sdj.oth_A _).symm, e2] at h2; exact ⟨h2, h1⟩

/-- **In the windows the wall of the pass is locally constant.** -/
theorem win_cst (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) (hy : Before Φ y) (hx : Middle x) (b : Bd Φ w φ n B x y) {e : End} {r : ℝ} (hr : 0 < r)
    (h : fp (sd Φ) φ r ∈ wnd Φ e) : ∀ᶠ r' in 𝓝 r, w.val r' = w.val r := by
  obtain ⟨C, hC⟩ := rdg_win hp G ok hy e
  have h1 : ∀ᶠ r' in 𝓝 r, w.val r' = C + 2 := by
    refine fill ?_
    filter_upwards [off_pos w r, ((fp_cont hx b.bed).continuousAt.eventually ((N10_9Fin.isOpen_near _ _).mem_nhds h)).filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with r' h1 h2 h3
    obtain ⟨g1, g2⟩ := fp_ends hx b.bed h3
    rw [b.read r' h3 h1, hC _ (wal_mem hx b.bed h3.le) h2 g1 g2]
  filter_upwards [h1] with r' h2 using h2.trans h1.self_of_nhds.symm

end IGBlueprint.Lib.N11_4Sha
