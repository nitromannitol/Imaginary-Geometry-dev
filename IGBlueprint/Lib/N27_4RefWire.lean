import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6Active
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4LocalCapConstruct

/-!
# Node 27.4, part 54b-1: exact two-mark stopped-`S_x` word (`stoppedSxWord`) and local `(n4_1 k hk.1).1`
equivalence with `localReference k (Word.one e.opp 0 (d / lam k - 2))`

When `S_x` is stopped at a finite rational time `q_x > s_x` and `H \ fillH (S_x.track q_x ∪ S_y.track s_y)`
is mapped conformally onto `H` sending `S_y.η s_y ↦ 0` and `S_x.η s_x ↦ e.opp.sign`, the tip
`S_x.η q_x` maps to a finite point `x_q` on `e.opp.ray` strictly beyond `e.opp.sign`
(`1 < e.opp.sign * x_q`). On the `S_y`-facing side of `S_x`, the cumulative boundary weight is
`d / lam k - 2 > -2`, jumping at `x_q` by `+2` to `d / lam k > 0`.

This module proves cleanly (zero `sorry`s):
* `stoppedSxWord`: the exact two-mark word `s.select ⟨[(x₀, m), (x_q, 2)], []⟩ ⟨[], [(x₀, m), (x_q, 2)]⟩`.
* `stoppedSxWord_legal` and `stoppedSxWord_ready`: legal and ready for any `flowing k`, `0 < d`,
  `0 ≤ s.sign * x₀ < s.sign * x_q`.
* `stoppedSxWord_cum_eq_word_one`: on `[0, R]` with `R < |x_q|`, cumulative weights agree identically
  with `Word.one s x₀ m`.
* `stoppedSxWord_heights_eq_word_one` and `stoppedSxWord_marks_iff_word_one`: on `Ioo (-R) R`
  (`R < |x_q|`), boundary heights and mark membership match `Word.one s x₀ m` identically.
* `stoppedSxWord_reword_eq_origin`: at any `NewRecord a s τ` with
  `s.sign * x₀ ≤ s.sign * (a.η τ).re < s.sign * x_q`, the first mark collides with `0` while the
  second mark remains strictly on `s.ray` at `x_q' := a.toDrive.V s 1 τ - a.W τ`.
* `stoppedSxWord_local_ac_localReference`: for any valid launch `B` on `N := N6_3Nest.semiNest 1`
  with `B.word = stoppedSxWord s 0 x_q' m` matching `Launch.mk (Word.one s 0 m) id 0` on `N`
  (guaranteed whenever the far mark `x_q'` lies outside `B.wall '' Ioo N.outer.l N.outer.r`!),
  `((B.experiment N k).map (Prod.map id castCap)) ≪ localReference k (Word.one s 0 m)`.
* `exists_landingStopN_near_contact_twoMark`: countable `landingStopN` density for `stoppedSxWord`
  along `NewRecord` contacts strictly before `x_q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Exact two-mark stopped-`S_x` word -/

/-- Exact two-mark word arising when `S_x` is stopped at finite time `q_x`:
mark `(x₀, m)` (the root/previous tip) and mark `(x_q, 2)` (the tip `Φ_q(S_x.η q_x)` on `s.ray`). -/
def stoppedSxWord (s : Side) (x₀ x_q m : ℝ) : Word :=
  s.select ⟨[(x₀, m), (x_q, 2)], []⟩ ⟨[], [(x₀, m), (x_q, 2)]⟩

theorem stoppedSxWord_ordered {s : Side} {x₀ x_q m : ℝ}
    (hx₀ : 0 ≤ s.sign * x₀) (hlt : s.sign * x₀ < s.sign * x_q) :
    (stoppedSxWord s x₀ x_q m).ordered := by
  cases s with
  | left =>
    simp only [stoppedSxWord, Side.select, Side.sign, neg_one_mul, ↓reduceIte] at hx₀ hlt ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · show x₀ ≤ 0; linarith
      · show x_q ≤ 0; linarith
    · intro i; exact i.elim0
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
      show x_q < x₀; linarith
    · intro i; exact i.elim0
  | right =>
    simp only [stoppedSxWord, Side.select, Side.sign, one_mul, reduceCtorEq, ↓reduceIte] at hx₀ hlt ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact i.elim0
    · intro i; fin_cases i
      · show 0 ≤ x₀; linarith
      · show 0 ≤ x_q; linarith
    · intro i; exact i.elim0
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
      show x₀ < x_q; linarith

theorem stoppedSxWord_cum_eq {s : Side} {x₀ x_q m r : ℝ} :
    (stoppedSxWord s x₀ x_q m).cum s r =
      (if |x₀| ≤ r then m else 0) + (if |x_q| ≤ r then (2 : ℝ) else 0) := by
  cases s <;> simp [stoppedSxWord, Word.cum, Word.atSide, Side.select, Fin.sum_univ_two]

theorem stoppedSxWord_cum_opp {s : Side} {x₀ x_q m r : ℝ} :
    (stoppedSxWord s x₀ x_q m).cum s.opp r = 0 := by
  cases s <;> simp [stoppedSxWord, Word.cum, Word.atSide, Side.select, Side.opp]

theorem stoppedSxWord_legal {s : Side} {x₀ x_q m : ℝ}
    (hm : -2 < m) (hx₀ : 0 ≤ s.sign * x₀) (hlt : s.sign * x₀ < s.sign * x_q) :
    (stoppedSxWord s x₀ x_q m).legal := by
  refine ⟨stoppedSxWord_ordered hx₀ hlt, fun s' r _ => ?_⟩
  by_cases hs : s' = s
  · subst hs
    rw [stoppedSxWord_cum_eq]
    split_ifs <;> linarith
  · have hs' : s' = s.opp := by cases s <;> cases s' <;> simp [Side.opp] at hs ⊢
    subst hs'
    rw [stoppedSxWord_cum_opp]
    norm_num

theorem stoppedSxWord_ready {s : Side} {x₀ x_q m : ℝ}
    (hm : -2 < m) (hx₀ : 0 ≤ s.sign * x₀) (hlt : s.sign * x₀ < s.sign * x_q) :
    (stoppedSxWord s x₀ x_q m).ready := by
  refine ⟨stoppedSxWord_ordered hx₀ hlt, ?_⟩
  rintro ⟨_, _, htr⟩
  cases s with
  | left =>
    rcases htr with ⟨i, hi, hsum⟩ | ⟨i, _⟩
    · have hcum := (stoppedSxWord_legal hm hx₀ hlt).2 .left _ (abs_nonneg _)
      fin_cases i <;> simp [stoppedSxWord, Side.select, Word.cum, Word.atSide, Fin.sum_univ_two] at hsum hcum <;> linarith
    · exact i.elim0
  | right =>
    rcases htr with ⟨i, _⟩ | ⟨i, hi, hsum⟩
    · exact i.elim0
    · have hcum := (stoppedSxWord_legal hm hx₀ hlt).2 .right _ (abs_nonneg _)
      fin_cases i <;> simp [stoppedSxWord, Side.select, Word.cum, Word.atSide, Fin.sum_univ_two] at hsum hcum <;> linarith

/-! ### 2. Agreement with `Word.one s x₀ m` on `(-R, R)` when `R < |x_q|` -/

theorem stoppedSxWord_cum_eq_word_one {s : Side} {x₀ x_q m r : ℝ} (hr : r < |x_q|) :
    ∀ s' : Side, (stoppedSxWord s x₀ x_q m).cum s' r = (Word.one s x₀ m).cum s' r := fun s' => by
  by_cases hs : s' = s
  · subst hs
    rw [stoppedSxWord_cum_eq, if_neg (not_le_of_gt hr), add_zero]
    cases s <;> simp [Word.one, Word.cum, Word.atSide, Side.select]
  · have hs' : s' = s.opp := by cases s <;> cases s' <;> simp [Side.opp] at hs ⊢
    subst hs'
    rw [stoppedSxWord_cum_opp]
    cases s <;> simp [Word.one, Word.cum, Word.atSide, Side.select, Side.opp]

theorem stoppedSxWord_marks_iff_word_one {s : Side} {x₀ x_q m y : ℝ} (hy : |y| < |x_q|) :
    y ∈ (stoppedSxWord s x₀ x_q m).marks ↔ y ∈ (Word.one s x₀ m).marks := by
  have hne : y ≠ x_q := fun h => by subst h; exact lt_irrefl _ hy
  cases s <;> simp [stoppedSxWord, Word.one, Word.marks, InteractingSLE.forceJumpSet,
    Side.select, Word.xL, Word.xR, hne]

theorem stoppedSxWord_heights_eq_word_one {k : ℝ} {s : Side} {x₀ x_q m y : ℝ} (hy : |y| < |x_q|) :
    (stoppedSxWord s x₀ x_q m).heights k y = (Word.one s x₀ m).heights k y := by
  have h1 := stoppedSxWord_cum_eq_word_one (s := s) (x₀ := x₀) (m := m) hy
  by_cases hy0 : y < 0
  · have hc := h1 .left
    rw [show |y| = -y from abs_of_neg hy0] at hc
    cases s <;> simp [Word.heights, InteractingSLE.forceBoundaryData, stoppedSxWord, Word.one,
      Side.select, Word.cum, Word.atSide, Word.xL, Word.xR, Word.ρL, Word.ρR, hy0, Fin.sum_univ_two] at hc ⊢
    all_goals linarith
  · by_cases hyz : y = 0
    · subst hyz
      cases s <;> simp [Word.heights, InteractingSLE.forceBoundaryData, stoppedSxWord, Word.one,
        Side.select, Word.xL, Word.xR, Word.ρL, Word.ρR]
    · have hpos : 0 < y := lt_of_le_of_ne (not_lt.1 hy0) (Ne.symm hyz)
      have hc := h1 .right
      rw [show |y| = y from abs_of_pos hpos] at hc
      cases s <;> simp [Word.heights, InteractingSLE.forceBoundaryData, stoppedSxWord, Word.one,
        Side.select, Word.cum, Word.atSide, Word.xL, Word.xR, Word.ρL, Word.ρR, hy0, hyz, Fin.sum_univ_two] at hc ⊢
      all_goals linarith

/-! ### 3. Rewording at a landing end strictly before `x_q` and local `(n4_1 k hk.1).1` equivalence -/

/-- At any `NewRecord a s τ` before lifetime on `stoppedSxWord s x₀ x_q m`, if the tip lies at or
beyond `x₀` and strictly before the far tip `x_q`, the first mark collides with `0` while the
second mark stays at `x_q' := a.toDrive.V s 1 τ - a.W τ` strictly on `s.ray`. -/
theorem stoppedSxWord_reword_eq_origin {k m x₀ x_q : ℝ} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k (stoppedSxWord s x₀ x_q m).xL (stoppedSxWord s x₀ x_q m).xR
      (stoppedSxWord s x₀ x_q m).ρL (stoppedSxWord s x₀ x_q m).ρR a.W
      (fun i => a.toDrive.left (stoppedSxWord s x₀ x_q m) i)
      (fun j => a.toDrive.right (stoppedSxWord s x₀ x_q m) j) B a.life)
    {τ : ℝ≥0} (hτ : (τ : ℝ≥0∞) < a.life) (hrec : NewRecord a s τ)
    (hge : s.sign * x₀ ≤ s.sign * (a.η τ).re)
    (hlt : s.sign * (a.η τ).re < s.sign * x_q) :
    let x_q' := a.toDrive.V s 1 τ - a.W τ
    a.reword (stoppedSxWord s x₀ x_q m) τ = stoppedSxWord s 0 x_q' m ∧
    0 < s.sign * x_q' := by
  intro x_q'
  cases s with
  | left =>
    have hre0 : (a.η τ).re ≤ (stoppedSxWord .left x₀ x_q m).xL ⟨0, by simp [stoppedSxWord, Side.select]⟩ := by
      change (a.η τ).re ≤ x₀; simp [Side.sign] at hge; linarith
    have hre1 : ¬ (a.η τ).re ≤ (stoppedSxWord .left x₀ x_q m).xL ⟨1, by simp [stoppedSxWord, Side.select]⟩ := by
      change ¬ (a.η τ).re ≤ x_q; simp [Side.sign] at hlt; linarith
    have hcoll0 := (N4_6TipClass.left_collision_iff hg hp hτ hrec ⟨0, by simp [stoppedSxWord, Side.select]⟩).2 hre0
    have hncoll1 : a.toDrive.V .left 1 τ - a.W τ < 0 := by
      have hle : a.toDrive.left (stoppedSxWord .left x₀ x_q m) ⟨1, by simp [stoppedSxWord, Side.select]⟩ τ ≤ a.W τ :=
        hp.vL_le_w hτ ⟨1, by simp [stoppedSxWord, Side.select]⟩
      have hne : a.toDrive.left (stoppedSxWord .left x₀ x_q m) ⟨1, by simp [stoppedSxWord, Side.select]⟩ τ ≠ a.W τ :=
        fun h => hre1 ((N4_6TipClass.left_collision_iff hg hp hτ hrec ⟨1, by simp [stoppedSxWord, Side.select]⟩).1 h)
      have hlt' := lt_of_le_of_ne hle hne
      change a.toDrive.V .left 1 τ < a.W τ at hlt'
      linarith
    refine ⟨?_, by simp [Side.sign]; linarith⟩
    unfold Stage.reword stoppedSxWord
    ext <;> simp [List.ofFn_succ, Side.select, hcoll0, Word.ρL, x_q', Drive.left]
  | right =>
    have hre0 : (stoppedSxWord .right x₀ x_q m).xR ⟨0, by simp [stoppedSxWord, Side.select]⟩ ≤ (a.η τ).re := by
      change x₀ ≤ (a.η τ).re; simp [Side.sign] at hge; linarith
    have hre1 : ¬ (stoppedSxWord .right x₀ x_q m).xR ⟨1, by simp [stoppedSxWord, Side.select]⟩ ≤ (a.η τ).re := by
      change ¬ x_q ≤ (a.η τ).re; simp [Side.sign] at hlt; linarith
    have hcoll0 := (N4_6TipClass.right_collision_iff hg hp hτ hrec ⟨0, by simp [stoppedSxWord, Side.select]⟩).2 hre0
    have hncoll1 : 0 < a.toDrive.V .right 1 τ - a.W τ := by
      have hgeW : a.W τ ≤ a.toDrive.right (stoppedSxWord .right x₀ x_q m) ⟨1, by simp [stoppedSxWord, Side.select]⟩ τ :=
        hp.w_le_vR hτ ⟨1, by simp [stoppedSxWord, Side.select]⟩
      have hne : a.toDrive.right (stoppedSxWord .right x₀ x_q m) ⟨1, by simp [stoppedSxWord, Side.select]⟩ τ ≠ a.W τ :=
        fun h => hre1 ((N4_6TipClass.right_collision_iff hg hp hτ hrec ⟨1, by simp [stoppedSxWord, Side.select]⟩).1 h)
      have hlt' := lt_of_le_of_ne hgeW hne.symm
      change a.W τ < a.toDrive.V .right 1 τ at hlt'
      linarith
    refine ⟨?_, by simp [Side.sign]; linarith⟩
    unfold Stage.reword stoppedSxWord
    ext <;> simp [List.ofFn_succ, Side.select, hcoll0, Word.ρR, x_q', Drive.right]

/-- Local `(n4_1 k hk.1).1` equivalence: whenever the far tip mark `x_q'` of `stoppedSxWord s 0 x_q' m`
stays strictly outside the image of `N.outer` under `B.wall`, a valid launch `B` with `B.word = stoppedSxWord s 0 x_q' m`,
`B.wall 0 = 0`, and matching `arg` limit automatically matches `A := Launch.mk (Word.one s 0 m) id 0`, so
`((B.experiment N k).map (Prod.map id castCap)) ≪ localReference k (Word.one s 0 m)`! -/
theorem stoppedSxWord_local_ac_localReference {k m x_q' : ℝ} {s : Side}
    (hk : flowing k) (hm : -2 < m) (hxq' : 0 < s.sign * x_q')
    {B : Launch} (hBw : B.word = stoppedSxWord s 0 x_q' m)
    (hB_val : B.valid (N6_3Nest.semiNest 1))
    (hwall0 : B.wall 0 = 0)
    (hfar : ∀ x ∈ Ioo (N6_3Nest.semiNest 1).outer.l (N6_3Nest.semiNest 1).outer.r, |B.wall x| < |x_q'|)
    (harg_zero : ∀ x ∈ Ioo (N6_3Nest.semiNest 1).outer.l (N6_3Nest.semiNest 1).outer.r,
      Tendsto B.arg (𝓝[points (N6_3Nest.semiNest 1).outer.inside] (x : ℂ)) (𝓝 0)) :
    let N := N6_3Nest.semiNest 1
    let w₀ := Word.one s 0 m
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    (B.experiment N k).map (Prod.map id castCap) ≪ localReference k w₀ := by
  intro N w₀ castCap
  have hwall_m : StrictMonoOn B.wall (Icc N.outer.l N.outer.r) := hB_val.2.2.2.2.2.2.2.2.1
  have h0I : (0 : ℝ) ∈ Icc N.outer.l N.outer.r := by
    simp [N, N6_3Nest.semiNest, N6_3Nest.semiCap]
  have hmatch : (Launch.mk w₀ id (fun _ => 0)).matchesOn N k B := by
    intro x hx
    have hxI : x ∈ Icc N.outer.l N.outer.r := ⟨hx.1.le, hx.2.le⟩
    have hsign : (0 < x ↔ 0 < B.wall x) ∧ (x < 0 ↔ B.wall x < 0) ∧ (x = 0 ↔ B.wall x = 0) :=
      ⟨⟨fun h => hwall0 ▸ hwall_m h0I hxI h, fun h => by
          by_contra hle; push_neg at hle; rcases hle.eq_or_lt with rfl | hlt
          · rw [hwall0] at h; exact lt_irrefl 0 h
          · exact lt_asymm h (hwall0 ▸ hwall_m hxI h0I hlt)⟩,
        ⟨fun h => hwall0 ▸ hwall_m hxI h0I h, fun h => by
          by_contra hge; push_neg at hge; rcases hge.eq_or_lt with rfl | hgt
          · rw [hwall0] at h; exact lt_irrefl 0 h
          · exact lt_asymm h (hwall0 ▸ hwall_m h0I hxI hgt)⟩,
        ⟨fun h => by rw [h, hwall0], fun h => hwall_m.injOn hxI h0I (h.trans hwall0.symm)⟩⟩
    have hAw : (Launch.mk w₀ id (fun _ => 0)).wall x = x := rfl
    rw [hAw, hBw]
    refine ⟨?_, ⟨0, tendsto_const_nhds, harg_zero x hx⟩, fun _ => ?_⟩
    · rw [stoppedSxWord_marks_iff_word_one (hfar x hx)]
      have hm0 : ∀ y : ℝ, y ∈ w₀.marks ↔ y = 0 := fun y => by
        cases s <;> simp [w₀, Word.one, Word.marks, InteractingSLE.forceJumpSet, Side.select, Word.xL, Word.xR]
      rw [hm0, hm0]; exact hsign.2.2
    · rw [stoppedSxWord_heights_eq_word_one (hfar x hx)]
      by_cases hx0 : x = 0
      · subst hx0; rw [hwall0]
      · rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · have hwl : B.wall x < 0 := hsign.2.1.1 hlt
          cases s <;> simp [w₀, Word.one, Word.heights, InteractingSLE.forceBoundaryData,
            Side.select, Word.xL, Word.xR, Word.ρL, Word.ρR, hlt.not_le, hwl.not_le, hlt.le, hwl.le, hlt, hwl]
        · have hwr : 0 < B.wall x := hsign.1.1 hgt
          cases s <;> simp [w₀, Word.one, Word.heights, InteractingSLE.forceBoundaryData,
            Side.select, Word.xL, Word.xR, Word.ρL, Word.ρR, hgt.not_le, hwr.not_le, hgt.le, hwr.le, hgt, hwr]
  -- Use `(n4_1 k hk.1).1` directly (same proof as `launch_experiment_ac_localReference`, noting
  -- `B.word` only needs `stoppedSxWord_ready` via `hB_val`!).
  have hN_val : N.valid := N6_3Nest.semiNest_valid one_pos
  have hw_ready : w₀.ready := word_one_ready s hm
  have hA_val : (Launch.mk w₀ id (fun _ => 0)).valid N := N5_2L.launch_valid_id hN_val hw_ready
  have hequiv := ((n4_1 k hk.1).1 N (Launch.mk w₀ id (fun _ => 0)) B hN_val hA_val hB_val hmatch).1
  have hw_leg : w₀.legal := ⟨hw_ready.1, fun s' r hr => by
    cases s <;> cases s' <;> simp [w₀, Word.one, Word.cum, hr] <;> linarith⟩
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable (Prod.map (id : Curve → Curve) castCap) := by
    have hm1 : Measurable castCap := by
      unfold castCap; generalize hcast_eq = h; cases h; exact measurable_id
    exact measurable_id.prodMap hm1
  have hA_eq_loc : ((Launch.mk w₀ id (fun _ => 0)).experiment N k).map (Prod.map id castCap) =
      localReference k w₀ := by
    have hchord_ae : ∀ᵐ x ∂paired k w₀, halfChord x.1 := by
      have h1 := N5_3.ae_ordinary_holder ⟨hk.1, hk.2.le⟩ hw_leg .right
      rw [← N4_5ZT.paired_fst hk.1 hw_leg.1] at h1
      exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun _ h => h.1.2
    have hN_le : N.middle.inside ≤ hWin := hN_val.2.1.2.2.1.1
    have hA_field : ∀ h : HField, castCap ((Launch.mk w₀ id (fun _ => 0)).localField N k h) =
        restrictField (hCap 2) h := fun h => by
      have h1 : (Launch.mk w₀ id (fun _ => 0)).localField N k h = restrictField N.middle.inside h := by
        unfold Launch.localField coordField
        have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
        rw [h0, N21_2.pullAdd_id_restrict hN_le]
      rw [h1]
      unfold castCap
      generalize hcast_eq = heq
      cases heq
      rfl
    have hA_seg : ∀ᵐ x ∂paired k w₀, (Launch.mk w₀ id (fun _ => 0)).segment N x.1 =
        x.1.through (outerCircle 1) := by
      filter_upwards [hchord_ae] with x hx
      unfold Launch.segment
      exact through_arc_eq_outerCircle one_pos hx
    have hA_exp_aem : AEMeasurable (fun x : Curve × HField =>
        ((Launch.mk w₀ id (fun _ => 0)).segment N x.1,
         (Launch.mk w₀ id (fun _ => 0)).localField N k x.2)) (paired k w₀) := by
      obtain ⟨G, hGm, hAG, -⟩ := ((n4_1 k hk.1).1 N (Launch.mk w₀ id (fun _ => 0)) B hN_val hA_val hB_val hmatch).2
      have hf_m : Measurable (fun x : Curve × HField => (Launch.mk w₀ id (fun _ => 0)).localField N k x.2) := by
        have h1 : (fun x : Curve × HField => (Launch.mk w₀ id (fun _ => 0)).localField N k x.2) =
            fun x => restrictField N.middle.inside x.2 := by
          funext x; unfold Launch.localField coordField
          have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
          rw [h0, N21_2.pullAdd_id_restrict hN_le]
        rw [h1]
        exact (N25_2.measurable_restrictField hN_le).comp measurable_snd
      exact ((hGm.comp hf_m).aemeasurable.congr hAG).prodMk hf_m.aemeasurable
    unfold Launch.experiment localReference
    rw [AEMeasurable.map_map_of_aemeasurable hcast_m.aemeasurable hA_exp_aem]
    refine Measure.map_congr ?_
    filter_upwards [hA_seg] with x hx
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hx, hA_field]
  rw [← hA_eq_loc]
  exact hequiv.2.map hcast_m

/-! ### 4. Countable `landingStopN` density for `stoppedSxWord` strictly before `x_q` -/

theorem exists_landingStopN_near_contact_twoMark {k m x₀ x_q : ℝ} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hs : SimpleStage a)
    (hp : IsIntegratedSLEPath k (stoppedSxWord s x₀ x_q m).xL (stoppedSxWord s x₀ x_q m).xR
      (stoppedSxWord s x₀ x_q m).ρL (stoppedSxWord s x₀ x_q m).ρR a.W
      (fun i => a.toDrive.left (stoppedSxWord s x₀ x_q m) i)
      (fun j => a.toDrive.right (stoppedSxWord s x₀ x_q m) j) B a.life)
    {u t : ℝ≥0}
    (hmiss : ∀ r : ℝ≥0, 0 < r → r ≤ t → (r : ℝ≥0∞) < a.life → (a.η r).im = 0 →
      s.sign * x₀ < s.sign * (a.η r).re ∧ s.sign * (a.η r).re < s.sign * x_q)
    (hx₀ : 0 ≤ s.sign * x₀)
    (hut : u < t) (ht : (t : ℝ≥0∞) < a.life) (hreal : (a.η t).im = 0) :
    ∃ (q : ℚ) (N : ℕ),
      let τ := N4_6LandingStop.landingStopN a (q : ℝ).toNNReal N
      τ ∈ Ioc u t ∧ a.landingEnd (stoppedSxWord s x₀ x_q m) s m τ ∧
      ∃ x_q' : ℝ, 0 < s.sign * x_q' ∧
        a.reword (stoppedSxWord s x₀ x_q m) τ = stoppedSxWord s 0 x_q' m := by
  have hbank : ∀ r ∈ Ioc u t, (a.η r).im = 0 →
      (a.η r).re ∈ s.ray ∧ (a.η r).re ∉ (stoppedSxWord s x₀ x_q m).marks ∧
      (stoppedSxWord s x₀ x_q m).cum s |(a.η r).re| = m := by
    intro r hr hrim
    have hr0 : 0 < r := zero_le.trans_lt hr.1
    have hrL : (r : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hr.2).trans_lt ht
    obtain ⟨hgt, hlt⟩ := hmiss r hr0 hr.2 hrL hrim
    have hray : (a.η r).re ∈ s.ray := hx₀.trans_lt hgt
    have hne0 : (a.η r).re ≠ x₀ := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    have hneq : (a.η r).re ≠ x_q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have habs0 : |x₀| ≤ |(a.η r).re| := by
      cases s <;> simp [Side.sign] at hx₀ hgt ⊢
      · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg hx₀, abs_of_pos (by linarith)]; linarith
    have hnabsq : ¬ |x_q| ≤ |(a.η r).re| := by
      push_neg
      cases s <;> simp [Side.sign] at hx₀ hgt hlt ⊢
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    refine ⟨hray, ?_, ?_⟩
    · cases s <;> simp [stoppedSxWord, Word.marks, InteractingSLE.forceJumpSet, Side.select, Word.xL, Word.xR, hne0, hneq]
    · rw [stoppedSxWord_cum_eq, if_pos habs0, if_neg hnabsq, add_zero]
  obtain ⟨τ, hτ_in, hτ_land⟩ :=
    N4_6LandingDensity.exists_landingEnd_after hg hW h0 hs hut ht hreal hbank
  obtain ⟨hτL, hrec, -, -, v, hvτ, havoid⟩ := hτ_land
  obtain ⟨q, hvq, hqτ⟩ := exists_rat_btwn (show (v : ℝ) < τ from hvτ)
  have hq0 : 0 ≤ (q : ℝ) := v.coe_nonneg.trans hvq.le
  have hvq' : v < (q : ℝ).toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hvq
  have hqτ' : (q : ℝ).toNNReal < τ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hqτ
  let N : ℕ := ⌈(τ : ℝ)⌉₊
  have hτN : τ ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_ceil (τ : ℝ)
  have hstop_eq : N4_6LandingStop.landingStopN a (q : ℝ).toNNReal N = τ :=
    N4_6LandingStop.landingStopN_eq hg hvq' hqτ' hτL hrec.1 havoid hτN
  obtain ⟨hgt, hlt⟩ := hmiss τ (zero_le.trans_lt hτ_in.1) hτ_in.2 hτL hrec.1
  obtain ⟨hrew, hxq'⟩ := stoppedSxWord_reword_eq_origin hg hp hτL hrec hgt.le hlt
  refine ⟨q, N, ?_⟩
  simp only [hstop_eq]
  exact ⟨hτ_in, hτ_land, _, hxq', hrew⟩

/-! ### 5. Exact `3 ≤ |x_q'|` reduction on `N6_3Nest.semiNest 1` -/

theorem semiNest_one_outer_bound {x : ℝ}
    (hx : x ∈ Ioo (N6_3Nest.semiNest 1).outer.l (N6_3Nest.semiNest 1).outer.r) :
    |x| < 3 := by
  have h1 : -3 < x ∧ x < 3 := by
    simpa [N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
  exact abs_lt.2 h1

/-- Whenever the far tip mark `x_q'` satisfies `3 ≤ |x_q'|` and `B.wall` is the identity on `(-3, 3)`,
`stoppedSxWord_local_ac_localReference` holds automatically on `N6_3Nest.semiNest 1`. -/
theorem stoppedSxWord_local_ac_of_three_le {k m x_q' : ℝ} {s : Side}
    (hk : flowing k) (hm : -2 < m) (hxq' : 0 < s.sign * x_q') (hfar3 : 3 ≤ |x_q'|)
    {B : Launch} (hBw : B.word = stoppedSxWord s 0 x_q' m)
    (hB_val : B.valid (N6_3Nest.semiNest 1))
    (hwall_eq : ∀ x ∈ Ioo (N6_3Nest.semiNest 1).outer.l (N6_3Nest.semiNest 1).outer.r, B.wall x = x)
    (harg_zero : ∀ x ∈ Ioo (N6_3Nest.semiNest 1).outer.l (N6_3Nest.semiNest 1).outer.r,
      Tendsto B.arg (𝓝[points (N6_3Nest.semiNest 1).outer.inside] (x : ℂ)) (𝓝 0)) :
    let N := N6_3Nest.semiNest 1
    let w₀ := Word.one s 0 m
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    (B.experiment N k).map (Prod.map id castCap) ≪ localReference k w₀ :=
  stoppedSxWord_local_ac_localReference hk hm hxq' hBw hB_val
    (hwall_eq 0 (by simp [N6_3Nest.semiNest, N6_3Nest.semiCap]))
    (fun x hx => by rw [hwall_eq x hx]; exact (semiNest_one_outer_bound hx).trans_le hfar3)
    harg_zero

/-! ### 6. Two-mark receiving-null theorem for `stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)` -/

open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving IGBlueprint.Lib.N4_6ReceivingCode
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6BoundaryFamily
open IGBlueprint.Lib.N2_3KK
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12

/-- Two-mark sibling of `N27_4StoppedAc.ae_boundary_receiving_null`: for any fixed
`x_q : ℝ` with `1 < e.opp.sign * x_q`, letting `w_q := stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)`
and `w_p := Word.one e.opp 0 (d / lam k - 2)`, almost surely under `coupled k w_q`, EVERY genuine
landing end `τ` whose valid launch `L` on `N6_3Nest.semiNest 1` has `L.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2)`
with `3 ≤ |x_q'|`, identity wall on `(-3, 3)`, and zero boundary arg limit avoids any Borel
`localReference k w_p`-null set `S_null`! -/
theorem ae_boundary_receiving_null_twoMark {k d x_q : ℝ} {e : Side}
    (hk : flowing k) (hd : 0 < d) (hxq : 1 < e.opp.sign * x_q)
    (F : DrivingHist (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).left.length
          (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).right.length → ℂ → ℂ)
    (arg : DrivingHist (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).left.length
            (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).right.length → ℂ → ℝ)
    (hF : Measurable fun p : DrivingHist _ _ × ℂ => F p.1 p.2)
    (harg : Measurable fun p : DrivingHist _ _ × ℂ => arg p.1 p.2)
    {S_null : Set (Curve × Fld (hCap 2))} (hS_m : MeasurableSet S_null)
    (hS_0 : localReference k (Word.one e.opp 0 (d / lam k - 2)) S_null = 0) :
    let w_q := stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    ∀ᵐ p ∂coupled k w_q, ∀ τ : ℝ≥0, p.1.landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K : DrivingHist w_q.left.length w_q.right.length,
        histPrefix K = p.1.segment τ ∧ histChart K = N37_3.lchart p.1.toDrive.realDriver τ ∧
        ∀ (L : Launch) (x_q' : ℝ),
          L.word = p.1.reword w_q τ →
          L.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) →
          0 < e.opp.sign * x_q' →
          L.valid N →
          L.wall 0 = 0 →
          (∀ x ∈ Ioo N.outer.l N.outer.r, |L.wall x| < |x_q'|) →
          (∀ x ∈ Ioo N.outer.l N.outer.r,
            Tendsto L.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) →
          EqOn (F K) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (L.segment N (p.1.liftedFuture τ), castCap (L.localField N k (p.1.active k p.2 τ))) ∉ S_null := by
  intro w_q N castCap
  have hm : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  have hwq_ord : w_q.ordered :=
    stoppedSxWord_ordered (by rw [N6_6.sign_mul_self]; exact zero_le_one)
      (by rw [N6_6.sign_mul_self]; exact hxq)
  have hN_val : N.valid := N6_3Nest.semiNest_valid one_pos
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable castCap := by
    unfold castCap; generalize hcast_eq = h; cases h; exact measurable_id
  obtain ⟨S_c, E_c, hSm, hEm, hEc⟩ := exists_receiving_code hN_val k hF harg
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w_q.ρL) (ρR := w_q.ρR) hk.1 hwq_ord
  let π : Measure (XCode w_q.left.length w_q.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w_q.left.length w_q.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w_q.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w_q.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w_q W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : ℚ × ℕ) (ω : Ω) := landingStopN (Q ω) (i.1 : ℝ).toNNReal i.2
  have hs (i : ℚ × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_landingStopN hk.1 hwq_ord hC hX _ _
  choose K hKm R hR using fun i => restart_identified_with_history hk.1 hwq_ord hC hX (T i) (hs i)
  let D : Set (DrivingHist w_q.left.length w_q.right.length × (Curve × HField)) :=
    {p | p.2.1.start = pt 0 ∧ p.2.1.trace ⊆ closure half ∧
      (S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2))) ∉ S_null}
  have hD_m : MeasurableSet D := by
    have hgeom : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
      (N4_3Start.measurableSet_start (pt 0)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hobs_m : Measurable (fun p : DrivingHist _ _ × (Curve × HField) =>
        (S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2)))) :=
      (hSm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hcast_m.comp (hEm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    simpa only [D, preimage_setOf_eq, ← setOf_and, and_assoc] using
      ((measurable_fst.comp measurable_snd) hgeom).inter (hobs_m hS_m).compl
  have hTests := ae_receiving_tests (m := fun i : ℚ × ℕ => (hs i).measurableSpace) R K hKm
    (fun _ => D) (fun _ => hD_m)
  have hA (ω : Ω) : Q ω = (canonPair w_q (ω.1.down, ω.2)).1 := by unfold Q canonPair stageOfC stageN; congr 1
  have hGen := ae_stageOfC_gen hk.1 hwq_ord hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hlift : ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (Q ω).landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K₀ : DrivingHist w_q.left.length w_q.right.length,
        histPrefix K₀ = (Q ω).segment τ ∧ histChart K₀ = N37_3.lchart (Q ω).toDrive.realDriver τ ∧
        ∀ (L : Launch) (x_q' : ℝ),
          L.word = (Q ω).reword w_q τ →
          L.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) →
          0 < e.opp.sign * x_q' →
          L.valid N →
          L.wall 0 = 0 →
          (∀ x ∈ Ioo N.outer.l N.outer.r, |L.wall x| < |x_q'|) →
          (∀ x ∈ Ioo N.outer.l N.outer.r,
            Tendsto L.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) →
          EqOn (F K₀) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K₀) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K₀ u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (L.segment N ((Q ω).liftedFuture τ), castCap (L.localField N k ((Q ω).active k (h ω) τ))) ∉ S_null := by
    filter_upwards [ae_all_iff.2 hR, hTests, hGen, hGood, hC.1.2.2.2.2] with ω hRω hTω hg hgood hp τ hτ
    have hgen := generated_of_mem hg
    obtain ⟨hτ0, hτalive, j, hj⟩ := exists_landing_stop_index hgen hτ
    have hTe : T j ω = τ := hj
    obtain ⟨hK, -, -, -, -, -, hRF, hRu, hRY⟩ := hRω j (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    rw [hTe] at hRu hRY
    have hprefix := histPrefix_eq (T := T j) hgen hp hgood (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    have hchart := histChart_eq_stage (T := T j) hp hgood (hTe.symm ▸ hτalive)
    rw [← hK, hTe] at hprefix hchart
    refine ⟨K j ω, hprefix, hchart, fun L x_q' hword hLw hxq' hLval hwall0 hwall_lt harg0 hF' harg' hlim => ?_⟩
    obtain ⟨hSeg, hField⟩ := hEc (K j ω) L hLval hF' harg' hlim
    have hfull : ∀ᵐ z ∂paired k ((R j).u ω), (K j ω, z) ∈ D := by
      have hu_eq : (R j).u ω = L.word := hRu.trans hword.symm
      rw [hu_eq]
      have hac := stoppedSxWord_local_ac_localReference hk hm hxq' hLw hLval hwall0 hwall_lt harg0
      have h0_exp : ((L.experiment N k).map (Prod.map id castCap)) S_null = 0 := hac hS_0
      have hobs_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, L.localField N k z.2))
          (paired k L.word) := N4_1.experiment_aemeasurable hN_val hLval hk.1
      have hcomp_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2)))
          (paired k L.word) := (measurable_id.prodMap hcast_m).aemeasurable.comp_aemeasurable hobs_aem
      have h0_pair : (paired k L.word).map (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2))) S_null = 0 := by
        unfold Launch.experiment at h0_exp
        rwa [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hcast_m).aemeasurable hobs_aem] at h0_exp
      have hnotS : ∀ᵐ z ∂paired k L.word, (L.segment N z.1, castCap (L.localField N k z.2)) ∉ S_null := by
        rw [ae_iff]
        have h1 : {z : Curve × HField | ¬ (L.segment N z.1, castCap (L.localField N k z.2)) ∉ S_null} =
            (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2))) ⁻¹' S_null := by
          ext z; simp
        rw [h1, ← Measure.map_apply_of_aemeasurable hcomp_aem hS_m]
        exact h0_pair
      filter_upwards [ae_paired_geom hk.1 hLval.1.1, hnotS] with z hz hzn
      refine ⟨hz.1, hz.2, ?_⟩
      rwa [hSeg z.1 hz.1 hz.2, hField z.2]
    have hu_ord : ((R j).u ω).ordered := by rw [hRu, ← hword]; exact hLval.1.1
    obtain ⟨hc0, hct, hnotS⟩ := hTω j hRF hu_ord hfull
    rw [hSeg ((R j).Y ω).1 hc0 hct, hField ((R j).Y ω).2, hRY] at hnotS
    exact hnotS
  refine ae_coupled_of_canon hk.1 hwq_ord hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

end IGBlueprint.Lib.N27_4
