import IGBlueprint.Lib.RMkMeas
import QuantumZipper.Proofs.Probability.StrongMarkov

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Interval

/-! # The gap path restarted at a time

Deterministic part of the Markov property of the one-force radial law.

* `pathSol_add`: the pathwise solution read after a time `T` is the pathwise solution started from
  its value at `T` and driven by the increments after `T`.
* `abs_pathSol_sub_le`: with an antitone drift, two solutions driven by the same path stay as close
  as their starts.
* `gLim_shift`: on the good event, the limit gap path started at its value at a time `T` and driven
  by the increments after `T` is the original limit gap path after `T`. The regularized paths are
  compared through the two lemmas above, and their limits agree.
* `rest_build`, `atCut_build`: the radial path of a gap path read after `T` is the radial path of
  the gap path after `T`, started from the driver and force point at `T`. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest IGBlueprint.Lib.GapEst
  IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou IGBlueprint.Lib.GapProps

variable {b w : ℝ → ℝ}

/-- **Restart of the pathwise solution.** -/
theorem pathSol_add (hb : Admissible b) (hw : Continuous w) (x : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ} (hs : 0 ≤ s) :
    pathSol b x w (T + s) = pathSol b (pathSol b x w T) (fun u => w (T + u) - w T) s := by
  have hw' : Continuous fun u => w (T + u) - w T :=
    (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨K, hK⟩ := hb.1
  have hbc : Continuous b := hK.continuous
  have hX : ContinuousOn (fun u => pathSol b x w (T + u)) (Icc 0 s) := by
    have h := continuousOn_pathSol (x := x) hb hw (T := T + s) (by linarith)
    refine h.comp (continuous_const.add continuous_id).continuousOn fun u hu => ?_
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine eq_pathSol hb hw' hs hX (fun u hu => ?_) s ⟨hs, le_rfl⟩
  have hTu : 0 ≤ T + u := by linarith [hu.1]
  rw [pathSol_eq hb hw hTu, pathSol_eq hb hw hT]
  have hint : ∀ c d : ℝ, 0 ≤ c → c ≤ T + s → 0 ≤ d → d ≤ T + s →
      IntervalIntegrable (fun r => b (pathSol b x w r)) volume c d := by
    intro c d hc hc' hd hd'
    have hcont := hbc.comp_continuousOn (continuousOn_pathSol (x := x) hb hw (T := T + s)
      (by linarith))
    refine (hcont.mono ?_).intervalIntegrable
    intro r hr
    rcases le_total c d with h | h
    · rw [uIcc_of_le h] at hr; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [uIcc_of_ge h] at hr; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := T)
    (hint 0 T le_rfl (by linarith) hT (by linarith))
    (hint T (T + u) hT (by linarith) hTu (by linarith [hu.2]))]
  have hsh : ∫ r in T..T + u, b (pathSol b x w r) = ∫ r in (0 : ℝ)..u, b (pathSol b x w (T + r)) := by
    rw [intervalIntegral.integral_comp_add_left (fun r => b (pathSol b x w r)) T, add_zero]
  rw [hsh]
  ring

/-- **Starts contract under an antitone drift.** -/
theorem abs_pathSol_sub_le (hb : Admissible b) (hanti : Antitone b) (hw : Continuous w)
    (y y' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |pathSol b y w t - pathSol b y' w t| ≤ |y - y'| := by
  set D : ℝ → ℝ := fun s => uncSol b y w s - uncSol b y' w s with hDdef
  have hPD : ∀ s, pathSol b y w s - pathSol b y' w s = D s := fun s => by
    simp only [pathSol, hDdef]; ring
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt D
      (b (pathSol b y w s) - b (pathSol b y' w s)) (Icc 0 t) s := fun s hs =>
    (uncSol_hasDerivWithinAt (x := y) hb hw ht s hs).sub
      (uncSol_hasDerivWithinAt (x := y') hb hw ht s hs)
  have hDc : ContinuousOn D (Icc 0 t) := fun s hs => (hd s hs).continuousWithinAt
  have hanti2 : AntitoneOn (fun s => D s ^ 2) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (hDc.pow 2)
    · intro s hs
      rw [interior_Icc] at hs ⊢
      exact ((hd s (Ioo_subset_Icc_self hs)).pow 2).mono Ioo_subset_Icc_self
    · intro s _
      have e := hPD s
      simp only [Nat.cast_ofNat]
      rcases le_total 0 (D s) with h | h
      · have hXY : pathSol b y' w s ≤ pathSol b y w s := by linarith
        have := hanti hXY
        have : 0 ≤ D s ^ (2 - 1) := by simpa using h
        nlinarith
      · have hXY : pathSol b y w s ≤ pathSol b y' w s := by linarith
        have := hanti hXY
        have h1 : D s ^ (2 - 1) = D s := by norm_num
        rw [h1]
        nlinarith
  have h := hanti2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only at h
  have hD0 : D 0 = y - y' := by simp only [hDdef, uncSol_zero hb hw]
  rw [hD0] at h
  rw [hPD]
  exact sq_le_sq.1 (by simpa using h) |>.trans (le_of_eq (abs_abs _).symm) |>.trans
    (le_of_eq (abs_abs _))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {a m e : ℝ}

open QuantumZipper.StrongMarkov (smShift)

theorem continuous_smShift (hBc : ∀ ω, Continuous (B · ω)) (T : Ω → ℝ≥0) (ω : Ω) :
    Continuous (smShift B T · ω) :=
  ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const

/-- The regularized path restarted at `T`. -/
theorem gProc_shift (hBc : ∀ ω, Continuous (B · ω)) {ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (x : ℝ) (T : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    gProc a m ε e x B (T ω + s) ω =
      pathSol (gDrift a m ε) (gProc a m ε e x B (T ω) ω)
        (fun u => e * realPath (smShift B T) ω u) s := by
  have hb := admissible_gDrift (m := m) ha hε hεπ
  have hw : Continuous fun u => e * realPath B ω u := (continuous_realPath hBc ω).const_mul e
  unfold gProc
  rw [NNReal.coe_add, pathSol_add hb hw x (T ω).coe_nonneg s.coe_nonneg]
  have hw1 : Continuous fun u => e * realPath B ω ((T ω : ℝ) + u) - e * realPath B ω (T ω) :=
    (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  have hw2 : Continuous fun u => e * realPath (smShift B T) ω u :=
    (continuous_realPath (continuous_smShift hBc T) ω).const_mul e
  refine IGBlueprint.Lib.OneStrong.pathSol_congr hb hw1 hw2 s.coe_nonneg (fun u hu => ?_) s ⟨s.coe_nonneg, le_rfl⟩
  simp only [realPath, smShift]
  have h1 : ((T ω : ℝ) + u).toNNReal = T ω + u.toNNReal := by
    rw [Real.toNNReal_add (T ω).coe_nonneg hu.1, Real.toNNReal_coe]
  rw [h1, Real.toNNReal_coe]
  ring

/-- **The limit gap path restarted at `T`.** -/
theorem gLim_shift (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {x : ℝ} {ω : Ω}
    (hω : Good a m e x B ω) (T : Ω → ℝ≥0) (s : ℝ≥0) :
    gLim a m e (gLim a m e x B (T ω) ω) (smShift B T) s ω = gLim a m e x B (T ω + s) ω := by
  have hpi := pi_gt_two
  set x' := gLim a m e x B (T ω) ω with hx'
  have hε : ∀ n, 0 < eps a m e n := eps_pos ha
  have hεπ : ∀ n, eps a m e n < π := fun n => by linarith [eps_le_pi (m := m) (e := e) ha n]
  have hT := tendsto_U hBc ha hω (T ω)
  have hTs := tendsto_U hBc ha hω (T ω + s)
  have hclose : ∀ n, |U a m e x' (smShift B T) n s ω - U a m e x B n (T ω + s) ω| ≤
      |x' - U a m e x B n (T ω) ω| := by
    intro n
    have hb := admissible_gDrift (m := m) ha.le (hε n) (hεπ n)
    have hw : Continuous fun u => e * realPath (smShift B T) ω u :=
      (continuous_realPath (continuous_smShift hBc T) ω).const_mul e
    unfold U
    rw [gProc_shift hBc ha.le (hε n) (hεπ n) x T s ω]
    unfold gProc
    exact abs_pathSol_sub_le hb (antitone_gDrift ha.le (hε n) (hεπ n).le) hw _ _ s.coe_nonneg
  have hdiff : Tendsto (fun n => U a m e x' (smShift B T) n s ω - U a m e x B n (T ω + s) ω)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |x' - U a m e x B n (T ω) ω|) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := x')).sub hT
      rw [sub_self] at this
      simpa using this.abs
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hclose n) h0
  have hlim : Tendsto (fun n => U a m e x' (smShift B T) n s ω) atTop
      (𝓝 (gLim a m e x B (T ω + s) ω)) := by
    have := hdiff.add hTs
    rw [zero_add] at this
    refine this.congr fun n => ?_
    ring
  rw [gLim, hlim.limsup_eq]

/-! ### The radial path after a time -/

theorem rest_build (w x : ℝ) {G : Angle} (hG : Continuous G) (hnc : ∀ t, noCollisionTime G t)
    (T : ℝ≥0) :
    (build w x G).rest T =
      build (w + x + cotInt G T - G T) (G T) (fun s => G (T + s)) := by
  have hii : ∀ c d : ℝ, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume c d := by
    intro c d
    have h1 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 c := by
      intro c
      rcases le_total 0 c with hc | hc
      · simpa [Real.coe_toNNReal _ hc] using
          GapContraction.intervalIntegrable_cot hG (hnc c.toNNReal)
      · have : EqOn (fun u : ℝ => Real.cot (G u.toNNReal / 2)) (fun _ => Real.cot (G 0 / 2))
            (Ι 0 c) := by
          intro u hu
          rw [uIoc_of_ge hc] at hu
          simp [Real.toNNReal_of_nonpos hu.2]
        exact (intervalIntegrable_const).congr this.symm
    exact (h1 c).symm.trans (h1 d)
  have hadd : ∀ s : ℝ≥0, cotInt G (T + s) = cotInt G T + cotInt (fun s => G (T + s)) s := by
    intro s
    unfold cotInt
    rw [NNReal.coe_add, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 T) (hii T (T + s))]
    congr 1
    have e : ∫ u in (0 : ℝ)..s, Real.cot ((fun s => G (T + s)) u.toNNReal / 2) =
        ∫ u in (0 : ℝ)..s, Real.cot (G ((T : ℝ) + u).toNNReal / 2) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le s.coe_nonneg] at hu
      simp only
      rw [Real.toNNReal_add T.coe_nonneg hu.1, Real.toNNReal_coe]
    rw [e, intervalIntegral.integral_comp_add_left (fun u : ℝ => Real.cot (G u.toNNReal / 2)) (T : ℝ),
      add_zero]
  simp only [Radial.rest, build]
  congr 1
  · funext s; rw [hadd]; ring
  · funext i s
    by_cases hi : i = 0
    · simp only [hi, if_true]; rw [hadd]; ring
    · simp only [hi, if_false]

theorem atCut_one (r : Radial) (w v ρ : ℝ) (T : ℝ≥0) :
    r.atCut (CircleWord.one w v ρ) T = CircleWord.one (r.W T) (r.V 0 T) ρ := by
  simp only [Radial.atCut, CircleWord.one]
  rfl

end IGBlueprint.Lib.RMk
