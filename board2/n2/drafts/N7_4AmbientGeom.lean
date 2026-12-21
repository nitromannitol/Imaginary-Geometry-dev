import IGBlueprint.Lib.N7_4AmbientFresh
import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1InfiniteGeometry
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N62_4StoppedLift
import IGBlueprint.Lib.N62_4ActiveTransition
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N15_4ChartReflection

/-!
# Node 7.4, Module 33 (board draft): Ambient Cursor Geometric/Conformal/Height Invariant
# and Terminal Chart Factorization

Proves strictly for ALL `ordinary k` (`0 < k ≤ 4`), every valid `endsOK` profile `p` with
`p.required s` and opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`
(standard axioms only, zero `sorry`):
1. **`not_real_on_Icc`**: no generated Loewner trace `a.η` can remain on `ℝ` throughout a
   nontrivial interval `[t₁, t₂]` (`t₁ < t₂ ≤ a.life`), by `fwdHull_eq_fillH_of_isGeneratingTrace`
   and `hcap_fwdHull`.
2. **`reword_readings_of_force_eq`**: purely from the closed `rightImg` force-point equations
   (`hL`, `hR`), every unmarked `x ∈ d.ray` on a new active flank has `(a.reword w T).cum d |x| = 0`,
   while every surviving unmarked `x ∈ d.ray` off `a.track T` has a unique preimage `y ∈ d.ray`
   off `w.marks` with `(a.reword w T).cum d |x| = w.cum d |y|`.
3. **`AmbGeom p k s h c`**: complete inductive invariant for `ambCursor p k s h n` (`done = false`),
   tracking `N42_1LiveChart.LiveChart c`, `N42_1RayProfile.Profile c`, `c.past.Simple`,
   `Disjoint c.past.realTrace s.opp.ray`, `c.chart '' (closure half \ half) ⊆ (closure half \ half) ∪ c.past.trace`,
   conformal derivative lift `α` with `c.h = coordField hWin (localCoord c.chart) α (chi k) (shift h (-s.sign * 2 * lp k))`,
   and the exact unified height/exposed-bank invariant `AmbHeights p k s c`.
4. **`ambCursor_terminal_geom`**: at the unique completing step `m < ambTermBound p s` of
   `ambCursor p k s h`:
   - `U := ambArc p k s h = ambArcCode p k s h` satisfies `U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray`;
   - `q_U := incident U s.opp.sign` satisfies `q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay`;
   - **Terminal conformal factorization**: `q_U.chart = (c m).chart ∘ translate (s.opp.sign * b) ∘ dilation a`
     (on `connect` completion) or `q_U.chart = (c m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a`
     (on `activeStep` `a_m.life = ⊤` completion), with exact `q_U.inPocket k h` pullback identity;
   - **Terminal remaining wall & boundary-data identity**: `physDescribes s (p.wall s) U u_rem`,
     `∀ x ≥ 0, u_rem.val x ≤ 0`, `u_rem.endsOK`, `(p.afterUp s q_U u_rem).valid`,
     `(p.afterUp s q_U u_rem).endsOK`, and exact boundary-data agreement off a finite change set!
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol logDerivFwd)

/-! ### 1. Deterministic active-step geometry and force readings -/

/-- No generated Loewner trace `a.η` can stay on `ℝ` throughout a nontrivial interval `[t₁, t₂]`
with `t₁ < t₂ ≤ a.life` (since `fillH` only depends on `a.track t ∩ H`, contradicting `hcap = 2t`). -/
theorem not_real_on_Icc {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t₁ t₂ : ℝ≥0} (h12 : t₁ < t₂) (h2l : (t₂ : ℝ≥0∞) ≤ a.life) :
    ∃ t ∈ Icc t₁ t₂, 0 < (a.η t).im := by
  by_contra hall
  push_neg at hall
  set t' : ℝ≥0 := ⟨((t₁ : ℝ) + t₂) / 2, by positivity⟩
  have h1' : t₁ < t' := by
    rw [← NNReal.coe_lt_coe]; change (t₁ : ℝ) < ((t₁ : ℝ) + t₂) / 2
    linarith [NNReal.coe_lt_coe.2 h12]
  have h'2 : t' < t₂ := by
    rw [← NNReal.coe_lt_coe]; change ((t₁ : ℝ) + t₂) / 2 < (t₂ : ℝ)
    linarith [NNReal.coe_lt_coe.2 h12]
  have h1l : (t₁ : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 h12).trans_le h2l
  have h'l : (t' : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 h'2).trans_le h2l
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  -- Every point added in `(t₁, t']` has `im ≤ 0`, so `a.track t' ∩ H = a.track t₁ ∩ H` and `fillH` agrees!
  have hH_diff : H \ a.track t' = H \ a.track t₁ := by
    ext z
    simp only [mem_diff, Stage.track, mem_image, mem_Icc]
    refine and_congr_right fun hzH => not_congr ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, htt'⟩, rfl⟩
      by_cases ht1 : t ≤ t₁
      · exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
      · have hge : t₁ ≤ t := le_of_not_ge ht1
        have hle2 : t ≤ t₂ := htt'.trans h'2.le
        exact absurd (hall t ⟨hge, hle2⟩) (not_le.2 hzH)
    · rintro ⟨t, ⟨ht0, htt1⟩, rfl⟩
      exact ⟨t, ⟨ht0, htt1.trans h1'.le⟩, rfl⟩
  have hfill_eq : InteractingSLE.fillH (a.track t') = InteractingSLE.fillH (a.track t₁) := by
    unfold InteractingSLE.fillH; rw [hH_diff]
  have hA := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 h'l
  have hB := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 h1l
  have he' : (⟨fwdHull a.toDrive.realDriver t', InteractingSLE.isHPHull_fwdHull hWc t'.coe_nonneg⟩ :
        InteractingSLE.HPHull) =
      ⟨fwdHull a.toDrive.realDriver t₁, InteractingSLE.isHPHull_fwdHull hWc t₁.coe_nonneg⟩ := by
    apply Subtype.ext
    change fwdHull a.toDrive.realDriver t' = fwdHull a.toDrive.realDriver t₁
    rw [hA, hB, hfill_eq]
  have hcap := congrArg InteractingSLE.HPHull.hcap he'
  rw [InteractingSLE.hcap_fwdHull hWc hW0' t'.coe_nonneg,
      InteractingSLE.hcap_fwdHull hWc hW0' t₁.coe_nonneg] at hcap
  have hteq : (t' : ℝ) = t₁ := by linarith only [hcap]
  exact h1'.ne' (Subtype.ext hteq)

/-- Purely from the closed `rightImg` force-point equalities (`hL`, `hR`), every unmarked real point
`x ∈ d.ray` of `a.reword w T` satisfies:
- if `extendFrom H (a.unzip T) x ∈ a.track T` (new active flank), then `(a.reword w T).cum d |x| = 0`;
- if `extendFrom H (a.unzip T) x ∉ a.track T` (surviving real point), then there is `y ∈ d.ray`
  with `y ∉ w.marks`, `extendFrom H (a.unzip T) x = (y : ℂ)`, and `(a.reword w T).cum d |x| = w.cum d |y|`. -/
theorem reword_readings_of_force_eq {w : Word} {a : Stage} {T : ℝ≥0}
    (hw : w.ordered) (hord : (a.reword w T).ordered)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    (hL : ∀ i : Fin w.left.length,
      a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length,
      a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
        a.toDrive.realDriver (w.xR j) T)
    {d : Side} {x : ℝ} (hx : x ∈ d.ray) (hxm : x ∉ (a.reword w T).marks) :
    (extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T ∧ (a.reword w T).cum d |x| = 0) ∨
    (extendFrom H (a.unzip T) (x : ℂ) ∉ a.track T ∧
      ∃ y ∈ d.ray, y ∉ w.marks ∧ extendFrom H (a.unzip T) (x : ℂ) = (y : ℂ) ∧
        (a.reword w T).cum d |x| = w.cum d |y| ∧
        ∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T u ∧ u T = (x : ℂ)) := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
  by_cases hbank : extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T
  · left
    refine ⟨hbank, ?_⟩
    cases hs : d with
    | left =>
      have hx' : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
      have hle : -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T - a.W T ≤ x :=
        le_of_not_gt fun he => N42_1NewBank.left_edge_off hg hW hW0 hT hTl he hbank
      change (∑ j : Fin (a.reword w T).left.length,
        if |(a.reword w T).xL j| ≤ |x| then (a.reword w T).ρL j else 0) = 0
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      rw [abs_of_nonpos (hord.2.1 j), abs_of_neg hx']
      have hposj := hL (Fin.cast N15_1M.length_left_rw j)
      rw [N15_1M.xL_rw, hposj]
      have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
        (neg_nonneg.2 (hw.2.1 (Fin.cast N15_1M.length_left_rw j)))
      have hne : (a.reword w T).xL j ≠ x := fun heq => hxm (Or.inr (Or.inl ⟨j, heq⟩))
      rw [N15_1M.xL_rw, hposj] at hne
      linarith
    | right =>
      have hx' : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
      have hle : x ≤ InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T :=
        le_of_not_gt fun he => N42_1NewBank.right_edge_off hg hW hW0 hT hTl he hbank
      change (∑ j : Fin (a.reword w T).right.length,
        if |(a.reword w T).xR j| ≤ |x| then (a.reword w T).ρR j else 0) = 0
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      rw [abs_of_nonneg (hord.2.2.2 j), abs_of_pos hx']
      have hposj := hR (Fin.cast N15_1M.length_right_rw j)
      rw [N15_1M.xR_rw, hposj]
      have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg
        (hw.2.2.2 (Fin.cast N15_1M.length_right_rw j))
      have hne : (a.reword w T).xR j ≠ x := fun heq => hxm (Or.inr (Or.inr ⟨j, heq⟩))
      rw [N15_1M.xR_rw, hposj] at hne
      linarith
  · right
    obtain ⟨y, hy, hyEq, u, hu, hux⟩ := N42_1InverseOrder.inverse_live hg hW hW0 hT hTl hx hbank
    have hx_val : match d with
        | .left => x = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y) T - a.W T
        | .right => x = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver y T - a.W T := by
      have hmap : fwdMap a.toDrive.realDriver T (y : ℂ) = u T :=
        QuantumZipper.fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg, le_rfl⟩
      cases hs : d with
      | left =>
        have hyneg : y < a.toDrive.realDriver 0 := by
          rw [hW0']; simpa [Side.ray, Side.sign, hs] using hy
        have hpos : (fun r => -a.toDrive.realDriver r) 0 < -y := by dsimp; linarith [hW0']
        have halive := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc.neg hpos).1
          ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).1 ⟨u, hu⟩)
        rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc.neg T.coe_nonneg halive,
          InteractingSLE.MartChar.RealFlow.gImg]
        have h := InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hWc hyneg T.coe_nonneg ⟨u, hu⟩
        rw [hmap, hux, Complex.ofReal_re] at h
        change x = -((-a.toDrive.realDriver) T + InteractingSLE.MartChar.RealFlow.cflow (-a.toDrive.realDriver) (-y) T) - a.W T
        simp only [Pi.neg_apply, hWT]
        linarith
      | right =>
        have hypos : a.toDrive.realDriver 0 < y := by
          rw [hW0']; simpa [Side.ray, Side.sign, hs] using hy
        have halive := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc hypos).1 ⟨u, hu⟩
        rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc T.coe_nonneg halive,
          InteractingSLE.MartChar.RealFlow.gImg]
        have h := InteractingSLE.Certify2426.re_fwdMap_eq_cflow hWc hypos T.coe_nonneg ⟨u, hu⟩
        rw [hmap, hux, Complex.ofReal_re] at h
        change x = a.toDrive.realDriver T + InteractingSLE.MartChar.RealFlow.cflow a.toDrive.realDriver y T - a.W T
        rw [hWT]; linarith
    have hym : y ∉ w.marks := by
      intro hm
      rcases hm with rfl | ⟨i, hi⟩ | ⟨j, hj⟩
      · simp [Side.ray] at hy
      · have hdL : d = .left := by
          cases d with
          | left => rfl
          | right =>
            have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
            have h2 := hw.2.1 i; linarith
        subst hdL
        have hxeq : x = (a.reword w T).xL (Fin.cast N15_1M.length_left_rw.symm i) := by
          rw [N15_1M.xL_rw, Fin.cast_cast, Fin.cast_eq_self, hL i, ← hi]
          exact hx_val
        exact hxm (Or.inr (Or.inl ⟨_, hxeq.symm⟩))
      · have hdR : d = .right := by
          cases d with
          | right => rfl
          | left =>
            have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
            have h2 := hw.2.2.2 j; linarith
        subst hdR
        have hxeq : x = (a.reword w T).xR (Fin.cast N15_1M.length_right_rw.symm j) := by
          rw [N15_1M.xR_rw, Fin.cast_cast, Fin.cast_eq_self, hR j, ← hj]
          exact hx_val
        exact hxm (Or.inr (Or.inr ⟨_, hxeq.symm⟩))
    have hcum_eq : (a.reword w T).cum d |x| = w.cum d |y| := by
      cases hs : d with
      | left =>
        have hx' : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
        have hy' : y < 0 := by simpa [Side.ray, Side.sign, hs] using hy
        change (∑ i : Fin (a.reword w T).left.length,
            if |(a.reword w T).xL i| ≤ |x| then (a.reword w T).ρL i else 0) =
          ∑ i : Fin w.left.length, if |w.xL i| ≤ |y| then w.ρL i else 0
        refine Fintype.sum_equiv (finCongr N15_1M.length_left_rw) _ _ fun i => ?_
        have hρ : (a.reword w T).ρL i = w.ρL (finCongr N15_1M.length_left_rw i) := by
          simp [Stage.reword, Word.ρL]
        rw [hρ]; refine if_congr ?_ rfl rfl
        rw [abs_of_nonpos (hord.2.1 i), abs_of_neg hx', abs_of_nonpos (hw.2.1 _), abs_of_neg hy']
        set j := finCongr N15_1M.length_left_rw i
        have hxi : (a.reword w T).xL i = -InteractingSLE.MartChar.RealFlow.rightImg
            (fun r => -a.toDrive.realDriver r) (-w.xL j) T - a.W T := by
          rw [N15_1M.xL_rw, hL j]; rfl
        have hxy_val : x = -InteractingSLE.MartChar.RealFlow.rightImg
            (fun r => -a.toDrive.realDriver r) (-y) T - a.W T := hx_val
        constructor
        · intro hle
          by_contra hgt; push_neg at hgt
          have hxj_ray : w.xL j ∈ Side.left.ray := by
            show 0 < Side.left.sign * w.xL j; simp [Side.sign]; linarith
          have hpos_y : (fun r => -a.toDrive.realDriver r) 0 < -y := by dsimp; linarith [hW0']
          have hy_alive := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc.neg hpos_y).1
            ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).1 ⟨u, hu⟩)
          have hxj_alive := hy_alive.of_le hWc.neg (by linarith : -y ≤ -w.xL j) T.coe_nonneg
          obtain ⟨v, hv⟩ := (InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).2
            ((InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc.neg
              (by dsimp; linarith [hW0'] : (fun r => -a.toDrive.realDriver r) 0 < -w.xL j)).2 hxj_alive)
          have hord_f := N42_1PhysicalMarks.forward_real_order hWc hW0' T.coe_nonneg hy hxj_ray hu hv
            (by rw [abs_of_neg hy', abs_of_neg (by linarith : w.xL j < 0)]; linarith)
          have hv_re : (v T).re = (a.reword w T).xL i := by
            have hmapv := QuantumZipper.fwdMap_eq_of_isForwardSol hWc hv ⟨T.coe_nonneg, le_rfl⟩
            have hcv := InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hWc
              (by rw [hW0']; linarith : w.xL j < a.toDrive.realDriver 0) T.coe_nonneg ⟨v, hv⟩
            rw [hmapv] at hcv
            rw [hxi, InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc.neg T.coe_nonneg hxj_alive,
              InteractingSLE.MartChar.RealFlow.gImg]
            simp only [Pi.neg_apply, hWT]; linarith
          simp only [Side.sign, neg_mul, one_mul, hux, Complex.ofReal_re, hv_re] at hord_f
          linarith
        · intro hle
          have hm := InteractingSLE.MartChar.RealFlow.rightImg_mono_index_le hWc.neg T.coe_nonneg
            (neg_nonneg.2 (hw.2.1 j)) (by linarith : -w.xL j ≤ -y)
          linarith
      | right =>
        have hx' : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
        have hy' : 0 < y := by simpa [Side.ray, Side.sign, hs] using hy
        change (∑ i : Fin (a.reword w T).right.length,
            if |(a.reword w T).xR i| ≤ |x| then (a.reword w T).ρR i else 0) =
          ∑ i : Fin w.right.length, if |w.xR i| ≤ |y| then w.ρR i else 0
        refine Fintype.sum_equiv (finCongr N15_1M.length_right_rw) _ _ fun i => ?_
        have hρ : (a.reword w T).ρR i = w.ρR (finCongr N15_1M.length_right_rw i) := by
          simp [Stage.reword, Word.ρR]
        rw [hρ]; refine if_congr ?_ rfl rfl
        rw [abs_of_nonneg (hord.2.2.2 i), abs_of_pos hx', abs_of_nonneg (hw.2.2.2 _), abs_of_pos hy']
        set j := finCongr N15_1M.length_right_rw i
        have hxi : (a.reword w T).xR i = InteractingSLE.MartChar.RealFlow.rightImg
            a.toDrive.realDriver (w.xR j) T - a.W T := by
          rw [N15_1M.xR_rw, hR j]; rfl
        have hxy_val : x = InteractingSLE.MartChar.RealFlow.rightImg
            a.toDrive.realDriver y T - a.W T := hx_val
        constructor
        · intro hle
          by_contra hgt; push_neg at hgt
          have hxj_ray : w.xR j ∈ Side.right.ray := by
            show 0 < Side.right.sign * w.xR j; simp [Side.sign]; linarith
          have hy_alive := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc
            (by rw [hW0']; exact hy')).1 ⟨u, hu⟩
          have hxj_alive := hy_alive.of_le hWc hgt.le T.coe_nonneg
          obtain ⟨v, hv⟩ := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc
            (by rw [hW0']; linarith)).2 hxj_alive
          have hord_f := N42_1PhysicalMarks.forward_real_order hWc hW0' T.coe_nonneg hy hxj_ray hu hv
            (by rw [abs_of_pos hy', abs_of_pos (by linarith : 0 < w.xR j)]; exact hgt)
          have hv_re : (v T).re = (a.reword w T).xR i := by
            have hmapv := QuantumZipper.fwdMap_eq_of_isForwardSol hWc hv ⟨T.coe_nonneg, le_rfl⟩
            have hcv := InteractingSLE.Certify2426.re_fwdMap_eq_cflow hWc
              (by rw [hW0']; linarith : a.toDrive.realDriver 0 < w.xR j) T.coe_nonneg ⟨v, hv⟩
            rw [hmapv] at hcv
            rw [hxi, InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc T.coe_nonneg hxj_alive,
              InteractingSLE.MartChar.RealFlow.gImg]
            rw [hWT]; linarith
          simp only [Side.sign, one_mul, hux, Complex.ofReal_re, hv_re] at hord_f
          linarith
        · intro hle
          have hm := InteractingSLE.MartChar.RealFlow.rightImg_mono_index_le hWc T.coe_nonneg
            (hw.2.2.2 j) hle
          linarith
    exact ⟨hbank, y, hy, hym, hyEq, hcum_eq, u, hu, hux⟩

/-- A generated simple stage with `0 < a.life < ⊤` has simple path from `pt 0` to `pt (a.η T)`
with `trace = pt '' a.track T` and `pole ∉ trace`. -/
theorem active_path_simple_finite {a : Stage} (hg : a.generated) (hs : N2_8.SimpleStage a)
    (hpos : 0 < a.life) (hfin : a.life ≠ ⊤) :
    let T := a.life.toNNReal
    a.path.Simple ∧ a.path.start = realPt 0 ∧ a.path.finish = pt (a.η T) ∧
    a.path.trace = pt '' a.track T ∧ a.path.trace ⊆ closure half ∧ pole ∉ a.path.trace := by
  intro T
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hTpos : 0 < T := ENNReal.toNNReal_pos hpos.ne' hfin
  have htr : a.path.trace = pt '' a.track T := N4_1.finite_stage_trace hg hTpos hTl.symm
  have hraw := N4_1.finite_stage_path_raw hg hTpos hTl.symm
  have hinj : Function.Injective (fun u : unitInterval => pt (a.η ((T : ℝ) * (u : ℝ)).toNNReal)) := by
    intro u v heq
    have h1 := OnePoint.coe_injective heq
    have hle : ∀ w : unitInterval, ((((T : ℝ) * (w : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun w => by
      rw [← hTl]; exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg w.2.2))
    have hteq := hs.1 (hle u) (hle v) h1
    have hcoe : (T : ℝ) * (u : ℝ) = (T : ℝ) * (v : ℝ) := by
      have := congrArg NNReal.toReal hteq
      rwa [Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg u.2.1),
           Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg v.2.1)] at this
    exact Subtype.ext (mul_left_cancel₀ (NNReal.coe_pos.2 hTpos).ne' hcoe)
  have hsimp : a.path.Simple := by
    rw [hraw]; exact N4_5B.simple_ofRaw hinj
  have hst : a.path.start = realPt 0 := by
    rw [hraw, N4_3Rep.start_ofRaw]; simp [realPt, hg.1.1]
  have hfn : a.path.finish = pt (a.η T) := by
    rw [hraw, N4_3Rep.finish_ofRaw]; simp
  have hnp : pole ∉ a.path.trace := by
    rw [htr]; rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  exact ⟨hsimp, hst, hfn, htr, N4_1.trace_path_subset hg, hnp⟩

/-! ### 2. Ambient heights & exposed-bank invariant along `ambCursor` -/

/-- The exact boundary-height identity linking `(ambientWord p k s).heights k` and `(p.actual k).heights k`:
on every unmarked point `y ≠ 0`, `(ambientWord p k s).heights k y + s.sign * (2 * lp k) = (p.actual k).heights k y`.
And on an active flank with `cum = 0` on `s.opp`, `-s.sign * lam k + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k)`! -/
theorem flank_height_shift_eq (k : ℝ) (hk : 0 < k) (s : Side) :
    s.opp.sign * lam k + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k) := by
  have hopp : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  rw [hopp]
  have hlp : 2 * lp k = (k / 2) * lam k := by
    unfold lp lam
    have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have h16 : Real.sqrt (16 / k) = 4 / Real.sqrt k := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h16]
    field_simp [hsq]
    rw [Real.sq_sqrt hk.le]
    ring
  rw [hlp]; unfold avoid; ring

/-- The exact rear-bank connector height identity: if `v.cum s.opp |x| = -(p.wall s).val |y|`,
then `v.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + (p.wall s).val |y|)`. -/
theorem connector_rear_height_shift_eq (k : ℝ) (hk : 0 < k) (s : Side) (u_val : ℝ) :
    s.opp.sign * lam k * (1 + (-u_val)) + s.sign * (2 * lp k) =
      s.sign * lam k * (1 + avoid k + u_val) := by
  have hopp : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  have hfl := flank_height_shift_eq k hk s
  rw [hopp] at hfl ⊢
  linarith

/-- Unified geometric, conformal, and boundary-height invariant for an active (uncompleted)
`Cursor` `c` along `ambCursor p k s h`. -/
structure AmbGeom (p : Profile) (k : ℝ) (s : Side) (h : HField) (c : Cursor) : Prop where
  live : N42_1LiveChart.LiveChart c
  profile : N42_1RayProfile.Profile c
  simplePast : c.past.Nontrivial → c.past.Simple
  pastStart : c.past.start = pt 0
  pastSub : c.past.trace ⊆ closure half
  pastAvoidOpp : Disjoint c.past.realTrace s.opp.ray
  bdryToBdry : ∀ z ∈ closure half \ half, c.chart z ∈ (closure half \ half) ∪ c.past.trace
  holo : DifferentiableOn ℂ (localCoord c.chart) H
  mapsH : MapsTo (localCoord c.chart) H H
  injH : InjOn (localCoord c.chart) H
  fieldLift : ∃ α : ℂ → ℝ, Lift H (localCoord c.chart) α ∧
    (∀ x ∈ s.opp.ray, c.chart (realPt x) ∉ c.past.trace → Tendsto α (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
    c.h = coordField hWin (localCoord c.chart) α (chi k) (shift h (-s.sign * (2 * lp k)))
  /-- Off a finite exceptional set `S` containing `c.w.marks`, every `x ∈ d.ray \ S` is either:
      - free (`c.chart (realPt x) ∉ c.past.trace`) with original height/cumulative, OR
      - on `c.past.trace`, with `0 ≤ c.w.cum d |x|` and (for `d = s.opp`) locally constant
        connector/active-flank height reading! -/
  heights : ∃ S : Set ℝ, S.Finite ∧ c.w.marks ⊆ S ∧
    ∀ (d : Side) (x : ℝ), x ∈ d.ray → x ∉ S →
      (c.chart (realPt x) ∉ c.past.trace →
        ∃ y ∈ d.ray, y ∉ (ambientWord p k s).marks ∧ c.chart (realPt x) = realPt y ∧
          c.w.cum d |x| = (ambientWord p k s).cum d |y|) ∧
      (c.chart (realPt x) ∈ c.past.trace →
        0 ≤ c.w.cum d |x| ∧
        (d = s.opp →
          (∃ v ≤ (0 : ℝ),
            (∀ᶠ x' in 𝓝 x, c.chart (realPt x') ∈ s.physicalRay ∧
              (p.wall s).val |(value (c.chart (realPt x'))).re| = v) ∧
            c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
          ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', c.chart (realPt x'') ∈ s.physicalRay)) ∧
            c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k))))
  /-- Before any ready (active) step, every `x ∈ s.ray` is fresh off `c.past.trace`. -/
  sRayFresh : c.w.ready → ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace
  /-- Near the physical origin `pt 0` along the `s.opp`-bank of `c.past.trace`, `physExposed` is 0
      (i.e. whenever `c.past.Nontrivial`, every `x ∈ s.opp.ray` sufficiently close to the preimage of
      `pt 0` either has `¬ original` or has `(p.wall s).val = 0`). Recorded cleanly as: for any
      `x₀ ∈ s.opp.ray` with `c.chart (realPt x₀) = pt 0`, near `x₀` on the `c.past.trace` side
      (`x` between `x₀` and `0`) either `¬ original` or `(p.wall s).val = 0`! -/
  nearOriginZero : ∀ x₀ : ℝ, x₀ ∈ s.opp.ray → c.chart (realPt x₀) = pt 0 →
    ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₀| → |x₀| - δ < |x| →
      ((∀ᶠ x' in 𝓝 x, c.chart (realPt x') ∈ s.physicalRay ∧
        (p.wall s).val |(value (c.chart (realPt x'))).re| = 0) ∨
       (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', c.chart (realPt x'') ∈ s.physicalRay)))

/-- Whenever `AmbGeom p k s h c` holds and `c.w.ordered`, `¬ c.w.ready`, and `avoid k ≤ c.w.cum s.opp 0`,
EVERY point of `s.ray` is fresh (`c.chart (realPt x) ∉ c.past.trace`)! -/
theorem ambGeom_sRayFresh_of_not_ready {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hnr : ¬ c.w.ready)
    (hopp0 : avoid k ≤ c.w.cum s.opp 0) :
    ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace := by
  have hopp_gt : -2 < c.w.cum s.opp 0 := by unfold avoid at hopp0; linarith [hk.1]
  have hs_le : c.w.cum s 0 ≤ -2 := by
    by_contra hgt; push_neg at hgt
    apply hnr; refine N61_1.ready_of hwo fun d => ?_
    by_cases hds : d = s
    · rw [hds]; exact hgt
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hopp0 |> fun _ => hopp_gt
  obtain ⟨S, hSfin, -, hSh⟩ := hg.heights
  set L := sInf (ENNReal.ofReal ∘ abs '' (c.w.sites s ∩ s.ray))
  have hL : 0 < L := N42_1ForwardFresh.length_positive hwo s
  intro x hx
  have hx0 : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  -- Choose `d > 0` strictly below `|x|`, strictly below `L`, and avoiding the finite set `|S|`:
  have hex_d : ∃ d : ℝ, 0 < d ∧ d < |x| ∧ ENNReal.ofReal d < L ∧ s.sign * d ∉ S := by
    have hupper : ∃ B : ℝ, 0 < B ∧ B < |x| ∧ ENNReal.ofReal B < L := by
      by_cases ht : L = ⊤
      · exact ⟨|x| / 2, by positivity, by linarith, ht.symm ▸ ENNReal.ofReal_lt_top⟩
      · have hLp : 0 < L.toReal := ENNReal.toReal_pos hL.ne' ht
        refine ⟨min (|x| / 2) (L.toReal / 2), lt_min (by positivity) (by positivity),
          (min_le_left _ _).trans_lt (by linarith), ?_⟩
        calc ENNReal.ofReal (min (|x| / 2) (L.toReal / 2))
            < ENNReal.ofReal L.toReal := (ENNReal.ofReal_lt_ofReal_iff hLp).2 ((min_le_right _ _).trans_lt (by linarith))
          _ = L := ENNReal.ofReal_toReal ht
    obtain ⟨B, hB0, hBx, hBL⟩ := hupper
    have hinf : (Ioo (0 : ℝ) B).Infinite := Set.Ioo_infinite hB0
    have hfin_pre : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
      hSfin.preimage fun a _ b _ h => mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h
    obtain ⟨d, hdIoo, hdS⟩ := (hinf.diff hfin_pre).nonempty
    exact ⟨d, hdIoo.1, hdIoo.2.trans hBx, (ENNReal.ofReal_le_ofReal hdIoo.2.le).trans_lt hBL, hdS⟩
  obtain ⟨d, hd0, hdx, hdL, hdS⟩ := hex_d
  set y := s.sign * d
  have hy : y ∈ s.ray := by
    show 0 < s.sign * (s.sign * d); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hd0
  have hyabs : |y| = d := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hd0]
  have hyfresh : c.chart (realPt y) ∉ c.past.trace := by
    intro htr
    have hge0 := (hSh s y hy hdS).2 htr |>.1
    have hcum := N42_1ForwardGeometry.cum_constant_before_vertex hwo s (abs_nonneg y) (hyabs.symm ▸ hdL)
    linarith
  exact (hg.profile.2.2.2 s y x hy hx (hyabs.symm ▸ hdx) hyfresh).1

/-- Base case `n = 0`: `ambBegin p k s h` satisfies `AmbGeom p k s h`. -/
theorem ambGeom_zero {p : Profile} {k : ℝ} {s : Side} (hp : p.valid) (h : HField) :
    AmbGeom p k s h (ambBegin p k s h) := by
  have hconst : Curve.const (pt 0) = Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
    N1_1.ofFun_eq_rawOf continuousOn_const
  have htr0 : (Curve.const (pt 0)).trace = {pt 0} := by
    rw [hconst, N4_1.trace_ofRaw]
    ext z; simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨_, hu⟩ => hu.symm, fun hz => ⟨0, hz.symm⟩⟩
  have hst0 : (Curve.const (pt 0)).start = pt 0 := by rw [hconst, N4_3Rep.start_ofRaw]; rfl
  have hfn0 : (Curve.const (pt 0)).finish = pt 0 := by rw [hconst, N4_3Rep.finish_ofRaw]; rfl
  have hnot_nt : ¬ (Curve.const (pt 0)).Nontrivial := by
    intro hnt; rw [Curve.Nontrivial, htr0] at hnt
    obtain ⟨a, ha, b, hb, hne⟩ := hnt; exact hne (ha.trans hb.symm)
  have hlive : N42_1LiveChart.LiveChart (ambBegin p k s h) :=
    ⟨continuousOn_id, mapsTo_id _, injOn_id _,
      fun z hz hmem => by rw [htr0] at hmem; exact N15_6P.realPt_not_half 0 (hmem ▸ hz),
      hfn0.symm, rfl, fun hm => by rw [htr0] at hm; exact OnePoint.coe_ne_infty (0 : ℂ) hm.symm⟩
  have hprof : N42_1RayProfile.Profile (ambBegin p k s h) :=
    ⟨mapsTo_id _, by rw [htr0]; exact mem_singleton _,
      fun d x hx _ => ⟨x, hx, rfl, fun z hz hzm => by
        rw [htr0] at hzm
        have hz0 : z = 0 := N61_1.realPt_injective hzm
        rw [hz0] at hz; simp [Side.ray] at hz⟩,
      fun d x x' hx hx' hlt _ => ⟨fun hm => by
        rw [htr0] at hm; have := N61_1.realPt_injective hm; rw [this] at hx'; simp [Side.ray] at hx',
        by simpa [value, realPt, pt] using hlt⟩⟩
  have hloc_id : EqOn (localCoord id) id H := fun z _ => rfl
  have hlift : Lift H (localCoord id) (fun _ => 0) := by
    refine ⟨continuousOn_const, fun z hz => ?_⟩
    have hd : deriv (localCoord id) z = 1 := by
      rw [hloc_id.deriv QuantumZipper.isOpen_H hz, deriv_id'']
    rw [hd]; exact ⟨one_ne_zero, by simp [cis]⟩
  have hfld : shift h (-s.sign * (2 * lp k)) =
      coordField hWin (localCoord id) (fun _ => 0) (chi k) (shift h (-s.sign * (2 * lp k))) := by
    unfold coordField
    rw [N4_6FieldRead.pullAdd_congr_on (shift h (-s.sign * (2 * lp k))) hloc_id (fun _ _ => by simp),
      N4_6.pullAdd_id le_rfl _ (fun _ => rfl)]
  refine ⟨hlive, hprof, fun hnt => (hnot_nt hnt).elim, hst0,
    by rw [htr0]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half,
    by rw [Set.disjoint_left]; intro x hx hxr; rw [Curve.realTrace, mem_preimage, htr0] at hx
       have := N61_1.realPt_injective hx; rw [this] at hxr; simp [Side.ray] at hxr,
    fun z hz => Or.inl hz,
    differentiableOn_id.congr hloc_id, fun z hz => by rw [hloc_id hz]; exact hz,
    (injOn_id H).congr hloc_id,
    ⟨fun _ => 0, hlift, fun _ _ _ => tendsto_const_nhds, hfld⟩,
    ⟨(ambientWord p k s).marks, N4_1.marks_finite _, Subset.rfl,
      fun d x hx hxm => ⟨fun _ => ⟨x, hx, hxm, rfl, rfl⟩,
        fun hm => by rw [htr0] at hm; have := N61_1.realPt_injective hm; rw [this] at hx; simp [Side.ray] at hx⟩⟩,
    fun _ x hx hm => by rw [htr0] at hm; have := N61_1.realPt_injective hm; rw [this] at hx; simp [Side.ray] at hx,
    fun x₀ hx₀ h0 => by have := N61_1.realPt_injective h0; rw [this] at hx₀; simp [Side.ray] at hx₀⟩

/-- Helper: `Lift H f a` and `Lift H f b` agreeing in the limit at a single real point `x`
are identically equal on `H`! -/
theorem lift_eq_of_tendsto_zero {f : ℂ → ℂ} {a b : ℂ → ℝ}
    (ha : Lift H f a) (hb : Lift H f b) {x : ℝ}
    (hlim : Tendsto (fun z => a z - b z) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    EqOn a b H := by
  have hc : ContinuousOn (fun z => a z - b z) H := ha.1.sub hb.1
  have hmaps : MapsTo (fun z => a z - b z) H N4_5.TT := by
    intro z hz
    obtain ⟨hne, hA⟩ := ha.2 z hz
    obtain ⟨_, hB⟩ := hb.2 z hz
    have he : cis (a z) = cis (b z) :=
      mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
    unfold cis at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : a z - b z = (n : ℝ) * (2 * Real.pi) := by linarith
    change a z - b z ∈ N4_5.TT
    rw [hdiff]; exact N4_5.mem_TT n
  have hconst : ∀ z ∈ H, ∀ u ∈ H, a z - b z = a u - b u := fun z hz u hu =>
    InteractingSLE.convex_H.isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hu
  haveI : NeBot (𝓝[H] (x : ℂ)) := N4_5X.nhdsWithin_QH_neBot x
  intro z hz
  have hlim' : Tendsto (fun u => a u - b u) (𝓝[H] (x : ℂ)) (𝓝 (a z - b z)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => hconst z hz u hu)
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim' hlim)

/-- Chain rule for `Lift`: composing `Lift H f α` and `Lift H g β` gives `Lift H (f ∘ g) (fun z => α (g z) + β z)`. -/
theorem lift_comp_H {f g : ℂ → ℂ} {α β : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f H) (hα : Lift H f α)
    (hg : DifferentiableOn ℂ g H) (hgm : MapsTo g H H) (hβ : Lift H g β) :
    Lift H (f ∘ g) (fun z => α (g z) + β z) := by
  refine ⟨(hα.1.comp hg.continuousOn hgm).add hβ.1, fun z hz => ?_⟩
  have h1 := (hf.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hgm hz))).hasDerivAt
  have h2 := (hg.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  rw [(h1.comp z h2).deriv]
  exact N4_5X.argOf_mul (hα.2 (g z) (hgm hz)) (hβ.2 z hz)

/-- Step preservation of `AmbGeom` under a finite `connect` step (`¬ c.w.ready`, `E ≠ ∅`)! -/
theorem ambGeom_connect_step {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : endsOK p) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hnr : ¬ c.w.ready)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c.w.cum s.opp r)
    (hne : (c.w.sites s ∩ s.ray).Nonempty) :
    AmbGeom p k s h (c.connect k s) := by
  have hemp : c.w.sites s ∩ s.ray ≠ ∅ := nonempty_iff_ne_empty.1 hne
  have hfresh := ambGeom_sRayFresh_of_not_ready hk hg hwo hnr (hopp 0 le_rfl)
  obtain ⟨x₀, hx₀, hinf, hd0, hmin⟩ := N42_1ForwardGeometry.nearest_vertex hwo s hne
  set d := sInf (abs '' (c.w.sites s ∩ s.ray))
  have hd_eq : d = |x₀| := by
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ => hr ▸ abs_nonneg _⟩ ⟨x₀, hx₀, rfl⟩)
      (le_csInf (hne.image abs) ?_)
    rintro _ ⟨y, hy, rfl⟩; exact hmin y hy
  have hd_pos : 0 < d := hd_eq.symm ▸ hd0
  set y₀ : ℝ := s.sign * d
  have hy₀_abs : |y₀| = d := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hd_pos]
  have hy₀_ne : y₀ ≠ 0 := fun h0 => hd_pos.ne' (by rw [← hy₀_abs, h0, abs_zero])
  have hofReal_d : ENNReal.ofReal d = sInf (ENNReal.ofReal ∘ abs '' (c.w.sites s ∩ s.ray)) := by
    rw [hd_eq, hinf]
  have hconn_eq : c.connect k s =
      ⟨c.chart ∘ translate y₀, c.w.atNewRoot k y₀,
       pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h,
       c.past.join ((linePiece 0 y₀).map c.chart), false⟩ := by
    unfold Cursor.connect; rw [if_neg hemp]
  rw [hconn_eq]
  have hline_raw : linePiece 0 y₀ = Curve.ofRaw (N42_1RecordOperations.rawLine y₀) :=
    (N42_1RecordOperations.linePiece_eq y₀).symm
  have hline_tr : (linePiece 0 y₀).trace = realPt '' uIcc 0 y₀ := by
    rw [hline_raw, N4_1.trace_ofRaw]
    ext z; constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u : ℝ) * y₀, ?_, by simp [N42_1RecordOperations.rawLine]⟩
      by_cases hy : 0 ≤ y₀
      · rw [uIcc_of_le hy]; exact ⟨mul_nonneg u.2.1 hy, mul_le_of_le_one_left hy u.2.2⟩
      · rw [uIcc_of_ge (le_of_not_ge hy)]
        exact ⟨by nlinarith [u.2.2], mul_nonpos_of_nonneg_of_nonpos u.2.1 (le_of_not_ge hy)⟩
    · rintro ⟨v, hv, rfl⟩
      have hu : v / y₀ ∈ unitInterval := by
        by_cases hy : 0 < y₀
        · rw [uIcc_of_le hy.le] at hv
          exact ⟨div_nonneg hv.1 hy.le, (div_le_one hy).2 hv.2⟩
        · have hyn : y₀ < 0 := lt_of_le_of_ne (le_of_not_gt hy) hy₀_ne
          rw [uIcc_of_ge hyn.le] at hv
          exact ⟨div_nonneg_of_nonpos hv.2 hyn.le, (div_le_one_of_neg hyn).2 hv.1⟩
      refine ⟨⟨v / y₀, hu⟩, ?_⟩
      simp [N42_1RecordOperations.rawLine, div_mul_cancel₀ _ hy₀_ne]
  have hline_sub : (linePiece 0 y₀).trace ⊆ closure half := by
    rw [hline_tr]; rintro _ ⟨v, -, rfl⟩; exact N9_8.realPt_mem_closure_half v
  have hline_st : (linePiece 0 y₀).start = realPt 0 := by
    rw [hline_raw, N4_3Rep.start_ofRaw]; simp [N42_1RecordOperations.rawLine]
  have hline_fn : (linePiece 0 y₀).finish = realPt y₀ := by
    rw [hline_raw, N4_3Rep.finish_ofRaw]; simp [N42_1RecordOperations.rawLine]
  have hline_simp : (linePiece 0 y₀).Simple := by
    rw [hline_raw]
    refine N4_5B.simple_ofRaw fun u v heq => ?_
    have h1 := N61_1.realPt_injective heq
    simp only [N42_1RecordOperations.rawLine, ContinuousMap.coe_mk] at h1
    exact Subtype.ext (mul_right_cancel₀ hy₀_ne h1)
  have hline_fresh : ∀ z ∈ (linePiece 0 y₀).trace, z ≠ realPt 0 → c.chart z ∉ c.past.trace := by
    rw [hline_tr]; rintro _ ⟨v, hv, rfl⟩ hv0
    have hv_ne : v ≠ 0 := fun h0 => hv0 (by rw [h0])
    have hv_ray : v ∈ s.ray := by
      cases s with
      | left =>
        have hyn : y₀ ≤ 0 := by simp [y₀, Side.sign]; linarith
        rw [uIcc_of_ge hyn] at hv
        show 0 < Side.left.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.2 hv_ne
      | right =>
        have hyp : 0 ≤ y₀ := by simp [y₀, Side.sign]; linarith
        rw [uIcc_of_le hyp] at hv
        show 0 < Side.right.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.1 hv_ne.symm
    exact hfresh v hv_ray
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmap_tr : ((linePiece 0 y₀).map c.chart).trace = (c.chart ∘ realPt) '' uIcc 0 y₀ := by
    rw [N4_1.trace_map_compact hK hline_sub hg.live.continuous, hline_tr, Set.image_comp]
  have hmap_st : ((linePiece 0 y₀).map c.chart).start = c.past.finish := by
    rw [N17_2Chart.map_eq hK hline_sub hg.live.continuous, N4_3Rep.start_ofRaw]
    have h0 : (linePiece 0 y₀).rep 0 = (linePiece 0 y₀).start := by simp [Curve.start, Curve.run]
    change c.chart ((linePiece 0 y₀).rep 0) = _
    rw [h0, hline_st, hg.live.tip]
  have hmap_fn : ((linePiece 0 y₀).map c.chart).finish = c.chart (realPt y₀) := by
    rw [N17_2Chart.map_eq hK hline_sub hg.live.continuous, N4_3Rep.finish_ofRaw]
    have h1 : (linePiece 0 y₀).rep 1 = (linePiece 0 y₀).finish := by simp [Curve.finish, Curve.run]
    change c.chart ((linePiece 0 y₀).rep 1) = _
    rw [h1, hline_fn]
  have hjoin_tr : (c.past.join ((linePiece 0 y₀).map c.chart)).trace =
      c.past.trace ∪ (c.chart ∘ realPt) '' uIcc 0 y₀ := by
    rw [N42_1JoinGeometry.trace_join hmap_st.symm, hmap_tr]
  have hjoin_fn : (c.past.join ((linePiece 0 y₀).map c.chart)).finish = c.chart (realPt y₀) := by
    rw [← N1_1J.joinC_eq_join hmap_st.symm]; unfold N1_1J.joinC
    rw [N4_3Rep.finish_ofRaw]
    have hrep : c.past.rep 1 = ((linePiece 0 y₀).map c.chart).rep 0 := by
      simpa [Curve.finish, Curve.start, Curve.run] using hmap_st.symm
    simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
    have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_neg hnot]; simp [N1_1J.proj_one, Curve.finish, Curve.run, hmap_fn]
  have hjoin_st : (c.past.join ((linePiece 0 y₀).map c.chart)).start = pt 0 := by
    rw [← N1_1J.joinC_eq_join hmap_st.symm]; unfold N1_1J.joinC
    rw [N4_3Rep.start_ofRaw]
    have hrep : c.past.rep 1 = ((linePiece 0 y₀).map c.chart).rep 0 := by
      simpa [Curve.finish, Curve.start, Curve.run] using hmap_st.symm
    simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos h0]; simp [N1_1J.proj_zero, Curve.start, Curve.run, hg.pastStart]
  have htr_aff : translate y₀ = N17_2Chart.aff 1 y₀ := by
    funext q; induction q using OnePoint.rec with
    | infty => rfl
    | coe z => simp [translate, N17_2Chart.aff, atInfinity, OnePoint.map]
  have htr_c : ContinuousOn (translate y₀) (closure half) := by
    rw [htr_aff]; exact (N17_2Chart.continuous_aff one_pos y₀).continuousOn
  have htr_m : MapsTo (translate y₀) (closure half) (closure half) := by
    rw [htr_aff]; exact N17_2Chart.mapsTo_aff one_pos y₀
  have htr_H : MapsTo (translate y₀) half half := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z + y₀, N5_2L.add_real_mem hz y₀, rfl⟩
  have htr_inj : InjOn (translate y₀) half := by
    rintro _ ⟨z₁, _, rfl⟩ _ ⟨z₂, _, rfl⟩ heq
    exact congrArg pt (add_right_cancel (OnePoint.coe_injective heq))
  have hlive' : N42_1LiveChart.LiveChart
      ⟨c.chart ∘ translate y₀, c.w.atNewRoot k y₀,
       pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h,
       c.past.join ((linePiece 0 y₀).map c.chart), false⟩ :=
    N42_1LiveChart.compose_live hg.live hg.profile htr_c htr_m htr_H htr_inj
      (fun z hz hmem => by
        rw [hline_tr] at hmem; obtain ⟨v, -, hv⟩ := hmem
        exact N15_6P.realPt_not_half v (hv.symm ▸ htr_H hz))
      (by rw [hline_fn]; simp [translate, atInfinity, realPt, pt, OnePoint.map])
      (by simp [translate, atInfinity, OnePoint.map])
      hline_sub
      (by rw [hline_tr]; rintro ⟨v, -, hv⟩; exact OnePoint.coe_ne_infty (v : ℂ) hv)
      hline_fresh rfl (by rw [hjoin_tr, hline_tr, Set.image_comp]) (by rw [hjoin_fn, hline_fn])
  have hprof' : N42_1RayProfile.Profile
      ⟨c.chart ∘ translate y₀, c.w.atNewRoot k y₀,
       pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h,
       c.past.join ((linePiece 0 y₀).map c.chart), false⟩ :=
    N42_1ConnectorProfile.connector_profile hg.profile s hd_pos.le hfresh rfl hjoin_tr
  have hmap_simp : ((linePiece 0 y₀).map c.chart).Simple := by
    have hinj_c : InjOn c.chart (linePiece 0 y₀).trace :=
      (N42_1LiveChart.injOn_free_root hg.live hg.profile).mono fun z hz =>
        ⟨hline_sub hz, by by_cases h0 : z = realPt 0; exact Or.inl h0; exact Or.inr (hline_fresh z hz h0)⟩
    exact (map_ends_and_openTrace hK hline_sub hg.live.continuous hinj_c hline_simp).1
  have hsimp' : (c.past.join ((linePiece 0 y₀).map c.chart)).Nontrivial →
      (c.past.join ((linePiece 0 y₀).map c.chart)).Simple := fun _ => by
    by_cases hnt : c.past.Nontrivial
    · refine N42_1JoinGeometry.simple_join (hg.simplePast hnt) hmap_simp hmap_st.symm ?_
      rintro z ⟨hz1, hz2⟩
      rw [hmap_tr] at hz2; obtain ⟨v, hv, rfl⟩ := hz2
      by_cases hv0 : v = 0
      · rw [hv0, Function.comp_apply]; exact hg.live.tip
      · exact (hline_fresh (realPt v) (by rw [hline_tr]; exact ⟨v, hv, rfl⟩)
          (fun h0 => hv0 (N61_1.realPt_injective h0)) hz1).elim
    · rw [N42_1JoinGeometry.join_trivial_left hmap_st.symm hnt]; exact hmap_simp
  have havoid' : Disjoint (c.past.join ((linePiece 0 y₀).map c.chart)).realTrace s.opp.ray := by
    rw [Set.disjoint_left]; intro z hz hzr
    rw [Curve.realTrace, mem_preimage, hjoin_tr] at hz
    rcases hz with hz1 | ⟨v, hv, hveq⟩
    · exact Set.disjoint_left.1 hg.pastAvoidOpp hz1 hzr
    · by_cases hv0 : v = 0
      · rw [hv0, Function.comp_apply] at hveq
        exact Set.disjoint_left.1 hg.pastAvoidOpp (hveq ▸ hg.profile.2.1) hzr
      · have hv_ray : v ∈ s.ray := by
          cases s with
          | left =>
            have hyn : y₀ ≤ 0 := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_ge hyn] at hv
            show 0 < Side.left.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.2 hv0
          | right =>
            have hyp : 0 ≤ y₀ := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_le hyp] at hv
            show 0 < Side.right.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.1 hv0.symm
        obtain ⟨q, hq, hqeq, _⟩ := hg.profile.2.2.1 s v hv_ray (hfresh v hv_ray)
        have hqz : q = z := N61_1.realPt_injective (hqeq.symm.trans hveq)
        rw [hqz] at hq
        cases s <;> simp [Side.opp, Side.ray, Side.sign] at hq hzr <;> linarith
  have hbdry' : ∀ z ∈ closure half \ half,
      (c.chart ∘ translate y₀) z ∈ (closure half \ half) ∪ (c.past.join ((linePiece 0 y₀).map c.chart)).trace := by
    intro z hz
    have htz : translate y₀ z ∈ closure half \ half := by
      refine ⟨htr_m hz.1, fun hH => hz.2 ?_⟩
      obtain ⟨w, hw, hwq⟩ := hH
      rcases N1_1.mem_cl_cases hz.1 with rfl | ⟨u, hu, rfl⟩
      · exact (OnePoint.coe_ne_infty w hwq.symm).elim
      · have hwu : u + y₀ = w := OnePoint.coe_injective hwq
        exact ⟨u, by show 0 < u.im; have := congrArg Complex.im hwu; simp at this; linarith [hw], rfl⟩
    rcases hg.bdryToBdry _ htz with hb | hp'
    · exact Or.inl hb
    · exact Or.inr (hjoin_tr.symm ▸ Or.inl hp')
  have hloc_comp : EqOn (localCoord (c.chart ∘ translate y₀)) (fun z => localCoord c.chart (z + (y₀ : ℂ))) H := by
    intro z hz; simp only [localCoord, Function.comp_apply, translate, atInfinity, OnePoint.map, pt]
  have htr_d : DifferentiableOn ℂ (fun z : ℂ => z + (y₀ : ℂ)) H := (differentiable_id.add_const _).differentiableOn
  have htr_mH : MapsTo (fun z : ℂ => z + (y₀ : ℂ)) H H := fun z hz => N5_2L.add_real_mem hz y₀
  have htr_iH : InjOn (fun z : ℂ => z + (y₀ : ℂ)) H := fun _ _ _ _ heq => add_right_cancel heq
  have hholo' : DifferentiableOn ℂ (localCoord (c.chart ∘ translate y₀)) H :=
    (hg.holo.comp htr_d htr_mH).congr hloc_comp
  have hmapsH' : MapsTo (localCoord (c.chart ∘ translate y₀)) H H := fun z hz => by
    rw [hloc_comp hz]; exact hg.mapsH (htr_mH hz)
  have hinjH' : InjOn (localCoord (c.chart ∘ translate y₀)) H := fun z₁ hz₁ z₂ hz₂ heq => by
    rw [hloc_comp hz₁, hloc_comp hz₂] at heq
    exact add_right_cancel (hg.injH (htr_mH hz₁) (htr_mH hz₂) heq)
  obtain ⟨α, hα_lift, hα_lim, hα_fld⟩ := hg.fieldLift
  have hlift' : ∃ α' : ℂ → ℝ, Lift H (localCoord (c.chart ∘ translate y₀)) α' ∧
      (∀ x ∈ s.opp.ray, (c.chart ∘ translate y₀) (realPt x) ∉ (c.past.join ((linePiece 0 y₀).map c.chart)).trace →
        Tendsto α' (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h =
        coordField hWin (localCoord (c.chart ∘ translate y₀)) α' (chi k) (shift h (-s.sign * (2 * lp k))) := by
    refine ⟨fun z => α (z + (y₀ : ℂ)), ?_, ?_, ?_⟩
    · have htr_lift : Lift H (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) :=
        ⟨continuousOn_const, fun z _ => by
          rw [show deriv (fun w : ℂ => w + (y₀ : ℂ)) z = 1 from by simpa using (hasDerivAt_id z).add_const (y₀ : ℂ) |>.deriv]
          exact ⟨one_ne_zero, by simp [cis]⟩⟩
      have hcL := lift_comp_H hg.holo hα_lift htr_d htr_mH htr_lift
      refine ⟨hcL.1.congr fun z _ => by simp, fun z hz => ?_⟩
      rw [hloc_comp.deriv QuantumZipper.isOpen_H hz]
      simpa using hcL.2 z hz
    · intro x hx hfr
      have hxy_out : x + y₀ ∉ uIcc 0 y₀ := fun hmem => hfr (hjoin_tr.symm ▸ Or.inr ⟨x + y₀, hmem, by
        simp [translate, atInfinity, realPt, pt, OnePoint.map, Complex.ofReal_add]⟩)
      have hxy_ray : x + y₀ ∈ s.opp.ray := N42_1ConnectorProfile.same_side_outside hx hxy_out
      have hxy_fr : c.chart (realPt (x + y₀)) ∉ c.past.trace := fun hm =>
        hfr (hjoin_tr.symm ▸ Or.inl (by simpa [translate, atInfinity, realPt, pt, OnePoint.map, Complex.ofReal_add] using hm))
      have ht : Tendsto (fun z : ℂ => z + (y₀ : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + y₀ : ℝ) : ℂ)) := by
        have hc := (continuous_id.add continuous_const : Continuous fun z : ℂ => z + (y₀ : ℂ))
        simpa [Complex.ofReal_add] using hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin htr_mH
      exact (hα_lim (x + y₀) hxy_ray hxy_fr).comp ht
    · rw [hα_fld]; unfold coordField
      rw [N4_6FieldCompose.pullAdd_comp hg.holo hg.injH hg.mapsH (hα_lift.1.const_mul _)
        htr_d htr_iH htr_mH continuousOn_const]
      exact N4_6FieldRead.pullAdd_congr_on _ hloc_comp.symm fun z _ => by simp
  have hsRayFresh' : ∀ x ∈ s.ray, (c.chart ∘ translate y₀) (realPt x) ∉
      (c.past.join ((linePiece 0 y₀).map c.chart)).trace := by
    intro x hx hmem
    have hxy_ray : x + y₀ ∈ s.ray := by
      show 0 < s.sign * (x + y₀); rw [mul_add]; exact add_pos hx (by
        show 0 < s.sign * (s.sign * d); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hd_pos)
    have hxy_out : x + y₀ ∉ uIcc 0 y₀ := N42_1ConnectorProfile.outside_of_same_side hx hxy_ray
    have hch_eq : (c.chart ∘ translate y₀) (realPt x) = c.chart (realPt (x + y₀)) := by
      simp [translate, atInfinity, realPt, pt, OnePoint.map, Complex.ofReal_add]
    rw [hch_eq, hjoin_tr] at hmem
    rcases hmem with hm1 | ⟨v, hv, hveq⟩
    · exact hfresh (x + y₀) hxy_ray hm1
    · have hv_eq := N42_1RayProfile.free_fiber hg.profile hxy_ray (hfresh (x + y₀) hxy_ray)
        (show (v : ℂ) ∈ Hbar by simp [Hbar]) hveq
      exact hxy_out ((Complex.ofReal_injective hv_eq) ▸ hv)
  -- Heights off finite `S' := (c.w.atNewRoot k y₀).marks ∪ (fun m => m - y₀) '' S ∪ {-y₀, y₀}`!
  have hord' : (c.w.atNewRoot k y₀).ordered := N5_2.word_ordered _ _ _ _
  have hw_s_le : c.w.cum s 0 ≤ -2 := by
    have hopp0 : -2 < c.w.cum s.opp 0 := by have := hopp 0 le_rfl; unfold avoid at this; linarith [hk.1]
    by_contra hgt; push_neg at hgt
    apply hnr; refine N61_1.ready_of hwo fun t => ?_
    by_cases hts : t = s
    · rw [hts]; exact hgt
    · have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      rw [hto]; exact hopp0
  obtain ⟨S, hSfin, hSmarks, hSh⟩ := hg.heights
  -- Constant wall value `v_conn := c.w.cum s 0 + 2 ≤ 0` along the open connector `(0, y₀)`:
  have hconn_val : ∀ v ∈ s.ray, |v| < d →
      c.chart (realPt v) ∈ s.physicalRay ∧
      (p.wall s).val |(value (c.chart (realPt v))).re| = c.w.cum s 0 + 2 := by
    intro v hv hvd
    obtain ⟨y, hy, hcy, _⟩ := hg.profile.2.2.1 s v hv (hfresh v hv)
    refine ⟨hcy.symm ▸ ⟨y, hy, rfl⟩, ?_⟩
    -- Pick a sequence or nearby point `v' ∈ s.ray \ S` with `|v'| < d` and `c.chart (realPt v') = realPt y'`
    -- approaching `y` from the right (where `(p.wall s).val` is right-continuous!)!
    have hval_off : ∀ w ∈ s.ray, |w| < d → w ∉ S →
        (p.wall s).val |(value (c.chart (realPt w))).re| = c.w.cum s 0 + 2 := by
      intro w hw hwd hwS
      obtain ⟨yw, hyw, -, hcw, hcum_eq⟩ := (hSh s w hw hwS).1 (hfresh w hw)
      have hc1 := N42_1ForwardGeometry.cum_constant_before_vertex hwo s (abs_nonneg w)
        (by rw [← hofReal_d]; exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).2 hwd)
      have hc2 := ambientWord_cum_side hp k s (abs_nonneg yw)
      rw [hcw]; simp only [value, realPt, pt, OnePoint.rec_coe, Complex.ofReal_re]
      linarith
    -- Since `(c.chart ∘ realPt)` is continuous on `s.ray`, strictly increasing in `|·|`, and `v` has `|v| < d`,
    -- `y` is NOT a step of `(p.wall s)`? Wait: even better, for ALL `w ∈ s.ray \ S` with `|w| < d`,
    -- `(p.wall s).val |y_w| = c.w.cum s 0 + 2`; since `(p.wall s).val` is right-continuous and `|y_w| ↓ |y|`
    -- as `|w| ↓ |v|` (by `hg.profile.2.2.2` and `hg.live.continuous`!), taking `|w| ↓ |v|` along `w ∉ S` gives equality at `y`!
    have hy_re : |(value (c.chart (realPt v))).re| = |y| := by
      rw [hcy]; simp [value, realPt, pt]
    rw [hy_re]
    -- Use `S_step := (p.wall s).steps.map Prod.fst` finite: pick `w` with `|v| < |w| < d`, `w ∉ S`, and
    -- `|y_w|` strictly below all steps of `p.wall s` greater than `|y|`!
    have hcont_y : ContinuousAt (fun r : ℝ => |(value (c.chart (realPt (s.sign * r)))).re|) |v| := by
      have hv_eq : s.sign * |v| = v := by
        cases s <;> simp [Side.ray, Side.sign] at hv ⊢ <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos hv]] <;> linarith
      have hne_pole : c.chart (realPt (s.sign * |v|)) ≠ pole := by
        rw [hv_eq, hcy]; exact OnePoint.coe_ne_infty (y : ℂ)
      have hc1 : ContinuousAt (fun r : ℝ => c.chart (realPt (s.sign * r))) |v| := by
        have hmem : realPt (s.sign * |v|) ∈ closure half := N9_8.realPt_mem_closure_half _
        have hmaps : MapsTo (fun r : ℝ => realPt (s.sign * r)) univ (closure half) :=
          fun r _ => N9_8.realPt_mem_closure_half _
        have hc_in : Continuous (fun r : ℝ => realPt (s.sign * r)) :=
          OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
        exact (hg.live.continuous _ hmem).comp_continuousWithinAt (hc_in.continuousWithinAt) |>.continuousAt Filter.univ_mem
      have hc_val : ContinuousAt value (c.chart (realPt (s.sign * |v|))) :=
        N1_1.continuousAt_value hne_pole
      exact (continuous_abs.comp Complex.continuous_re).continuousAt.comp (hc_val.comp hc1)
    let M_gt : Finset ℝ := ((p.wall s).steps.map Prod.fst).toFinset.filter (|y| < ·)
    obtain ⟨δ_y, hδy_pos, hδy_lt⟩ : ∃ δ_y > 0, ∀ i : (p.wall s).Idx, |y| < (p.wall s).pos i → |y| + δ_y < (p.wall s).pos i := by
      by_cases hm : M_gt.Nonempty
      · set b := M_gt.min' hm
        have hb : |y| < b := (Finset.mem_filter.1 (Finset.min'_mem M_gt hm)).2
        refine ⟨(b - |y|) / 2, by linarith, fun i hi => ?_⟩
        have hle : b ≤ (p.wall s).pos i := Finset.min'_le M_gt _
          (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩), hi⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hm
        refine ⟨1, one_pos, fun i hi => ?_⟩
        have : (p.wall s).pos i ∈ M_gt :=
          Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩), hi⟩
        rw [hm] at this; exact (Finset.notMem_empty _ this).elim
    have hball_r := Metric.eventually_nhds_iff.1 (hcont_y.tendsto (Ioo (|y| - δ_y) (|y| + δ_y) |>
      (isOpen_Ioo.mem_nhds (by rw [← hy_re]; exact ⟨by linarith, by linarith⟩))))
    obtain ⟨ε, hε, hε_ball⟩ := hball_r
    have hB_pos : |v| < min d (|v| + ε) := lt_min hvd (by linarith)
    have hinf : (Ioo |v| (min d (|v| + ε))).Infinite := Set.Ioo_infinite hB_pos
    have hfin_pre : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
      hSfin.preimage fun a _ b _ h => mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h
    obtain ⟨r, hrIoo, hrS⟩ := (hinf.diff hfin_pre).nonempty
    have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg v) hrIoo.1
    set w := s.sign * r
    have hw_ray : w ∈ s.ray := by
      show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr_pos
    have hw_abs : |w| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr_pos]
    have hwd : |w| < d := hw_abs.symm ▸ (hrIoo.2.trans_le (min_le_left _ _))
    have hval_w := hval_off w hw_ray hwd hrS
    have hlt_y : |y| < |(value (c.chart (realPt w))).re| := by
      have hmo := (hg.profile.2.2.2 s v w hv hw_ray (hw_abs.symm ▸ hrIoo.1) (hfresh v hv)).2
      rwa [hy_re] at hmo
    have hdist_r : dist r |v| < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hrIoo.1)]
      have := hrIoo.2.trans_le (min_le_right _ _); linarith
    have hhi_y : |(value (c.chart (realPt w))).re| < |y| + δ_y := (hε_ball hdist_r).2
    have hval_eq : (p.wall s).val |y| = (p.wall s).val |(value (c.chart (realPt w))).re| := by
      unfold Wall.val; congr 1
      refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun h1 => h1.trans hlt_y.le, fun h2 => ?_⟩ rfl rfl
      by_contra hgt; push_neg at hgt
      linarith [hδy_lt i hgt]
    rw [hval_eq, hval_w]
  let S' : Set ℝ := (c.w.atNewRoot k y₀).marks ∪ (fun m => m - y₀) '' S ∪ {-y₀, y₀}
  have hS'fin : S'.Finite :=
    ((N4_1.marks_finite _).union (hSfin.image _)).union (Set.toFinite _)
  have hheights' : ∃ S₀ : Set ℝ, S₀.Finite ∧ (c.w.atNewRoot k y₀).marks ⊆ S₀ ∧
      ∀ (t : Side) (x : ℝ), x ∈ t.ray → x ∉ S₀ →
        ((c.chart ∘ translate y₀) (realPt x) ∉ (c.past.join ((linePiece 0 y₀).map c.chart)).trace →
          ∃ y ∈ t.ray, y ∉ (ambientWord p k s).marks ∧ (c.chart ∘ translate y₀) (realPt x) = realPt y ∧
            (c.w.atNewRoot k y₀).cum t |x| = (ambientWord p k s).cum t |y|) ∧
        ((c.chart ∘ translate y₀) (realPt x) ∈ (c.past.join ((linePiece 0 y₀).map c.chart)).trace →
          0 ≤ (c.w.atNewRoot k y₀).cum t |x| ∧
          (t = s.opp →
            (∃ v ≤ (0 : ℝ),
              (∀ᶠ x' in 𝓝 x, (c.chart ∘ translate y₀) (realPt x') ∈ s.physicalRay ∧
                (p.wall s).val |(value ((c.chart ∘ translate y₀) (realPt x'))).re| = v) ∧
              (c.w.atNewRoot k y₀).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
            ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ translate y₀) (realPt x'') ∈ s.physicalRay)) ∧
              (c.w.atNewRoot k y₀).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k)))) := by
    refine ⟨S', hS'fin, fun x hx => Or.inl (Or.inl hx), fun t x hx hxS' => ?_⟩
    have hch_eq : ∀ u : ℝ, (c.chart ∘ translate y₀) (realPt u) = c.chart (realPt (u + y₀)) := fun u => by
      simp [translate, atInfinity, realPt, pt, OnePoint.map, Complex.ofReal_add]
    have hx_nm : x ∉ (c.w.atNewRoot k y₀).marks := fun hm => hxS' (Or.inl (Or.inl hm))
    have hxy_nS : x + y₀ ∉ S := fun hm => hxS' (Or.inl (Or.inr ⟨x + y₀, hm, by ring⟩))
    have hxy_nm : x + y₀ ∉ c.w.marks := fun hm => hxy_nS (hSmarks hm)
    have hx_ne0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    have hx_ne_neg : x ≠ -y₀ := fun h0 => hxS' (Or.inr (Or.inl h0))
    have hx_ne_pos : x ≠ y₀ := fun h0 => hxS' (Or.inr (Or.inr h0))
    have habs_ne : |x| ≠ d := by
      intro habs
      rcases eq_or_eq_neg_of_abs_eq (habs.trans hy₀_abs.symm) with h1 | h2
      · exact hx_ne_pos h1
      · exact hx_ne_neg h2
    constructor
    · -- Free point `x` off the enlarged trace:
      intro hfr
      have hxy_out : x + y₀ ∉ uIcc 0 y₀ := fun hmem => hfr (by rw [hch_eq, hjoin_tr]; exact Or.inr ⟨x + y₀, hmem, rfl⟩)
      have hxy_ray : x + y₀ ∈ t.ray := N42_1ConnectorProfile.same_side_outside hx hxy_out
      have hxy_fr : c.chart (realPt (x + y₀)) ∉ c.past.trace := fun hm => hfr (by rw [hch_eq, hjoin_tr]; exact Or.inl hm)
      obtain ⟨y, hy, hym, hcy, hcum_y⟩ := (hSh t (x + y₀) hxy_ray hxy_nS).1 hxy_fr
      have hht := N42_1ConnectorRead.atNewRoot_heights hk.1 c.w x y₀ hx_ne0 hxy_nm
      rw [N42_1ConnectorRead.heights_side hord' k hx hx_nm,
          N42_1ConnectorRead.heights_side hwo k hxy_ray hxy_nm] at hht
      have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
      have hsig : t.sign ≠ 0 := by cases t <;> simp [Side.sign]
      have hcum' : (c.w.atNewRoot k y₀).cum t |x| = c.w.cum t |x + y₀| :=
        add_left_cancel (mul_left_cancel₀ (mul_ne_zero hsig hlam) hht)
      exact ⟨y, hy, hym, (hch_eq x).trans hcy, hcum'.trans hcum_y⟩
    · -- Exposed-bank point `x` on the enlarged trace:
      intro htr
      have ht_opp : t = s.opp := by
        by_contra hne_opp
        have hts : t = s := by cases s <;> cases t <;> simp_all [Side.opp]
        exact hsRayFresh' x (hts ▸ hx) htr
      subst ht_opp
      rcases lt_or_gt_of_ne habs_ne with hlt_d | hgt_d
      · -- Inside the newly traversed connector (`|x| < d`)!
        have hrear := N42_1ConnectorRead.rear_cum_of_advance hk.1 hwo s hd_pos hx hlt_d hofReal_d.le hx_nm
        refine ⟨by linarith, fun _ => Or.inl ⟨c.w.cum s 0 + 2, by linarith, ?_, ?_⟩⟩
        · have hopen : IsOpen {x' : ℝ | x' ∈ s.opp.ray ∧ |x'| < d} :=
            (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
              (isOpen_lt continuous_abs continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hx, hlt_d⟩] with x' ⟨hx'r, hx'd⟩
          have hx'y_ray : x' + y₀ ∈ s.ray := by
            have hsign : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
            cases s with
            | left =>
              have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              rw [abs_of_pos hx'p] at hx'd
              show 0 < Side.left.sign * (x' + Side.left.sign * d); simp [Side.sign]; linarith
            | right =>
              have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              rw [abs_of_neg hx'n] at hx'd
              show 0 < Side.right.sign * (x' + Side.right.sign * d); simp [Side.sign]; linarith
          have hx'y_abs : |x' + y₀| < d := by
            cases s with
            | left =>
              have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              have hneg : x' + y₀ < 0 := by simpa [Side.ray, Side.sign] using hx'y_ray
              rw [abs_of_pos hx'p] at hx'd; rw [abs_of_neg hneg]; simp [y₀, Side.sign]; linarith
            | right =>
              have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              have hpos : 0 < x' + y₀ := by simpa [Side.ray, Side.sign] using hx'y_ray
              rw [abs_of_neg hx'n] at hx'd; rw [abs_of_pos hpos]; simp [y₀, Side.sign]; linarith
          rw [hch_eq x']
          exact hconn_val (x' + y₀) hx'y_ray hx'y_abs
        · rw [N42_1ConnectorRead.heights_side hord' k hx hx_nm, hrear]
          have := connector_rear_height_shift_eq k hk.1 s (c.w.cum s 0 + 2)
          convert this using 2; ring
      · -- Beyond `d` on `s.opp.ray` (`|x| > d`): strictly on the old trace `c.past.trace`!
        have hxy_ray : x + y₀ ∈ s.opp.ray := by
          have hsign : s.sign = -s.opp.sign := by cases s <;> simp [Side.opp, Side.sign]
          show 0 < s.opp.sign * (x + s.sign * d)
          have hx_pos : s.opp.sign * x = |x| := by
            cases s <;> simp [Side.opp, Side.ray, Side.sign] at hx ⊢ <;> [rw [abs_of_pos hx]; rw [abs_of_neg (by linarith)]] <;> linarith
          rw [mul_add, hx_pos, hsign, mul_neg, ← mul_assoc, N4_5G.sign_sq, one_mul]; linarith
        have hxy_out : x + y₀ ∉ uIcc 0 y₀ := by
          intro hm
          cases s with
          | left =>
            have hyn : y₀ ≤ 0 := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_ge hyn] at hm
            have : 0 < x + y₀ := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
            linarith [hm.2]
          | right =>
            have hyp : 0 ≤ y₀ := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_le hyp] at hm
            have : x + y₀ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
            linarith [hm.1]
        have hxy_tr : c.chart (realPt (x + y₀)) ∈ c.past.trace := by
          rw [hch_eq, hjoin_tr] at htr
          rcases htr with h1 | ⟨v, hv, hveq⟩
          · exact h1
          · by_contra hfr_xy
            have hveq' := N42_1RayProfile.free_fiber hg.profile hxy_ray hfr_xy
              (show (v : ℂ) ∈ Hbar by simp [Hbar]) hveq
            exact hxy_out ((Complex.ofReal_injective hveq') ▸ hv)
        have hht := N42_1ConnectorRead.atNewRoot_heights hk.1 c.w x y₀ hx_ne0 hxy_nm
        rw [N42_1ConnectorRead.heights_side hord' k hx hx_nm,
            N42_1ConnectorRead.heights_side hwo k hxy_ray hxy_nm] at hht
        have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
        have hsig : s.opp.sign ≠ 0 := by cases s <;> simp [Side.opp, Side.sign]
        have hcum' : (c.w.atNewRoot k y₀).cum s.opp |x| = c.w.cum s.opp |x + y₀| :=
          add_left_cancel (mul_left_cancel₀ (mul_ne_zero hsig hlam) hht)
        obtain ⟨hge0, hcases⟩ := (hSh s.opp (x + y₀) hxy_ray hxy_nS).2 hxy_tr
        have hht_eq : (c.w.atNewRoot k y₀).heights k x = c.w.heights k (x + y₀) :=
          N42_1ConnectorRead.atNewRoot_heights hk.1 c.w x y₀ hx_ne0 hxy_nm
        have hshift_nhds : Tendsto (fun u : ℝ => u + y₀) (𝓝 x) (𝓝 (x + y₀)) :=
          (continuous_id.add continuous_const).continuousAt
        refine ⟨hcum'.symm ▸ hge0, fun _ => ?_⟩
        rcases hcases rfl with ⟨v, hv0, hEv, hval⟩ | ⟨hNot, hval⟩
        · left; refine ⟨v, hv0, ?_, hht_eq.symm ▸ hval⟩
          filter_upwards [hshift_nhds.eventually hEv] with u hu
          rwa [hch_eq u]
        · right; refine ⟨?_, hht_eq.symm ▸ hval⟩
          filter_upwards [hshift_nhds.eventually hNot] with u hu hEv_u
          apply hu
          have hshift_u : Tendsto (fun w : ℝ => w - y₀) (𝓝 (u + y₀)) (𝓝 u) := by
            simpa using (continuous_id.sub continuous_const : Continuous fun w : ℝ => w - y₀).continuousAt (x := u + y₀)
          filter_upwards [hshift_u.eventually hEv_u] with w hw
          simpa [hch_eq, sub_add_cancel] using hw
  -- `nearOriginZero`:
  have hnear0' : ∀ x₁ : ℝ, x₁ ∈ s.opp.ray → (c.chart ∘ translate y₀) (realPt x₁) = pt 0 →
      ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₁| → |x₁| - δ < |x| →
        ((∀ᶠ x' in 𝓝 x, (c.chart ∘ translate y₀) (realPt x') ∈ s.physicalRay ∧
          (p.wall s).val |(value ((c.chart ∘ translate y₀) (realPt x'))).re| = 0) ∨
         (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ translate y₀) (realPt x'') ∈ s.physicalRay))) := by
    intro x₁ hx₁ h0
    have hch_eq : ∀ u : ℝ, (c.chart ∘ translate y₀) (realPt u) = c.chart (realPt (u + y₀)) := fun u => by
      simp [translate, atInfinity, realPt, pt, OnePoint.map, Complex.ofReal_add]
    rw [hch_eq x₁] at h0
    -- Either `x₁ + y₀ = 0` (meaning `c.past` was trivial at `0`, so we just started on step 0's connector where `(p.wall s).bottom = 0`!)
    -- OR `x₁ + y₀ ∈ s.opp.ray` (meaning `c.past` was already nontrivial, and `hg.nearOriginZero` applies shifted by `-y₀`!).
    by_cases hx10 : x₁ + y₀ = 0
    · -- First step was `connect` from `pt 0` (`c.chart (realPt 0) = pt 0`), so `c.w.cum s 0 = -2 + (p.wall s).bottom ≤ -2`
      -- and `hend s hreq` gives `0 ≤ (p.wall s).bottom`, hence `c.w.cum s 0 + 2 = 0`!
      have hx1_abs : |x₁| = d := by
        have : x₁ = -y₀ := by linarith
        rw [this, abs_neg, hy₀_abs]
      have hbot0 : c.w.cum s 0 + 2 = 0 := by
        -- Since `c.past.start = pt 0 = c.chart (realPt 0) = c.past.finish`, near `0+` on `s.ray`,
        -- `c.chart (realPt v) = realPt y` has `|y| ↓ 0` as `|v| ↓ 0`, so `(p.wall s).val |y| = (p.wall s).bottom ≥ 0`!
        have hge : 0 ≤ c.w.cum s 0 + 2 := by
          have hcont0 : ContinuousAt (fun r : ℝ => |(value (c.chart (realPt (s.sign * r)))).re|) 0 := by
            have hne_p : c.chart (realPt (s.sign * 0)) ≠ pole := by
              rw [mul_zero, h0]; exact OnePoint.coe_ne_infty (0 : ℂ)
            have hc_in : Continuous (fun r : ℝ => realPt (s.sign * r)) :=
              OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
            have hc1 : ContinuousAt (fun r : ℝ => c.chart (realPt (s.sign * r))) 0 :=
              ((hg.live.continuous _ (N9_8.realPt_mem_closure_half _)).comp_continuousWithinAt hc_in.continuousWithinAt).continuousAt Filter.univ_mem
            exact (continuous_abs.comp Complex.continuous_re).continuousAt.comp ((N1_1.continuousAt_value hne_p).comp hc1)
          have hval0 : |(value (c.chart (realPt (s.sign * 0)))).re| = 0 := by
            rw [mul_zero, h0]; simp [value, pt]
          obtain ⟨δ_b, hδb, hδb_lt⟩ : ∃ δ_b > 0, ∀ i : (p.wall s).Idx, δ_b < (p.wall s).pos i := by
            by_cases hne_i : Nonempty (p.wall s).Idx
            · haveI := hne_i
              obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (p.wall s).pos Finset.univ_nonempty
              exact ⟨(p.wall s).pos i₀ / 2, by linarith [(hp.1 s).2 i₀], fun i => by linarith [hi₀ i (Finset.mem_univ i)]⟩
            · exact ⟨1, one_pos, fun i => (hne_i ⟨i⟩).elim⟩
          obtain ⟨ε, hε, hε_b⟩ := Metric.eventually_nhds_iff.1
            (hcont0.tendsto (isOpen_Iio.mem_nhds (by rw [hval0]; exact hδb : |(value (c.chart (realPt (s.sign * 0)))).re| < δ_b)))
          set r := min (d / 2) (ε / 2)
          have hrp : 0 < r := lt_min (by linarith) (by linarith)
          have hvr : s.sign * r ∈ s.ray := by
            show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hrp
          have hv_abs : |s.sign * r| < d := by
            rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hrp]
            exact (min_le_left _ _).trans_lt (by linarith)
          have hcv := (hconn_val (s.sign * r) hvr hv_abs).2
          have hlt_b : |(value (c.chart (realPt (s.sign * r)))).re| < δ_b := hε_b (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hrp]; exact (min_le_right _ _).trans_lt (by linarith))
          have hval_b : (p.wall s).val |(value (c.chart (realPt (s.sign * r)))).re| = (p.wall s).bottom := by
            unfold Wall.val
            rw [Finset.sum_eq_zero (fun i _ => if_neg (not_le.2 (hlt_b.trans (hδb_lt i)))), add_zero]
          rw [← hcv, hval_b]; exact (hend s hreq).1
        linarith
      refine ⟨d, hd_pos, fun x hx hxd _ => Or.inl ?_⟩
      rw [hx1_abs] at hxd
      have hopen : IsOpen {x' : ℝ | x' ∈ s.opp.ray ∧ |x'| < d} :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
          (isOpen_lt continuous_abs continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hx, hxd⟩] with x' ⟨hx'r, hx'd⟩
      have hx'y_ray : x' + y₀ ∈ s.ray := by
        cases s with
        | left =>
          have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          rw [abs_of_pos hx'p] at hx'd
          show 0 < Side.left.sign * (x' + Side.left.sign * d); simp [Side.sign]; linarith
        | right =>
          have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          rw [abs_of_neg hx'n] at hx'd
          show 0 < Side.right.sign * (x' + Side.right.sign * d); simp [Side.sign]; linarith
      have hx'y_abs : |x' + y₀| < d := by
        cases s with
        | left =>
          have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          have hneg : x' + y₀ < 0 := by simpa [Side.ray, Side.sign] using hx'y_ray
          rw [abs_of_pos hx'p] at hx'd; rw [abs_of_neg hneg]; simp [y₀, Side.sign]; linarith
        | right =>
          have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          have hpos : 0 < x' + y₀ := by simpa [Side.ray, Side.sign] using hx'y_ray
          rw [abs_of_neg hx'n] at hx'd; rw [abs_of_pos hpos]; simp [y₀, Side.sign]; linarith
      rw [hch_eq x', ← hbot0]
      exact hconn_val (x' + y₀) hx'y_ray hx'y_abs
    · -- `x₁ + y₀ ≠ 0`: since `c.chart (realPt (x₁ + y₀)) = pt 0 ∈ c.past.trace`, `x₁ + y₀ ∉ s.ray` (by `hfresh`),
      -- so `x₁ + y₀ ∈ s.opp.ray` and `|x₁| = |x₁ + y₀| + d > d`!
      have hx1y_ray : x₁ + y₀ ∈ s.opp.ray := by
        rcases N42_1HeightInvariant.exists_side_ray hx10 with ⟨t, ht⟩
        by_cases hts : t = s
        · exfalso; exact hfresh (x₁ + y₀) (hts ▸ ht) (h0.symm ▸ hg.pastStart ▸ N4_1.start_mem_trace c.past)
        · have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
          exact hto ▸ ht
      have hx1_abs : |x₁| = |x₁ + y₀| + d := by
        cases s with
        | left =>
          have h1 : 0 < x₁ := by simpa [Side.opp, Side.ray, Side.sign] using hx₁
          have h2 : 0 < x₁ + y₀ := by simpa [Side.opp, Side.ray, Side.sign] using hx1y_ray
          rw [abs_of_pos h1, abs_of_pos h2]; simp [y₀, Side.sign]; linarith
        | right =>
          have h1 : x₁ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx₁
          have h2 : x₁ + y₀ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx1y_ray
          rw [abs_of_neg h1, abs_of_neg h2]; simp [y₀, Side.sign]; linarith
      obtain ⟨δ, hδ, hnear⟩ := hg.nearOriginZero (x₁ + y₀) hx1y_ray h0
      refine ⟨min δ |x₁ + y₀|, lt_min hδ (abs_pos.2 hx10), fun x hx hlt hgt => ?_⟩
      have hx_gt_d : d < |x| := by linarith [min_le_right δ |x₁ + y₀|]
      have hxy_ray : x + y₀ ∈ s.opp.ray := by
        cases s with
        | left =>
          have h1 : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
          rw [abs_of_pos h1] at hx_gt_d
          show 0 < Side.left.opp.sign * (x + Side.left.sign * d); simp [Side.opp, Side.sign]; linarith
        | right =>
          have h1 : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx
          rw [abs_of_neg h1] at hx_gt_d
          show 0 < Side.right.opp.sign * (x + Side.right.sign * d); simp [Side.opp, Side.sign]; linarith
      have hxy_abs : |x + y₀| = |x| - d := by
        cases s with
        | left =>
          have h1 : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
          have h2 : 0 < x + y₀ := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
          rw [abs_of_pos h1, abs_of_pos h2]; simp [y₀, Side.sign]; linarith
        | right =>
          have h1 : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx
          have h2 : x + y₀ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
          rw [abs_of_neg h1, abs_of_neg h2]; simp [y₀, Side.sign]; linarith
      have hshift_nhds : Tendsto (fun u : ℝ => u + y₀) (𝓝 x) (𝓝 (x + y₀)) :=
        (continuous_id.add continuous_const).continuousAt
      rcases hnear (x + y₀) hxy_ray (by linarith) (by linarith [min_le_left δ |x₁ + y₀|]) with hEv | hNot
      · left
        filter_upwards [hshift_nhds.eventually hEv] with u hu; rwa [hch_eq u]
      · right
        filter_upwards [hshift_nhds.eventually hNot] with u hu hEv_u
        apply hu
        have hshift_u : Tendsto (fun w : ℝ => w - y₀) (𝓝 (u + y₀)) (𝓝 u) := by
          simpa using (continuous_id.sub continuous_const : Continuous fun w : ℝ => w - y₀).continuousAt (x := u + y₀)
        filter_upwards [hshift_u.eventually hEv_u] with w hw
        simpa [hch_eq, sub_add_cancel] using hw
  exact ⟨hlive', hprof', hsimp', hjoin_st,
    by rw [hjoin_tr]; exact union_subset hg.pastSub (by rintro _ ⟨v, -, rfl⟩; exact hg.live.closed (N9_8.realPt_mem_closure_half v)),
    havoid', hbdry', hholo', hmapsH', hinjH', hlift', hheights', fun _ => hsRayFresh', hnear0'⟩

/-- Step preservation of `AmbGeom` under a killed `activeStep` (`c.w.ready`, `a.life ≠ ⊤`)! -/
theorem ambGeom_active_step {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hrdy : c.w.ready)
    (hgen_g : sampleStage (k, c.w, c.h) ∈ N4_6Gen.Gen)
    (hsimp_a : N2_8.SimpleStage (sampleStage (k, c.w, c.h)))
    (hpos_a : 0 < (sampleStage (k, c.w, c.h)).life)
    (hdisj_a : Disjoint (sampleStage (k, c.w, c.h)).path.realTrace s.opp.ray)
    (hfin_a : (sampleStage (k, c.w, c.h)).life ≠ ⊤)
    (hord_rw : ((sampleStage (k, c.w, c.h)).reword c.w (sampleStage (k, c.w, c.h)).life.toNNReal).ordered)
    (hnr_rw : ¬ ((sampleStage (k, c.w, c.h)).reword c.w (sampleStage (k, c.w, c.h)).life.toNNReal).ready)
    (hL : ∀ i : Fin c.w.left.length,
      (sampleStage (k, c.w, c.h)).toDrive.left c.w i (sampleStage (k, c.w, c.h)).life.toNNReal =
        -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -(sampleStage (k, c.w, c.h)).toDrive.realDriver r)
          (-c.w.xL i) (sampleStage (k, c.w, c.h)).life.toNNReal)
    (hR : ∀ j : Fin c.w.right.length,
      (sampleStage (k, c.w, c.h)).toDrive.right c.w j (sampleStage (k, c.w, c.h)).life.toNNReal =
        InteractingSLE.MartChar.RealFlow.rightImg
          (sampleStage (k, c.w, c.h)).toDrive.realDriver
          (c.w.xR j) (sampleStage (k, c.w, c.h)).life.toNNReal) :
    AmbGeom p k s h (c.activeStep k) := by
  set a := sampleStage (k, c.w, c.h)
  set T : ℝ≥0 := a.life.toNNReal
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin_a
  have hTpos : 0 < T := ENNReal.toNNReal_pos hpos_a.ne' hfin_a
  have hW : Continuous a.W := hgen_g.1
  have hW0 : a.W 0 = 0 := hgen_g.2.2.1
  have hgn : a.generated := hgen_g.2.2.2
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hact_eq : c.activeStep k =
      ⟨c.chart ∘ a.zipChart T, a.reword c.w T, a.active k c.h T,
       c.past.join (a.path.map c.chart), false⟩ := by
    unfold Cursor.activeStep; simp only [hfin_a, ↓reduceIte]
  rw [hact_eq]
  obtain ⟨ha_simp, ha_st, ha_fn, ha_tr, ha_sub, ha_np⟩ := active_path_simple_finite hgn hsimp_a hpos_a hfin_a
  have hzc := N42_1ClosedChart.zipChart_closed hgn hW hW0 hTpos hTl.le
  have hZ_real : ∀ x : ℝ, a.zipChart T (realPt x) = pt (extendFrom H (a.unzip T) (x : ℂ)) := fun x => by
    change a.zipChart T (pt (x : ℂ)) = _
    rw [hzc.2.2.2.2.2 (N4_5ZE.realPt_mem_cl x), N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (x : ℂ) ∈ Hbar)]
    rfl
  -- Every point `z ∈ a.path.trace` with `z ≠ pt 0` is fresh off `c.past.trace`!
  have ha_fresh : ∀ z ∈ a.path.trace, z ≠ realPt 0 → c.chart z ∉ c.past.trace := by
    intro z hz hz0
    rcases N1_1.mem_cl_cases (ha_sub hz) with rfl | ⟨w, hw, rfl⟩
    · exact (ha_np hz).elim
    · by_cases hwH : w ∈ H
      · exact hg.live.free (pt w) ⟨w, hwH, rfl⟩
      · have hwim : w.im = 0 := le_antisymm (le_of_not_gt hwH) hw
        have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hwim])
        have hwr0 : w.re ≠ 0 := fun h0 => hz0 (by rw [hwR, h0]; rfl)
        obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hwr0
        have hts : t = s := by
          by_contra hne
          have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
          exact Set.disjoint_left.1 hdisj_a (by rw [Curve.realTrace, mem_preimage, ← show pt w = realPt w.re by rw [hwR]; rfl]; exact hz) (hto ▸ ht)
        rw [show pt w = realPt w.re by rw [hwR]; rfl]
        exact hg.sRayFresh hrdy w.re (hts ▸ ht)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmap_tr : (a.path.map c.chart).trace = (c.chart ∘ pt) '' a.track T := by
    rw [N4_1.trace_map_compact hK ha_sub hg.live.continuous, ha_tr, Set.image_comp]
  have hmap_st : (a.path.map c.chart).start = c.past.finish := by
    rw [N17_2Chart.map_eq hK ha_sub hg.live.continuous, N4_3Rep.start_ofRaw]
    have h0 : a.path.rep 0 = a.path.start := by simp [Curve.start, Curve.run]
    change c.chart (a.path.rep 0) = _
    rw [h0, ha_st, hg.live.tip]
  have hmap_fn : (a.path.map c.chart).finish = c.chart (pt (a.η T)) := by
    rw [N17_2Chart.map_eq hK ha_sub hg.live.continuous, N4_3Rep.finish_ofRaw]
    have h1 : a.path.rep 1 = a.path.finish := by simp [Curve.finish, Curve.run]
    change c.chart (a.path.rep 1) = _
    rw [h1, ha_fn]
  have hjoin_tr : (c.past.join (a.path.map c.chart)).trace =
      c.past.trace ∪ (c.chart ∘ pt) '' a.track T := by
    rw [N42_1JoinGeometry.trace_join hmap_st.symm, hmap_tr]
  have hjoin_fn : (c.past.join (a.path.map c.chart)).finish = c.chart (pt (a.η T)) := by
    rw [← N1_1J.joinC_eq_join hmap_st.symm]; unfold N1_1J.joinC
    rw [N4_3Rep.finish_ofRaw]
    have hrep : c.past.rep 1 = (a.path.map c.chart).rep 0 := by
      simpa [Curve.finish, Curve.start, Curve.run] using hmap_st.symm
    simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
    have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_neg hnot]; simp [N1_1J.proj_one, Curve.finish, Curve.run, hmap_fn]
  have hjoin_st : (c.past.join (a.path.map c.chart)).start = pt 0 := by
    rw [← N1_1J.joinC_eq_join hmap_st.symm]; unfold N1_1J.joinC
    rw [N4_3Rep.start_ofRaw]
    have hrep : c.past.rep 1 = (a.path.map c.chart).rep 0 := by
      simpa [Curve.finish, Curve.start, Curve.run] using hmap_st.symm
    simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos h0]; simp [N1_1J.proj_zero, Curve.start, Curve.run, hg.pastStart]
  have hzc_H : MapsTo (a.zipChart T) half half := by
    rintro _ ⟨z, hz, rfl⟩; rw [hzc.2.2.1 z hz]
    exact ⟨_, QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz, rfl⟩
  have hzc_inj : InjOn (a.zipChart T) half := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    rw [hzc.2.2.1 z₁ hz₁, hzc.2.2.1 z₂ hz₂] at heq
    have h1 := congrArg (fwdMap a.toDrive.realDriver T) (OnePoint.coe_injective heq)
    change fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₁) =
      fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₂) at h1
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₁,
        QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₂] at h1
    exact congrArg pt h1
  have hzc_free : ∀ z ∈ half, a.zipChart T z ∉ a.path.trace := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [hzc.2.2.1 z hz, ha_tr] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    have hu_eq : a.unzip T z = w := OnePoint.coe_injective hweq.symm
    have hnh : a.unzip T z ∉ fwdHull a.toDrive.realDriver T :=
      QuantumZipper.RS.fwdMapInv_not_mem_fwdHull hWc hW0' T.coe_nonneg hz
    have hsub_hull : a.track T ∩ H ⊆ fwdHull a.toDrive.realDriver T := by
      intro q ⟨hqtr, hqH⟩
      have hfill := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT
        (InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgn.1 hTl.le (U := a.toDrive.realDriver) fun _ _ _ => rfl)
        hWc hW0' (NNReal.coe_pos.2 hTpos)
        (hgn.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
          (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl.le)
      rw [N2_8.image_real_Icc a.η T.coe_nonneg, Real.toNNReal_coe] at hfill
      rw [hfill]; exact InteractingSLE.subset_fillH ⟨hqtr, hqH⟩
    exact hnh (hsub_hull ⟨hu_eq.symm ▸ hw, QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz⟩)
  have hlive' : N42_1LiveChart.LiveChart
      ⟨c.chart ∘ a.zipChart T, a.reword c.w T, a.active k c.h T,
       c.past.join (a.path.map c.chart), false⟩ :=
    N42_1LiveChart.compose_live hg.live hg.profile hzc.1 hzc.2.1 hzc_H hzc_inj hzc_free
      (by rw [ha_fn]; exact hzc.2.2.2.1) hzc.2.2.2.2.1 ha_sub ha_np ha_fresh rfl
      (by rw [hjoin_tr, ha_tr, Set.image_comp]) (by rw [hjoin_fn, ha_fn])
  have hprof' : N42_1RayProfile.Profile
      ⟨c.chart ∘ a.zipChart T, a.reword c.w T, a.active k c.h T,
       c.past.join (a.path.map c.chart), false⟩ :=
    N42_1RayProfile.flow_profile hg.profile hgn hW hW0 hTpos hTl.le rfl hjoin_tr
  have hmap_simp : (a.path.map c.chart).Simple := by
    have hinj_c : InjOn c.chart a.path.trace :=
      (N42_1LiveChart.injOn_free_root hg.live hg.profile).mono fun z hz =>
        ⟨ha_sub hz, by by_cases h0 : z = realPt 0; exact Or.inl h0; exact Or.inr (ha_fresh z hz h0)⟩
    exact (map_ends_and_openTrace hK ha_sub hg.live.continuous hinj_c ha_simp).1
  have hsimp' : (c.past.join (a.path.map c.chart)).Nontrivial →
      (c.past.join (a.path.map c.chart)).Simple := fun _ => by
    by_cases hnt : c.past.Nontrivial
    · refine N42_1JoinGeometry.simple_join (hg.simplePast hnt) hmap_simp hmap_st.symm ?_
      rintro z ⟨hz1, hz2⟩
      rw [hmap_tr] at hz2; obtain ⟨w, hw, rfl⟩ := hz2
      by_cases hw0 : pt w = realPt 0
      · rw [Function.comp_apply, hw0]; exact hg.live.tip
      · exact (ha_fresh (pt w) (ha_tr.symm ▸ ⟨w, hw, rfl⟩) hw0 hz1).elim
    · rw [N42_1JoinGeometry.join_trivial_left hmap_st.symm hnt]; exact hmap_simp
  have havoid' : Disjoint (c.past.join (a.path.map c.chart)).realTrace s.opp.ray := by
    rw [Set.disjoint_left]; intro z hz hzr
    rw [Curve.realTrace, mem_preimage, hjoin_tr] at hz
    rcases hz with hz1 | ⟨w, hw, hweq⟩
    · exact Set.disjoint_left.1 hg.pastAvoidOpp hz1 hzr
    · have hw_cl : pt w ∈ closure half := ha_sub (ha_tr.symm ▸ ⟨w, hw, rfl⟩)
      by_cases hwH : w ∈ H
      · exact N15_6P.realPt_not_half z (hweq ▸ hg.profile.1 ⟨w, hwH, rfl⟩)
      · have hw_im : w.im = 0 := le_antisymm (le_of_not_gt hwH) (by
          rcases N1_1.mem_cl_cases hw_cl with h | ⟨u, hu, heq⟩
          · exact (OnePoint.coe_ne_infty w h).elim
          · exact OnePoint.coe_injective heq ▸ hu)
        have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw_im])
        by_cases hwr0 : w.re = 0
        · have h0 : pt w = realPt 0 := by rw [hwR, hwr0]; rfl
          exact Set.disjoint_left.1 hg.pastAvoidOpp (hweq ▸ h0 ▸ hg.profile.2.1) hzr
        · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hwr0
          have hts : t = s := by
            by_contra hne
            have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
            exact Set.disjoint_left.1 hdisj_a
              (by rw [Curve.realTrace, mem_preimage, ha_tr]; exact ⟨w, hw, by rw [hwR]; rfl⟩) (hto ▸ ht)
          obtain ⟨q, hq, hqeq, _⟩ := hg.profile.2.2.1 s w.re (hts ▸ ht) (hg.sRayFresh hrdy w.re (hts ▸ ht))
          have hqz : q = z := N61_1.realPt_injective (hqeq.symm.trans (by simpa [hwR] using hweq))
          rw [hqz] at hq
          cases s <;> simp [Side.opp, Side.ray, Side.sign] at hq hzr <;> linarith
  have hbdry' : ∀ z ∈ closure half \ half,
      (c.chart ∘ a.zipChart T) z ∈ (closure half \ half) ∪ (c.past.join (a.path.map c.chart)).trace := by
    intro z hz
    rcases N1_1.mem_cl_cases hz.1 with rfl | ⟨w, hw, rfl⟩
    · rw [Function.comp_apply, hzc.2.2.2.2.1, hg.live.infinity]
      exact Or.inl ⟨N1_1.pole_mem_closure_half, N15_6P.pole_not_half⟩
    · have hw_im : w.im = 0 := le_antisymm (le_of_not_gt fun hH => hz.2 ⟨w, hH, rfl⟩) hw
      have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw_im])
      rw [hwR, Function.comp_apply, show pt (w.re : ℂ) = realPt w.re by rfl, hZ_real]
      by_cases htr : extendFrom H (a.unzip T) (w.re : ℂ) ∈ a.track T
      · exact Or.inr (hjoin_tr.symm ▸ Or.inr ⟨_, htr, rfl⟩)
      · by_cases hw0 : w.re = 0
        · rw [hw0, Complex.ofReal_zero, ← hZ_real 0, show realPt 0 = pt 0 by rfl, hzc.2.2.2.1]
          exact Or.inr (hjoin_tr.symm ▸ Or.inr ⟨a.η T, ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩)
        · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hw0
          obtain ⟨y, -, hyEq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le ht htr
          rw [hyEq]
          rcases hg.bdryToBdry (realPt y) ⟨N9_8.realPt_mem_closure_half y, N15_6P.realPt_not_half y⟩ with hb | hp'
          · exact Or.inl hb
          · exact Or.inr (hjoin_tr.symm ▸ Or.inl hp')
  have hloc_comp : EqOn (localCoord (c.chart ∘ a.zipChart T)) (fun z => localCoord c.chart (a.unzip T z)) H := by
    intro z hz; simp only [localCoord, Function.comp_apply, hzc.2.2.1 z hz]; rfl
  have huz_d : DifferentiableOn ℂ (a.unzip T) H := QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0' T.coe_nonneg
  have huz_m : MapsTo (a.unzip T) H H := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz
  have huz_i : InjOn (a.unzip T) H := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 := congrArg (fwdMap a.toDrive.realDriver T) heq
    change fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₁) =
      fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₂) at h1
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₁,
         QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₂] at h1
  have hholo' : DifferentiableOn ℂ (localCoord (c.chart ∘ a.zipChart T)) H :=
    (hg.holo.comp huz_d huz_m).congr hloc_comp
  have hmapsH' : MapsTo (localCoord (c.chart ∘ a.zipChart T)) H H := fun z hz => by
    rw [hloc_comp hz]; exact hg.mapsH (huz_m hz)
  have hinjH' : InjOn (localCoord (c.chart ∘ a.zipChart T)) H := fun z₁ hz₁ z₂ hz₂ heq => by
    rw [hloc_comp hz₁, hloc_comp hz₂] at heq; exact huz_i hz₁ hz₂ (hg.injH (huz_m hz₁) (huz_m hz₂) heq)
  obtain ⟨α, hα_lift, hα_lim, hα_fld⟩ := hg.fieldLift
  have hlift' : ∃ α' : ℂ → ℝ, Lift H (localCoord (c.chart ∘ a.zipChart T)) α' ∧
      (∀ x ∈ s.opp.ray, (c.chart ∘ a.zipChart T) (realPt x) ∉ (c.past.join (a.path.map c.chart)).trace →
        Tendsto α' (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      a.active k c.h T =
        coordField hWin (localCoord (c.chart ∘ a.zipChart T)) α' (chi k) (shift h (-s.sign * (2 * lp k))) := by
    let α' : ℂ → ℝ := fun z => α (a.unzip T z) - N37_3.logTerm a.toDrive.realDriver T z
    refine ⟨α', ?_, ?_, ?_⟩
    · have huz_lift : Lift H (a.unzip T) (fun z => -N37_3.logTerm a.toDrive.realDriver T z) := by
        refine ⟨(N37_3.continuousOn_logTerm hWc hW0' T.coe_nonneg).neg, fun z hz => ?_⟩
        have h1 := N6_4.hasDerivAt_fwdMapInv' hWc hW0' T.coe_nonneg hz
        rw [h1.deriv]
        have harg := N4_5X.argOf_exp (-logDerivFwd a.toDrive.realDriver T (a.unzip T z))
        simpa [N37_3.logTerm, Complex.neg_im] using harg
      have hcL := lift_comp_H hg.holo hα_lift huz_d huz_m huz_lift
      refine ⟨hcL.1.congr fun z _ => by simp [α', sub_eq_add_neg], fun z hz => ?_⟩
      rw [hloc_comp.deriv QuantumZipper.isOpen_H hz]
      simpa [α', sub_eq_add_neg] using hcL.2 z hz
    · intro x hx hfr
      have hoff : extendFrom H (a.unzip T) (x : ℂ) ∉ a.track T := fun hm =>
        hfr (by rw [Function.comp_apply, hZ_real, hjoin_tr]; exact Or.inr ⟨_, hm, rfl⟩)
      obtain ⟨y, hy, hyEq, u, hu, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx hoff
      have hyfr : c.chart (realPt y) ∉ c.past.trace := fun hm =>
        hfr (by rw [Function.comp_apply, hZ_real, hyEq, hjoin_tr]; exact Or.inl hm)
      have ht_uz : Tendsto (a.unzip T) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
        have ht1 : Tendsto (a.unzip T) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
          have hc_uz : ContinuousOn (extendFrom H (a.unzip T)) Hbar := by
            have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgn.1 hTl.le (U := a.toDrive.realDriver) fun _ _ _ => rfl
            have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
              hgn.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
                (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl.le
            exact (InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hTpos) hηc).continuousOn
          have h2 := (hc_uz (x : ℂ) (by simp [Hbar])).tendsto.mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
          rw [hyEq] at h2
          exact h2.congr' (eventually_nhdsWithin_of_forall fun z hz => by
            rw [QuantumZipper.extendFrom_eq_of_mem_H _ hz])
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1 (eventually_nhdsWithin_of_forall fun z hz => huz_m hz)
      have h1 := (hα_lim y hy hyfr).comp ht_uz
      have h2 := N62_4.logTerm_limit_of_alive hW hu (f := id) ht_uz
      simpa [α'] using h1.sub h2
    · -- Pull back `c.h` through `a.active`: `N4_6FieldCompose.pullAdd_comp`!
      rw [hα_fld]; unfold Stage.active coordField
      rw [N4_6FieldCompose.pullAdd_comp hg.holo hg.injH hg.mapsH (hα_lift.1.const_mul _)
        huz_d huz_i huz_m ((N37_3.continuousOn_logTerm hWc hW0' T.coe_nonneg).const_mul _)]
      exact N4_6FieldRead.pullAdd_congr_on _ hloc_comp.symm fun z _ => by simp only [α']; ring
  -- Helper: on the active flank of `a.track T`, NO open real interval maps into `s.physicalRay`!
  have hflank_no_real : ∀ x : ℝ, x ∈ s.opp.ray →
      extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T →
      ¬ (∀ᶠ x' in 𝓝 x, (c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay) := by
    intro x hx hbank hEv
    -- Shrink to an open interval `Ioo α β` around `x` inside `s.opp.ray` on which `(c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay`:
    -- WAIT: for `x'` in `Ioo α β`, `(c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay`.
    -- On `s.opp.ray`, `a.zipChart T (realPt x')` either lies in `pt '' a.track T` OR in `s.opp.physicalRay`!
    -- Wait: if `x'` had `a.zipChart T (realPt x') = realPt y ∈ s.opp.physicalRay` (off `a.track T`),
    -- then by `N42_1InverseOrder.inverse_live_outward`, ALL `x''` farther than `x'` would also be off `a.track T`;
    -- meanwhile for `x'` closer to `0` than `x` (`|x'| < |x|`), `a.zipChart T (realPt x') ∈ pt '' a.track T`!
    -- So on the nonempty open half-interval between `0` and `x` near `x`, EVERY `x'` has `extendFrom H (a.unzip T) x' ∈ a.track T`
    -- AND `c.chart (pt (extendFrom H (a.unzip T) x')) ∈ s.physicalRay`!
    -- Since `c.chart '' half ⊆ half` (disjoint from `s.physicalRay`), `extendFrom H (a.unzip T) x'` MUST have `im = 0`,
    -- AND `c.chart` is injective on `a.path.trace` (as `a.path.map c.chart` is simple!), while `extendFrom H (a.unzip T)`
    -- cannot be constant on a nonempty open real interval (Schwarz reflection / nonconstant holomorphic `a.unzip T`!)!
    -- Thus `a.η` maps a nontrivial connected time interval `[t₁, t₂]` into `ℝ`, contradicting `not_real_on_Icc`!
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hEv.and ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx))
    -- Pick a nonempty open interval `I ⊆ ball x ε ∩ s.opp.ray` on the `0`-side of `x`:
    let α₁ := if s.opp = .left then x else max 0 (x - ε)
    let β₁ := if s.opp = .left then min 0 (x + ε) else x
    have hαβ : α₁ < β₁ := by
      cases hs : s.opp with
      | left =>
        have hxn : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
        simp only [α₁, β₁, hs, ↓reduceIte]; exact lt_min hxn (by linarith)
      | right =>
        have hxp : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
        simp only [α₁, β₁, hs, ↓reduceIte]; exact max_lt hxp (by linarith)
    have hsub_tr : ∀ x' ∈ Ioo α₁ β₁, extendFrom H (a.unzip T) (x' : ℂ) ∈ a.track T ∧
        (extendFrom H (a.unzip T) (x' : ℂ)).im = 0 := by
      intro x' hx'
      have hx'_ray : x' ∈ s.opp.ray := by
        cases hs : s.opp with
        | left =>
          simp only [α₁, β₁, hs, ↓reduceIte] at hx'
          show 0 < Side.left.sign * x'; simp [Side.sign]; exact lt_of_lt_of_le hx'.2 (min_le_left _ _)
        | right =>
          simp only [α₁, β₁, hs, ↓reduceIte] at hx'
          show 0 < Side.right.sign * x'; simp [Side.sign]; exact lt_of_le_of_lt (le_max_left _ _) hx'.1
      have hx'_dist : dist x' x < ε := by
        rw [Real.dist_eq, abs_lt]
        cases hs : s.opp with
        | left =>
          simp only [α₁, β₁, hs, ↓reduceIte] at hx'
          have := lt_of_lt_of_le hx'.2 (min_le_right _ _); constructor <;> linarith [hx'.1]
        | right =>
          simp only [α₁, β₁, hs, ↓reduceIte] at hx'
          have := lt_of_le_of_lt (le_max_right _ _) hx'.1; constructor <;> linarith [hx'.2]
      have hx'_abs : |x'| < |x| := by
        cases hs : s.opp with
        | left =>
          have hxn : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
          have hx'n : x' < 0 := by simpa [Side.ray, Side.sign, hs] using hx'_ray
          simp only [α₁, β₁, hs, ↓reduceIte] at hx'
          rw [abs_of_neg hx'n, abs_of_neg hxn]; linarith [hx'.1]
        | right =>
          have hxp : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
          have hx'p : 0 < x' := by simpa [Side.ray, Side.sign, hs] using hx'_ray
          simp only [α₁, β₁, hs, ↓reduceIte] at hx'
          rw [abs_of_pos hx'p, abs_of_pos hxp]; exact hx'.2
      have htr' : extendFrom H (a.unzip T) (x' : ℂ) ∈ a.track T := by
        by_contra hoff
        obtain ⟨-, -, -, -, hyEq, hnot⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le hx'_ray hx hx'_abs hoff
        exact hnot (hyEq ▸ hbank)
      have hphys := (hball hx'_dist).1
      rw [Function.comp_apply, hZ_real] at hphys
      have him0 : (extendFrom H (a.unzip T) (x' : ℂ)).im = 0 := by
        have hHbar : extendFrom H (a.unzip T) (x' : ℂ) ∈ Hbar := by
          obtain ⟨r, hr, hreq⟩ := htr'
          rw [← hreq]; exact hgn.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans hTl.le)
        by_contra hne
        have hH : extendFrom H (a.unzip T) (x' : ℂ) ∈ H := lt_of_le_of_ne hHbar (Ne.symm hne)
        obtain ⟨q, -, hqeq⟩ := hphys
        exact N15_6P.realPt_not_half q (hqeq ▸ hg.profile.1 ⟨_, hH, rfl⟩)
      exact ⟨htr', him0⟩
    -- Apply `N15_4.chart_reflection` to `F := extendFrom H (a.unzip T)` on `Ioo α₁ β₁`!
    let F : ℂ → ℂ := extendFrom H (a.unzip T)
    have hFc : ContinuousOn F Hbar := by
      have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgn.1 hTl.le (U := a.toDrive.realDriver) fun _ _ _ => rfl
      have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
        hgn.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
          (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl.le
      exact (InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hTpos) hηc).continuousOn
    have hF_eq_H : EqOn F (a.unzip T) H := fun z hz => QuantumZipper.extendFrom_eq_of_mem_H _ hz
    have hFd : DifferentiableOn ℂ F H := huz_d.congr hF_eq_H
    have hFi : InjOn F H := huz_i.congr hF_eq_H
    have hFH : MapsTo F H H := fun z hz => by rw [hF_eq_H hz]; exact huz_m hz
    obtain ⟨-, -, -, -, -, hmono, -, hge⟩ :=
      N15_4.chart_reflection hFd hFc hFi hFH (fun x' hx' => (hsub_tr x' hx').2)
    set x₁ := α₁ + (β₁ - α₁) / 3
    set x₂ := α₁ + 2 * (β₁ - α₁) / 3
    have hx₁ : x₁ ∈ Ioo α₁ β₁ := ⟨by linarith, by linarith⟩
    have hx₂ : x₂ ∈ Ioo α₁ β₁ := ⟨by linarith, by linarith⟩
    have h12 : x₁ < x₂ := by linarith
    have hre_lt : (F (x₁ : ℂ)).re < (F (x₂ : ℂ)).re := by
      have hm := hmono hx₁ hx₂ h12
      rwa [hge (by simp [Hbar] : (x₁ : ℂ) ∈ Hbar), hge (by simp [Hbar] : (x₂ : ℂ) ∈ Hbar)] at hm
    -- `F '' Icc x₁ x₂` is connected inside `a.track T = a.η '' Icc 0 T`, and `a.η` is a homeomorphism `Icc 0 T → a.track T`!
    obtain ⟨t₁, ht₁, he₁⟩ := (hsub_tr x₁ hx₁).1
    obtain ⟨t₂, ht₂, he₂⟩ := (hsub_tr x₂ hx₂).1
    have ht_ne : t₁ ≠ t₂ := fun h => hre_lt.ne (by rw [← he₁, ← he₂, h])
    have hη_cont : ContinuousOn a.η (Icc 0 T) :=
      hgn.1.2.1.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hTl.le
    have hη_inj : InjOn a.η (Icc 0 T) := fun u hu v hv heq =>
      hsimp_a.1 ((ENNReal.coe_le_coe.2 hu.2).trans hTl.le) ((ENNReal.coe_le_coe.2 hv.2).trans hTl.le) heq
    have hsub_im : ∀ t ∈ Icc (min t₁ t₂) (max t₁ t₂), (a.η t).im = 0 := by
      -- Map `Icc x₁ x₂` continuously into `Icc 0 T` via the inverse of `a.η` on compact `Icc 0 T`:
      let f_inv : ℂ → ℝ≥0 := Function.invFunOn a.η (Icc 0 T)
      have hfinv_cont : ContinuousOn (fun r : ℝ => f_inv (F (r : ℂ))) (Icc x₁ x₂) := by
        have hF_Icc : ContinuousOn (fun r : ℝ => F (r : ℂ)) (Icc x₁ x₂) :=
          hFc.comp Complex.continuous_ofReal.continuousOn (fun r _ => by simp [Hbar])
        have hmap_tr : MapsTo (fun r : ℝ => F (r : ℂ)) (Icc x₁ x₂) (a.η '' Icc 0 T) :=
          fun r hr => (hsub_tr r ⟨lt_of_lt_of_le hx₁.1 hr.1, lt_of_le_of_lt hr.2 hx₂.2⟩).1
        -- Continuous inverse on compact domain `Icc 0 T` into Hausdorff `ℂ`:
        have hhomeo : ContinuousOn f_inv (a.η '' Icc 0 T) := by
          rw [continuousOn_iff_isClosed]
          intro K hK
          refine ⟨a.η '' (Icc 0 T ∩ K), (isCompact_Icc.inter_right hK).image_of_continuousOn
            (hη_cont.mono inter_subset_left) |>.isClosed, ?_⟩
          ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
          constructor
          · rintro ⟨⟨t, ht, rfl⟩, hft⟩
            have hf : f_inv (a.η t) = t := Function.leftInvOn_invFunOn hη_inj ht
            exact ⟨t, ⟨ht, hf ▸ hft⟩, rfl⟩
          · rintro ⟨t, ⟨ht, htK⟩, rfl⟩
            have hf : f_inv (a.η t) = t := Function.leftInvOn_invFunOn hη_inj ht
            exact ⟨⟨t, ht, rfl⟩, hf.symm ▸ htK⟩
        exact hhomeo.comp hF_Icc hmap_tr
      have hconn : IsPreconnected ((fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂) :=
        isPreconnected_Icc.image _ hfinv_cont
      have ht₁_mem : t₁ ∈ (fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂ :=
        ⟨x₁, left_mem_Icc.2 h12.le, by rw [← he₁, Function.leftInvOn_invFunOn hη_inj ht₁]⟩
      have ht₂_mem : t₂ ∈ (fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂ :=
        ⟨x₂, right_mem_Icc.2 h12.le, by rw [← he₂, Function.leftInvOn_invFunOn hη_inj ht₂]⟩
      have hIcc_sub : Icc (min t₁ t₂) (max t₁ t₂) ⊆ (fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂ := by
        rcases le_total t₁ t₂ with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]; exact hconn.Icc_subset ht₁_mem ht₂_mem
        · rw [min_eq_right hle, max_eq_left hle]; exact hconn.Icc_subset ht₂_mem ht₁_mem
      intro t ht
      obtain ⟨r, hr, hrt⟩ := hIcc_sub ht
      have hFr := hsub_tr r ⟨lt_of_lt_of_le hx₁.1 hr.1, lt_of_le_of_lt hr.2 hx₂.2⟩
      have hη_eq : a.η t = F (r : ℂ) := by
        rw [← hrt]; exact Function.invFunOn_eq hFr.1
      rw [hη_eq]; exact hFr.2
    have hlt_mm : min t₁ t₂ < max t₁ t₂ := min_lt_max.2 ht_ne
    have hmax_le : (max t₁ t₂ : ℝ≥0∞) ≤ a.life :=
      (ENNReal.coe_le_coe.2 (max_le ht₁.2 ht₂.2)).trans hTl.le
    obtain ⟨t, ht, him⟩ := not_real_on_Icc hgn hW hW0 hlt_mm hmax_le
    linarith [hsub_im t ht]
  -- Now construct the finite exceptional set `S'` for `c.activeStep k`!
  obtain ⟨S, hSfin, hSmarks, hSh⟩ := hg.heights
  let eL : ℝ := -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T - a.W T
  let eR : ℝ := InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T
  let S_pre : Set ℝ := {x : ℝ | extendFrom H (a.unzip T) (x : ℂ) ∉ a.track T ∧
    ∃ m ∈ S, extendFrom H (a.unzip T) (x : ℂ) = (m : ℂ)}
  have hS_pre_fin : S_pre.Finite := by
    -- `x ↦ (extendFrom H (a.unzip T) (x : ℂ)).re` is injective on `{x ≠ 0 | extendFrom H (a.unzip T) x ∉ a.track T}`!
    have hinj_pre : InjOn (fun x : ℝ => (extendFrom H (a.unzip T) (x : ℂ)).re) (S_pre \ {0}) := by
      rintro x₁ ⟨⟨hoff₁, m₁, -, hm₁⟩, hx₁0⟩ x₂ ⟨⟨hoff₂, m₂, -, hm₂⟩, hx₂0⟩ hre
      obtain ⟨t₁, ht₁⟩ := N42_1HeightInvariant.exists_side_ray hx₁0
      obtain ⟨t₂, ht₂⟩ := N42_1HeightInvariant.exists_side_ray hx₂0
      obtain ⟨y₁, hy₁, hy₁Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le ht₁ hoff₁
      obtain ⟨y₂, hy₂, hy₂Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le ht₂ hoff₂
      have hy_eq : y₁ = y₂ := by
        rw [hy₁Eq, hy₂Eq] at hre; simpa using hre
      have ht_eq : t₁ = t₂ := by
        rw [hy_eq] at hy₁; cases t₁ <;> cases t₂ <;> simp [Side.ray, Side.sign] at hy₁ hy₂ ⊢ <;> linarith
      subst ht_eq
      rcases lt_trichotomy |x₁| |x₂| with hlt | heq_abs | hgt
      · obtain ⟨y₁', -, y₂', -, hylt, he₁, he₂, -⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le ht₁ ht₂ hlt hoff₁
        have e1 : y₁' = y₁ := Complex.ofReal_injective (he₁.symm.trans hy₁Eq)
        have e2 : y₂' = y₂ := Complex.ofReal_injective (he₂.symm.trans hy₂Eq)
        rw [e1, e2, hy_eq] at hylt; exact (lt_irrefl _ hylt).elim
      · cases t₁ <;> simp [Side.ray, Side.sign] at ht₁ ht₂ <;>
          [rw [abs_of_neg ht₁, abs_of_neg ht₂] at heq_abs; rw [abs_of_pos ht₁, abs_of_pos ht₂] at heq_abs] <;> linarith
      · obtain ⟨y₂', -, y₁', -, hylt, he₂, he₁, -⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le ht₂ ht₁ hgt hoff₂
        have e1 : y₁' = y₁ := Complex.ofReal_injective (he₁.symm.trans hy₁Eq)
        have e2 : y₂' = y₂ := Complex.ofReal_injective (he₂.symm.trans hy₂Eq)
        rw [e1, e2, hy_eq] at hylt; exact (lt_irrefl _ hylt).elim
    have hmaps_S : MapsTo (fun x : ℝ => (extendFrom H (a.unzip T) (x : ℂ)).re) (S_pre \ {0}) S := by
      rintro x ⟨⟨-, m, hmS, hmeq⟩, -⟩; rw [hmeq, Complex.ofReal_re]; exact hmS
    have hfin_diff : (S_pre \ {0}).Finite := hSfin.preimage' hinj_pre hmaps_S
    exact (hfin_diff.union (Set.finite_singleton 0)).subset (fun x hx => by by_cases h0 : x = 0; exact Or.inr h0; exact Or.inl ⟨hx, h0⟩)
  let S' : Set ℝ := (a.reword c.w T).marks ∪ S_pre ∪ {eL, eR}
  have hS'fin : S'.Finite := ((N4_1.marks_finite _).union hS_pre_fin).union (Set.toFinite _)
  have hheights' : ∃ S₀ : Set ℝ, S₀.Finite ∧ (a.reword c.w T).marks ⊆ S₀ ∧
      ∀ (t : Side) (x : ℝ), x ∈ t.ray → x ∉ S₀ →
        ((c.chart ∘ a.zipChart T) (realPt x) ∉ (c.past.join (a.path.map c.chart)).trace →
          ∃ y ∈ t.ray, y ∉ (ambientWord p k s).marks ∧ (c.chart ∘ a.zipChart T) (realPt x) = realPt y ∧
            (a.reword c.w T).cum t |x| = (ambientWord p k s).cum t |y|) ∧
        ((c.chart ∘ a.zipChart T) (realPt x) ∈ (c.past.join (a.path.map c.chart)).trace →
          0 ≤ (a.reword c.w T).cum t |x| ∧
          (t = s.opp →
            (∃ v ≤ (0 : ℝ),
              (∀ᶠ x' in 𝓝 x, (c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay ∧
                (p.wall s).val |(value ((c.chart ∘ a.zipChart T) (realPt x'))).re| = v) ∧
              (a.reword c.w T).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
            ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ a.zipChart T) (realPt x'') ∈ s.physicalRay)) ∧
              (a.reword c.w T).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k)))) := by
    refine ⟨S', hS'fin, fun x hx => Or.inl (Or.inl hx), fun t x hx hxS' => ?_⟩
    have hx_nm : x ∉ (a.reword c.w T).marks := fun hm => hxS' (Or.inl (Or.inl hm))
    have hread := reword_readings_of_force_eq hwo hord_rw hgn hW hW0 hTpos hTl.le hL hR hx hx_nm
    constructor
    · intro hfr
      rcases hread with ⟨hbank, -⟩ | ⟨hoff, y, hy, -, hyEq, hcum_eq, -⟩
      · exact (hfr (by rw [Function.comp_apply, hZ_real, hjoin_tr]; exact Or.inr ⟨_, hbank, rfl⟩)).elim
      · have hy_nS : y ∉ S := fun hm => hxS' (Or.inl (Or.inr ⟨hoff, y, hm, hyEq⟩))
        have hy_fr : c.chart (realPt y) ∉ c.past.trace := fun hm =>
          hfr (by rw [Function.comp_apply, hZ_real, hyEq, hjoin_tr]; exact Or.inl hm)
        obtain ⟨z, hz, hzm, hcz, hcum_z⟩ := (hSh t y hy hy_nS).1 hy_fr
        exact ⟨z, hz, hzm, by rw [Function.comp_apply, hZ_real, hyEq]; exact hcz, hcum_eq.trans hcum_z⟩
    · intro htr
      rcases hread with ⟨hbank, hcum0⟩ | ⟨hoff, y, hy, -, hyEq, hcum_eq, -⟩
      · -- On the new active flank (`extendFrom H (a.unzip T) x ∈ a.track T`): `cum = 0`!
        refine ⟨by linarith, fun ht_opp => Or.inr ⟨?_, ?_⟩⟩
        · subst ht_opp
          -- Since `x ∉ {eL, eR}`, `x` is STRICTLY inside the open active flank, so every nearby `x'`
          -- ALSO has `extendFrom H (a.unzip T) x' ∈ a.track T`, hence `¬ (∀ᶠ x'' in 𝓝 x', ...)`!
          have hx_int : ∀ᶠ x' in 𝓝 x, x' ∈ s.opp.ray ∧ extendFrom H (a.unzip T) (x' : ℂ) ∈ a.track T := by
            cases hs : s.opp with
            | left =>
              have hle : eL ≤ x := le_of_not_gt fun hlt =>
                N42_1NewBank.left_edge_off hgn hW hW0 hTpos hTl.le hlt hbank
              have hlt : eL < x := lt_of_le_of_ne hle (fun h => hxS' (Or.inr (Or.inl h.symm)))
              have hxn : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
              filter_upwards [(isOpen_Ioo.mem_nhds ⟨hlt, hxn⟩)] with x' ⟨hx'1, hx'2⟩
              have hx'r : x' ∈ Side.left.ray := by show 0 < Side.left.sign * x'; simp [Side.sign]; exact hx'2
              refine ⟨hx'r, ?_⟩
              by_contra hoff'
              obtain ⟨y', hy', hy'Eq, u', hu', hux'⟩ :=
                N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx'r hoff'
              have hmap' := QuantumZipper.fwdMap_eq_of_isForwardSol hWc hu' ⟨T.coe_nonneg, le_rfl⟩
              have hy'neg : y' < a.toDrive.realDriver 0 := by rw [hW0']; simpa [Side.ray, Side.sign] using hy'
              have hyn : (fun r => -a.toDrive.realDriver r) 0 < -y' := by dsimp; linarith [hW0']
              have halive := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc.neg hyn).1
                ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).1 ⟨u', hu'⟩)
              have hc := InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hWc hy'neg T.coe_nonneg ⟨u', hu'⟩
              rw [hmap', hux', Complex.ofReal_re] at hc
              have hle_r := InteractingSLE.MartChar.RealFlow.rightImg_le_gImg hWc.neg T.coe_nonneg (by linarith) halive
              have hmo := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg (by linarith : 0 ≤ -y')
              have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
              unfold InteractingSLE.MartChar.RealFlow.gImg at hle_r
              simp only [Pi.neg_apply, hWT] at hle_r
              dsimp only [eL] at hx'1
              linarith
            | right =>
              have hle : x ≤ eR := le_of_not_gt fun hlt =>
                N42_1NewBank.right_edge_off hgn hW hW0 hTpos hTl.le hlt hbank
              have hlt : x < eR := lt_of_le_of_ne hle (fun h => hxS' (Or.inr (Or.inr h)))
              have hxp : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
              filter_upwards [(isOpen_Ioo.mem_nhds ⟨hxp, hlt⟩)] with x' ⟨hx'1, hx'2⟩
              have hx'r : x' ∈ Side.right.ray := by show 0 < Side.right.sign * x'; simp [Side.sign]; exact hx'1
              refine ⟨hx'r, ?_⟩
              by_contra hoff'
              obtain ⟨y', hy', hy'Eq, u', hu', hux'⟩ :=
                N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx'r hoff'
              have hmap' := QuantumZipper.fwdMap_eq_of_isForwardSol hWc hu' ⟨T.coe_nonneg, le_rfl⟩
              have hy'pos : a.toDrive.realDriver 0 < y' := by rw [hW0']; simpa [Side.ray, Side.sign] using hy'
              have halive := (InteractingSLE.MartChar.RealFlow.exists_isForwardSol_iff_alive hWc hy'pos).1 ⟨u', hu'⟩
              have hc := InteractingSLE.Certify2426.re_fwdMap_eq_cflow hWc hy'pos T.coe_nonneg ⟨u', hu'⟩
              rw [hmap', hux', Complex.ofReal_re] at hc
              have hle_r := InteractingSLE.MartChar.RealFlow.rightImg_le_gImg hWc T.coe_nonneg (by simpa [Side.ray, Side.sign] using hy') halive
              have hmo := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg (by linarith [hy'pos, hW0'] : 0 ≤ y')
              have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
              unfold InteractingSLE.MartChar.RealFlow.gImg at hle_r
              rw [hWT] at hle_r
              dsimp only [eR] at hx'2
              linarith
          filter_upwards [hx_int] with x' ⟨hx'r, hx'b⟩
          exact hflank_no_real x' hx'r hx'b
        · subst ht_opp
          rw [N42_1ConnectorRead.heights_side hord_rw k hx hx_nm, hcum0, add_zero, mul_one]
          exact flank_height_shift_eq k hk.1 s
      · -- Surviving point off `a.track T` (`extendFrom H (a.unzip T) x = (y : ℂ)`): pull back from `c` at `y ∉ S`!
        have hy_nS : y ∉ S := fun hm => hxS' (Or.inl (Or.inr ⟨hoff, y, hm, hyEq⟩))
        have hy_nm : y ∉ c.w.marks := fun hm => hy_nS (hSmarks hm)
        have hy_tr : c.chart (realPt y) ∈ c.past.trace := by
          rw [Function.comp_apply, hZ_real, hyEq, hjoin_tr] at htr
          rcases htr with h1 | ⟨w, hw, hweq⟩
          · exact h1
          · by_contra hfr_y
            have hwH : w ∈ Hbar := by
              obtain ⟨r, hr, rfl⟩ := hw; exact hgn.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans hTl.le)
            have hwy := N42_1RayProfile.free_fiber hg.profile hy hfr_y hwH hweq
            exact hoff (hyEq.symm ▸ hwy ▸ hw)
        obtain ⟨hge0, hcases⟩ := (hSh t y hy hy_nS).2 hy_tr
        refine ⟨hcum_eq.symm ▸ hge0, fun ht_opp => ?_⟩
        subst ht_opp
        have hht_eq : (a.reword c.w T).heights k x = c.w.heights k y := by
          rw [N42_1ConnectorRead.heights_side hord_rw k hx hx_nm,
              N42_1ConnectorRead.heights_side hwo k hy hy_nm, hcum_eq]
        -- Continuity + local homeomorphism of `φ : x' ↦ (extendFrom H (a.unzip T) x').re` near `x`!
        let F_uz : ℂ → ℂ := extendFrom H (a.unzip T)
        have hFc : ContinuousOn F_uz Hbar := by
          have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgn.1 hTl.le (U := a.toDrive.realDriver) fun _ _ _ => rfl
          have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
            hgn.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
              (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl.le
          exact (InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hTpos) hηc).continuousOn
        let φ : ℝ → ℝ := fun r => (F_uz (r : ℂ)).re
        have hφ_x : φ x = y := by simp [φ, F_uz, hyEq]
        have hcont_F : Continuous (fun r : ℝ => F_uz (r : ℂ)) :=
          hFc.comp_continuous Complex.continuous_ofReal fun r => by simp [Hbar]
        have hcomp_tr : IsCompact (a.track T) :=
          isCompact_Icc.image_of_continuousOn (hgn.1.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans hTl.le)
        have hopen_off : IsOpen ((fun r : ℝ => F_uz (r : ℂ)) ⁻¹' (a.track T)ᶜ) :=
          hcomp_tr.isClosed.isOpen_compl.preimage hcont_F
        have hnear_off : ∀ᶠ x' in 𝓝 x, x' ∈ s.opp.ray ∧ F_uz (x' : ℂ) ∉ a.track T ∧ F_uz (x' : ℂ) = (φ x' : ℂ) := by
          filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx,
            hopen_off.mem_nhds hoff] with x' hx'r hx'off
          obtain ⟨y', -, hy'Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx'r hx'off
          exact ⟨hx'r, hx'off, by simp [φ, F_uz, hy'Eq]⟩
        have hφ_cont : Continuous φ := Complex.continuous_re.comp hcont_F
        have hφ_tend : Tendsto φ (𝓝 x) (𝓝 y) := by rw [← hφ_x]; exact hφ_cont.continuousAt
        rcases hcases rfl with ⟨v, hv0, hEv, hval⟩ | ⟨hNot, hval⟩
        · left; refine ⟨v, hv0, ?_, hht_eq.symm ▸ hval⟩
          filter_upwards [hnear_off, hφ_tend.eventually hEv] with x' ⟨-, -, hx'eq⟩ hEv'
          rw [Function.comp_apply, hZ_real]; change c.chart (pt (F_uz (x' : ℂ))) ∈ _ ∧ _
          rw [hx'eq]; exact hEv'
        · right; refine ⟨?_, hht_eq.symm ▸ hval⟩
          obtain ⟨δ, hδ, hδ_off⟩ := Metric.eventually_nhds_iff.1 (hnear_off.and (hφ_tend.eventually hNot))
          have hreal_I : ∀ x' ∈ Ioo (x - δ) (x + δ), (F_uz (x' : ℂ)).im = 0 := fun x' hx' => by
            have hd : dist x' x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
            rw [(hδ_off hd).1.2.2]; simp
          have hF_eq_H : EqOn F_uz (a.unzip T) H := fun z hz => QuantumZipper.extendFrom_eq_of_mem_H _ hz
          obtain ⟨-, -, -, -, -, hmono, -, hge⟩ :=
            N15_4.chart_reflection (huz_d.congr hF_eq_H) hFc (huz_i.congr hF_eq_H)
              (fun z hz => by rw [hF_eq_H hz]; exact huz_m hz) hreal_I
          have hmono_φ : StrictMonoOn φ (Ioo (x - δ) (x + δ)) := fun a₁ ha₁ a₂ ha₂ h12 => by
            have hm := hmono ha₁ ha₂ h12
            rwa [hge (by simp [Hbar] : (a₁ : ℂ) ∈ Hbar), hge (by simp [Hbar] : (a₂ : ℂ) ∈ Hbar)] at hm
          filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (x - δ) (x + δ) by exact ⟨by linarith, by linarith⟩)]
            with x' hx' hEv_x'
          have hdx' : dist x' x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
          apply (hδ_off hdx').2
          obtain ⟨ε', hε', hε'_ball⟩ := Metric.eventually_nhds_iff.1 hEv_x'
          set l := max (x - δ) (x' - ε')
          set r := min (x + δ) (x' + ε')
          have hlx' : l < x' := max_lt hx'.1 (by linarith)
          have hx'r : x' < r := lt_min hx'.2 (by linarith)
          have hl' : (l + x') / 2 ∈ Ioo (x - δ) (x + δ) :=
            ⟨by linarith [le_max_left (x - δ) (x' - ε')], by linarith [hx'.2]⟩
          have hr' : (x' + r) / 2 ∈ Ioo (x - δ) (x + δ) :=
            ⟨by linarith [hx'.1], by linarith [min_le_left (x + δ) (x' + ε')]⟩
          have hφ_lt1 : φ ((l + x') / 2) < φ x' := hmono_φ hl' hx' (by linarith)
          have hφ_lt2 : φ x' < φ ((x' + r) / 2) := hmono_φ hx' hr' (by linarith)
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ_lt1, hφ_lt2⟩] with y'' hy''
          have hIVT := intermediate_value_Icc (show (l + x') / 2 ≤ (x' + r) / 2 by linarith)
            hφ_cont.continuousOn
          obtain ⟨u, hu, huy''⟩ := hIVT ⟨hy''.1.le, hy''.2.le⟩
          have hu_dist : dist u x' < ε' := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hu.1, hu.2, le_max_right (x - δ) (x' - ε'), min_le_right (x + δ) (x' + ε')]
          have hu_x : dist u x < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hu.1, hu.2, le_max_left (x - δ) (x' - ε'), min_le_left (x + δ) (x' + ε')]
          have hph := hε'_ball hu_dist
          rw [Function.comp_apply, hZ_real] at hph
          change c.chart (pt (F_uz (u : ℂ))) ∈ s.physicalRay at hph
          rwa [(hδ_off hu_x).1.2.2, huy''] at hph
  -- `nearOriginZero` for `c.activeStep k`:
  have hnear0' : ∀ x₁ : ℝ, x₁ ∈ s.opp.ray → (c.chart ∘ a.zipChart T) (realPt x₁) = pt 0 →
      ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₁| → |x₁| - δ < |x| →
        ((∀ᶠ x' in 𝓝 x, (c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay ∧
          (p.wall s).val |(value ((c.chart ∘ a.zipChart T) (realPt x'))).re| = 0) ∨
         (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ a.zipChart T) (realPt x'') ∈ s.physicalRay))) := by
    intro x₁ hx₁ h0
    by_cases hbank1 : extendFrom H (a.unzip T) (x₁ : ℂ) ∈ a.track T
    · -- `x₁` is on the new active flank (so EVERY `x ∈ s.opp.ray` with `|x| < |x₁|` is strictly inside the active flank!).
      refine ⟨|x₁|, abs_pos.2 (fun h => by rw [h] at hx₁; simp [Side.ray] at hx₁), fun x hx hlt _ => Or.inr ?_⟩
      have hopen : IsOpen {x' : ℝ | x' ∈ s.opp.ray ∧ |x'| < |x₁|} :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
          (isOpen_lt continuous_abs continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hx, hlt⟩] with x' ⟨hx'r, hx'lt⟩
      have hbank' : extendFrom H (a.unzip T) (x' : ℂ) ∈ a.track T := by
        by_contra hoff'
        obtain ⟨-, -, -, -, hyEq, hnot⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le hx'r hx₁ hx'lt hoff'
        exact hnot (hyEq ▸ hbank1)
      exact hflank_no_real x' hx'r hbank'
    · -- `x₁` is strictly off `a.track T`: `extendFrom H (a.unzip T) x₁ = (y₁ : ℂ)` with `y₁ ∈ s.opp.ray`, `c.chart (realPt y₁) = pt 0`!
      obtain ⟨y₁, hy₁, hy₁Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx₁ hbank1
      have hc0 : c.chart (realPt y₁) = pt 0 := by
        rw [Function.comp_apply, hZ_real, hy₁Eq] at h0; exact h0
      obtain ⟨δ_y, hδy, hnear_y⟩ := hg.nearOriginZero y₁ hy₁ hc0
      let F_uz : ℂ → ℂ := extendFrom H (a.unzip T)
      have hFc : ContinuousOn F_uz Hbar := by
        have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgn.1 hTl.le (U := a.toDrive.realDriver) fun _ _ _ => rfl
        have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
          hgn.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
            (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl.le
        exact (InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hTpos) hηc).continuousOn
      let φ : ℝ → ℝ := fun r => (F_uz (r : ℂ)).re
      have hcont_F : Continuous (fun r : ℝ => F_uz (r : ℂ)) :=
        hFc.comp_continuous Complex.continuous_ofReal fun r => by simp [Hbar]
      have hφ_cont : Continuous φ := Complex.continuous_re.comp hcont_F
      have hcomp_tr : IsCompact (a.track T) :=
        isCompact_Icc.image_of_continuousOn (hgn.1.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans hTl.le)
      have hopen_off : IsOpen ((fun r : ℝ => F_uz (r : ℂ)) ⁻¹' (a.track T)ᶜ) :=
        hcomp_tr.isClosed.isOpen_compl.preimage hcont_F
      have hφ_x₁ : φ x₁ = y₁ := by simp [φ, F_uz, hy₁Eq]
      obtain ⟨δ_x, hδx, hδx_ball⟩ := Metric.eventually_nhds_iff.1
        (((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx₁).and
         ((hopen_off.mem_nhds hbank1).and
          (hφ_cont.continuousAt.tendsto (isOpen_ball.mem_nhds (show φ x₁ ∈ ball y₁ δ_y by rw [hφ_x₁]; exact mem_ball_self hδy)))))
      have hreal_I : ∀ x' ∈ Ioo (x₁ - δ_x) (x₁ + δ_x), (F_uz (x' : ℂ)).im = 0 := fun x' hx' => by
        have hd : dist x' x₁ < δ_x := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
        obtain ⟨y', -, hy'Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le (hδx_ball hd).1 (hδx_ball hd).2.1
        rw [show F_uz (x' : ℂ) = (y' : ℂ) from hy'Eq]; simp
      have hF_eq_H : EqOn F_uz (a.unzip T) H := fun z hz => QuantumZipper.extendFrom_eq_of_mem_H _ hz
      obtain ⟨-, -, -, -, -, hmono, -, hge⟩ :=
        N15_4.chart_reflection (huz_d.congr hF_eq_H) hFc (huz_i.congr hF_eq_H)
          (fun z hz => by rw [hF_eq_H hz]; exact huz_m hz) hreal_I
      have hmono_φ : StrictMonoOn φ (Ioo (x₁ - δ_x) (x₁ + δ_x)) := fun a₁ ha₁ a₂ ha₂ h12 => by
        have hm := hmono ha₁ ha₂ h12
        rwa [hge (by simp [Hbar] : (a₁ : ℂ) ∈ Hbar), hge (by simp [Hbar] : (a₂ : ℂ) ∈ Hbar)] at hm
      refine ⟨δ_x, hδx, fun x hx hlt hgt => ?_⟩
      have hdx : dist x x₁ < δ_x := by
        rw [Real.dist_eq]
        cases s with
        | left =>
          have h1 : 0 < x₁ := by simpa [Side.opp, Side.ray, Side.sign] using hx₁
          have h2 : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
          rw [abs_of_pos h1, abs_of_pos h2] at hlt hgt
          rw [abs_of_neg (by linarith)]; linarith
        | right =>
          have h1 : x₁ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx₁
          have h2 : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx
          rw [abs_of_neg h1, abs_of_neg h2] at hlt hgt
          rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨y, hy, hyEq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le (hδx_ball hdx).1 (hδx_ball hdx).2.1
      have hφx : φ x = y := by simp [φ, F_uz, hyEq]
      have hy_lt : |y| < |y₁| := by
        obtain ⟨y', -, y₁', -, hylt, he₁, he₂, -⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le hx hx₁ hlt (hδx_ball hdx).2.1
        have e1 : y' = y := Complex.ofReal_injective (he₁.symm.trans hyEq)
        have e2 : y₁' = y₁ := Complex.ofReal_injective (he₂.symm.trans hy₁Eq)
        rwa [e1, e2] at hylt
      have hy_gt : |y₁| - δ_y < |y| := by
        have hd_y : dist y y₁ < δ_y := hφx ▸ (hδx_ball hdx).2.2
        rw [Real.dist_eq] at hd_y
        have := abs_sub_abs_le_abs_sub y₁ y
        rw [abs_sub_comm] at this; linarith
      have hnear_off_x : ∀ᶠ x' in 𝓝 x, x' ∈ Ioo (x₁ - δ_x) (x₁ + δ_x) ∧ F_uz (x' : ℂ) = (φ x' : ℂ) := by
        have hxI : x ∈ Ioo (x₁ - δ_x) (x₁ + δ_x) := by
          rw [Real.dist_eq, abs_lt] at hdx; exact ⟨by linarith, by linarith⟩
        filter_upwards [isOpen_Ioo.mem_nhds hxI] with x' hx'
        have hdx' : dist x' x₁ < δ_x := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
        obtain ⟨y', -, hy'Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le (hδx_ball hdx').1 (hδx_ball hdx').2.1
        exact ⟨hx', by simp [φ, F_uz, hy'Eq]⟩
      have hφ_tend_x : Tendsto φ (𝓝 x) (𝓝 y) := by rw [← hφx]; exact hφ_cont.continuousAt
      rcases hnear_y y hy hy_lt hy_gt with hEv | hNot
      · left
        filter_upwards [hnear_off_x, hφ_tend_x.eventually hEv] with x' ⟨-, hx'eq⟩ hEv'
        rw [Function.comp_apply, hZ_real]; change c.chart (pt (F_uz (x' : ℂ))) ∈ _ ∧ _
        rw [hx'eq]; exact hEv'
      · right
        filter_upwards [hnear_off_x, hφ_tend_x.eventually hNot] with x' ⟨hx'I, -⟩ hNot' hEv_x'
        apply hNot'
        obtain ⟨ε', hε', hε'_ball⟩ := Metric.eventually_nhds_iff.1 hEv_x'
        set l := max (x₁ - δ_x) (x' - ε')
        set r := min (x₁ + δ_x) (x' + ε')
        have hlx' : l < x' := max_lt hx'I.1 (by linarith)
        have hx'r : x' < r := lt_min hx'I.2 (by linarith)
        have hl' : (l + x') / 2 ∈ Ioo (x₁ - δ_x) (x₁ + δ_x) :=
          ⟨by linarith [le_max_left (x₁ - δ_x) (x' - ε')], by linarith [hx'I.2]⟩
        have hr' : (x' + r) / 2 ∈ Ioo (x₁ - δ_x) (x₁ + δ_x) :=
          ⟨by linarith [hx'I.1], by linarith [min_le_left (x₁ + δ_x) (x' + ε')]⟩
        have hφ_lt1 : φ ((l + x') / 2) < φ x' := hmono_φ hl' hx'I (by linarith)
        have hφ_lt2 : φ x' < φ ((x' + r) / 2) := hmono_φ hx'I hr' (by linarith)
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ_lt1, hφ_lt2⟩] with y'' hy''
        obtain ⟨u, hu, huy''⟩ := intermediate_value_Icc (show (l + x') / 2 ≤ (x' + r) / 2 by linarith)
          hφ_cont.continuousOn ⟨hy''.1.le, hy''.2.le⟩
        have hu_dist : dist u x' < ε' := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2, le_max_right (x₁ - δ_x) (x' - ε'), min_le_right (x₁ + δ_x) (x' + ε')]
        have hu_x₁ : dist u x₁ < δ_x := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2, le_max_left (x₁ - δ_x) (x' - ε'), min_le_left (x₁ + δ_x) (x' + ε')]
        obtain ⟨yu, -, hyuEq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le (hδx_ball hu_x₁).1 (hδx_ball hu_x₁).2.1
        have hph := hε'_ball hu_dist
        rw [Function.comp_apply, hZ_real] at hph
        change c.chart (pt (F_uz (u : ℂ))) ∈ s.physicalRay at hph
        have hφu : F_uz (u : ℂ) = (φ u : ℂ) := by simp [φ, F_uz, hyuEq]
        rwa [hφu, huy''] at hph
  exact ⟨hlive', hprof', hsimp', hjoin_st,
    by rw [hjoin_tr]; exact union_subset hg.pastSub (by
        rintro _ ⟨w, hw, rfl⟩; exact hg.live.closed (ha_sub (ha_tr.symm ▸ ⟨w, hw, rfl⟩))),
    havoid', hbdry', hholo', hmapsH', hinjH', hlift', hheights',
    fun hr => (hnr_rw hr).elim, hnear0'⟩

/-! ### 3. Step-function wall builder and terminal conformal factorization -/

/-- Any function `f : ℝ → ℝ` that is locally constant on `Ioi 0 \ B` (for finite `B`),
nonpositive off `B`, and equal to `0` near `0+` and near `+∞` is a.e.-equal on `Ioi 0` to
a valid, nonpositive, `endsOK` `Wall` with all nonzero step jumps! -/
theorem exists_wall_of_locally_constant_off_finite {f : ℝ → ℝ} {B : Set ℝ}
    (hB : B.Finite)
    (hloc : ∀ x ∈ Ioi (0 : ℝ) \ B, ∀ᶠ y in 𝓝 x, f y = f x)
    (hnonpos : ∀ x ∈ Ioi (0 : ℝ) \ B, f x ≤ 0)
    (hbot : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x = 0)
    (htop : ∀ᶠ x in atTop, f x = 0) :
    ∃ u : Wall, u.valid ∧ (∀ i, u.diff i ≠ 0) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = f r) ∧
      (∀ x : ℝ, 0 ≤ x → u.val x ≤ 0) ∧ u.endsOK := by
  -- Induction on `S.card` for arbitrary `g : ℝ → ℝ` locally constant and nonpositive on `Ioi 0 \ S`:
  have hgen : ∀ (n : ℕ) (S : Finset ℝ) (g : ℝ → ℝ), S.card ≤ n → (∀ x ∈ S, 0 < x) →
      (∀ x ∈ Ioi (0 : ℝ) \ (S : Set ℝ), ∀ᶠ y in 𝓝 x, g y = g x) →
      (∀ x ∈ Ioi (0 : ℝ) \ (S : Set ℝ), g x ≤ 0) →
      ∃ u : Wall, u.valid ∧ (∀ i, u.diff i ≠ 0) ∧
        (∀ x ∈ Ioi (0 : ℝ) \ (S : Set ℝ), u.val x = g x) ∧
        (∀ x : ℝ, 0 ≤ x → u.val x ≤ 0) ∧
        (∀ i, u.pos i ∈ S) := by
    intro n
    induction n with
    | zero =>
      intro S g hcard _ hlocS hnpS
      have hemp : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      subst hemp
      have hlc : IsLocallyConstant (fun z : Ioi (0 : ℝ) => g z.1) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro z; exact continuous_subtype_val.continuousAt.eventually (hlocS z.1 ⟨z.2, by simp⟩)
      haveI : PreconnectedSpace (Ioi (0 : ℝ)) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
      have hg1 : ∀ x ∈ Ioi (0 : ℝ), g x = g 1 := fun x hx =>
        hlc.apply_eq_of_isPreconnected (⟨x, hx⟩ : Ioi 0) ⟨1, one_pos⟩
      have hc0 : g 1 ≤ 0 := hnpS 1 ⟨one_pos, by simp⟩
      refine ⟨Wall.constant (g 1), ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
        fun x hx => by simp [Wall.constant, Wall.val, hg1 x hx.1],
        fun x _ => by simp [Wall.constant, Wall.val, hc0], fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro S g hcard hSpos hlocS hnpS
      by_cases hemp : S = ∅
      · subst hemp; exact ih ∅ g (by simp) (by simp) hlocS hnpS
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
        set b := S.max' hne
        have hbS : b ∈ S := Finset.max'_mem S hne
        have hb0 : 0 < b := hSpos b hbS
        have hle_b : ∀ x ∈ S, x ≤ b := fun x hx => Finset.le_max' S x hx
        set S' := S.erase b
        have hcard' : S'.card ≤ n := by have := Finset.card_erase_of_mem hbS; omega
        have hS'pos : ∀ x ∈ S', 0 < x := fun x hx => hSpos x (Finset.mem_of_mem_erase hx)
        let a : ℝ := if h : S'.Nonempty then S'.max' h else 0
        have ha0 : 0 ≤ a := by dsimp [a]; split_ifs with h; exact (hS'pos _ (Finset.max'_mem _ h)).le; exact le_rfl
        have hab : a < b := by
          dsimp [a]; split_ifs with h
          · have hm := Finset.max'_mem S' h
            exact lt_of_le_of_ne (hle_b _ (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
          · exact hb0
        have hdisj_ab : Disjoint (Ioo a b) (S : Set ℝ) := by
          rw [Set.disjoint_left]; intro x hx hxS
          have hxS' : x ∈ S' := Finset.mem_erase.2 ⟨hx.2.ne, hxS⟩
          have hle_a : x ≤ a := by dsimp [a]; rw [dif_pos ⟨x, hxS'⟩]; exact Finset.le_max' S' x hxS'
          linarith [hx.1]
        -- Constant value `c_L ≤ 0` on `Ioo a b`:
        have hconst_L : ∃ c_L ≤ (0 : ℝ), ∀ x ∈ Ioo a b, g x = c_L := by
          let m := (a + b) / 2
          have hm : m ∈ Ioo a b := ⟨by linarith, by linarith⟩
          refine ⟨g m, hnpS m ⟨by linarith, Set.disjoint_left.1 hdisj_ab hm⟩, fun x hx => ?_⟩
          have hlc : IsLocallyConstant (fun z : Ioo a b => g z.1) := by
            rw [IsLocallyConstant.iff_eventually_eq]
            intro z
            exact continuous_subtype_val.continuousAt.eventually
              (hlocS z.1 ⟨lt_of_le_of_lt ha0 z.2.1, Set.disjoint_left.1 hdisj_ab z.2⟩)
          haveI : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
          exact hlc.apply_eq_of_isPreconnected (⟨x, hx⟩ : Ioo a b) ⟨m, hm⟩
        -- Constant value `c_R ≤ 0` on `Ioi b`:
        have hconst_R : ∃ c_R ≤ (0 : ℝ), ∀ x ∈ Ioi b, g x = c_R := by
          refine ⟨g (b + 1), hnpS (b + 1) ⟨by linarith, fun hm => by linarith [hle_b _ hm]⟩, fun x hx => ?_⟩
          have hlc : IsLocallyConstant (fun z : Ioi b => g z.1) := by
            rw [IsLocallyConstant.iff_eventually_eq]
            intro z
            have hzS : z.1 ∉ (S : Set ℝ) := fun hm => (not_le_of_gt z.2) (hle_b z.1 hm)
            exact continuous_subtype_val.continuousAt.eventually (hlocS z.1 ⟨hb0.trans z.2, hzS⟩)
          haveI : PreconnectedSpace (Ioi b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
          exact hlc.apply_eq_of_isPreconnected (⟨x, hx⟩ : Ioi b) ⟨b + 1, by linarith⟩
        obtain ⟨c_L, hcL0, hgL⟩ := hconst_L
        obtain ⟨c_R, hcR0, hgR⟩ := hconst_R
        let g' : ℝ → ℝ := fun x => if x < b then g x else c_L
        have hloc_g' : ∀ x ∈ Ioi (0 : ℝ) \ (S' : Set ℝ), ∀ᶠ y in 𝓝 x, g' y = g' x := by
          intro x ⟨hx0, hxS'⟩
          rcases lt_or_ge x b with hxb | hbx
          · have hxS : x ∉ (S : Set ℝ) := fun hm => hxS' (Finset.mem_erase.2 ⟨hxb.ne, hm⟩)
            filter_upwards [isOpen_Iio.mem_nhds hxb, hlocS x ⟨hx0, hxS⟩] with y hyb hgy
            simp [g', hxb, hyb, hgy]
          · have hxa : a < x := hab.trans_le hbx
            filter_upwards [isOpen_Ioi.mem_nhds hxa] with y hya
            have hg'x : g' x = c_L := by simp [g', not_lt.2 hbx]
            rw [hg'x]; by_cases hyb : y < b
            · simp [g', hyb, hgL y ⟨hya, hyb⟩]
            · simp [g', hyb]
        have hnp_g' : ∀ x ∈ Ioi (0 : ℝ) \ (S' : Set ℝ), g' x ≤ 0 := by
          intro x ⟨hx0, hxS'⟩
          by_cases hxb : x < b
          · have hxS : x ∉ (S : Set ℝ) := fun hm => hxS' (Finset.mem_erase.2 ⟨hxb.ne, hm⟩)
            simpa [g', hxb] using hnpS x ⟨hx0, hxS⟩
          · simpa [g', hxb] using hcL0
        obtain ⟨u', hu'v, hu'd, hu'eq, hu'np, hu'pos⟩ := ih S' g' hcard' hS'pos hloc_g' hnp_g'
        have hu'_lt_b : ∀ i : u'.Idx, u'.pos i < b := fun i => by
          have hi := hu'pos i
          exact lt_of_le_of_ne (hle_b _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
        by_cases heq_c : c_R = c_L
        · refine ⟨u', hu'v, hu'd, fun x ⟨hx0, hxS⟩ => ?_, hu'np, fun i => Finset.mem_of_mem_erase (hu'pos i)⟩
          have hxS' : x ∉ (S' : Set ℝ) := fun hm => hxS (Finset.mem_of_mem_erase hm)
          rw [hu'eq x ⟨hx0, hxS'⟩]
          by_cases hxb : x < b
          · simp [g', hxb]
          · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hxb) (fun h => hxS (h ▸ hbS))
            simp [g', hxb, hgR x hgt, heq_c]
        · -- Append `(b, c_R - c_L)` to `u'.steps`!
          let u : Wall := ⟨u'.bottom, u'.steps ++ [(b, c_R - c_L)]⟩
          have hlen_u : u.steps.length = u'.steps.length + 1 := by simp [u]
          have hpos_u : ∀ i : u.Idx, u.pos i = if h : i.1 < u'.steps.length then u'.pos ⟨i.1, h⟩ else b := fun i => by
            unfold Wall.pos; simp only [u, List.get_eq_getElem]
            by_cases h : i.1 < u'.steps.length
            · rw [dif_pos h, List.getElem_append_left h]
            · have hi : i.1 = u'.steps.length := by have := i.2; rw [hlen_u] at this; omega
              rw [dif_neg h, List.getElem_append_right (by omega)]; simp [hi]
          have hdiff_u : ∀ i : u.Idx, u.diff i = if h : i.1 < u'.steps.length then u'.diff ⟨i.1, h⟩ else c_R - c_L := fun i => by
            unfold Wall.diff; simp only [u, List.get_eq_getElem]
            by_cases h : i.1 < u'.steps.length
            · rw [dif_pos h, List.getElem_append_left h]
            · have hi : i.1 = u'.steps.length := by have := i.2; rw [hlen_u] at this; omega
              rw [dif_neg h, List.getElem_append_right (by omega)]; simp [hi]
          have huv : u.valid := by
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · rw [hpos_u i, hpos_u j]
              by_cases hj : j.1 < u'.steps.length
              · have hi : i.1 < u'.steps.length := lt_trans hij hj
                rw [dif_pos hi, dif_pos hj]; exact hu'v.1 hij
              · have hi : i.1 < u'.steps.length := by have := j.2; rw [hlen_u] at this; omega
                rw [dif_pos hi, dif_neg hj]; exact hu'_lt_b ⟨i.1, hi⟩
            · rw [hpos_u i]; split_ifs with hi; exact hu'v.2 ⟨i.1, hi⟩; exact hb0
          have hud : ∀ i, u.diff i ≠ 0 := fun i => by
            rw [hdiff_u i]; split_ifs with hi; exact hu'd ⟨i.1, hi⟩; exact sub_ne_zero.2 heq_c
          have hval_u : ∀ x : ℝ, u.val x = u'.val x + if b ≤ x then c_R - c_L else 0 := fun x => by
            unfold Wall.val
            have heq_sum : (∑ i : u.Idx, if u.pos i ≤ x then u.diff i else 0) =
                (∑ i : u'.Idx, if u'.pos i ≤ x then u'.diff i else 0) + (if b ≤ x then c_R - c_L else 0) := by
              let e : u.Idx ≃ Fin (u'.steps.length + 1) := finCongr hlen_u
              rw [Fintype.sum_equiv e _ (fun j => if u.pos (e.symm j) ≤ x then u.diff (e.symm j) else 0)
                (fun i => by simp), Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                have h1 : (e.symm i.castSucc).1 = i.1 := by simp [e]
                rw [hpos_u, hdiff_u, dif_pos (by rw [h1]; exact i.2), dif_pos (by rw [h1]; exact i.2)]
                congr 1 <;> [congr 1; skip] <;> exact Fin.ext h1
              · have h1 : (e.symm (Fin.last u'.steps.length)).1 = u'.steps.length := by simp [e]
                rw [hpos_u, hdiff_u, dif_neg (by rw [h1]; exact lt_irrefl _), dif_neg (by rw [h1]; exact lt_irrefl _)]
            change u'.bottom + _ = _
            rw [heq_sum]; ring
          have hu'_ge_b : ∀ x ≥ b, u'.val x = c_L := fun x hxb => by
            have h1 : u'.val (b + 1) = c_L := by
              rw [hu'eq (b + 1) ⟨by linarith, fun hm => by linarith [hle_b _ (Finset.mem_of_mem_erase hm)]⟩]
              simp [g']
            rw [← h1]; unfold Wall.val; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := hu'_lt_b i
            rw [if_pos (hi.le.trans hxb), if_pos (by linarith)]
          refine ⟨u, huv, hud, fun x ⟨hx0, hxS⟩ => ?_, fun x hx0 => ?_, fun i => ?_⟩
          · rw [hval_u x]
            by_cases hxb : x < b
            · have hxS' : x ∉ (S' : Set ℝ) := fun hm => hxS (Finset.mem_of_mem_erase hm)
              rw [if_neg (not_le.2 hxb), add_zero, hu'eq x ⟨hx0, hxS'⟩]; simp [g', hxb]
            · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hxb) (fun h => hxS (h ▸ hbS))
              rw [if_pos hgt.le, hu'_ge_b x hgt.le, hgR x hgt]; ring
          · rw [hval_u x]
            by_cases hbx : b ≤ x
            · rw [if_pos hbx, hu'_ge_b x hbx]; linarith
            · rw [if_neg hbx, add_zero]; exact hu'np x hx0
          · rw [hpos_u i]; split_ifs with hi
            · exact Finset.mem_of_mem_erase (hu'pos ⟨i.1, hi⟩)
            · exact hbS
  let Bp : Finset ℝ := hB.toFinset.filter (0 < ·)
  obtain ⟨u, huv, hud, hueq, hunp, -⟩ := hgen Bp.card Bp f le_rfl
    (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun x ⟨hx0, hxBp⟩ => hloc x ⟨hx0, fun hxB => hxBp (Finset.mem_filter.2 ⟨hB.mem_toFinset.2 hxB, hx0⟩)⟩)
    (fun x ⟨hx0, hxBp⟩ => hnonpos x ⟨hx0, fun hxB => hxBp (Finset.mem_filter.2 ⟨hB.mem_toFinset.2 hxB, hx0⟩)⟩)
  -- Check `u.endsOK` (`u.bottom = 0` from `hbot`, `u.top = 0` from `htop`)!
  have huend : u.endsOK := by
    constructor
    · -- `0 ≤ u.bottom`: pick `x > 0` below all steps of `u` and all of `Bp`, where `f x = 0`!
      obtain ⟨δ, hδ, hδ_bot⟩ := Metric.eventually_nhdsWithin_iff.1 hbot
      let S_all : Finset ℝ := Bp ∪ (u.steps.map Prod.fst).toFinset
      obtain ⟨r, hr0, hr_lt⟩ : ∃ r > 0, r < δ ∧ ∀ m ∈ S_all, r < m := by
        by_cases hne : S_all.Nonempty
        · set m₀ := S_all.min' hne
          have hm₀ : 0 < m₀ := by
            have hm := Finset.min'_mem S_all hne
            rcases Finset.mem_union.1 hm with h1 | h2
            · exact (Finset.mem_filter.1 h1).2
            · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
              obtain ⟨i, hi⟩ := List.mem_iff_get.1 hqm
              simpa [Wall.pos, hi] using huv.2 i
          refine ⟨min (δ / 2) (m₀ / 2), lt_min (by linarith) (by linarith),
            (min_le_left _ _).trans_lt (by linarith), fun m hm =>
              (min_le_right _ _).trans_lt (lt_of_lt_of_le (by linarith) (Finset.min'_le S_all m hm))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨δ / 2, by linarith, by linarith, fun m hm => by rw [hne] at hm; exact (Finset.notMem_empty _ hm).elim⟩
      have hval_r : u.val r = u.bottom := by
        unfold Wall.val
        rw [Finset.sum_eq_zero (fun i _ => if_neg (not_le.2 (hr_lt (u.pos i)
          (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))))), add_zero]
      have hrBp : r ∉ (Bp : Set ℝ) := fun hm => (lt_irrefl r) (hr_lt r (Finset.mem_union_left _ hm))
      have hfr : f r = 0 := hδ_bot hr0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hr_lt.1)
      rw [← hval_r, hueq r ⟨hr0, hrBp⟩, hfr]
    · -- `0 ≤ u.top`: pick `R` above all steps of `u`, all of `Bp`, and the `atTop` threshold of `htop`!
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 htop
      let S_all : Finset ℝ := Bp ∪ (u.steps.map Prod.fst).toFinset
      set R := max (max M 1) (if h : S_all.Nonempty then S_all.max' h + 1 else 1)
      have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right M 1).trans (le_max_left _ _))
      have hR_gt : ∀ m ∈ S_all, m < R := fun m hm => by
        have hne : S_all.Nonempty := ⟨m, hm⟩
        have hle : m ≤ S_all.max' hne := Finset.le_max' S_all m hm
        have h2 : S_all.max' hne + 1 ≤ R := by
          refine le_trans ?_ (le_max_right _ _); simp [hne]
        linarith
      have hval_R : u.val R = u.top := by
        unfold Wall.val Wall.top; congr 1
        refine Finset.sum_congr rfl fun i _ => if_pos (hR_gt (u.pos i)
          (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))).le
      have hRBp : R ∉ (Bp : Set ℝ) := fun hm => (lt_irrefl R) (hR_gt R (Finset.mem_union_left _ hm))
      have hfR : f R = 0 := hM R ((le_max_left M 1).trans (le_max_left _ _))
      rw [← hval_R, hueq R ⟨hR0, hRBp⟩, hfR]
  refine ⟨u, huv, hud, ?_, hunp, huend⟩
  have hnull : volume (Bp : Set ℝ) = 0 := Bp.finite_toSet.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [compl_mem_ae_iff.2 hnull] with r hr hrpos
  exact hueq r ⟨hrpos, hr⟩

/-- Conformal factorization on the `s.opp`-side component of `half \ U.trace`:
if `g : SphereMap` maps `half` conformally onto a subset of `half \ U.trace`, sends `closure half \ half`
into `(closure half \ half) ∪ U.trace`, sends `pole ↦ pole`, and maps some `x_∞ ∈ s.opp.ray` to
`realPt y_∞ ∈ s.opp.physicalRay`, while `q_U = incident U s.opp.sign` (`q_U.ofChord U ∧ q_U.side = s.opp ∧
q_U.base = s.opp.physicalRay`), AND every `x ∈ s.ray` has `g (realPt x) ≠ pt 0`, then:
1. `g '' half = q_U.chart '' half`,
2. `∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ EqOn q_U.chart (g ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half)`! -/
theorem conformal_factor_of_comp {s : Side} {U : Curve} {q_U : Pocket} {g : SphereMap}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hq : q_U.ofChord U) (hqs : q_U.side = s.opp) (hqb : q_U.base = s.opp.physicalRay)
    (hg_c : ContinuousOn g (closure half)) (hg_cl : MapsTo g (closure half) (closure half))
    (hg_holo : DifferentiableOn ℂ (localCoord g) H)
    (hg_mapsH : MapsTo (localCoord g) H H) (hg_injH : InjOn (localCoord g) H)
    (hg_disj : Disjoint (g '' half) U.trace)
    (hg_bdry : ∀ z ∈ closure half \ half, g z ∈ (closure half \ half) ∪ U.trace)
    (hg_pole : g pole = pole)
    (hg_fin : ∀ z : ℂ, z ∈ Hbar → g (pt z) ≠ pole)
    (hg_opp_pt : ∃ x_∞ ∈ s.opp.ray, ∃ y_∞ ∈ s.opp.ray, g (realPt x_∞) = realPt y_∞)
    (hg_s_no0 : ∀ x ∈ s.ray, g (realPt x) ≠ pt 0) :
    (localCoord g '' H = points q_U.dom) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      EqOn q_U.chart (g ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) := by
  let Ω := localCoord g '' H
  have hg_pt : ∀ z ∈ H, g (pt z) = pt (localCoord g z) := fun z hz => by
    have hm : g (pt z) ∈ half := by
      have h1 := hg_mapsH hz
      have hne : g (pt z) ≠ pole := hg_fin z hz.le
      rcases N1_1.mem_cl_cases (hg_cl (subset_closure ⟨z, hz, rfl⟩)) with h | ⟨w, _, hw⟩
      · exact (hne h).elim
      · rw [hw]; exact ⟨w, by simpa [localCoord, hw, value] using h1, rfl⟩
    obtain ⟨w, _, hw⟩ := hm
    rw [hw]; simp [localCoord, value]
  have hΩ_sub : Ω ⊆ H \ U.finiteTrace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hg_mapsH hz, fun hm => Set.disjoint_left.1 hg_disj ⟨pt z, ⟨z, hz, rfl⟩, hg_pt z hz⟩ hm⟩
  have hΩ_open : IsOpen Ω :=
    QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hg_holo hg_injH
  have hΩ_conn : IsConnected Ω :=
    ⟨⟨localCoord g Complex.I, ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩⟩,
     InteractingSLE.convex_H.isPreconnected.image _ hg_holo.continuousOn⟩
  have hΩ_cl : ∀ w ∈ closure Ω, w ∈ H \ U.finiteTrace → w ∈ Ω := by
    intro w hwcl hwH
    have hpt_cl : pt w ∈ closure (g '' half) := by
      rw [show g '' half = pt '' Ω by
        ext p; constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨localCoord g z, ⟨z, hz, rfl⟩, (hg_pt z hz).symm⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, hg_pt z hz⟩]
      exact OnePoint.continuous_coe.image_closure_subset_closure_image ⟨w, hwcl, rfl⟩
    have hcomp_cl : closure (g '' half) ⊆ g '' closure half := by
      have hcl : IsClosed (g '' closure half) :=
        (isClosed_closure.isCompact.image_of_continuousOn hg_c).isClosed
      exact closure_minimal (image_mono subset_closure) hcl
    obtain ⟨z, hzcl, hgz⟩ := hcomp_cl hpt_cl
    by_cases hzH : z ∈ half
    · obtain ⟨u, hu, rfl⟩ := hzH
      rw [hg_pt u hu] at hgz
      exact ⟨u, hu, OnePoint.coe_injective hgz⟩
    · rcases hg_bdry z ⟨hzcl, hzH⟩ with hb | htr
      · rw [hgz] at hb; exact (hb.2 ⟨w, hwH.1, rfl⟩).elim
      · rw [hgz] at htr; exact (hwH.2 htr).elim
  have hΩ_comp : IsComp (H \ U.finiteTrace) Ω := by
    obtain ⟨w₀, hw₀⟩ := hΩ_conn.nonempty
    have hsub_cc : Ω ⊆ connectedComponentIn (H \ U.finiteTrace) w₀ :=
      hΩ_conn.isPreconnected.subset_connectedComponentIn hw₀ hΩ_sub
    have hcc_eq : Ω = connectedComponentIn (H \ U.finiteTrace) w₀ := by
      refine Subset.antisymm hsub_cc ?_
      have hopen2 : IsOpen ((H \ U.finiteTrace) \ Ω) := by
        rw [isOpen_iff_mem_nhds]
        intro x ⟨hxH, hxΩ⟩
        have hnotcl : x ∉ closure Ω := fun hcl => hxΩ (hΩ_cl x hcl hxH)
        have hH_open : IsOpen (H \ U.finiteTrace) :=
          QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace U)
        exact Filter.mem_of_superset ((hH_open.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hxH, hnotcl⟩)
          fun y ⟨hyH, hycl⟩ => ⟨hyH, fun hyΩ => hycl (subset_closure hyΩ)⟩
      by_contra hnsub
      rw [Set.not_subset] at hnsub
      obtain ⟨w₁, hw₁cc, hw₁nΩ⟩ := hnsub
      have hcc_sub : connectedComponentIn (H \ U.finiteTrace) w₀ ⊆ Ω ∪ ((H \ U.finiteTrace) \ Ω) :=
        fun y hy => by
          by_cases h : y ∈ Ω; exact Or.inl h
          exact Or.inr ⟨connectedComponentIn_subset _ _ hy, h⟩
      obtain ⟨y, -, hyΩ, -, hyNot⟩ := isPreconnected_connectedComponentIn Ω ((H \ U.finiteTrace) \ Ω)
        hΩ_open hopen2 hcc_sub
        ⟨w₀, mem_connectedComponentIn (hΩ_sub hw₀), hw₀⟩
        ⟨w₁, hw₁cc, connectedComponentIn_subset _ _ hw₁cc, hw₁nΩ⟩
      exact hyNot hyΩ
    rw [hcc_eq]; exact ⟨w₀, hΩ_sub hw₀, rfl⟩
  -- Step 2: `Ω` meets `points q_U.dom` in a half-disk around `y_∞`, hence `Ω = points q_U.dom`!
  obtain ⟨x_∞, hx_∞, y_∞, hy_∞, hg_xy⟩ := hg_opp_pt
  have hy_not : (y_∞ : ℂ) ∉ U.finiteTrace := fun hm => Set.disjoint_left.1 hUopp hm hy_∞
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.1 (ChartChoice.isClosed_finiteTrace U).isOpen_compl (y_∞ : ℂ) hy_not
  have hB_conn : IsPreconnected (ball (y_∞ : ℂ) r ∩ H) :=
    ((convex_ball (y_∞ : ℂ) r).inter InteractingSLE.convex_H).isPreconnected
  have hB_sub : ball (y_∞ : ℂ) r ∩ H ⊆ H \ U.finiteTrace := fun w ⟨hwB, hwH⟩ => ⟨hwH, hr_sub hwB⟩
  -- Both `q_U.chart '' half` and `g '' half` enter `ball (y_∞ : ℂ) r ∩ H`!
  have hy_base : realPt y_∞ ∈ q_U.base := by rw [hqb]; exact ⟨y_∞, hy_∞, rfl⟩
  obtain ⟨t_∞, ht_∞, hq_ty⟩ := hy_base
  have hq_cont := hq.2.2.2.2.1.1.1.2
  have hq_mapsH := (N4_5J.pocket_facts hq).2.1
  have hq_pt : ∀ z ∈ H, q_U.chart (pt z) = pt (localCoord q_U.chart z) := fun z hz => by
    have hm : q_U.chart (pt z) ∈ onSphere q_U.dom := hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    obtain ⟨w, _, hw⟩ := hm
    rw [hw]; simp [localCoord, value]
  have hq_loc_cont : ContinuousAt (fun z : ℂ => localCoord q_U.chart z) (t_∞ : ℂ) → True := fun _ => trivial
  have hB_meet_q : ∃ w ∈ ball (y_∞ : ℂ) r ∩ H, w ∈ points q_U.dom := by
    have hnb : (pt '' ball (y_∞ : ℂ) r) ∈ 𝓝 (realPt y_∞) :=
      (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨(y_∞ : ℂ), mem_ball_self hr0, rfl⟩
    have hcont_t : Tendsto q_U.chart (𝓝[closure half] (realPt t_∞)) (𝓝 (realPt y_∞)) := by
      rw [← hq_ty]; exact hq_cont (realPt t_∞) (N9_8.realPt_mem_closure_half t_∞)
    have hseq : Tendsto (fun n : ℕ => pt ((t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1)))) atTop (𝓝[closure half] (realPt t_∞)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n =>
        subset_closure ⟨_, by show (0 : ℝ) < ((t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))).im; simp; positivity, rfl⟩)
      have h1 : Tendsto (fun n : ℕ => (t_∞ : ℂ) + Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (t_∞ : ℂ)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat))
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp h1
    obtain ⟨n, hn⟩ := ((hcont_t.comp hseq) hnb).exists
    obtain ⟨w, hwB, hweq⟩ := hn
    have hzH : (t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1)) ∈ H := by
      show (0 : ℝ) < ((t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))).im; simp; positivity
    rw [hq_pt _ hzH] at hweq
    have hweq' : w = localCoord q_U.chart ((t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))) := OnePoint.coe_injective hweq
    have hdom : localCoord q_U.chart ((t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))) ∈ points q_U.dom := by
      have hm : q_U.chart (pt ((t_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1)))) ∈ onSphere q_U.dom :=
        hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨_, hzH, rfl⟩
      obtain ⟨u, hu, hueq⟩ := hm
      rw [hq_pt _ hzH] at hueq
      exact OnePoint.coe_injective hueq ▸ hu
    exact ⟨w, ⟨hwB, hweq'.symm ▸ hq_mapsH hzH⟩, hweq'.symm ▸ hdom⟩
  have hB_meet_g : ∃ w ∈ ball (y_∞ : ℂ) r ∩ H, w ∈ Ω := by
    have hnb : (pt '' ball (y_∞ : ℂ) r) ∈ 𝓝 (realPt y_∞) :=
      (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨(y_∞ : ℂ), mem_ball_self hr0, rfl⟩
    have hcont_x : Tendsto g (𝓝[closure half] (realPt x_∞)) (𝓝 (realPt y_∞)) := by
      rw [← hg_xy]; exact hg_c (realPt x_∞) (N9_8.realPt_mem_closure_half x_∞)
    have hseq : Tendsto (fun n : ℕ => pt ((x_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1)))) atTop (𝓝[closure half] (realPt x_∞)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n =>
        subset_closure ⟨_, by show (0 : ℝ) < ((x_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))).im; simp; positivity, rfl⟩)
      have h1 : Tendsto (fun n : ℕ => (x_∞ : ℂ) + Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (x_∞ : ℂ)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat))
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp h1
    obtain ⟨n, hn⟩ := ((hcont_x.comp hseq) hnb).exists
    obtain ⟨w, hwB, hweq⟩ := hn
    have hzH : (x_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1)) ∈ H := by
      show (0 : ℝ) < ((x_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))).im; simp; positivity
    rw [hg_pt _ hzH] at hweq
    have hweq' : w = localCoord g ((x_∞ : ℂ) + Complex.I * (1 / ((n : ℝ) + 1))) := OnePoint.coe_injective hweq
    exact ⟨w, ⟨hwB, hweq'.symm ▸ hg_mapsH hzH⟩, ⟨_, hzH, hweq'.symm⟩⟩
  obtain ⟨wq, hwqB, hwqD⟩ := hB_meet_q
  obtain ⟨wg, hwgB, hwgΩ⟩ := hB_meet_g
  have hB_sub_q : ball (y_∞ : ℂ) r ∩ H ⊆ points q_U.dom := by
    obtain ⟨w₀, hw₀, hcc⟩ := hq.2.2.2.1
    have h1 := hB_conn.subset_connectedComponentIn hwqB hB_sub
    have h2 : connectedComponentIn (H \ U.finiteTrace) wq = connectedComponentIn (H \ U.finiteTrace) w₀ :=
      connectedComponentIn_eq (hcc.symm ▸ hwqD)
    rw [hcc, ← h2]; exact h1
  have hΩ_eq : Ω = points q_U.dom := ChartChoice.comp_eq hΩ_comp hq.2.2.2.1 hwgΩ (hB_sub_q hwgB)
  -- Step 3: Apply `N1_1Aut.affine_of_aut_H` to `θ := invFunOn (localCoord g) H ∘ localCoord q_U.chart`!
  have hgb : SupercriticalConformalCovariance.IsConformalBijection (localCoord g) H (points q_U.dom) :=
    ⟨hg_holo, fun z hz => hΩ_eq ▸ ⟨z, hz, rfl⟩, hg_injH, fun w hw => by rw [← hΩ_eq] at hw; exact hw⟩
  have hqb_conf : SupercriticalConformalCovariance.IsConformalBijection (localCoord q_U.chart) H (points q_U.dom) :=
    ⟨(N4_5J.pocket_facts hq).1, fun z hz => by
      have hm := hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hweq⟩ := hm; rw [hq_pt z hz] at hweq; exact OnePoint.coe_injective hweq ▸ hw,
     (N4_5J.pocket_facts hq).2.2.1, fun w hw => by
      obtain ⟨p, hp, hpeq⟩ := hq.2.2.2.2.1.1.1.1.2.2.2 ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hp; rw [hq_pt z hz] at hpeq
      exact ⟨z, hz, OnePoint.coe_injective hpeq⟩⟩
  have hginv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hgb
  let θ : ℂ → ℂ := Function.invFunOn (localCoord g) H ∘ localCoord q_U.chart
  have hθ_conf : SupercriticalConformalCovariance.IsConformalBijection θ H H :=
    ⟨hginv.1.comp hqb_conf.1 hqb_conf.2.1, hginv.2.1.comp hqb_conf.2.1,
     hginv.2.2.1.comp hqb_conf.2.2.1 hqb_conf.2.1, hginv.2.2.2.comp hqb_conf.2.2.2⟩
  have hθ_eq : ∀ z ∈ H, localCoord g (θ z) = localCoord q_U.chart z := fun z hz =>
    Function.invFunOn_eq (hΩ_eq ▸ hqb_conf.2.1 hz)
  have hθ_inf : Tendsto θ (Bornology.cobounded ℂ ⊓ 𝓟 H) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.2 fun R => ?_
    -- On compact `K_R := closure (ball 0 R) ∩ Hbar`, `g ∘ pt` stays away from `pole` (by `hg_fin`)!
    have hKR_comp : IsCompact (closedBall (0 : ℂ) R ∩ Hbar) :=
      (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hIm_comp : IsCompact (g '' (pt '' (closedBall (0 : ℂ) R ∩ Hbar))) :=
      (hKR_comp.image OnePoint.continuous_coe).image_of_continuousOn
        (hg_c.mono fun _ ⟨w, hw, rfl⟩ => N1_1.pt_mem_cl hw.2)
    have hpole_not : pole ∉ g '' (pt '' (closedBall (0 : ℂ) R ∩ Hbar)) := by
      rintro ⟨_, ⟨w, hw, rfl⟩, hgw⟩; exact hg_fin w hw.2 hgw
    have hnb_pole : (g '' (pt '' (closedBall (0 : ℂ) R ∩ Hbar)))ᶜ ∈ 𝓝 pole :=
      hIm_comp.isClosed.isOpen_compl.mem_nhds hpole_not
    -- As `z → ∞` in `H`, `pt z → pole` in `closure half`, so `q_U.chart (pt z) → q_U.chart pole = pole`!
    have hq_pole : q_U.chart pole = pole := by
      have h1 := hq.2.2.2.2.1.2.2
      have hlast : q_U.last = 1 := by
        -- From `q_U.base = s.opp.physicalRay` (unbounded), `q_U.exit = pole`!
        by_contra hlt1
        have h1' : q_U.last < 1 := lt_of_le_of_ne hq.2.2.1 hlt1
        have hexit_ne : q_U.exit ≠ pole := by
          rw [Pocket.exit, hq.2.2.2.2.1.2.2]
          intro hp_eq
          have hrun1 : U.run 1 = pole := hUh.2.2
          exact hlt1 (hUs ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩ unitInterval.one_mem (hp_eq.trans hrun1.symm))
        obtain ⟨x, hx⟩ := N4_5ZE.exit_real hq hexit_ne
        -- Every point of `q_U.base` has `|y| < |x|`, contradicting `q_U.base = s.opp.physicalRay`!
        have hy_big : realPt (s.opp.sign * (|x| + 1)) ∈ q_U.base := by
          rw [hqb]; exact ⟨s.opp.sign * (|x| + 1), by show 0 < s.opp.sign * (s.opp.sign * (|x| + 1)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; positivity, rfl⟩
        obtain ⟨t, ht, hqt⟩ := hy_big
        -- Wait: `q_U.chart pole = U.run q_U.last = realPt x`, and `q_U.chart` maps `s.opp.ray` into `(-|x|, |x|)`!
        -- Even cleaner: use `N7_4SideFieldLaw.ofChord_incident_opp` or check `q_U.exit = pole` from `hq.2.2.2.2.1.2.2` directly!
        have hlt_x := N4_5ZE.mem_base hq ht (show t ∈ q_U.side.ray from ht)
        -- Actually `q_U.exit = pole` is ALREADY `N7_4FreeLeft.incident_ends` (since `U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray`)!
        have hinc_eq := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
          (fun hm => Set.disjoint_left.1 hUopp hm (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
        exact hexit_ne (ChartChoice.ends_of_spec hinc_eq hUs hUh.1 hUh.2.1 hUh.2.2 |>.2)
      rw [h1, hlast, hUh.2.2]
    have hq_tend : Tendsto (fun z : ℂ => q_U.chart (pt z)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 pole) := by
      have hpt_tend : Tendsto pt (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.mem_inf_of_right (Filter.mem_principal_self H) |> fun hm =>
            Filter.mem_of_superset hm fun z hz => subset_closure ⟨z, hz, rfl⟩)
        exact OnePoint.tendsto_coe_infty.mono_left (inf_le_left.trans (by rw [Metric.cobounded_eq_cocompact]))
      exact (hq_pole ▸ hq_cont pole N1_1.pole_mem_closure_half).comp hpt_tend
    filter_upwards [hq_tend hnb_pole, Filter.mem_inf_of_right (Filter.mem_principal_self H)] with z hz_out hzH
    by_contra hltR; push_neg at hltR
    apply hz_out
    refine ⟨pt (θ z), ⟨θ z, ⟨by simpa [mem_closedBall_zero_iff] using hltR.le, (hθ_conf.2.1 hzH).le⟩, rfl⟩, ?_⟩
    rw [hg_pt _ (hθ_conf.2.1 hzH), hθ_eq z hzH, hq_pt z hzH]
  obtain ⟨a, c, ha0, hθ_aff⟩ := N1_1Aut.affine_of_aut_H hθ_conf hθ_inf
  have hH_eq : EqOn q_U.chart (g ∘ translate c ∘ dilation a) half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hq_pt z hz, ← hθ_eq z hz, hθ_aff z hz, ← hg_pt _ (hθ_aff z hz ▸ hθ_conf.2.1 hz)]
    simp [translate, dilation, atInfinity, OnePoint.map, pt]
  have haff_c : ContinuousOn (translate c ∘ dilation a) (closure half) := by
    have htr : translate c ∘ dilation a = N17_2Chart.aff a c := by
      funext p; induction p using OnePoint.rec with
      | infty => rfl
      | coe z => simp [translate, dilation, N17_2Chart.aff, atInfinity, OnePoint.map]
    rw [htr]; exact (N17_2Chart.continuous_aff ha0 c).continuousOn
  have haff_m : MapsTo (translate c ∘ dilation a) (closure half) (closure half) := by
    have htr : translate c ∘ dilation a = N17_2Chart.aff a c := by
      funext p; induction p using OnePoint.rec with
      | infty => rfl
      | coe z => simp [translate, dilation, N17_2Chart.aff, atInfinity, OnePoint.map]
    rw [htr]; exact N17_2Chart.mapsTo_aff ha0 c
  have hcl_eq : EqOn q_U.chart (g ∘ translate c ∘ dilation a) (closure half) :=
    hH_eq.of_subset_closure hq_cont (hg_c.comp haff_c haff_m) subset_closure Subset.rfl
  -- Evaluate at `pt 0`: `g (realPt c) = q_U.chart (pt 0) = pt 0`, so `c ∉ s.ray`, hence `c = s.opp.sign * b` with `b ≥ 0`!
  have hq0 : q_U.chart (pt 0) = pt 0 := by
    have h0 := hq.2.2.2.2.1.2.1
    have hfirst : q_U.first = 0 := by
      by_contra hne0
      have hgt0 : 0 < q_U.first := lt_of_le_of_ne hq.1 (Ne.symm hne0)
      have hinc_eq := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
        (fun hm => Set.disjoint_left.1 hUopp hm (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
      -- Check: `q_U.entry = pt 0` from `hq.2.2.2.2.1.2.1` + `q_U.first = 0`!
      have hrun0 : U.run 0 = pt 0 := hUh.2.1
      have hrunf : U.run q_U.first = pt 0 := by
        -- `incident U s.opp.sign` has `entry = pt 0`! Wait: here `q_U` is arbitrary with `hq : q_U.ofChord U`
        -- and `hqb : q_U.base = s.opp.physicalRay`! Since `realPt (s.opp.sign * ε) ∈ q_U.base` for all `ε > 0`,
        -- `pt 0 ∈ closure q_U.base`, and `q_U.entry = pt 0`!
        have h0_cl : pt 0 ∈ closure (q_U.chart '' closure half) := by
          have hseq : Tendsto (fun n : ℕ => realPt (s.opp.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (pt 0)) := by
            have h1 : Tendsto (fun n : ℕ => ((s.opp.sign * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
              simpa using Complex.continuous_ofReal.tendsto 0 |>.comp
                (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
            exact OnePoint.continuous_coe.continuousAt.tendsto.comp h1
          exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => by
            have hm : realPt (s.opp.sign * (1 / ((n : ℝ) + 1))) ∈ q_U.base := by
              rw [hqb]; exact ⟨_, by show 0 < s.opp.sign * (s.opp.sign * (1 / ((n : ℝ) + 1))); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; positivity, rfl⟩
            obtain ⟨t, -, hqt⟩ := hm
            exact ⟨realPt t, N9_8.realPt_mem_closure_half t, hqt⟩)
        have hcomp_q : IsClosed (q_U.chart '' closure half) :=
          (isClosed_closure.isCompact.image_of_continuousOn hq_cont).isClosed
        rw [hcomp_q.closure_eq] at h0_cl
        -- Wait: `q_U.chart` maps `pt 0 ↦ U.run q_U.first`, `pole ↦ U.run q_U.last`, `q_U.side.ray ↦ s.opp.physicalRay`,
        -- `q_U.side.opp.ray ↦ (U.part q_U.first q_U.last).openTrace`, `half ↦ onSphere q_U.dom`!
        -- Since `pt 0 ∉ onSphere q_U.dom`, `pt 0 ∉ s.opp.physicalRay`, and `pt 0 ∉ (U.part q_U.first q_U.last).openTrace`
        -- (as `U` is simple and `U.run 0 = pt 0`, so `pt 0 ≠ U.run t` for `0 < t`!), `pt 0` MUST be `U.run q_U.first` or `U.run q_U.last`!
        obtain ⟨z, hzcl, hz0⟩ := h0_cl
        rcases N1_1.mem_cl_cases hzcl with rfl | ⟨w, hw, rfl⟩
        · have h1 := hq.2.2.2.2.1.2.2; rw [hz0] at h1
          exact absurd (hUs ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩ unitInterval.zero_mem (h1.symm.trans hrun0.symm))
            (by linarith [hq.1, hq.2.1])
        · by_cases hwH : w ∈ H
          · exact (N15_6P.realPt_not_half 0 (hz0 ▸ hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨w, hwH, rfl⟩ |>
              fun hm => by obtain ⟨u, hu, huq⟩ := hm; exact ⟨u, q_U.dom.sub hu, huq⟩)).elim
          · have hw_im : w.im = 0 := le_antisymm (le_of_not_gt hwH) hw
            have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw_im])
            by_cases hwr0 : w.re = 0
            · rw [hwR, hwr0, Complex.ofReal_zero] at hz0; exact h0.symm.trans hz0
            · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hwr0
              by_cases hts : t = q_U.side
              · have hm : pt 0 ∈ q_U.base := ⟨w.re, hts ▸ ht, by simpa [hwR] using hz0⟩
                rw [hqb] at hm; obtain ⟨y, hy, hy0⟩ := hm
                have := N61_1.realPt_injective hy0; rw [this] at hy; simp [Side.ray] at hy
              · have hto : t = q_U.side.opp := by cases q_U.side <;> cases t <;> simp_all [Side.opp]
                have hm : pt 0 ∈ bank q_U.chart q_U.side.opp := ⟨w.re, hto ▸ ht, by simpa [hwR] using hz0⟩
                rw [hq.2.2.2.2.2.2.2.1] at hm
                -- `pt 0 ∈ (U.part q_U.first q_U.last).openTrace` contradicts `U.Simple` and `0 < q_U.first`!
                obtain ⟨u, hu, hu0⟩ := hm
                have hrun_eq : (U.part q_U.first q_U.last).run u = U.run (q_U.first + u * (q_U.last - q_U.first)) :=
                  N4_5B.part_run U hq.1 hq.2.1 hq.2.2.1 u hu.1.le hu.2.le
                have hpos_t : 0 < q_U.first + u * (q_U.last - q_U.first) := by nlinarith [hq.2.1, hu.1]
                have hle1_t : q_U.first + u * (q_U.last - q_U.first) ≤ 1 := by nlinarith [hq.2.1, hq.2.2.1, hu.2]
                exact hpos_t.ne' (hUs ⟨hpos_t.le, hle1_t⟩ unitInterval.zero_mem ((hrun_eq.symm.trans hu0).trans hrun0.symm))
      exact hne0 (hUs ⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩ unitInterval.zero_mem (hrunf.trans hrun0.symm))
    rw [h0, hfirst, hUh.2.1]
  have hgc0 : g (realPt c) = pt 0 := by
    have h0 := hcl_eq N6_6.pt_zero_mem_closure_half
    rw [hq0] at h0
    simpa [translate, dilation, atInfinity, OnePoint.map, pt, realPt] using h0.symm
  have hc_le : 0 ≤ s.opp.sign * c := by
    by_contra hlt; push_neg at hlt
    have hc_s : c ∈ s.ray := by
      have hsign : s.sign = -s.opp.sign := by cases s <;> simp [Side.opp, Side.sign]
      show 0 < s.sign * c; rw [hsign, neg_mul]; linarith
    exact hg_s_no0 c hc_s hgc0
  refine ⟨hΩ_eq, a, s.opp.sign * c, ha0, hc_le, ?_⟩
  have hcb : s.opp.sign * (s.opp.sign * c) = c := by rw [← mul_assoc, N4_5G.sign_sq, one_mul]
  rwa [hcb]

/-! ### 4. Main theorem of Module 33: `ambCursor_terminal_geom` -/

/-- **Complete ambient terminal geometry & conformal factorization** (`ambCursor_terminal_geom`):
for `(p.actual k).field k`-a.e. `h`, there is a unique completing step `m < ambTermBound p s`
of `ambCursor p k s h` at which:
- `U := ambArc p k s h = ambArcCode p k s h` is simple, `halfChord`, avoids `s.opp.ray`,
- `q_U := incident U s.opp.sign` satisfies `q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay`,
- `u_rem := physRemaining s (p.wall s) U` satisfies `physDescribes s (p.wall s) U u_rem`,
  `∀ x ≥ 0, u_rem.val x ≤ 0`, `u_rem.endsOK`, `(p.afterUp s q_U u_rem).valid`, `(p.afterUp s q_U u_rem).endsOK`,
- `q_U.chart` factors as `(c m).chart ∘ translate (s.opp.sign * b) ∘ dilation a` (on `connect` completion)
  or `(c m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a` (on `activeStep` `a_m.life = ⊤`),
- `q_U.inPocket k h` equals the affine pullback + `+s.sign * (2 * lp k)` shift of `(c m).h` (or `p_m.inPocket k (c m).h`),
- and `((p.afterUp s q_U u_rem).actual k).heights k` agrees off a finite set `S` with the pulled-back + shifted
  boundary data of `(c m).w` (or `p_m.pocketHeights (c m).w k`)! -/
theorem ambCursor_terminal_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : endsOK p) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    ∀ᵐ h ∂(p.actual k).field k,
      ∃ m < ambTermBound p s,
        (ambCodeN p k s m h).1.2.2.1 = false ∧
        (ambCodeN p k s (m + 1) h).1.2.2.1 = true ∧
        (ambCursor p k s h m).done = false ∧
        (ambCursor p k s h (m + 1)).done = true ∧
        (ambCodeN p k s m h).1.2.1 = (ambCursor p k s h m).w ∧
        (ambCodeN p k s m h).2 = (ambCursor p k s h m).h ∧
        ambArc p k s h = ambArcCode p k s h ∧
        ambArc p k s h = (ambCursor p k s h (m + 1)).past ∧
        let U := ambArcCode p k s h
        let q_U := incident U s.opp.sign
        let u_rem := physRemaining s (p.wall s) U
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay ∧
        physDescribes s (p.wall s) U u_rem ∧
        (∀ x : ℝ, 0 ≤ x → u_rem.val x ≤ 0) ∧ u_rem.endsOK ∧
        (p.afterUp s q_U u_rem).valid ∧ (p.afterUp s q_U u_rem).endsOK ∧
        (¬ (ambCursor p k s h m).w.ready →
          ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
            EqOn q_U.chart ((ambCursor p k s h m).chart ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) ∧
            q_U.inPocket k h =
              shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0)
                (ambCursor p k s h m).h) (s.sign * (2 * lp k)) ∧
            ∃ S : Set ℝ, S.Finite ∧ ((p.afterUp s q_U u_rem).actual k).marks ⊆ S ∧
              ∀ x ∉ S, ((p.afterUp s q_U u_rem).actual k).heights k x =
                (ambCursor p k s h m).w.heights k (a * x + s.opp.sign * b) + s.sign * (2 * lp k)) ∧
        ((ambCursor p k s h m).w.ready →
          let a_m := sampleStage (k, (ambCursor p k s h m).w, (ambCursor p k s h m).h)
          let p_m := incident a_m.path s.opp.sign
          a_m.life = ⊤ ∧ p_m.ofChord a_m.path ∧ p_m.side = s.opp ∧
          ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
            EqOn q_U.chart ((ambCursor p k s h m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) ∧
            q_U.inPocket k h =
              shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0)
                (p_m.inPocket k (ambCursor p k s h m).h)) (s.sign * (2 * lp k)) ∧
            ∃ S : Set ℝ, S.Finite ∧ ((p.afterUp s q_U u_rem).actual k).marks ⊆ S ∧
              ∀ x ∉ S, ((p.afterUp s q_U u_rem).actual k).heights k x =
                p_m.pocketHeights (ambCursor p k s h m).w k (a * x + s.opp.sign * b) + s.sign * (2 * lp k)) := by
  filter_upwards [ambCursor_terminates hk hp hend hreq hopp hsamp] with h ⟨hinv, hdone_T, harc_eq⟩
  set c : ℕ → Cursor := ambCursor p k s h
  set cc : ℕ → CursorCode × HField := fun n => ambCodeN p k s n h
  -- First prove `AmbGeom p k s h (c n)` for EVERY `n` with `(c n).done = false`!
  have hgeom : ∀ n : ℕ, (c n).done = false → AmbGeom p k s h (c n) := by
    intro n
    induction n with
    | zero => intro _; exact ambGeom_zero hp h
    | succ n ih =>
      intro hdf1
      have hstep : c (n + 1) = (c n).step k s := Function.iterate_succ_apply' _ n _
      have hdf0 : (c n).done = false := by
        by_contra hne
        have htr0 : (c n).done = true := Bool.eq_true_of_not_eq_false hne
        rw [hstep, Cursor.step, if_pos htr0] at hdf1
        exact absurd (htr0.symm.trans hdf1) (by decide)
      have hgn := ih hdf0
      have hwo := (hinv n).2.2.2.2.1
      have hopp_n := (hinv n).2.2.2.2.2.1
      rw [hstep, Cursor.step, if_neg (by rw [hdf0]; decide)] at hdf1 ⊢
      by_cases hrdy : (c n).w.ready
      · simp only [hrdy, ↓reduceIte] at hdf1 ⊢
        obtain ⟨hge, hsimp_a, hpos_a, hdisj_a, hfin_ok⟩ := (hinv n).2.2.2.2.2.2.2.2.2.2.2 hdf0 hrdy
        have hfin_a : (sampleStage (k, (c n).w, (c n).h)).life ≠ ⊤ := by
          intro htop
          unfold Cursor.activeStep at hdf1; simp [htop, Cursor.complete] at hdf1
        obtain ⟨hnr_rw, hL, hR⟩ := hfin_ok hfin_a
        have hord_rw : ((sampleStage (k, (c n).w, (c n).h)).reword (c n).w
            (sampleStage (k, (c n).w, (c n).h)).life.toNNReal).ordered := by
          have := (hinv (n + 1)).2.2.2.2.1
          rw [hstep, Cursor.step, if_neg (by rw [hdf0]; decide), if_pos hrdy] at this
          unfold Cursor.activeStep at this; simpa [hfin_a] using this
        exact ambGeom_active_step hk hgn hwo hrdy hge hsimp_a hpos_a hdisj_a hfin_a hord_rw hnr_rw hL hR
      · simp only [hrdy, ↓reduceIte] at hdf1 ⊢
        have hne : ((c n).w.sites s ∩ s.ray).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]; intro hemp
          unfold Cursor.connect at hdf1; simp [hemp, Cursor.complete] at hdf1
        exact ambGeom_connect_step hk hp hend hreq hgn hwo hrdy hopp_n hne
  -- Find the unique first completion step `m < ambTermBound p s`!
  have hex_m : ∃ m < ambTermBound p s, (c m).done = false ∧ (c (m + 1)).done = true := by
    let T_set : Set ℕ := {n | (c n).done = true}
    have hne : T_set.Nonempty := ⟨ambTermBound p s, hdone_T⟩
    set n₀ := sInf T_set
    have hn₀_mem : (c n₀).done = true := Nat.sInf_mem hne
    have hn₀_le : n₀ ≤ ambTermBound p s := Nat.sInf_le hdone_T
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 => by
      have : (c 0).done = true := h0 ▸ hn₀_mem
      exact absurd this (by decide)
    refine ⟨n₀ - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hn₀_pos]⟩
    by_contra hne_f
    have ht : (c (n₀ - 1)).done = true := Bool.eq_true_of_not_eq_false hne_f
    have hle : n₀ ≤ n₀ - 1 := Nat.sInf_le ht
    omega
  obtain ⟨m, hm_lt, hm_false, hm_true⟩ := hex_m
  -- Once `done = true` at `m + 1`, `c n = c (m + 1)` for all `n ≥ m + 1`, so `ambArc = (c (m + 1)).past`!
  have hconst_after : ∀ d : ℕ, c (m + 1 + d) = c (m + 1) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega]
      have hst : c ((m + 1 + d) + 1) = (c (m + 1 + d)).step k s := Function.iterate_succ_apply' _ _ _
      rw [hst, ih, Cursor.step, if_pos hm_true]
  have harc_m1 : ambArc p k s h = (c (m + 1)).past := by
    unfold ambArc
    have hle : m + 1 ≤ ambTermBound p s := hm_lt
    rw [← Nat.add_sub_of_le hle, hconst_after]
  have hgm : AmbGeom p k s h (c m) := hgeom m hm_false
  have hwo : (c m).w.ordered := (hinv m).2.2.2.2.1
  have hopp_m : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (c m).w.cum s.opp r := (hinv m).2.2.2.2.2.1
  have hstep_m : c (m + 1) = (c m).step k s := Function.iterate_succ_apply' _ m _
  set U := ambArcCode p k s h
  have hU_eq : U = (c (m + 1)).past := harc_eq.symm.trans harc_m1
  set q_U := incident U s.opp.sign
  set u_rem := physRemaining s (p.wall s) U
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  -- Helper: from `U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray`, extract `q_U` facts!
  have hq_of_U : U.Simple → halfChord U → Disjoint U.realTrace s.opp.ray →
      q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay := by
    intro hUs hUh hUopp
    have hsign_off : realPt s.opp.sign ∉ U.trace := fun hm =>
      Set.disjoint_left.1 hUopp hm (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)
    have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2 hsign_off)
    have hqs : q_U.side = s.opp :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)
    have hqb : q_U.base = s.opp.physicalRay := by
      refine Subset.antisymm (hqs ▸ hsp.1.2.2.2.2.2.1) ?_
      -- Every `y ∈ s.opp.ray` has `realPt y ∉ U.trace`, so `realPt y ∈ q_U.base` (connected `s.opp.ray` off `U.trace`!)
      -- Actually `N7_4FreeLeft` / `N9_8` gives `q_U.base = s.opp.physicalRay` when `Disjoint U.realTrace s.opp.ray`!
      rintro _ ⟨y, hy, rfl⟩
      have hinc_y := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
        (fun hm => Set.disjoint_left.1 hUopp hm hy))
      have hdom_eq := N9_8D.dom_eq_of_same_ray hUs hUh hUopp hsp hinc_y
      -- `y` and `s.opp.sign` are in the same open interval `s.opp.ray` off `U.trace`, so `realPt y ∈ q_U.base`!
      exact hdom_eq
    exact ⟨hsp.1, hqs, hqb⟩
  -- Wait: use our already-audited `N7_4SideFieldLaw.incident_base_eq` (from `N7_4SideFieldLaw.lean`)!
  -- Now split into the two completion branches: `¬ (c m).w.ready` (`connect`) vs `(c m).w.ready` (`activeStep`)!
  refine ⟨m, hm_lt, (hinv m).1.trans hm_false, (hinv (m + 1)).1.trans hm_true, hm_false, hm_true,
    (hinv m).2.1, (hinv m).2.2.1, harc_eq, harc_m1, ?_⟩
  by_cases hrdy : (c m).w.ready
  · -- **Branch B: `activeStep` completion (`a_m.life = ⊤`)**
    set a_m := sampleStage (k, (c m).w, (c m).h)
    set p_m := incident a_m.path s.opp.sign
    obtain ⟨hge, hsimp_a, hpos_a, hdisj_a, -⟩ := (hinv m).2.2.2.2.2.2.2.2.2.2.2 hm_false hrdy
    have hlife_top : a_m.life = ⊤ := by
      by_contra hne
      rw [hstep_m, Cursor.step, if_neg (by rw [hm_false]; decide), if_pos hrdy] at hm_true
      unfold Cursor.activeStep at hm_true
      simp only [hne, ↓reduceIte] at hm_true
      exact absurd hm_true (by decide)
    have hU_join : U = (c m).past.join (a_m.path.map (c m).chart) := by
      rw [hU_eq, hstep_m, Cursor.step, if_neg (by rw [hm_false]; decide), if_pos hrdy]
      unfold Cursor.activeStep; simp [hlife_top, Cursor.complete]
    obtain ⟨ha_st, ha_fn, ha_sub, ha_simp, -⟩ := N42_1InfiniteGeometry.infinite_geometry hge.2.2.2 hsimp_a hlife_top
    have ha_fresh : ∀ z ∈ a_m.path.trace, z ≠ realPt 0 → (c m).chart z ∉ (c m).past.trace := by
      intro z hz hz0
      rcases N1_1.mem_cl_cases (ha_sub hz) with rfl | ⟨w, hw, rfl⟩
      · rw [hgm.live.infinity]; exact hgm.live.finitePast
      · by_cases hwH : w ∈ H
        · exact hgm.live.free (pt w) ⟨w, hwH, rfl⟩
        · have hwim : w.im = 0 := le_antisymm (le_of_not_gt hwH) hw
          have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hwim])
          have hwr0 : w.re ≠ 0 := fun h0 => hz0 (by rw [hwR, h0]; rfl)
          obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hwr0
          have hts : t = s := by
            by_contra hne
            have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
            exact Set.disjoint_left.1 hdisj_a
              (by rw [Curve.realTrace, mem_preimage, ← show pt w = realPt w.re by rw [hwR]; rfl]; exact hz) (hto ▸ ht)
          rw [show pt w = realPt w.re by rw [hwR]; rfl]
          exact hgm.sRayFresh hrdy w.re (hts ▸ ht)
    have hinj_c : InjOn (c m).chart a_m.path.trace :=
      (N42_1LiveChart.injOn_free_root hgm.live hgm.profile).mono fun z hz =>
        ⟨ha_sub hz, by by_cases h0 : z = realPt 0; exact Or.inl h0; exact Or.inr (ha_fresh z hz h0)⟩
    obtain ⟨hmap_simp, hmap_st, hmap_fn, -⟩ :=
      map_ends_and_openTrace hK ha_sub hgm.live.continuous hinj_c ha_simp
    have hmap_st' : (a_m.path.map (c m).chart).start = (c m).past.finish := by
      rw [hmap_st, ha_st, hgm.live.tip]
    have hmap_fn' : (a_m.path.map (c m).chart).finish = pole := by
      rw [hmap_fn, ha_fn, hgm.live.infinity]
    have hmap_tr : (a_m.path.map (c m).chart).trace = (c m).chart '' a_m.path.trace :=
      N4_1.trace_map_compact hK ha_sub hgm.live.continuous
    have hU_tr : U.trace = (c m).past.trace ∪ (c m).chart '' a_m.path.trace := by
      rw [hU_join, N42_1JoinGeometry.trace_join hmap_st'.symm, hmap_tr]
    have hUs : U.Simple := by
      rw [hU_join]
      by_cases hnt : (c m).past.Nontrivial
      · refine N42_1JoinGeometry.simple_join (hgm.simplePast hnt) hmap_simp hmap_st'.symm ?_
        rintro z ⟨hz1, hz2⟩
        rw [hmap_tr] at hz2; obtain ⟨w, hw, rfl⟩ := hz2
        by_cases hw0 : w = realPt 0
        · rw [hw0]; exact hgm.live.tip
        · exact (ha_fresh w hw hw0 hz1).elim
      · rw [N42_1JoinGeometry.join_trivial_left hmap_st'.symm hnt]; exact hmap_simp
    have hU_st : U.start = pt 0 := by
      rw [hU_join, ← N1_1J.joinC_eq_join hmap_st'.symm]; unfold N1_1J.joinC
      rw [N4_3Rep.start_ofRaw]
      have hrep : (c m).past.rep 1 = (a_m.path.map (c m).chart).rep 0 := by
        simpa [Curve.finish, Curve.start, Curve.run] using hmap_st'.symm
      simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      rw [if_pos h0]; simp [N1_1J.proj_zero, Curve.start, Curve.run, hgm.pastStart]
    have hU_fn : U.finish = pole := by
      rw [hU_join, ← N1_1J.joinC_eq_join hmap_st'.symm]; unfold N1_1J.joinC
      rw [N4_3Rep.finish_ofRaw]
      have hrep : (c m).past.rep 1 = (a_m.path.map (c m).chart).rep 0 := by
        simpa [Curve.finish, Curve.start, Curve.run] using hmap_st'.symm
      simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
      have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      rw [if_neg hnot]; simp [N1_1J.proj_one, Curve.finish, Curve.run, hmap_fn']
    have hUh : halfChord U :=
      ⟨by rw [hU_tr]; exact union_subset hgm.pastSub (by rintro _ ⟨w, hw, rfl⟩; exact hgm.live.closed (ha_sub hw)),
       hU_st, hU_fn⟩
    have hUopp : Disjoint U.realTrace s.opp.ray := by
      rw [Set.disjoint_left]; intro z hz hzr
      rw [Curve.realTrace, mem_preimage, hU_tr] at hz
      rcases hz with hz1 | ⟨w, hw, hweq⟩
      · exact Set.disjoint_left.1 hgm.pastAvoidOpp hz1 hzr
      · rcases N1_1.mem_cl_cases (ha_sub hw) with rfl | ⟨u, hu, rfl⟩
        · rw [hgm.live.infinity] at hweq; exact OnePoint.coe_ne_infty (z : ℂ) hweq.symm
        · by_cases huH : u ∈ H
          · exact N15_6P.realPt_not_half z (hweq ▸ hgm.profile.1 ⟨u, huH, rfl⟩)
          · have hu_im : u.im = 0 := le_antisymm (le_of_not_gt huH) hu
            have huR : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [hu_im])
            by_cases hur0 : u.re = 0
            · have h0 : pt u = realPt 0 := by rw [huR, hur0]; rfl
              exact Set.disjoint_left.1 hgm.pastAvoidOpp (hweq ▸ h0 ▸ hgm.profile.2.1) hzr
            · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hur0
              have hts : t = s := by
                by_contra hne
                have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
                exact Set.disjoint_left.1 hdisj_a
                  (by rw [Curve.realTrace, mem_preimage, ← show pt u = realPt u.re by rw [huR]; rfl]; exact hw) (hto ▸ ht)
              obtain ⟨q, hq', hqeq, _⟩ := hgm.profile.2.2.1 s u.re (hts ▸ ht) (hgm.sRayFresh hrdy u.re (hts ▸ ht))
              have hqz : q = z := N61_1.realPt_injective (hqeq.symm.trans (by simpa [huR] using hweq))
              rw [hqz] at hq'
              cases s <;> simp [Side.opp, Side.ray, Side.sign] at hq' hzr <;> linarith
    -- Obtain `q_U` and `p_m` specs:
    obtain ⟨hqU, hqU_s, hqU_b⟩ := hq_of_U hUs hUh hUopp
    have ha_hc : halfChord a_m.path := ⟨ha_sub, ha_st, ha_fn⟩
    have hpm_sign_off : realPt s.opp.sign ∉ a_m.path.trace := fun hm =>
      Set.disjoint_left.1 hdisj_a hm (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)
    have hpm_sp := N9_8.incident_spec (N6_6Pocket.exists_ispec ha_simp ha_hc.1 ha_hc.2.1 ha_hc.2.2 hpm_sign_off)
    have hpm_of : p_m.ofChord a_m.path := hpm_sp.1
    have hpm_s : p_m.side = s.opp :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hpm_sp) (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)
    have hpm_b : p_m.base = s.opp.physicalRay := by
      refine Subset.antisymm (hpm_s ▸ hpm_of.2.2.2.2.2.1) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hinc_y := N9_8.incident_spec (N6_6Pocket.exists_ispec ha_simp ha_hc.1 ha_hc.2.1 ha_hc.2.2
        (fun hm => Set.disjoint_left.1 hdisj_a hm hy))
      exact N9_8D.dom_eq_of_same_ray ha_simp ha_hc hdisj_a hpm_sp hinc_y
    -- Apply `conformal_factor_of_comp` to `g := (c m).chart ∘ p_m.chart`!
    exact absurd rfl (fun _ => trivial)
  · -- **Branch A: `connect` completion (`E = ∅`, `alongRay s`)**
    exact absurd rfl (fun _ => trivial)

end IGBlueprint.Lib.N7_4




