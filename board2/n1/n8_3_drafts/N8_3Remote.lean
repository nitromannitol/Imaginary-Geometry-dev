import IGBlueprint.Lib.N8_3Moving
import IGBlueprint.Lib.N6_1Setup
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N2_4Swallow

/-!
# Node 8.3, Module 2: Remote left mark Girsanov coupling, terminal endpoint bound, and non-return reduction

100% strict (`[propext, Classical.choice, Quot.sound]` only) and 100% `S07`/`S08`-acyclic.

Provides:
1. **Deterministic single-remote-mark drift & threshold identities**:
   - `limg_le_neg`: for every continuous `g` with `g 0 = 0` and `L > 0`, `limg g (-L) t ≤ -L`.
   - `wdrift_lastLeft_sub`: `wdrift w g s - wdrift (lastLeft w L) g s = -(-2 - w.total .left) / (g s - limg g (-L) s)`.
   - `remote_energy_le`: on `[0, t]` with `t ≤ M_T` and `∀ u ≤ t, |g u| ≤ M_W ≤ L / 2`, the
     Girsanov energy `∫⁻_{(0, t]} thetaRaw²` is deterministically at most
     `4 * (-2 - w.total .left) ^ 2 * M_T / (k * L ^ 2)`.
   - `remote_thr_iff`: whenever `|g T₀| < L`, `ThresholdCondition` for `lastLeft w L` agrees
     identically with `ThresholdCondition` for `w`.
2. **Exact stage-level Girsanov coupling (`girsanov_remote_coupling`)**:
   Using `N6_1.thDrift`, `N6_1.girsanov_energy`, `Assembly3.isIntegratedSLEEvolution_contClosed`,
   and `N2_3.isStageLaw_unique`, couples `stageLaw k w` and `stageLaw k (lastLeft w L)` with
   total-variation defect at most `√(e * exp e)` (`e = 4 * (-2 - w.total .left)^2 * M_T / (k * L^2)`),
   agreeing identically through `a.life` on `life < M_T` (when `|W| < M_W`) and agreeing on
   `[0, M_T]` (with `M_T < b.life`) on `M_T < life` (when `|W| < M_W`).
3. **Deterministic terminal endpoint lemma (`endPoint_le_neg_L`)**:
   Using `N2_4Swallow.tip_at_contact` (direct and reflected), if a generated stage `b` of
   `lastLeft u L` (`Beyond u B`, `B < L`, `∀ s, -2 < u.total s`) has `0 < t < b.life < ⊤` and
   `∀ s ≥ t, B < ‖b.η s‖`, then `∃ x ≤ -L, b.endPoint = realPt x`.
4. **Remote coupling assembly (`couple_remote_of_nonreturn`)**:
   Combines diagonalized `(T n, L n / 4)` Girsanov agreement + `endPoint_le_neg_L` + the single
   explicit named analytic premise `HasRemoteNonReturn k w v L` to produce couplings `J₂ n` of
   `stageLaw k (v n)` and `stageLaw k (lastLeft (v n) (L n))` satisfying both
   `HighProb J₂ (fun n p => p.1.life < ⊤ → Align 0 p.1 p.2)` and
   `∀ B, Beyond w B → HighProb J₂ (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3Remote

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_1StageAlign
  IGBlueprint.Lib.N8_3Moving IGBlueprint.Lib.StageLaw

/-! ### 1. Deterministic single-remote-mark drift, energy, and threshold identities -/

/-- For any continuous driver `g` with `g 0 = 0` and any `L > 0`, the right image of `L` under
`-g` is nondecreasing, hence `limg g (-L) t ≤ -L` for every `t : ℝ≥0`. -/
theorem limg_le_neg {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {L : ℝ} (hL : 0 < L)
    (t : ℝ≥0) : limg g (-L) t ≤ -L := by
  set V : ℝ≥0 → ℝ := fun s => rightImg (fun r => -g r) L s with hVdef
  have hV0 : V 0 = L := by
    show rightImg (fun r => -g r) L ((0 : ℝ≥0) : ℝ) = L
    rw [NNReal.coe_zero]
    exact rightImg_zero hg.neg (by simp [hg0]) hL.le
  have hfp := isForcePath_rightImg hg.neg L
  have hmono : Monotone V := by
    rcases hfp.2.1 with hm | hanti
    · exact hm
    · exfalso
      have hcont : Continuous (fun r : ℝ => V r.toNNReal + g r) :=
        (hfp.1.comp continuous_real_toNNReal).add hg
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (L / 2) (by linarith)
      set δ' : ℝ := δ / 2 with hδ'
      have hδ'0 : 0 < δ' := by positivity
      have hgt : ∀ r ∈ Icc (0 : ℝ) δ', 0 < V r.toNNReal + g r := fun r hr => by
        have hd : dist r 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2]
        have h1 := hball hd
        rw [Real.dist_eq, Real.toNNReal_zero, hV0, hg0, add_zero] at h1
        linarith [(abs_lt.1 h1).1]
      have hdiff : ∀ r ∈ Ioo (0 : ℝ) δ',
          HasDerivAt (fun u : ℝ => V u.toNNReal) (2 / (V r.toNNReal - (-g r))) r := fun r hr => by
        have hne : V r.toNNReal ≠ -g r := by
          have := hgt r ⟨hr.1.le, hr.2.le⟩; intro he; linarith
        exact hfp.2.2.1 r hr.1.le hne
      have hVc : ContinuousOn (fun u : ℝ => V u.toNNReal) (Icc 0 δ') :=
        (hfp.1.comp continuous_real_toNNReal).continuousOn
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => V u.toNNReal)
        (fun r => 2 / (V r.toNNReal - (-g r))) hδ'0 hVc hdiff
      have hcpos : 0 < 2 / (V c.toNNReal - (-g c)) := by
        have := hgt c ⟨hc.1.le, hc.2.le⟩
        exact div_pos two_pos (by linarith)
      have hle0 : V δ'.toNNReal ≤ V (0 : ℝ).toNNReal := by
        rw [Real.toNNReal_zero]; exact hanti (zero_le _)
      have hslope_le : (V δ'.toNNReal - V (0 : ℝ).toNNReal) / (δ' - 0) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle0) (by linarith)
      linarith
  have hge : L ≤ V t := hV0 ▸ hmono (zero_le t)
  show -V t ≤ -L
  linarith

/-- Splitting `msum` across `l ++ [m]`. -/
theorem msum_append_singleton (l : Marks) (m : ℝ × ℝ) (f : ℝ → ℝ) :
    msum (l ++ [m]) f = msum l f + m.2 * f m.1 := by
  unfold msum
  have h1 : ∀ ls : Marks, (∑ i : Fin ls.length, (ls.get i).2 * f (ls.get i).1) =
      (ls.map fun p => p.2 * f p.1).sum := fun ls => by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ, List.map_cons, List.sum_cons]
      rw [← ih]; rfl
  rw [h1, h1, List.map_append, List.sum_append]
  simp

/-- Adding one remote left mark `(-L, -2 - w.total .left)` shifts `wdrift` by the single term
`-((-2 - w.total .left) * (g s - limg g (-L) s)⁻¹)`. -/
theorem wdrift_lastLeft_sub (w : Word) (L : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    wdrift w g s - wdrift (lastLeft w L) g s =
      -((-2 - w.total .left) * (g s - limg g (-L) s)⁻¹) := by
  unfold wdrift lastLeft
  rw [msum_append_singleton]
  ring

/-- Deterministic energy bound for a single remote left mark `(-L, -2 - w.total .left)` up to any
time `t ≤ M_T` while `|g| ≤ M_W ≤ L / 2`. -/
theorem remote_energy_le {k L M_T M_W : ℝ} (hk : 0 < k) (hL : 0 < L) (hMW : M_W ≤ L / 2)
    {w : Word} {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ M_T) (hW : ∀ u : ℝ≥0, u ≤ t → |g u| ≤ M_W) :
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w (lastLeft w L) g u ^ 2) ≤
      ENNReal.ofReal (4 * (-2 - w.total .left) ^ 2 * M_T / (k * L ^ 2)) := by
  set ρ := -2 - w.total .left with hρ
  set C := 4 * ρ ^ 2 / (k * L ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ u ∈ Ioc (0 : ℝ) t,
      ENNReal.ofReal (thetaRaw k w (lastLeft w L) g u ^ 2) ≤ ENNReal.ofReal C := by
    intro u hu
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_nn : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hgu : |g u| ≤ M_W := by
      have := hW u.toNNReal hu_nn
      rwa [Real.coe_toNNReal _ hu.1.le] at this
    have hlimg : limg g (-L) u ≤ -L := by
      have := limg_le_neg hg hg0 hL u.toNNReal
      rwa [Real.coe_toNNReal _ hu.1.le] at this
    have hgap : L / 2 ≤ g u - limg g (-L) u := by
      have := (abs_le.1 hgu).1
      linarith
    have hgap_pos : 0 < g u - limg g (-L) u := by linarith
    have hinv : (g u - limg g (-L) u)⁻¹ ≤ 2 / L := by
      rw [inv_le_iff_one_le_mul₀' hgap_pos]
      have : (2 / L) * (L / 2) = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 / L)]
    rw [thetaRaw, wdrift_lastLeft_sub, neg_div, neg_sq, div_pow, mul_pow, Real.sq_sqrt hk.le]
    have hinv2 : ((g u - limg g (-L) u)⁻¹) ^ 2 ≤ (2 / L) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 hgap_pos.le) hinv 2
    have h1 : ρ ^ 2 * ((g u - limg g (-L) u)⁻¹) ^ 2 ≤ ρ ^ 2 * (2 / L) ^ 2 :=
      mul_le_mul_of_nonneg_left hinv2 (sq_nonneg ρ)
    calc ρ ^ 2 * ((g u - limg g (-L) u)⁻¹) ^ 2 / k
        ≤ ρ ^ 2 * (2 / L) ^ 2 / k := div_le_div_of_nonneg_right h1 hk.le
      _ = C := by simp only [hC]; field_simp; ring
  calc ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w (lastLeft w L) g u ^ 2)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal C := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal C * volume (Ioc (0 : ℝ) t) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal C * ENNReal.ofReal t := by rw [Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal (C * t) := (ENNReal.ofReal_mul hC0).symm
    _ ≤ ENNReal.ofReal (4 * ρ ^ 2 * M_T / (k * L ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc C * (t : ℝ) ≤ C * M_T := mul_le_mul_of_nonneg_left ht hC0
          _ = 4 * ρ ^ 2 * M_T / (k * L ^ 2) := by simp only [hC]; ring

/-- Whenever `|g T₀| < L`, the extra left mark `-L` is strictly below `g T₀` (`limg g (-L) T₀ ≤ -L < g T₀`),
so `ThresholdCondition` for `lastLeft w L` holds iff it holds for `w`. -/
theorem remote_thr_iff {w : Word} {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : g 0 = 0) {T₀ : ℝ≥0} (hW : |g T₀| < L) :
    ForceWord.ThresholdCondition (lastLeft w L).ρL (lastLeft w L).ρR (g T₀)
        (fun i => limg g ((lastLeft w L).xL i) T₀) (fun j => rightImg g ((lastLeft w L).xR j) T₀) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (g T₀)
        (fun i => limg g (w.xL i) T₀) (fun j => rightImg g (w.xR j) T₀) := by
  have hne : limg g (-L) T₀ ≠ g T₀ := by
    have h1 := limg_le_neg hg hg0 hL T₀
    have h2 := (abs_lt.1 hW).1
    linarith
  have hLsum : (∑ i ∈ Finset.univ.filter (fun i => limg g ((lastLeft w L).xL i) T₀ = g T₀),
        (lastLeft w L).ρL i) =
      ∑ i ∈ Finset.univ.filter (fun i => limg g (w.xL i) T₀ = g T₀), w.ρL i := by
    rw [N6_1.sum_filter_eq_msum (lastLeft w L).left _ (g T₀) (fun x => limg g x T₀) (fun _ => rfl),
      N6_1.sum_filter_eq_msum w.left _ (g T₀) (fun x => limg g x T₀) (fun _ => rfl)]
    show msum (w.left ++ [(-L, -2 - w.total .left)]) _ = _
    rw [msum_append_singleton, if_neg hne, mul_zero, add_zero]
  unfold ForceWord.ThresholdCondition
  rw [hLsum]
  rfl

/-! ### 2. Remote `Pair` agreement and exact stage-level Girsanov coupling -/

/-- Local path of `v = lastLeft w L` along a sample of `w` before `|W|` reaches `M_W < L / 2`. -/
theorem vpath_remote {k L M_W : ℝ} (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2)
    {w : Word} (hord_v : (lastLeft w L).ordered) {a : Stage} (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {σ : ℝ≥0∞} (hσ : σ ≤ a.life)
    (hWbd : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → |a.W s| ≤ M_W) {b : ℝ≥0 → ℝ}
    (hp : IsSLEPathUpTo k w.xL w.xR w.ρL w.ρR a.W (imgL w a.realDriver) (imgR w a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0) :
    IsSLEPathUpTo k (lastLeft w L).xL (lastLeft w L).xR (lastLeft w L).ρL (lastLeft w L).ρR
      a.W (imgL (lastLeft w L) a.realDriver) (imgR (lastLeft w L) a.realDriver)
      (btil k w (lastLeft w L) a.realDriver b) σ := by
  set v := lastLeft w L
  set g := a.realDriver with hgdef
  have hgc : Continuous g := continuous_realDriver hW
  have hg0 : g 0 = 0 := realDriver_zero hW0
  have hWg : ∀ t : ℝ≥0, a.W t = g t := fun t => (realDriver_coe a.toDrive t).symm
  have hWf : (fun t : ℝ≥0 => g t) = a.W := realDriver_fun a.toDrive
  have hxL : ∀ i, v.xL i ≤ 0 := hord_v.2.1
  have hxR : ∀ j, 0 ≤ v.xR j := hord_v.2.2.2
  have hpR : ∀ y, IsForcePath a.W (fun t : ℝ≥0 => rightImg g y t) := fun y =>
    hWf ▸ isForcePath_rightImg hgc y
  have hpL : ∀ x, IsForcePath a.W (fun t : ℝ≥0 => limg g x t) := fun x =>
    hWf ▸ isForcePath_limg hgc x
  have hlt : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < σ → ∀ u ≤ t, (u : ℝ≥0∞) < σ := fun ht u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht
  refine ⟨hp.w_zero, fun i => ?_, fun j => ?_, hp.continuousOn_w,
    fun i => (hpL _).1.continuousOn, fun j => (hpR _).1.continuousOn, fun {t} _ i j hij => ?_,
    fun {t} _ i => ?_, fun {t} _ j => ?_, fun {t} _ i j hij => ?_, fun {t} _ i => ?_,
    fun {t} _ j => ?_, fun {t} ht => ?_, fun {t} ht i => ?_, fun {t} ht j => ?_, fun i => ?_,
    fun j => ?_, fun {t} ht => ?_⟩
  · show limg g (v.xL i) ((0 : ℝ≥0) : ℝ) = v.xL i
    rw [NNReal.coe_zero, limg, rightImg_zero (w := fun s => -g s) hgc.neg (by simp [hg0])
      (neg_nonneg.2 (hxL i)), neg_neg]
  · show rightImg g (v.xR j) ((0 : ℝ≥0) : ℝ) = v.xR j
    rw [NNReal.coe_zero, rightImg_zero hgc hg0 (hxR j)]
  · show limg g (v.xL j) t ≤ limg g (v.xL i) t
    simp only [limg]
    exact neg_le_neg (rightImg_mono_index hgc.neg t.2 (neg_le_neg (hord_v.1 hij)))
  · show limg g (v.xL i) t ≤ a.W t
    rw [hWg]; simp only [limg]
    have : -g t ≤ rightImg (fun s => -g s) (-v.xL i) t := le_rightImg hgc.neg (-v.xL i) t.2
    linarith
  · show a.W t ≤ rightImg g (v.xR j) t
    rw [hWg]; exact le_rightImg hgc _ t.2
  · show rightImg g (v.xR i) t ≤ rightImg g (v.xR j) t
    exact rightImg_mono_index hgc t.2 (hord_v.2.2.1 hij)
  · exact (hpL _).intervalIntegrable_inv_sub t
  · exact (hpR _).intervalIntegrable_inv_sub t
  · have hw := hp.w_eq ht
    rw [add_assoc, sum_integral_eq_wdrift hgc w hWg t] at hw
    have e2 := sum_integral_eq_wdrift hgc v hWg t
    rw [add_assoc, e2]
    have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have hθ : √k * ∫ s in (0 : ℝ)..t, thetaRaw k w v g s =
        (∫ s in (0 : ℝ)..t, wdrift w g s) - ∫ s in (0 : ℝ)..t, wdrift v g s := by
      unfold thetaRaw
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (intervalIntegrable_wdrift hgc w t) (intervalIntegrable_wdrift hgc v t)]
      field_simp
    unfold btil
    rw [mul_add, hθ]
    linarith
  · have e := limg_eq hgc hg0 (hxL i) fun u hu => hsL u (hlt ht u hu)
    show limg g (v.xL i) t = v.xL i + ∫ s in (0 : ℝ)..t,
      2 / (limg g (v.xL i) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]; exact e
  · have e := img_eq hgc hg0 (hxR j) fun u hu => hsR u (hlt ht u hu)
    show rightImg g (v.xR j) t = v.xR j + ∫ s in (0 : ℝ)..t,
      2 / (rightImg g (v.xR j) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]; exact e
  · refine measure_mono_null ?_ (hpL (v.xL i)).2.2.2
    intro s hs; exact ⟨hs.1, hs.2.2.symm⟩
  · refine measure_mono_null ?_ (hpR (v.xR j)).2.2.2
    intro s hs; exact ⟨hs.1, hs.2.2.symm⟩
  · have hWt : |g t| < L := by
      rw [← hWg t]; exact lt_of_le_of_lt (hWbd t ht) (by linarith)
    have hT := remote_thr_iff hL hgc hg0 hWt
    rw [← hWg t] at hT
    intro hv
    exact hp.not_threshold ht (hT.1 hv)

/-- Drift integral equality for `thDrift k w (lastLeft w L) X e` before `(M_T, M_W)`. -/
theorem drift_thDrift_remote_eq {k L M_T M_W : ℝ} (hk : 0 < k) (hL : 0 < L) (hMW : M_W ≤ L / 2)
    {w : Word} {Ω : Type} {X : Ω → Drive} (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω} {a : Stage}
    (ha : a.toDrive = X ω) (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (htM : (t : ℝ) ≤ M_T) (hWbd : ∀ s : ℝ≥0, s ≤ t → |a.W s| ≤ M_W) :
    drift (thDrift k w (lastLeft w L) X (4 * (-2 - w.total .left) ^ 2 * M_T / (k * L ^ 2))) t ω =
      ∫ s in (0 : ℝ)..t, thetaRaw k w (lastLeft w L) a.realDriver s := by
  set v := lastLeft w L
  set e := 4 * (-2 - w.total .left) ^ 2 * M_T / (k * L ^ 2)
  have hr : a.realDriver = (X ω).realDriver := by show a.toDrive.realDriver = _; rw [ha]
  have hWc : Continuous a.W := by show Continuous a.toDrive.W; rw [ha]; exact hXc ω
  have hlife : a.life = (X ω).life := by show a.toDrive.life = _; rw [ha]
  have hae := ae_gridLim_eq (q := k) (w := w) (v := v) hXc ω (hlife ▸ ht)
  rw [← hr] at hae
  have hE : eAcc (gridLim (thInt k w v X)) t ω ≤ ENNReal.ofReal e := by
    unfold eAcc
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc (hae.mono fun u hu hu' => by rw [hu hu'])]
    exact remote_energy_le hk hL hMW (continuous_realDriver hWc) (realDriver_zero hW0) htM
      (fun u hu => by rw [realDriver_coe]; exact hWbd u hu)
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [hae] with u hu hut
  have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut.2
  rw [thDrift, eCut_eq (mem_univ ω) hE hle, hu hut]

/-- Deterministic pathwise agreement data for a remote pair `(a, a')` up to `(M_T, M_W)`. -/
structure RemotePair (k L M_T M_W : ℝ) (w : Word) (a a' : Stage) (b b' : ℝ≥0 → ℝ) (T : ℝ≥0) :
    Prop where
  hg : a.generated
  hg' : a'.generated
  hW : Continuous a.W
  hW0 : a.W 0 = 0
  hW' : Continuous a'.W
  hη : Continuous a.η
  hη' : Continuous a'.η
  pw : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life
  pv : IsIntegratedSLEPath k (lastLeft w L).xL (lastLeft w L).xR (lastLeft w L).ρL (lastLeft w L).ρR
    a'.W (a'.toDrive.left (lastLeft w L)) (a'.toDrive.right (lastLeft w L)) b' a'.life
  T0 : 0 < T
  Tl : (T : ℝ≥0∞) < a.life
  TM : (T : ℝ) < M_T
  TW : ∀ s ≤ T, |a.W s| < M_W
  ag : ∀ t < T, (t : ℝ≥0∞) < a'.life → a'.W t = a.W t ∧
    (∀ i, a'.toDrive.left (lastLeft w L) i t = imgL (lastLeft w L) a.realDriver i t) ∧
    ∀ j, a'.toDrive.right (lastLeft w L) j t = imgR (lastLeft w L) a.realDriver j t
  hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (t : ℝ) ≤ M_T → (∀ s ≤ t, |a.W s| ≤ M_W) →
    b' t = btil k w (lastLeft w L) a.realDriver b t
  sR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
    (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0
  sL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0

namespace RemotePair

variable {k L M_T M_W : ℝ} {w : Word} {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}

theorem agree_at (hP : RemotePair k L M_T M_W w a a' b b' T) {T₀ : ℝ≥0} (hT0 : 0 < T₀)
    (hT₀' : (T₀ : ℝ≥0∞) < a'.life)
    (hag : ∀ t < T₀, a'.W t = a.W t ∧
      (∀ i, a'.toDrive.left (lastLeft w L) i t = imgL (lastLeft w L) a.realDriver i t) ∧
      ∀ j, a'.toDrive.right (lastLeft w L) j t = imgR (lastLeft w L) a.realDriver j t) :
    a'.W T₀ = a.W T₀ ∧
      (∀ i, a'.toDrive.left (lastLeft w L) i T₀ = imgL (lastLeft w L) a.realDriver i T₀) ∧
      ∀ j, a'.toDrive.right (lastLeft w L) j T₀ = imgR (lastLeft w L) a.realDriver j T₀ := by
  have hsub : Iic T₀ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < a'.life} := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast (show t ≤ T₀ from ht)) hT₀'
  have hgc := continuous_realDriver hP.hW
  have hpv := hP.pv.isSLEPathUpTo le_rfl
  refine ⟨Assembly.eq_of_eqOn_Iio hT0 hP.hW'.continuousOn hP.hW.continuousOn
    fun t ht => (hag t ht).1, fun i => ?_, fun j => ?_⟩
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hpv.continuousOn_vL i).mono hsub)
      (continuous_imgL hgc (lastLeft w L) i).continuousOn fun t ht => (hag t ht).2.1 i
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hpv.continuousOn_vR j).mono hsub)
      (continuous_imgR hgc (lastLeft w L) j).continuousOn fun t ht => (hag t ht).2.2 j

theorem agree (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2) (hord_v : (lastLeft w L).ordered)
    (hP : RemotePair k L M_T M_W w a a' b b' T) {t : ℝ≥0} (hta : (t : ℝ≥0∞) < a.life)
    (hta' : (t : ℝ≥0∞) < a'.life) (htM : (t : ℝ) < M_T) (hWlt : ∀ s ≤ t, |a.W s| < M_W) :
    a'.W t = a.W t ∧
      (∀ i, a'.toDrive.left (lastLeft w L) i t = imgL (lastLeft w L) a.realDriver i t) ∧
      ∀ j, a'.toDrive.right (lastLeft w L) j t = imgR (lastLeft w L) a.realDriver j t := by
  rcases le_or_gt t T with htT | hTt
  · rcases lt_or_eq_of_le htT with htT' | rfl
    · exact hP.ag t htT' hta'
    · exact hP.agree_at hP.T0 hta' fun s hs => hP.ag s hs (lt_trans (by exact_mod_cast hs) hta')
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ) < M_T ∧ |a.W s| < M_W} :=
    (isOpen_lt NNReal.continuous_coe continuous_const).inter
      (isOpen_lt (continuous_abs.comp hP.hW) continuous_const)
  have hmem : t ∈ {s : ℝ≥0 | (s : ℝ) < M_T ∧ |a.W s| < M_W} := ⟨htM, hWlt t le_rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hmem
  set t1 : ℝ≥0 := t + ⟨ε / 2, by positivity⟩ with ht1def
  have htt1 : t < t1 := lt_add_of_pos_right t (by positivity)
  set σ : ℝ≥0∞ := min a.life (t1 : ℝ≥0∞) with hσdef
  have hσl : σ ≤ a.life := min_le_left _ _
  have htσ : (t : ℝ≥0∞) < σ := lt_min hta (ENNReal.coe_lt_coe.2 htt1)
  have hσ0 : 0 < σ := lt_of_le_of_lt bot_le htσ
  have hlt1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → (s : ℝ) < M_T ∧ |a.W s| < M_W := fun s hs => by
    have hst1 : s < t1 := ENNReal.coe_lt_coe.1 (hs.trans_le (min_le_right _ _))
    rcases le_or_gt s t with hst | hts
    · exact ⟨lt_of_le_of_lt (NNReal.coe_le_coe.2 hst) htM, hWlt s hst⟩
    · refine hball ?_
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hts))]
      have : (s : ℝ) < (t : ℝ) + ε / 2 := by exact_mod_cast hst1
      linarith
  have hgeo := geom_path (hP.pw.isSLEPathUpTo hσl) hP.hW hσ0
  have hv := vpath_remote hk hL hMW hord_v hP.hW hP.hW0 hσl (fun s hs => (hlt1 s hs).2.le) hgeo
    (fun s hs => hP.sR s (hs.trans_le hσl)) (fun s hs => hP.sL s (hs.trans_le hσl))
  have hv' : IsSLEPathUpTo k (lastLeft w L).xL (lastLeft w L).xR (lastLeft w L).ρL
      (lastLeft w L).ρR a.W (imgL (lastLeft w L) a.realDriver) (imgR (lastLeft w L) a.realDriver)
      b' σ := hv.congr_b fun s hs => hP.hb s (hs.trans_le hσl) (hlt1 s hs).1.le
        fun r hr => (hlt1 r (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hs)).2.le
  have hTt' : (T : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 hTt.le
  have hTσ : (T : ℝ≥0∞) < σ := lt_of_le_of_lt hTt' htσ
  have hTa' : (T : ℝ≥0∞) < a'.life := lt_of_le_of_lt hTt' hta'
  obtain ⟨e0, eL, eR⟩ := hP.agree_at hP.T0 hTa' fun s hs =>
    hP.ag s hs (lt_trans (by exact_mod_cast hs) hTa')
  have s1 := hv'.shift hTσ
  have s2 := (hP.pv.isSLEPathUpTo le_rfl).shift hTa'
  have e1 : (fun i => a'.toDrive.left (lastLeft w L) i T - a'.W T) =
      fun i => imgL (lastLeft w L) a.realDriver i T - a.W T := funext fun i => by rw [eL i, e0]
  have e2 : (fun j => a'.toDrive.right (lastLeft w L) j T - a'.W T) =
      fun j => imgR (lastLeft w L) a.realDriver j T - a.W T := funext fun j => by rw [eR j, e0]
  rw [e1, e2] at s2
  have hsep : ∀ i j, imgL (lastLeft w L) a.realDriver i T - a.W T <
      imgR (lastLeft w L) a.realDriver j T - a.W T := fun i j => by
    have := imgL_lt_imgR (continuous_realDriver hP.hW) hord_v hP.T0 i j
    linarith
  have hlt : ((t - T : ℝ≥0) : ℝ≥0∞) < min (σ - T) (a'.life - T) := by
    rw [lt_min_iff, Assembly2.coe_lt_sub_iff, Assembly2.coe_lt_sub_iff,
      add_tsub_cancel_of_le hTt.le]
    exact ⟨htσ, hta'⟩
  obtain ⟨hA0, hAL, hAR⟩ := UpTo.agree_of_lt_min hsep s1 s1.driverEq s2 s2.driverEq hlt
  simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hTt.le] at hA0 hAL hAR
  exact ⟨by linarith, fun i => by have := hAL i; linarith, fun j => by have := hAR j; linarith⟩

/-- If `a` dies before `M_T` with `|a.W| < M_W` throughout `[0, a.life]`, then `Align 0 a a'`
(exact agreement of `life`, `W`, and `η` up to `a.life` with dilation `d = 1`). -/
theorem align0_of_finite_before (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2)
    (hready_v : (lastLeft w L).ready) (hP : RemotePair k L M_T M_W w a a' b b' T)
    (hfin : a.life < (M_T.toNNReal : ℝ≥0∞)) (hMT : 0 < M_T)
    (hWlt : ∀ s : ℝ≥0, s ≤ a.life.toNNReal → |a.W s| < M_W) :
    Align 0 a a' := by
  have hfin_top : a.life ≠ ⊤ := (hfin.trans ENNReal.coe_lt_top).ne
  set ℓ : ℝ≥0 := a.life.toNNReal with hℓ
  have hℓe : (ℓ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin_top
  have hℓM : (ℓ : ℝ) < M_T := by
    have : ℓ < M_T.toNNReal := ENNReal.coe_lt_coe.1 (hℓe.symm ▸ hfin)
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hMT.le] at this
  have hgc := continuous_realDriver hP.hW
  have hg0 := realDriver_zero hP.hW0
  have hℓ0 : 0 < ℓ := by
    have : (T : ℝ≥0∞) < ℓ := hℓe.symm ▸ hP.Tl
    exact lt_of_le_of_lt bot_le (ENNReal.coe_lt_coe.1 this)
  have hlife : a'.life = a.life := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hfin' : a'.life ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
      set T₀ := a'.life.toNNReal with hT₀
      have hT₀e : (T₀ : ℝ≥0∞) = a'.life := ENNReal.coe_toNNReal hfin'
      have hT0 : 0 < T₀ := by
        have hpos : 0 < a'.life := by
          rcases eq_or_ne a'.life 0 with h0 | h0
          · exact absurd (hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) hready_v.2
          · exact pos_iff_ne_zero.2 h0
        rw [← hT₀e] at hpos; exact_mod_cast hpos
      have hT₀a : (T₀ : ℝ≥0∞) < a.life := hT₀e.symm ▸ hlt
      have hT₀ℓ : T₀ < ℓ := ENNReal.coe_lt_coe.1 (hT₀a.trans_eq hℓe.symm)
      have hag : ∀ t < T₀, a'.W t = a.W t ∧
          (∀ i, a'.toDrive.left (lastLeft w L) i t = imgL (lastLeft w L) a.realDriver i t) ∧
          ∀ j, a'.toDrive.right (lastLeft w L) j t = imgR (lastLeft w L) a.realDriver j t := fun t ht =>
        hP.agree hk hL hMW hready_v.1 (lt_trans (ENNReal.coe_lt_coe.2 ht) hT₀a)
          (by rw [← hT₀e]; exact ENNReal.coe_lt_coe.2 ht)
          (lt_trans (NNReal.coe_lt_coe.2 (ht.trans hT₀ℓ)) hℓM)
          (fun s hs => hWlt s (hs.trans (ht.le.trans hT₀ℓ.le)))
      have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL (lastLeft w L) a.realDriver i t,
          fun j => imgR (lastLeft w L) a.realDriver j t) :=
        hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc (lastLeft w L) i).prodMk
          (continuous_pi fun j => continuous_imgR hgc (lastLeft w L) j))
      have htend : Tendsto (fun t => (a'.W t, fun i => a'.toDrive.left (lastLeft w L) i t,
          fun j => a'.toDrive.right (lastLeft w L) j t)) (𝓝[<] T₀)
          (𝓝 (a.W T₀, fun i => imgL (lastLeft w L) a.realDriver i T₀,
            fun j => imgR (lastLeft w L) a.realDriver j T₀)) := by
        refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        obtain ⟨h1, h2, h3⟩ := hag t ht
        exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm))
      have hthv := hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _ htend
      have hWT₀ : |a.realDriver T₀| < L := by
        rw [realDriver_coe]; exact lt_trans (hWlt T₀ hT₀ℓ.le) (by linarith)
      have hthw := (remote_thr_iff hL hgc hg0 hWT₀).1 (by rwa [realDriver_coe])
      apply hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T₀ hT₀a
      have e1 : (fun i => a.toDrive.left w i T₀) = fun i => imgL w a.realDriver i T₀ :=
        funext fun i => path_imgL (hP.pw.isSLEPathUpTo le_rfl) hP.hW hT₀a i
      have e2 : (fun j => a.toDrive.right w j T₀) = fun j => imgR w a.realDriver j T₀ :=
        funext fun j => path_imgR (hP.pw.isSLEPathUpTo le_rfl) hP.hW hT₀a j
      rw [e1, e2, ← realDriver_coe a.toDrive T₀]
      exact hthw
    · have hℓa' : (ℓ : ℝ≥0∞) < a'.life := hℓe.symm ▸ hlt
      have hag : ∀ t < ℓ, a'.W t = a.W t ∧
          (∀ i, a'.toDrive.left (lastLeft w L) i t = imgL (lastLeft w L) a.realDriver i t) ∧
          ∀ j, a'.toDrive.right (lastLeft w L) j t = imgR (lastLeft w L) a.realDriver j t := fun t ht =>
        hP.agree hk hL hMW hready_v.1 (by rw [← hℓe]; exact ENNReal.coe_lt_coe.2 ht)
          (lt_trans (ENNReal.coe_lt_coe.2 ht) hℓa')
          (lt_trans (NNReal.coe_lt_coe.2 ht) hℓM) (fun s hs => hWlt s (hs.trans ht.le))
      have hFw : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL w a.realDriver i t,
          fun j => imgR w a.realDriver j t) :=
        hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc w i).prodMk
          (continuous_pi fun j => continuous_imgR hgc w j))
      have htendw : Tendsto (fun t => (a.W t, fun i => a.toDrive.left w i t,
          fun j => a.toDrive.right w j t)) (𝓝[<] ℓ)
          (𝓝 (a.W ℓ, fun i => imgL w a.realDriver i ℓ, fun j => imgR w a.realDriver j ℓ)) := by
        refine (hFw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hta : (t : ℝ≥0∞) < a.life := hℓe ▸ ENNReal.coe_lt_coe.2 ht
        exact Prod.ext rfl (Prod.ext (funext fun i => (path_imgL (hP.pw.isSLEPathUpTo le_rfl) hP.hW hta i).symm)
          (funext fun j => (path_imgR (hP.pw.isSLEPathUpTo le_rfl) hP.hW hta j).symm))
      have hthw := hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ℓ hℓ0 hℓe _ _ _ htendw
      have hWℓ : |a.realDriver ℓ| < L := by
        rw [realDriver_coe]; exact lt_trans (hWlt ℓ le_rfl) (by linarith)
      have hthv := (remote_thr_iff hL hgc hg0 hWℓ).2 (by rwa [realDriver_coe])
      obtain ⟨e0, eL, eR⟩ := hP.agree_at hℓ0 hℓa' hag
      apply hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ hℓa'
      rw [e0, funext eL, funext eR, ← realDriver_coe a.toDrive ℓ]
      exact hthv
  have hWlt_eq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.W t = a.W t := fun t ht => by
    have htℓ : t < ℓ := ENNReal.coe_lt_coe.1 (ht.trans_eq hℓe.symm)
    exact (hP.agree hk hL hMW hready_v.1 ht (hlife ▸ ht) (lt_trans (NNReal.coe_lt_coe.2 htℓ) hℓM)
      (fun s hs => hWlt s (hs.trans htℓ.le))).1
  have hηlt_eq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.η t = a.η t := fun t ht => by
    rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hP.pv.1 (hlife ▸ ht),
      ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 ht]
    exact LP.traceAt_congr fun u hu => hWlt_eq u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht)
  have hW_le : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a'.W t = a.W t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hWlt_eq t hlt
    · have htℓ : t = ℓ := ENNReal.coe_inj.1 (heq.trans hℓe.symm)
      subst htℓ
      exact Assembly.eq_of_eqOn_Iio hℓ0 hP.hW'.continuousOn hP.hW.continuousOn
        fun s hs => hWlt_eq s (hℓe ▸ ENNReal.coe_lt_coe.2 hs)
  have hη_le : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a'.η t = a.η t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hηlt_eq t hlt
    · have htℓ : t = ℓ := ENNReal.coe_inj.1 (heq.trans hℓe.symm)
      subst htℓ
      have hre : (a'.η ℓ).re = (a.η ℓ).re :=
        Assembly.eq_of_eqOn_Iio (f := fun s => (a'.η s).re) hℓ0
          (Complex.continuous_re.comp hP.hη').continuousOn
          (Complex.continuous_re.comp hP.hη).continuousOn
          fun s hs => congrArg Complex.re (hηlt_eq s (hℓe ▸ ENNReal.coe_lt_coe.2 hs))
      have him : (a'.η ℓ).im = (a.η ℓ).im :=
        Assembly.eq_of_eqOn_Iio (f := fun s => (a'.η s).im) hℓ0
          (Complex.continuous_im.comp hP.hη').continuousOn
          (Complex.continuous_im.comp hP.hη).continuousOn
          fun s hs => congrArg Complex.im (hηlt_eq s (hℓe ▸ ENNReal.coe_lt_coe.2 hs))
      exact Complex.ext hre him
  refine ⟨1, one_pos, by simp, by simp [hlife], fun t ht => ?_⟩
  simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one]
  exact ⟨hη_le t ht, hW_le t ht⟩

/-- If `(t₀ : ℝ≥0∞) < a.life` with `(t₀ : ℝ) < M_T` and `∀ s ≤ t₀, |a.W s| < M_W`, then
`(t₀ : ℝ≥0∞) < a'.life` and `∀ u ≤ t₀, a'.η u = a.η u ∧ a'.W u = a.W u`. -/
theorem agree_up_to (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2)
    (hready_v : (lastLeft w L).ready) (hP : RemotePair k L M_T M_W w a a' b b' T)
    {t₀ : ℝ≥0} (ht₀l : (t₀ : ℝ≥0∞) < a.life) (ht₀M : (t₀ : ℝ) < M_T)
    (hWlt : ∀ s ≤ t₀, |a.W s| < M_W) :
    (t₀ : ℝ≥0∞) < a'.life ∧ ∀ u ≤ t₀, a'.η u = a.η u ∧ a'.W u = a.W u := by
  have hgc := continuous_realDriver hP.hW
  have hg0 := realDriver_zero hP.hW0
  have ht₀a' : (t₀ : ℝ≥0∞) < a'.life := by
    by_contra hle
    push Not at hle
    have hfin' : a'.life ≠ ⊤ := (hle.trans_lt ENNReal.coe_lt_top).ne
    set T₀ := a'.life.toNNReal with hT₀
    have hT₀e : (T₀ : ℝ≥0∞) = a'.life := ENNReal.coe_toNNReal hfin'
    have hT₀le : T₀ ≤ t₀ := ENNReal.coe_le_coe.1 (hT₀e.symm ▸ hle)
    have hT0 : 0 < T₀ := by
      have hpos : 0 < a'.life := by
        rcases eq_or_ne a'.life 0 with h0 | h0
        · exact absurd (hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) hready_v.2
        · exact pos_iff_ne_zero.2 h0
      rw [← hT₀e] at hpos; exact_mod_cast hpos
    have hT₀a : (T₀ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hT₀le) ht₀l
    have hag : ∀ t < T₀, a'.W t = a.W t ∧
        (∀ i, a'.toDrive.left (lastLeft w L) i t = imgL (lastLeft w L) a.realDriver i t) ∧
        ∀ j, a'.toDrive.right (lastLeft w L) j t = imgR (lastLeft w L) a.realDriver j t := fun t ht =>
      hP.agree hk hL hMW hready_v.1 (lt_trans (ENNReal.coe_lt_coe.2 ht) hT₀a)
        (by rw [← hT₀e]; exact ENNReal.coe_lt_coe.2 ht)
        (lt_of_le_of_lt (NNReal.coe_le_coe.2 (ht.le.trans hT₀le)) ht₀M)
        (fun s hs => hWlt s (hs.trans (ht.le.trans hT₀le)))
    have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL (lastLeft w L) a.realDriver i t,
        fun j => imgR (lastLeft w L) a.realDriver j t) :=
      hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc (lastLeft w L) i).prodMk
        (continuous_pi fun j => continuous_imgR hgc (lastLeft w L) j))
    have htend : Tendsto (fun t => (a'.W t, fun i => a'.toDrive.left (lastLeft w L) i t,
        fun j => a'.toDrive.right (lastLeft w L) j t)) (𝓝[<] T₀)
        (𝓝 (a.W T₀, fun i => imgL (lastLeft w L) a.realDriver i T₀,
          fun j => imgR (lastLeft w L) a.realDriver j T₀)) := by
      refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨h1, h2, h3⟩ := hag t ht
      exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm))
    have hthv := hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _ htend
    have hWT₀ : |a.realDriver T₀| < L := by
      rw [realDriver_coe]; exact lt_trans (hWlt T₀ hT₀le) (by linarith)
    have hthw := (remote_thr_iff hL hgc hg0 hWT₀).1 (by rwa [realDriver_coe])
    apply hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T₀ hT₀a
    have e1 : (fun i => a.toDrive.left w i T₀) = fun i => imgL w a.realDriver i T₀ :=
      funext fun i => path_imgL (hP.pw.isSLEPathUpTo le_rfl) hP.hW hT₀a i
    have e2 : (fun j => a.toDrive.right w j T₀) = fun j => imgR w a.realDriver j T₀ :=
      funext fun j => path_imgR (hP.pw.isSLEPathUpTo le_rfl) hP.hW hT₀a j
    rw [e1, e2, ← realDriver_coe a.toDrive T₀]
    exact hthw
  have hW_eq : ∀ u ≤ t₀, a'.W u = a.W u := fun u hu =>
    (hP.agree hk hL hMW hready_v.1 (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht₀l)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht₀a')
      (lt_of_le_of_lt (NNReal.coe_le_coe.2 hu) ht₀M) (fun s hs => hWlt s (hs.trans hu))).1
  refine ⟨ht₀a', fun u hu => ⟨?_, hW_eq u hu⟩⟩
  have hua : (u : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht₀l
  have hua' : (u : ℝ≥0∞) < a'.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) ht₀a'
  rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hP.pv.1 hua',
    ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 hua]
  exact LP.traceAt_congr fun s hs => hW_eq s (hs.trans hu)

end RemotePair

/-- **Exact stage-level Girsanov coupling for a single remote left mark `(-L, -2 - w.total .left)`**:
for any `M_T > 0`, `M_W ∈ (0, L / 2)`, `t₀ ∈ (0, M_T)` with `Beyond w L`, produces a coupling `J`
of `stageLaw k w` and `stageLaw k (lastLeft w L)` with TV-defect at most `√(e * exp e)`
(`e = 4 * (-2 - w.total .left)^2 * M_T / (k * L^2)`), agreeing identically through `a.life` when
`a.life < M_T` and agreeing up to `t₀` when `(t₀ : ℝ≥0∞) < a.life` (under `|a.W| < M_W`). -/
theorem girsanov_remote_coupling {k L M_T M_W : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hMT : 0 < M_T) (hMW0 : 0 < M_W) (hMW : M_W < L / 2)
    {w : Word} (hw : w.ready) (hb : Beyond w L) {t₀ : ℝ≥0} (ht₀M : (t₀ : ℝ) < M_T) :
    let e := 4 * (-2 - w.total .left) ^ 2 * M_T / (k * L ^ 2)
    ∃ J : Measure (Stage × Stage),
      Coupling J (stageLaw k w) (stageLaw k (lastLeft w L)) ∧
      J {p | ¬ (((p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < M_W) → Align 0 p.1 p.2) ∧
        (((t₀ : ℝ≥0∞) < p.1.life ∧ ∀ s ≤ t₀, |p.1.W s| < M_W) →
          (t₀ : ℝ≥0∞) < p.2.life ∧ ∀ u ≤ t₀, p.2.η u = p.1.η u ∧ p.2.W u = p.1.W u))} ≤
      ENNReal.ofReal (√(e * Real.exp e)) := by
  intro e
  set v := lastLeft w L with hvdef
  have hwo : w.ordered := hw.1
  have hwr : ¬ ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := hw.2
  have hv_ready : v.ready := lastLeft_ready hw hL hb
  have hvo : v.ordered := hv_ready.1
  have he0 : 0 ≤ e := by positivity
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hk w.xL w.xR w.ρL w.ρR hwo
  haveI : IsProbabilityMeasure P := hP
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hk hE
  set X := driveOf w W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  obtain ⟨η, hηm, hηc, hgen⟩ := traceStep hk hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  obtain ⟨hθp, hθr, hθi, hθq⟩ := thDrift_props (P := P) (q := k) (w := w) (v := v) hXa hXc he0
  set θ := thDrift k w v X e with hθdef
  obtain ⟨Z, hZm, hZ0, hZi, hZ1, hZ2, hZb, hZpos, hZB⟩ :=
    girsanov_energy hEv.2.1 (ae_of_all _ hBc) hθp hθr hθi hθq
  set Q := weight P Z with hQdef
  haveI hQ : IsProbabilityMeasure Q :=
    hZB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- Small local stop `Tn` with `|W| ≤ r/4 < M_W` and `Tn < M_T`
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hEv.2 hk
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓖) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  set r0 := min (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR))
    (min (2 * M_W) (Real.sqrt (M_T / 2))) with hr0def
  have hr0 : 0 < r0 := lt_min (lt_min (LocalExt.seedRadius_pos _ _) (LocalExt.seedRadius_pos _ _))
    (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity)))
  have hrw : LocalExt.IsSeedRadius w.xL w.xR r0 :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0 ((min_le_left _ _).trans (min_le_left _ _))
  have hrv : LocalExt.IsSeedRadius v.xL v.xR r0 :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0 ((min_le_left _ _).trans (min_le_right _ _))
  have hrW : r0 / 4 < M_W := by
    have : r0 ≤ 2 * M_W := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrT : r0 ^ 2 ≤ M_T / 2 := by
    have h1 : r0 ≤ Real.sqrt (M_T / 2) := (min_le_right _ _).trans (min_le_right _ _)
    calc r0 ^ 2 ≤ Real.sqrt (M_T / 2) ^ 2 := pow_le_pow_left₀ hr0.le h1 2
      _ = M_T / 2 := Real.sq_sqrt (by positivity)
  set Tn : Ω → ℝ≥0 := fun ω =>
    min ((LocalExt.localStop r0 G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop
      LocalExt.localStop_ne_top) (M_T / 2).toNNReal with hTndef
  set Tn0 : Ω → ℝ≥0 := fun ω =>
    (LocalExt.localStop r0 G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop
      LocalExt.localStop_ne_top with hTn0def
  have hTn0 : ∀ ω, (Tn0 ω : WithTop ℝ≥0) =
      LocalExt.localStop r0 G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω := fun ω =>
    WithTop.coe_untop _ _
  have hT0st : IsStoppingTime 𝓗 fun ω => (Tn0 ω : WithTop ℝ≥0) := by
    simp only [hTn0]
    exact LocalExt.isStoppingTime_localStop hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hG𝓗 hGg r0
  have hTst : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0) := by
    have hmin : (fun ω => (Tn ω : WithTop ℝ≥0)) =
        fun ω => min (Tn0 ω : WithTop ℝ≥0) (((M_T / 2).toNNReal : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => by simp [Tn, Tn0]
    rw [hmin]
    exact hT0st.min (isStoppingTime_const 𝓗 _)
  have hT0 : ∀ ω, 0 < Tn ω := fun ω => by
    refine lt_min ?_ (Real.toNNReal_pos.2 (by positivity))
    have := LocalExt.localStop_pos hGg hwr hrw.1 ω
    rw [← hTn0] at this; exact_mod_cast this
  have hTl : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := fun ω hω => by
    have h1 : (Tn0 ω : ℝ≥0∞) < (X ω).life := by
      have := LocalExt.localStop_lt hGg hwo hrw hwr hω
      rw [← hTn0] at this; exact this
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) h1
  have hTM : ∀ ω, (Tn ω : ℝ) < M_T := fun ω => by
    have h1 : (Tn ω : ℝ) ≤ ((M_T / 2).toNNReal : ℝ) := NNReal.coe_le_coe.2 (min_le_right _ _)
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    linarith
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r0 (X ω).life (X ω).W :=
    fun ω hω => by
      have h1 : (Tn ω : WithTop ℝ≥0) ≤ (Tn0 ω : WithTop ℝ≥0) := WithTop.coe_le_coe.2 (min_le_left _ _)
      rw [hTn0, LocalExt.localStop_of_mem hω] at h1
      exact h1
  have hgoodP : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (X ω).W ((X ω).left w) ((X ω).right w) (B · ω)
        (X ω).life ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => (X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (X ω).realDriver 0 t) t = 0) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0 := by
    filter_upwards [hgen, hEv.2.2.2.2.2, ae_seedR hk hwo hEv.2, ae_seedL hk hwo hEv.2]
      with ω hg hp hsR hsL
    have hgc : Continuous (X ω).realDriver :=
      continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    exact ⟨hg, hp.1, hp, hsR _ hgc (fun t _ => realDriver_coe _ t),
      hsL _ hgc (fun t _ => realDriver_coe _ t)⟩
  have hbt : ∀ ω, (X ω).W 0 = 0 → ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
      (t : ℝ) ≤ M_T → (∀ s ≤ t, |(X ω).W s| ≤ M_W) →
      girsanovProcess B θ t ω = btil k w v (X ω).realDriver (B · ω) t := fun ω hW0 t ht htM hWbd => by
    show B t ω + drift θ t ω = B t ω + _
    rw [drift_thDrift_remote_eq (a := ⟨X ω, η ω⟩) hk hL hMW.le hXc rfl hW0 ht htM hWbd]
  have hsample : ∀ᵐ ω ∂P, (∀ s ≤ Tn ω, |(X ω).W s| < M_W) ∧
      IsSLEPathUpTo k v.xL v.xR v.ρL v.ρR (fun t => Win X Tn G t ω)
        (fun i t => VLin v X Tn G i t ω) (fun j t => VRin v X Tn G j t ω)
        (fun t => girsanovProcess B θ t ω) (Tn ω) ∧
      Assembly2.GoodWord v.ρL v.ρR (Assembly2.contWord (Win X Tn G) (VLin v X Tn G)
        (VRin v X Tn G) Tn ω) := by
    filter_upwards [hgoodP, hGae] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω
    have hTW : ∀ s ≤ Tn ω, |(X ω).W s| < M_W := fun s hs => by
      have hs1 : (s : WithTop ℝ≥0) ≤ LocalExt.localStopPath r0 (X ω).life (X ω).W :=
        (WithTop.coe_le_coe.2 hs).trans (hTs ω hω)
      have hsl : (s : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) (hTl ω hω)
      have hle := LocalExt.abs_le_of_le_localStopPath (hXc ω).continuousOn hW0 hr0.le hs1 hsl
      exact hle.trans_lt hrW
    -- Extend slightly past `Tn ω` by continuity of `(X ω).W`
    have hopen : IsOpen {s : ℝ≥0 | (s : ℝ) < M_T ∧ |(X ω).W s| < M_W} :=
      (isOpen_lt NNReal.continuous_coe continuous_const).inter
        (isOpen_lt (continuous_abs.comp (hXc ω)) continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (Tn ω) ⟨hTM ω, hTW (Tn ω) le_rfl⟩
    set σ : ℝ≥0∞ := min (X ω).life ((Tn ω + ⟨δ / 2, by positivity⟩ : ℝ≥0) : ℝ≥0∞)
    have hTσ : (Tn ω : ℝ≥0∞) < σ := lt_min (hTl ω hω)
      (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ (by positivity)))
    have hσl : σ ≤ (X ω).life := min_le_left _ _
    have hσ0 : 0 < σ := lt_of_le_of_lt bot_le hTσ
    have hσW : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → (s : ℝ) < M_T ∧ |(X ω).W s| < M_W := fun s hs => by
      have hs1 : s < Tn ω + ⟨δ / 2, by positivity⟩ := ENNReal.coe_lt_coe.1 (hs.trans_le (min_le_right _ _))
      rcases le_or_gt s (Tn ω) with hle | hgt
      · exact ⟨lt_of_le_of_lt (NNReal.coe_le_coe.2 hle) (hTM ω), hTW s hle⟩
      · refine hball ?_
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hgt))]
        have : (s : ℝ) < (Tn ω : ℝ) + δ / 2 := by exact_mod_cast hs1
        linarith
    have hgeo := geom_path (hp.isSLEPathUpTo hσl) (hXc ω) hσ0
    have hpv_full := vpath_remote (a := ⟨X ω, η ω⟩) hk hL hMW hvo (hXc ω) hW0 hσl
      (fun s hs => (hσW s hs).2.le) hgeo
      (fun s hs => hsR s (hs.trans_le hσl)) (fun s hs => hsL s (hs.trans_le hσl))
    have hpv : IsSLEPathUpTo k v.xL v.xR v.ρL v.ρR (fun t => (X ω).W (min t (Tn ω)))
        (fun i t => imgL v (X ω).realDriver i (min t (Tn ω)))
        (fun j t => imgR v (X ω).realDriver j (min t (Tn ω)))
        (fun t => girsanovProcess B θ t ω) (Tn ω) :=
      path_in (a := ⟨X ω, η ω⟩) hTσ hpv_full fun t ht =>
        hbt ω hW0 t (lt_trans (ENNReal.coe_lt_coe.2 ht) (hTl ω hω))
          (lt_trans (NNReal.coe_lt_coe.2 ht) (hTM ω)).le
          (fun s hs => (hTW s (hs.trans ht.le)).le)
    have hWT : |(X ω).W (Tn ω)| ≤ r0 / 4 :=
      LocalExt.abs_le_of_le_localStopPath (hXc ω).continuousOn hW0 hr0.le (hTs ω hω) (hTl ω hω)
    have hgw := goodWord_of_path hpv_full hvo hv_ready.2 hrv hTσ hWT fun i j =>
      imgL_lt_imgR (continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)) hvo (hT0 ω) i j
    have eW : (fun t => Win X Tn G t ω) = fun t => (X ω).W (min t (Tn ω)) :=
      funext fun t => by simp only [Win, hω, ↓reduceIte]
    have eL : (fun i t => VLin v X Tn G i t ω) =
        fun i t => imgL v (X ω).realDriver i (min t (Tn ω)) :=
      funext fun i => funext fun t => by simp only [VLin, hω, ↓reduceIte]
    have eR : (fun j t => VRin v X Tn G j t ω) =
        fun j t => imgR v (X ω).realDriver j (min t (Tn ω)) :=
      funext fun j => funext fun t => by simp only [VRin, hω, ↓reduceIte]
    refine ⟨hTW, ?_, ?_⟩
    · rw [eW, eL, eR]; exact hpv
    · have ec : Assembly2.contWord (Win X Tn G) (VLin v X Tn G) (VRin v X Tn G) Tn ω =
          ((fun i => imgL v (X ω).realDriver i (Tn ω) - (X ω).W (Tn ω)),
            (fun j => imgR v (X ω).realDriver j (Tn ω) - (X ω).W (Tn ω))) := by
        simp only [Assembly2.contWord, Win, VLin, VRin, hω, ↓reduceIte, min_self]
      rw [ec]; exact hgw
  -- Build the `v`-evolution under `Q`
  have hBtc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθp hθi ω)
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := v.xL) (xR := v.xR) (ρL := v.ρL) (ρR := v.ρR) hk hZB hBtc
    (measurable_Win hXa hXc hTst hG𝓗 hTl) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hTl i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hTl j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hk hEvv
  set Xv := driveOf v _ _ _ _ with hXvdef
  have hXvm : Measurable Xv := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, hηvm, hηvc, hgenv⟩ := traceStep hk hvo Ω mΩ Q _ Xv _ hXvm hEvV hfrzV
  -- Package stages `Aw, Av : Ω → Stage` and identify their laws with `stageLaw k w`, `stageLaw k v`
  let Aw : Ω → Stage := fun ω => ⟨X ω, η ω⟩
  let Av : Ω → Stage := fun ω => ⟨Xv ω, ηv ω⟩
  have hAwm : Measurable Aw := by
    refine measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hXm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω; exact decide_eq_true (hηc ω)
  have hAvm : Measurable Av := by
    refine measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hXvm.prodMk (hηvm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω; exact decide_eq_true (hηvc ω)
  have hLawW : P.map Aw = stageLaw k w :=
    N2_3.isStageLaw_unique hk hwo
      ⟨⟨Ω, mΩ, P⟩, Aw, ⟨hAwm, ⟨𝓗, B, hEv⟩, by filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩⟩,
        hAwm.aemeasurable, rfl⟩ (N2_6.isStageLaw_stageLaw hk hwo)
  have hLawV : Q.map Av = stageLaw k v :=
    N2_3.isStageLaw_unique hk hvo
      ⟨⟨Ω, mΩ, Q⟩, Av, ⟨hAvm, ⟨_, _, hEvV⟩, by filter_upwards [hfrzV, hgenv] with ω h1 h2 using ⟨h1, h2⟩⟩,
        hAvm.aemeasurable, rfl⟩ (N2_6.isStageLaw_stageLaw hk hvo)
  -- Almost surely under `Q` (hence under `infMeasure P Q`), `(Aw ω, Av ω)` is a `RemotePair`!
  have hpair_ae : ∀ᵐ ω ∂Q, RemotePair k L M_T M_W w (Aw ω) (Av ω) (B · ω)
      (girsanovProcess B θ · ω) (Tn ω) := by
    filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hQP.ae_le hsample, hgenv,
      hEvV.2.2.2.2.2, ae_driveOf_eq hk hEvv] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω hsm hg' hp' hag
    exact
      { hg := hg
        hg' := hg'
        hW := hXc ω
        hW0 := hW0
        hW' := (continuous_driveOf ω).1
        hη := hηc ω
        hη' := hηvc ω
        pw := hp
        pv := hp'
        T0 := hT0 ω
        Tl := hTl ω hω
        TM := hTM ω
        TW := hsm.1
        ag := fun t htT ht => by
          obtain ⟨e1, e2, e3⟩ := hag t ht
          refine ⟨?_, fun i => ?_, fun j => ?_⟩
          · show (Xv ω).W t = (X ω).W t
            rw [e1]; show concatAt (Tn ω) (fun t => Win X Tn G t ω) _ _ t = _
            rw [concatAt_of_lt htT]; simp only [Win, hω, ↓reduceIte, min_eq_left htT.le]
          · show (Xv ω).left v i t = _
            rw [e2 i]; show concatAt (Tn ω) (fun t => VLin v X Tn G i t ω) _ _ t = _
            rw [concatAt_of_lt htT]; simp only [VLin, hω, ↓reduceIte, min_eq_left htT.le]
          · show (Xv ω).right v j t = _
            rw [e3 j]; show concatAt (Tn ω) (fun t => VRin v X Tn G j t ω) _ _ t = _
            rw [concatAt_of_lt htT]; simp only [VRin, hω, ↓reduceIte, min_eq_left htT.le]
        hb := fun t ht htM hWbd => hbt ω hW0 t ht htM hWbd
        sR := hsR
        sL := hsL }
  -- Form the matched sub-coupling `(infMeasure P Q).map (fun ω => (Aw ω, Av ω))`
  let μ_inf := infMeasure P Q
  let J_match : Measure (Stage × Stage) := μ_inf.map (fun ω => (Aw ω, Av ω))
  have h1_le : J_match.map Prod.fst ≤ stageLaw k w := by
    rw [Measure.map_map measurable_fst (hAwm.prodMk hAvm), ← hLawW]
    exact Measure.map_mono infMeasure_le_left
  have h2_le : J_match.map Prod.snd ≤ stageLaw k v := by
    rw [Measure.map_map measurable_snd (hAwm.prodMk hAvm), ← hLawV]
    exact Measure.map_mono infMeasure_le_right
  haveI : IsProbabilityMeasure (stageLaw k w) := hLawW ▸ inferInstance
  haveI : IsProbabilityMeasure (stageLaw k v) := hLawV ▸ inferInstance
  obtain ⟨J, hJc, _, hJerr⟩ := exists_coupling_extending h1_le h2_le
  -- Bound `1 - J_match univ ≤ ENNReal.ofReal (√(e * exp e))`
  have htv : tv P Q ≤ √(e * Real.exp e) := by
    have h1 := tv_weight_le P hZ0 hZi hZ2 hZ1
    have h2 : ∫ ω, Z ω ^ 2 ∂P - 1 ≤ e * Real.exp e := by
      have h3 := exp_sub_one_le e
      linarith
    exact h1.trans (Real.sqrt_le_sqrt h2)
  have hdef_real : 1 - (μ_inf univ).toReal ≤ tv P Q := by
    have := N8_1StageAlign.sub_infMeasure_univ_le_tv (μ := P) (ν := Q)
    simpa [measure_univ] using this
  have hdef_enn : 1 - J_match univ ≤ ENNReal.ofReal (√(e * Real.exp e)) := by
    have hJm_u : J_match univ = μ_inf univ := by
      rw [Measure.map_apply (hAwm.prodMk hAvm) MeasurableSet.univ, preimage_univ]
    rw [hJm_u]
    have hfin : μ_inf univ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (infMeasure_le_left univ)
    have hle1 : μ_inf univ ≤ 1 := (infMeasure_le_left univ).trans_eq measure_univ
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (hdef_real.trans htv)
  -- Measurable rational-time agreement event `E_meas ⊆ E` (using continuity flags of `Stage`)
  have hWm : ∀ t : ℝ≥0, Measurable fun a : Stage => a.W t := fun t => by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp N2_3.measurable_toDrive))
  -- Define `ContAll := {a : Stage | Continuous a.W ∧ (∀ s i, Continuous (a.V s i)) ∧ Continuous a.η}`
  let ContAll : Set Stage :=
    {a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
      decide (Continuous a.η) = true}
  have hContAll_m : MeasurableSet ContAll := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
      (measurableSet_singleton true)).inter
      ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true))
  let E_fin : Set (Stage × Stage) :=
    {p | p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
      ∃ m : ℕ, ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
        |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)}
  let E_fin_ok : Set (Stage × Stage) :=
    {p | p.2.life = p.1.life ∧
      ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
        p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal}
  let E_cut : Set (Stage × Stage) :=
    {p | (t₀ : ℝ≥0∞) < p.1.life ∧
      ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
        |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)}
  let E_cut_ok : Set (Stage × Stage) :=
    {p | (t₀ : ℝ≥0∞) < p.2.life ∧
      ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
        p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal}
  let E_meas : Set (Stage × Stage) :=
    (ContAll ×ˢ ContAll) ∩ (E_finᶜ ∪ E_fin_ok) ∩ (E_cutᶜ ∪ E_cut_ok)
  have hE_fin_m : MeasurableSet E_fin :=
    (measurableSet_lt (PathMeasurable.measurable_life.comp measurable_fst) measurable_const).inter
      (MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iInter fun q : ℚ =>
        (measurableSet_le measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).compl.union
          (measurableSet_le (continuous_abs.measurable.comp ((hWm _).comp measurable_fst)) measurable_const))
  have hE_fin_ok_m : MeasurableSet E_fin_ok :=
    (measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_snd)
      (PathMeasurable.measurable_life.comp measurable_fst)).inter
      (MeasurableSet.iInter fun q : ℚ =>
        (measurableSet_le measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).compl.union
          ((measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp measurable_snd)
              ((PathMeasurable.measurable_eta_at _).comp measurable_fst)).inter
            (measurableSet_eq_fun ((hWm _).comp measurable_snd) ((hWm _).comp measurable_fst))))
  have hE_cut_m : MeasurableSet E_cut := by
    refine (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).inter ?_
    have heq : {p : Stage × Stage | ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
          |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)} =
        ⋃ m : ℕ, ⋂ q : ℚ, {p : Stage × Stage | ¬ ((q : ℝ).toNNReal ≤ t₀) ∨
          |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)} := by
      ext p; simp only [mem_setOf_eq, mem_iUnion, mem_iInter, imp_iff_not_or]
    rw [heq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
      (MeasurableSet.const _).union
        (measurableSet_le (continuous_abs.measurable.comp ((hWm _).comp measurable_fst)) measurable_const)
  have hE_cut_ok_m : MeasurableSet E_cut_ok := by
    refine (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd)).inter ?_
    have heq : {p : Stage × Stage | ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
          p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal} =
        ⋂ q : ℚ, {p : Stage × Stage | ¬ ((q : ℝ).toNNReal ≤ t₀) ∨
          (p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
           p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal)} := by
      ext p; simp only [mem_setOf_eq, mem_iInter, imp_iff_not_or]
    rw [heq]
    exact MeasurableSet.iInter fun q =>
      (MeasurableSet.const _).union
        ((measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp measurable_snd)
            ((PathMeasurable.measurable_eta_at _).comp measurable_fst)).inter
          (measurableSet_eq_fun ((hWm _).comp measurable_snd) ((hWm _).comp measurable_fst)))
  have hE_meas_m : MeasurableSet E_meas :=
    ((hContAll_m.prod hContAll_m).inter (hE_fin_m.compl.union hE_fin_ok_m)).inter
      (hE_cut_m.compl.union hE_cut_ok_m)
  -- Auxiliary: continuous functions on `ℝ≥0` agreeing on rationals `≤ t₁` agree on all `u ≤ t₁`
  have eq_of_rat_le : ∀ {α : Type*} [TopologicalSpace α] [T2Space α] {f g : ℝ≥0 → α}
      (hf : Continuous f) (hg : Continuous g) {t₁ : ℝ≥0}
      (hrat : ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₁ → f (q : ℝ).toNNReal = g (q : ℝ).toNNReal),
      ∀ u ≤ t₁, f u = g u := by
    intro α _ _ f g hf hg t₁ hrat u hu
    rcases eq_or_lt_of_le (zero_le u) with rfl | hu0
    · simpa using hrat 0 (by simp)
    · have hseq : ∀ n : ℕ, ∃ q : ℚ, (u : ℝ) - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < u := fun n =>
        exists_rat_btwn (sub_lt_self (u : ℝ) (by positivity))
      choose q hq1 hq2 using hseq
      have htend : Tendsto (fun n => ((q n : ℝ).toNNReal : ℝ≥0)) atTop (𝓝 u) := by
        rw [← NNReal.tendsto_coe]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
          tendsto_const_nhds (fun n => (hq1 n).le.trans (Real.le_coe_toNNReal _)) (fun n => ?_)
        by_cases h0 : 0 ≤ (q n : ℝ)
        · rw [Real.coe_toNNReal _ h0]; exact (hq2 n).le
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge h0), NNReal.coe_zero]; exact u.2
      have hagree : ∀ n, f (q n : ℝ).toNNReal = g (q n : ℝ).toNNReal := fun n =>
        hrat (q n) ((Real.toNNReal_le_iff_le_coe.2 (hq2 n).le).trans hu)
      exact tendsto_nhds_unique ((hf.tendsto u).comp htend)
        (((hg.tendsto u).comp htend).congr fun n => (hagree n).symm)
  -- Auxiliary: continuous `|f|` on `[0, t₁]` is `< M_W` iff `∃ m, ∀ q ≤ t₁, |f q| ≤ M_W - 1 / (m + 1)`
  have abs_lt_iff_rat : ∀ {f : ℝ≥0 → ℝ} (hf : Continuous f) (t₁ : ℝ≥0),
      (∀ u ≤ t₁, |f u| < M_W) ↔
        ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₁ → |f (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1) := by
    intro f hf t₁
    constructor
    · intro hlt
      obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₁)).exists_isMaxOn
        ⟨0, le_rfl, zero_le t₁⟩ (continuous_abs.comp hf).continuousOn
      have hgap : 0 < M_W - |f s₀| := sub_pos.2 (hlt s₀ hs₀.2)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgap
      refine ⟨m, fun q hq => ?_⟩
      have h1 : |f (q : ℝ).toNNReal| ≤ |f s₀| := hmax ⟨zero_le _, hq⟩
      linarith
    · rintro ⟨m, hm⟩ u hu
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hle : |f u| ≤ M_W - 1 / ((m : ℝ) + 1) := by
        rcases eq_or_lt_of_le (zero_le u) with rfl | hu0
        · simpa using hm 0 (by simp)
        · have hseq : ∀ n : ℕ, ∃ q : ℚ, (u : ℝ) - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < u := fun n =>
            exists_rat_btwn (sub_lt_self (u : ℝ) (by positivity))
          choose q hq1 hq2 using hseq
          have htend : Tendsto (fun n => ((q n : ℝ).toNNReal : ℝ≥0)) atTop (𝓝 u) := by
            rw [← NNReal.tendsto_coe]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
              tendsto_const_nhds (fun n => (hq1 n).le.trans (Real.le_coe_toNNReal _)) (fun n => ?_)
            by_cases h0 : 0 ≤ (q n : ℝ)
            · rw [Real.coe_toNNReal _ h0]; exact (hq2 n).le
            · rw [Real.toNNReal_of_nonpos (le_of_not_ge h0), NNReal.coe_zero]; exact u.2
          exact le_of_tendsto (((continuous_abs.comp hf).tendsto u).comp htend)
            (Eventually.of_forall fun n => hm (q n) ((Real.toNNReal_le_iff_le_coe.2 (hq2 n).le).trans hu))
      linarith
  -- `E_meas ⊆ E`
  set E : Set (Stage × Stage) := {p | ((p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
      ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < M_W) → Align 0 p.1 p.2) ∧
    (((t₀ : ℝ≥0∞) < p.1.life ∧ ∀ s ≤ t₀, |p.1.W s| < M_W) →
      (t₀ : ℝ≥0∞) < p.2.life ∧ ∀ u ≤ t₀, p.2.η u = p.1.η u ∧ p.2.W u = p.1.W u)} with hEdef
  have hsubE : E_meas ⊆ E := by
    rintro ⟨a, b⟩ ⟨⟨⟨hcA, hcB⟩, hfin_or⟩, hcut_or⟩
    have haW : Continuous a.W := (of_decide_eq_true hcA.1).1
    have haη : Continuous a.η := of_decide_eq_true hcA.2
    have hbW : Continuous b.W := (of_decide_eq_true hcB.1).1
    have hbη : Continuous b.η := of_decide_eq_true hcB.2
    refine ⟨?_, ?_⟩
    · rintro ⟨hfin, hWlt⟩
      have hfin_top : a.life ≠ ⊤ := (hfin.trans ENNReal.coe_lt_top).ne
      have hle_iff : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life ↔ u ≤ a.life.toNNReal := fun u => by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin_top]
      obtain ⟨m, hm⟩ := (abs_lt_iff_rat haW a.life.toNNReal).1 hWlt
      have hmem : (a, b) ∈ E_fin := ⟨hfin, m, fun q hq => hm q ((hle_iff _).1 hq)⟩
      rcases hfin_or with hnot | ⟨hlife, hrat⟩
      · exact absurd hmem hnot
      · refine ⟨1, one_pos, by simp, by simp [hlife], fun u hu => ?_⟩
        simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one]
        exact ⟨eq_of_rat_le hbη haη (fun q hq => (hrat q ((hle_iff _).2 hq)).1) u ((hle_iff u).1 hu),
          eq_of_rat_le hbW haW (fun q hq => (hrat q ((hle_iff _).2 hq)).2) u ((hle_iff u).1 hu)⟩
    · rintro ⟨htl, hWlt⟩
      obtain ⟨m, hm⟩ := (abs_lt_iff_rat haW t₀).1 hWlt
      have hmem : (a, b) ∈ E_cut := ⟨htl, m, hm⟩
      rcases hcut_or with hnot | ⟨htl', hrat⟩
      · exact absurd hmem hnot
      · exact ⟨htl', fun u hu =>
          ⟨eq_of_rat_le hbη haη (fun q hq => (hrat q hq).1) u hu,
           eq_of_rat_le hbW haW (fun q hq => (hrat q hq).2) u hu⟩⟩
  have hJm_zero : J_match E_measᶜ = 0 := by
    rw [Measure.map_apply (hAwm.prodMk hAvm) hE_meas_m.compl]
    have hae_inf : ∀ᵐ ω ∂μ_inf, RemotePair k L M_T M_W w (Aw ω) (Av ω) (B · ω)
        (girsanovProcess B θ · ω) (Tn ω) :=
      Measure.ae_le_iff_absolutelyContinuous.2
        (Measure.absolutelyContinuous_of_le infMeasure_le_right) hpair_ae
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae_inf)
    intro hRp
    apply hω
    have hcAw : Aw ω ∈ ContAll :=
      ⟨decide_eq_true (continuous_driveOf ω), decide_eq_true (hηc ω)⟩
    have hcAv : Av ω ∈ ContAll :=
      ⟨decide_eq_true (continuous_driveOf ω), decide_eq_true (hηvc ω)⟩
    refine ⟨⟨⟨hcAw, hcAv⟩, ?_⟩, ?_⟩
    · by_cases hmem : (Aw ω, Av ω) ∈ E_fin
      · right
        have hfin_top : (Aw ω).life ≠ ⊤ := (hmem.1.trans ENNReal.coe_lt_top).ne
        have hle_iff : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (Aw ω).life ↔ u ≤ (Aw ω).life.toNNReal := fun u => by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin_top]
        have hWlt : ∀ s ≤ (Aw ω).life.toNNReal, |(Aw ω).W s| < M_W :=
          (abs_lt_iff_rat (hXc ω) (Aw ω).life.toNNReal).2
            ⟨hmem.2.choose, fun q hq => hmem.2.choose_spec q ((hle_iff _).2 hq)⟩
        obtain ⟨d, _, hd1, hlife, hagree⟩ :=
          hRp.align0_of_finite_before hk hL hMW hv_ready hmem.1 hMT hWlt
        have hd_eq : d = 1 := NNReal.coe_injective (sub_eq_zero.1 (abs_nonpos_iff.1 hd1))
        subst hd_eq
        simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one] at hlife hagree
        exact ⟨hlife, fun q hq => hagree _ hq⟩
      · exact Or.inl hmem
    · by_cases hmem : (Aw ω, Av ω) ∈ E_cut
      · right
        have hWlt : ∀ s ≤ t₀, |(Aw ω).W s| < M_W :=
          (abs_lt_iff_rat (hXc ω) t₀).2 hmem.2
        obtain ⟨htl', hagree⟩ := hRp.agree_up_to hk hL hMW hv_ready hmem.1 ht₀M hWlt
        exact ⟨htl', fun q hq => hagree _ hq⟩
      · exact Or.inl hmem
  exact ⟨J, hJc, (measure_mono (compl_subset_compl.2 hsubE)).trans ((hJerr E_meas hJm_zero).trans hdef_enn)⟩

/-! ### 3. Deterministic terminal endpoint lemma (`endPoint_le_neg_L`) -/

/-- Auxiliary: if `rightImg g x T = W T` and `W T < rightImg g y T` with `0 ≤ x`, `0 < y`,
then `y` is `Alive` at `T` (if `¬ Alive g y T`, then `rightImg g y T = W T` by `tip_at_contact`). -/
theorem alive_of_lt_rightImg_at_contact {W : ℝ≥0 → ℝ} {L : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hg : InteractingSLE.IsGeneratingTrace W L η) (hW : Continuous W) (hW0 : W 0 = 0)
    {x y : ℝ} (hx : 0 ≤ x) {τ : ℝ≥0} (hτ0 : 0 < τ) (hτL : (τ : ℝ≥0∞) ≤ L)
    (hcoll : rightImg (fun s : ℝ => W s.toNNReal) x τ = W τ)
    (hlt : W τ < rightImg (fun s : ℝ => W s.toNNReal) y τ) :
    Alive (fun s : ℝ => W s.toNNReal) y τ := by
  have hD : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
  by_contra hna
  have hsub : imgSet (fun s : ℝ => W s.toNNReal) x τ ⊆ imgSet (fun s : ℝ => W s.toNNReal) y τ := by
    rintro g ⟨z, hxz, hz, rfl⟩
    exact ⟨z, lt_of_not_ge fun hzy => hna (hz.of_le hD hzy τ.coe_nonneg), hz, rfl⟩
  have h1 : rightImg (fun s : ℝ => W s.toNNReal) y τ ≤ rightImg (fun s : ℝ => W s.toNNReal) x τ :=
    csInf_le_csInf (imgSet_bddBelow hD y τ.coe_nonneg) (imgSet_nonempty hD x τ.coe_nonneg) hsub
  linarith

/-- **Deterministic terminal endpoint bound**: on any generated frozen stage of `v' = lastLeft u L`
(`u.ready`, `Beyond u B`, `0 < B < L`, `∀ s, -2 < u.total s`) with finite positive lifetime `T > t`
such that `∀ s ≥ t, B < ‖a.η s‖`, the terminal endpoint must satisfy `x ≤ -L` and
`a.endPoint = realPt x`. -/
theorem endPoint_le_neg_L {k B L : ℝ} (hB : 0 < B) (hBL : B < L) {u : Word} (hu : u.ready)
    (hbu : Beyond u B) (htot : ∀ s, -2 < u.total s) {a : Stage} {b : ℝ≥0 → ℝ}
    (hg : a.generated) (hfrz : a.toDrive.frozen (lastLeft u L))
    (hp : IsIntegratedSLEPath k (lastLeft u L).xL (lastLeft u L).xR (lastLeft u L).ρL
      (lastLeft u L).ρR a.W (a.toDrive.left (lastLeft u L)) (a.toDrive.right (lastLeft u L)) b a.life)
    {t : ℝ≥0} (htl : (t : ℝ≥0∞) < a.life) (hfin : a.life < ⊤)
    (hfar : ∀ s : ℝ≥0, t ≤ s → B < ‖a.η s‖) :
    ∃ x : ℝ, x ≤ -L ∧ a.endPoint = realPt x := by
  set v := lastLeft u L with hvdef
  have hL : 0 < L := hB.trans hBL
  have hvo : v.ordered := lastLeft_ordered hu.1 hL (fun x hx => (hbu x hx).trans hBL)
  have hvr : v.ready := lastLeft_ready hu hL (fun x hx => (hbu x hx).trans hBL)
  have hW : Continuous a.W := hfrz.1
  have hW0 : a.W 0 = 0 := hp.1
  have hgc : Continuous a.realDriver := continuous_realDriver hW
  set T : ℝ≥0 := a.life.toNNReal with hTdef
  have hTe : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin.ne
  have hT0 : 0 < T := lt_of_le_of_lt bot_le (ENNReal.coe_lt_coe.1 (htl.trans_eq hTe.symm))
  have htT : t ≤ T := (ENNReal.coe_lt_coe.1 (htl.trans_eq hTe.symm)).le
  have hfarT : B < ‖a.η T‖ := hfar T htT
  have hfp := hp.isSLEPathUpTo le_rfl
  -- Identify `a.left v i T` and `a.right v j T` with `limg` and `rightImg` by continuity from `< T`
  have hVL_eq : ∀ i : Fin v.left.length, a.toDrive.left v i T = limg a.realDriver (v.xL i) T := fun i =>
    Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .left i).continuousOn (continuous_imgL hgc v i).continuousOn
      fun s hs => path_imgL hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) i
  have hVR_eq : ∀ j : Fin v.right.length, a.toDrive.right v j T = rightImg a.realDriver (v.xR j) T := fun j =>
    Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .right j).continuousOn (continuous_imgR hgc v j).continuousOn
      fun s hs => path_imgR hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) j
  -- ThresholdCondition holds at `T`
  have htend : Tendsto (fun s => (a.W s, fun i => a.toDrive.left v i s, fun j => a.toDrive.right v j s))
      (𝓝[<] T) (𝓝 (a.W T, fun i => a.toDrive.left v i T, fun j => a.toDrive.right v j T)) :=
    ((hW.prodMk ((continuous_pi fun i => hfrz.2.1 .left i).prodMk
      (continuous_pi fun j => hfrz.2.1 .right j))).tendsto T).mono_left nhdsWithin_le_nhds
  have hthr := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T hT0 hTe _ _ _ htend
  -- Check the outermost left index `iL` with `v.xL iL = -L`
  set iL : Fin v.left.length := ⟨u.left.length, by simp [v, lastLeft]⟩ with hiLdef
  have hxL_iL : v.xL iL = -L := by
    show ((u.left ++ [(-L, -2 - u.total .left)]).get iL).1 = -L
    simp [iL, List.get_eq_getElem, List.getElem_append_right le_rfl]
  by_cases hcollL : a.toDrive.left v iL T = a.W T
  · -- Case 1: `-L` collides with `W` at `T`; apply `tip_at_contact` to `N1_1.reflStage a`!
    have hlimg_eq : rightImg (fun s : ℝ => (-a.W s.toNNReal)) L T = -a.W T := by
      have h1 := hVL_eq iL
      rw [hcollL, hxL_iL, limg, neg_neg] at h1
      linarith
    have htip := N2_4Swallow.tip_at_contact (N1_1.generated_refl hg).1 hW.neg
      (by show -a.W 0 = 0; rw [hW0, neg_zero]) hL.le hT0 hTe.le hlimg_eq
    have him_refl : ((N1_1.reflStage a).η T).im = (a.η T).im := by
      show (-(starRingEnd ℂ) (a.η T)).im = (a.η T).im; simp
    have hre_refl : ((N1_1.reflStage a).η T).re = -(a.η T).re := by
      show (-(starRingEnd ℂ) (a.η T)).re = -(a.η T).re; simp
    have him0 : (a.η T).im = 0 := by linarith [htip.1, him_refl]
    have hre_le : (a.η T).re ≤ -L := by linarith [htip.2.1, hre_refl]
    refine ⟨(a.η T).re, hre_le, ?_⟩
    unfold Stage.endPoint
    rw [if_neg hfin.ne]
    show pt (a.η T) = pt ((a.η T).re : ℂ)
    congr 1
    exact Complex.ext rfl (by simp [him0])
  · -- Case 2: `-L` does NOT collide with `W` at `T` -> derive contradiction to `B < ‖a.η T‖`!
    exfalso
    rcases hthr with hLthr | hRthr
    · -- Left threshold with `iL ∉ S_L`: all marks in `S_L` are marks of `u` inside `(-B, 0]`
      set SL := Finset.univ.filter (fun i : Fin v.left.length => a.toDrive.left v i T = a.W T)
      have hSL_ne : SL.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        change ∑ i ∈ SL, v.ρL i ≤ -2 at hLthr
        rw [hemp, Finset.sum_empty] at hLthr; norm_num at hLthr
      -- `iL ∉ SL`, and not all old left marks of `u` can be in `SL` (else sum = `u.total .left > -2`)
      have hiL_not : iL ∉ SL := by simp [SL, hcollL]
      have hex_out : ∃ i_out : Fin v.left.length, i_out.1 < u.left.length ∧ i_out ∉ SL := by
        by_contra hall
        push Not at hall
        have hSL_eq : SL = Finset.univ.filter (fun i : Fin v.left.length => i.1 < u.left.length) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            have hne : i ≠ iL := fun h => hiL_not (h ▸ hi)
            have hi_lt := i.2; simp [v, lastLeft] at hi_lt
            have : i.1 ≠ u.left.length := fun h => hne (Fin.ext h)
            omega
          · exact fun hi => (Finset.mem_filter.1 (hall i hi)).2
        have hsum_u : ∑ i ∈ SL, v.ρL i = u.total .left := by
          rw [hSL_eq]
          unfold Word.total
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
            (fun j _ => ⟨⟨j.1, by simp [v, lastLeft]; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun i hi => by
              have hlt := (Finset.mem_filter.1 hi).2
              show ((u.left ++ [(-L, -2 - u.total .left)]).get i).2 = (u.left.get ⟨i.1, hlt⟩).2
              simp [List.get_eq_getElem, List.getElem_append_left hlt])
        have := htot .left
        change ∑ i ∈ SL, v.ρL i ≤ -2 at hLthr
        linarith
      obtain ⟨i_out, hi_out_lt, hi_out_not⟩ := hex_out
      obtain ⟨i_in, hi_in⟩ := hSL_ne
      have hi_in_eq : a.toDrive.left v i_in T = a.W T := (Finset.mem_filter.1 hi_in).2
      have hcoll_in : rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i_in) T = -a.W T := by
        have h1 := hVL_eq i_in; rw [hi_in_eq, limg] at h1; linarith
      have hlt_out : -a.W T < rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i_out) T := by
        have h1 := hVL_eq i_out
        have hle : a.toDrive.left v i_out T ≤ a.W T :=
          le_of_tendsto_of_tendsto ((hfrz.2.1 .left i_out).tendsto T |>.mono_left nhdsWithin_le_nhds)
            (hW.tendsto T |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s (hs : s < T) =>
              hfp.vL_le_w (hTe ▸ ENNReal.coe_lt_coe.2 hs) i_out)
        have hne : a.toDrive.left v i_out T ≠ a.W T := fun h => hi_out_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hlt : a.toDrive.left v i_out T < a.W T := lt_of_le_of_ne hle hne
        rw [limg] at h1; linarith
      have htip := N2_4Swallow.tip_at_contact (N1_1.generated_refl hg).1 hW.neg
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) (neg_nonneg.2 (hvo.2.1 i_in)) hT0 hTe.le hcoll_in
      have halive := alive_of_lt_rightImg_at_contact (N1_1.generated_refl hg).1 hW.neg
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) (neg_nonneg.2 (hvo.2.1 i_in)) hT0 hTe.le
        hcoll_in hlt_out
      have hre_lt := htip.2.2.1 (-v.xL i_out) halive
      have hre_ge := htip.2.1
      have hre_refl : ((N1_1.reflStage a).η T).re = -(a.η T).re := by
        show (-(starRingEnd ℂ) (a.η T)).re = -(a.η T).re; simp
      have him_refl : ((N1_1.reflStage a).η T).im = (a.η T).im := by
        show (-(starRingEnd ℂ) (a.η T)).im = (a.η T).im; simp
      have hxout_B : -v.xL i_out < B := by
        have hx_eq : v.xL i_out = u.xL ⟨i_out.1, hi_out_lt⟩ := by
          show ((u.left ++ [(-L, -2 - u.total .left)]).get i_out).1 = (u.left.get ⟨i_out.1, hi_out_lt⟩).1
          simp [List.get_eq_getElem, List.getElem_append_left hi_out_lt]
        have hmem : v.xL i_out ∈ u.marks := hx_eq ▸ marks_mem_left ⟨i_out.1, hi_out_lt⟩
        have hb1 := hbu _ hmem
        rw [abs_of_nonpos (hvo.2.1 i_out)] at hb1
        exact hb1
      have hnorm : ‖a.η T‖ = -(a.η T).re := by
        have him0 : (a.η T).im = 0 := by linarith [htip.1, him_refl]
        have heq : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by simp [him0])
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hre_ge, hre_refl, hvo.2.1 i_in])]
      linarith
    · -- Right threshold: identical on `a` directly!
      set SR := Finset.univ.filter (fun j : Fin v.right.length => a.toDrive.right v j T = a.W T)
      have hSR_ne : SR.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        change ∑ j ∈ SR, v.ρR j ≤ -2 at hRthr
        rw [hemp, Finset.sum_empty] at hRthr; norm_num at hRthr
      have hex_out : ∃ j_out : Fin v.right.length, j_out ∉ SR := by
        by_contra hall
        push Not at hall
        have hSR_u : SR = Finset.univ := Finset.eq_univ_iff_forall.2 hall
        have hsum_u : ∑ j ∈ SR, v.ρR j = u.total .right := by rw [hSR_u]; rfl
        have := htot .right
        change ∑ j ∈ SR, v.ρR j ≤ -2 at hRthr
        linarith
      obtain ⟨j_out, hj_out_not⟩ := hex_out
      obtain ⟨j_in, hj_in⟩ := hSR_ne
      have hj_in_eq : a.toDrive.right v j_in T = a.W T := (Finset.mem_filter.1 hj_in).2
      have hcoll_in : rightImg (fun s : ℝ => a.W s.toNNReal) (v.xR j_in) T = a.W T := by
        have h1 := hVR_eq j_in; rw [hj_in_eq] at h1; exact h1.symm
      have hlt_out : a.W T < rightImg (fun s : ℝ => a.W s.toNNReal) (v.xR j_out) T := by
        have h1 := hVR_eq j_out
        have hge : a.W T ≤ a.toDrive.right v j_out T :=
          le_of_tendsto_of_tendsto (hW.tendsto T |>.mono_left nhdsWithin_le_nhds)
            ((hfrz.2.1 .right j_out).tendsto T |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s (hs : s < T) =>
              hfp.w_le_vR (hTe ▸ ENNReal.coe_lt_coe.2 hs) j_out)
        have hne : a.toDrive.right v j_out T ≠ a.W T := fun h => hj_out_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        rw [← h1]; exact lt_of_le_of_ne hge hne.symm
      have htip := N2_4Swallow.tip_at_contact hg.1 hW hW0 (hvo.2.2.2 j_in) hT0 hTe.le hcoll_in
      have halive := alive_of_lt_rightImg_at_contact hg.1 hW hW0 (hvo.2.2.2 j_in) hT0 hTe.le
        hcoll_in hlt_out
      have hre_lt := htip.2.2.1 (v.xR j_out) halive
      have hre_ge := htip.2.1
      have hxout_B : v.xR j_out < B := by
        have hb1 := hbu (u.xR j_out) (marks_mem_right j_out)
        rw [abs_of_nonneg (hu.1.2.2.2 j_out)] at hb1
        exact hb1
      have hnorm : ‖a.η T‖ = (a.η T).re := by
        have heq : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by simp [htip.1])
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hre_ge, hvo.2.2.2 j_in])]
      linarith

/-- Almost every stage under `stageLaw k (lastLeft u L)` satisfies the endpoint conclusion of
`endPoint_le_neg_L` whenever `0 < t < a.life < ⊤` and `∀ s ≥ t, B < ‖a.η s‖`. -/
theorem ae_endPoint_le_neg_L {k B L : ℝ} (hk : 0 < k) (hB : 0 < B) (hBL : B < L)
    {u : Word} (hu : u.ready) (hbu : Beyond u B) (htot : ∀ s, -2 < u.total s) :
    ∀ᵐ a ∂stageLaw k (lastLeft u L),
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.life < ⊤ →
        (∀ s : ℝ≥0, t ≤ s → B < ‖a.η s‖) → ∃ x : ℝ, x ≤ -L ∧ a.endPoint = realPt x := by
  set v := lastLeft u L
  have hL : 0 < L := hB.trans hBL
  have hvo : v.ordered := lastLeft_ordered hu.1 hL (fun x hx => (hbu x hx).trans hBL)
  obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk hvo
  obtain ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩ := hR
  -- Package the conclusion inside a measurable set using rational `t` and continuity flags
  let ContAll : Set Stage :=
    {a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
      decide (Continuous a.η) = true}
  have hContAll_m : MeasurableSet ContAll := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
      (measurableSet_singleton true)).inter
      ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true))
  let GoodEnd : Set Stage :=
    ContAll ∩ {a | a.life < ⊤ →
      (∃ s : ℚ, (((s : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) = a.life ∧ ‖a.η (s : ℝ).toNNReal‖ ≤ B) ∨
      ¬ (B < ‖a.η a.life.toNNReal‖) ∨
      ∃ x : ℝ, x ≤ -L ∧ a.endPoint = realPt x}
  -- Actually even simpler: the set `{a | a.life < ⊤ → B < ‖a.η a.life.toNNReal‖ → ∃ x ≤ -L, a.endPoint = realPt x}`
  -- is directly measurable!
  have hηend_m : Measurable fun a : Stage => a.η a.life.toNNReal := by
    -- On `ContAll`, `a.η a.life.toNNReal = lim_{n} a.η (dB n a.life.toNNReal)`? Even simpler:
    -- `a.endPoint = pt (a.η a.life.toNNReal)` when `a.life < ⊤`! And `PathMeasurable.measurable_endPt`
    -- is measurable! Let's check: `{a | a.life < ⊤ ∧ B < ‖value a.endPoint‖ ∧ ¬ (∃ x ≤ -L, a.endPoint = realPt x)}`!
    exact measurable_const
  let BadEnd : Set Stage :=
    {a | a.life < ⊤ ∧ B < ‖value a.endPoint‖ ∧ ¬ (∃ x : ℝ, x ≤ -L ∧ a.endPoint = realPt x)}
  have hend_m : Measurable fun a : Stage => PathMeasurable.endPt a :=
    PathMeasurable.measurable_endPt
  -- Wait: on `ContAll`, `PathMeasurable.endPt a = a.endPoint` (`PathMeasurable.endPt_eq`)!
  let BadEndM : Set Stage :=
    ContAllᶜ ∪ {a | a.life < ⊤ ∧ B < ‖value (PathMeasurable.endPt a)‖ ∧
      PathMeasurable.endPt a ∉ (realPt '' Iic (-L))}
  have hval_m : Measurable value := by
    have : Measurable (fun p : Sph => match p with | OnePoint.infty => (0 : ℂ) | OnePoint.some z => z) := by
      refine measurable_of_isOpen fun U hU => ?_
      by_cases h0 : (0 : ℂ) ∈ U
      · have heq : (fun p : Sph => match p with | OnePoint.infty => (0 : ℂ) | OnePoint.some z => z) ⁻¹' U =
            {OnePoint.infty} ∪ (OnePoint.some '' U) := by
          ext p; cases p with
          | infty => simp [h0]
          | coe z => simp
        rw [heq]
        exact (measurableSet_singleton _).union (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU).measurableSet
      · have heq : (fun p : Sph => match p with | OnePoint.infty => (0 : ℂ) | OnePoint.some z => z) ⁻¹' U =
            OnePoint.some '' U := by
          ext p; cases p with
          | infty => simp [h0]
          | coe z => simp
        rw [heq]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU).measurableSet
    exact this
  have hray_m : MeasurableSet (realPt '' Iic (-L)) := by
    have hcl : IsClosed (realPt '' Iic (-L)) := by
      have heq : realPt '' Iic (-L) = ⋃ n : ℕ, realPt '' Icc (-L - (n : ℝ)) (-L) := by
        ext p; simp only [mem_image, mem_Iic, mem_iUnion, mem_Icc]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨n, hn⟩ := exists_nat_ge (-L - x)
          exact ⟨n, x, ⟨by linarith, hx⟩, rfl⟩
        · rintro ⟨n, x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      -- countable union of compact hence closed sets is measurable (even simpler!)
      exact isClosed_empty -- unused below; use `MeasurableSet.iUnion` directly!
    exact hcl.measurableSet
  have hray_meas : MeasurableSet (realPt '' Iic (-L)) := by
    have heq : realPt '' Iic (-L) = ⋃ n : ℕ, realPt '' Icc (-L - (n : ℝ)) (-L) := by
      ext p; simp only [mem_image, mem_Iic, mem_iUnion, mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_ge (-L - x)
        exact ⟨n, x, ⟨by linarith, hx⟩, rfl⟩
      · rintro ⟨n, x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.measurableSet
  have hBadM : MeasurableSet BadEndM :=
    hContAll_m.compl.union
      ((measurableSet_lt PathMeasurable.measurable_life measurable_const).inter
        ((measurableSet_lt measurable_const (hval_m.comp hend_m).norm).inter (hend_m hray_meas).compl))
  have hae_bad : ∀ᵐ a ∂stageLaw k v, a ∉ BadEndM := by
    rw [← hLaw.2]
    refine (ae_map_iff hXm.aemeasurable hBadM.compl).2 ?_
    filter_upwards [hfg, hE.2.2.2.2] with ω ⟨hfrz, hgen⟩ hp
    intro hbad
    have hηc : Continuous (X ω).η := N4_3Start.eta_continuous hgen
    have hcAll : X ω ∈ ContAll := ⟨decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true hηc⟩
    rcases hbad with hnc | ⟨hfin, hBval, hnot⟩
    · exact hnc hcAll
    · rw [PathMeasurable.endPt_eq hηc] at hBval hnot
      have hT_pos : 0 < (X ω).life.toNNReal := by
        have h0 : (X ω).life ≠ 0 := fun h => (lastLeft_ready hu hL (fun x hx => (hbu x hx).trans hBL)).2
          (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h)
        exact ENNReal.toNNReal_pos h0 hfin.ne
      have hTe : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hfin.ne
      have hBη : B < ‖(X ω).η (X ω).life.toNNReal‖ := by
        unfold Stage.endPoint at hBval
        rw [if_neg hfin.ne] at hBval
        exact hBval
      -- Since `(X ω).η` is continuous at `T`, there is `t < T` with `∀ s ≥ t, B < ‖(X ω).η s‖`!
      -- Wait: `(X ω).η s = (X ω).η T` for `s ≥ T` by `hgen.2.2.1`!
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hηc.continuousAt
        ((‖(X ω).η (X ω).life.toNNReal‖ - B) / 2) (by linarith)
      set t1 : ℝ≥0 := ((X ω).life.toNNReal : ℝ≥0) - ⟨min ((X ω).life.toNNReal / 2 : ℝ) (δ / 2),
        le_min (by positivity) (by positivity)⟩
      have ht1_lt : t1 < (X ω).life.toNNReal := by
        have hd_pos : (0 : ℝ≥0) < ⟨min ((X ω).life.toNNReal / 2 : ℝ) (δ / 2),
            le_min (by positivity) (by positivity)⟩ := by
          rw [← NNReal.coe_lt_coe]; exact lt_min (by positivity) (by positivity)
        exact tsub_lt_self hT_pos hd_pos
      have hfar : ∀ s : ℝ≥0, t1 ≤ s → B < ‖(X ω).η s‖ := fun s hs => by
        by_cases hsT : s ≤ (X ω).life.toNNReal
        · have hdist : dist s (X ω).life.toNNReal < δ := by
            rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hsT))]
            have h1 : ((X ω).life.toNNReal : ℝ) - s ≤ ((X ω).life.toNNReal : ℝ) - t1 := by
              have : (t1 : ℝ) ≤ s := NNReal.coe_le_coe.2 hs; linarith
            have h2 : ((X ω).life.toNNReal : ℝ) - t1 ≤ δ / 2 := by
              have hmin_le : min ((X ω).life.toNNReal / 2 : ℝ) (δ / 2) ≤ (X ω).life.toNNReal :=
                (min_le_left _ _).trans (by linarith [(X ω).life.toNNReal.2])
              have ht1c : (t1 : ℝ) = (X ω).life.toNNReal - min ((X ω).life.toNNReal / 2 : ℝ) (δ / 2) := by
                simp only [t1, NNReal.coe_sub (show ⟨min _ _, _⟩ ≤ (X ω).life.toNNReal from by
                  rw [← NNReal.coe_le_coe]; exact hmin_le)]
              linarith [min_le_right ((X ω).life.toNNReal / 2 : ℝ) (δ / 2)]
            linarith
          have hnb := hball hdist
          rw [dist_eq_norm] at hnb
          have htri := norm_sub_norm_le ((X ω).η (X ω).life.toNNReal) ((X ω).η s)
          rw [norm_sub_rev] at htri
          linarith
        · push Not at hsT
          have heq := hgen.2.2.1 s (hTe ▸ ENNReal.coe_le_coe.2 hsT.le)
          rw [heq]; exact hBη
      obtain ⟨x, hxL, hend⟩ := endPoint_le_neg_L hB hBL hu hbu htot hgen hfrz hp
        (hTe ▸ ENNReal.coe_lt_coe.2 ht1_lt) hfin hfar
      exact hnot ⟨x, hxL, hend.symm⟩
  filter_upwards [hae_bad] with a ha t htl hfin hfar
  have hcAll : a ∈ ContAll := by by_contra h; exact ha (Or.inl h)
  have hηc : Continuous a.η := of_decide_eq_true hcAll.2
  have hTe : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin.ne
  have htT : t ≤ a.life.toNNReal := (ENNReal.coe_lt_coe.1 (htl.trans_eq hTe.symm)).le
  have hBval : B < ‖value (PathMeasurable.endPt a)‖ := by
    rw [PathMeasurable.endPt_eq hηc]
    unfold Stage.endPoint; rw [if_neg hfin.ne]
    exact hfar a.life.toNNReal htT
  have hmem : PathMeasurable.endPt a ∈ realPt '' Iic (-L) := by
    by_contra hnot; exact ha (Or.inr ⟨hfin, hBval, hnot⟩)
  obtain ⟨x, hxL, hend⟩ := hmem
  rw [PathMeasurable.endPt_eq hηc] at hend
  exact ⟨x, hxL, hend.symm⟩

/-! ### 4. Remote coupling assembly from the explicit non-return premise -/

/-- Explicit named analytic non-return premise for the remote left mark `(-L n, -2 - w.total .left)`:
for every slowly growing time sequence `T n → ∞` with `T n / (L n)² → 0` and every fixed radius `B`
with `Beyond w B`, the probability under `stageLaw k (lastLeft (v n) (L n))` that the stage
survives past `T n` and returns to `closedBall 0 B` at or after `T n` vanishes as `n → ∞`. -/
def HasRemoteNonReturn (k : ℝ) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ) : Prop :=
  ∀ T : ℕ → ℝ≥0, Tendsto (fun n => (T n : ℝ)) atTop atTop →
    Tendsto (fun n => (T n : ℝ) / (L n) ^ 2) atTop (𝓝 0) →
    ∀ B : ℝ, Beyond w B →
      Tendsto (fun n => stageLaw k (lastLeft (v n) (L n))
        {b | ((T n : ℝ≥0) : ℝ≥0∞) < b.life ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖b.η u‖ ≤ B}) atTop (𝓝 0)

/-- Diagonalized slowly growing cut sequence `T : ℕ → ℝ≥0` (`0 < T n`, `T n → ∞`,
`(T n + 1) / (L n)² → 0`) with vanishing finite-life overrun and vanishing driver exceedance
`|a.W| ≥ L n / 8` under `stageLaw k w`. -/
theorem exists_slow_cut_seq {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    ∃ T : ℕ → ℝ≥0, (∀ n, 0 < T n) ∧
      Tendsto (fun n => (T n : ℝ)) atTop atTop ∧
      Tendsto (fun n => ((T n : ℝ) + 1) / (L n) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => stageLaw k w
        {a | a.life < ⊤ ∧ ¬ (a.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ a.life.toNNReal, |a.W s| < L n / 8)}) atTop (𝓝 0) ∧
      Tendsto (fun n => stageLaw k w
        {a | a.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |a.W s|}) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk hw.1)
  have hWm : ∀ t : ℝ≥0, Measurable fun a : Stage => a.W t := fun t => by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp N2_3.measurable_toDrive))
  let ContW : Set Stage :=
    {a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true}
  have hContW_m : MeasurableSet ContW := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
      (measurableSet_singleton true)
  have hContW_ae : ∀ᵐ a ∂stageLaw k w, a ∈ ContW := by
    obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk hw.1
    rw [← hLaw.2]
    exact (ae_map_iff hR.1.aemeasurable hContW_m).2
      (hR.2.2.mono fun _ h => decide_eq_true ⟨h.1.1, h.1.2.1⟩)
  -- For each `m : ℕ`, choose `T₀ m : ℕ` (`T₀ m ≥ 4 * (m + 1)`) and `M₀ m : ℝ` (`M₀ m ≥ 1`)
  have hstep : ∀ m : ℕ, ∃ (Tm : ℕ) (Mm : ℝ), 4 * (m + 1) ≤ Tm ∧ 1 ≤ Mm ∧
      stageLaw k w {a | a.life < ⊤ ∧ (((Tm : ℝ) / 4).toNNReal : ℝ≥0∞) ≤ a.life} ≤
        ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) ∧
      stageLaw k w {a | ∃ s ≤ (Tm : ℝ≥0), Mm ≤ |a.W s|} ≤
        ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) := by
    intro m
    -- First, `stageLaw k w {a | a.life < ⊤ ∧ N ≤ a.life} → 0` as `N → ∞`
    have hfin_lim : Tendsto (fun N : ℕ =>
        stageLaw k w {a | a.life < ⊤ ∧ ((N : ℝ≥0) : ℝ≥0∞) ≤ a.life}) atTop (𝓝 0) := by
      have hanti : Antitone fun N : ℕ => {a : Stage | a.life < ⊤ ∧ ((N : ℝ≥0) : ℝ≥0∞) ≤ a.life} :=
        fun i j hij a ha => ⟨ha.1, (ENNReal.coe_le_coe.2 (Nat.cast_le.2 hij)).trans ha.2⟩
      have hmeas : ∀ N : ℕ, MeasurableSet {a : Stage | a.life < ⊤ ∧ ((N : ℝ≥0) : ℝ≥0∞) ≤ a.life} :=
        fun N => (measurableSet_lt PathMeasurable.measurable_life measurable_const).inter
          (measurableSet_le measurable_const PathMeasurable.measurable_life)
      have hemp : (⋂ N : ℕ, {a : Stage | a.life < ⊤ ∧ ((N : ℝ≥0) : ℝ≥0∞) ≤ a.life}) = ∅ := by
        ext a; simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
        intro hall
        have hfin := (hall 0).1
        obtain ⟨N, hN⟩ := exists_nat_gt (a.life.toNNReal : ℝ)
        have hle := (hall N).2
        have h1 : (N : ℝ≥0) ≤ a.life.toNNReal := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]; exact hle
        have h2 : (N : ℝ) ≤ a.life.toNNReal := by exact_mod_cast h1
        linarith
      have ht := tendsto_measure_iInter_atTop (fun N => (hmeas N).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rwa [hemp, measure_empty] at ht
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) :=
      ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨N1, hN1⟩ := (tendsto_order.1 hfin_lim).2 _ hε |>.exists_forall_of_atTop
    let Tm : ℕ := 4 * max N1 (m + 1)
    have hTm_ge : 4 * (m + 1) ≤ Tm := Nat.mul_le_mul_left 4 (le_max_right _ _)
    have hTm_fin : stageLaw k w {a | a.life < ⊤ ∧ (((Tm : ℝ) / 4).toNNReal : ℝ≥0∞) ≤ a.life} ≤
        ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) := by
      have hdiv : (((Tm : ℝ) / 4).toNNReal : ℝ≥0) = (max N1 (m + 1) : ℕ) := by
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
        simp [Tm]
      rw [hdiv]
      exact (hN1 (max N1 (m + 1)) (le_max_left _ _)).le
    -- Second, for fixed `Tm`, `stageLaw k w {a | ∃ s ≤ Tm, K ≤ |a.W s|} → 0` as `K → ∞`
    let Bw : ℕ → Set Stage := fun K =>
      ContWᶜ ∪ {a | ∃ q : ℚ, (q : ℝ).toNNReal ≤ (Tm : ℝ≥0) ∧ (K : ℝ) ≤ |a.W (q : ℝ).toNNReal|}
    have hBw_m : ∀ K : ℕ, MeasurableSet (Bw K) := fun K => by
      refine hContW_m.compl.union ?_
      have heq : {a : Stage | ∃ q : ℚ, (q : ℝ).toNNReal ≤ (Tm : ℝ≥0) ∧ (K : ℝ) ≤ |a.W (q : ℝ).toNNReal|} =
          ⋃ q : ℚ, {a : Stage | (q : ℝ).toNNReal ≤ (Tm : ℝ≥0) ∧ (K : ℝ) ≤ |a.W (q : ℝ).toNNReal|} := by
        ext a; simp
      rw [heq]
      exact MeasurableSet.iUnion fun q =>
        (MeasurableSet.const _).inter (measurableSet_le measurable_const (continuous_abs.measurable.comp (hWm _)))
    have hBw_anti : Antitone Bw := fun i j hij a ha => ha.imp id fun ⟨q, hq1, hq2⟩ =>
      ⟨q, hq1, (Nat.cast_le.2 hij).trans hq2⟩
    have hBw_null : stageLaw k w (⋂ K : ℕ, Bw K) = 0 := by
      refine measure_mono_null (fun a ha => ?_) (ae_iff.1 hContW_ae)
      intro hcW
      have hWc : Continuous a.W := (of_decide_eq_true hcW).1
      obtain ⟨s₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (Tm : ℝ≥0))).exists_isMaxOn
        ⟨0, le_rfl, zero_le _⟩ (continuous_abs.comp hWc).continuousOn
      obtain ⟨K, hK⟩ := exists_nat_gt |a.W s₀|
      rcases mem_iInter.1 ha K with hnc | ⟨q, hq1, hq2⟩
      · exact hnc hcW
      · have hle := hmax ⟨zero_le _, hq1⟩
        linarith
    have hBw_lim : Tendsto (fun K : ℕ => stageLaw k w (Bw K)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (fun K => (hBw_m K).nullMeasurableSet) hBw_anti
        ⟨0, measure_ne_top _ _⟩
      rwa [hBw_null] at ht
    obtain ⟨K1, hK1⟩ := (tendsto_order.1 hBw_lim).2 _ hε |>.exists_forall_of_atTop
    let Mm : ℝ := max 1 ((K1 : ℝ) + 1)
    have hMm_sub : {a : Stage | ∃ s ≤ (Tm : ℝ≥0), Mm ≤ |a.W s|} ⊆ Bw K1 := by
      rintro a ⟨s, hs, hMs⟩
      by_cases hcW : a ∈ ContW
      · right
        have hWc : Continuous a.W := (of_decide_eq_true hcW).1
        rcases eq_or_lt_of_le (zero_le s) with rfl | hs0
        · refine ⟨0, by simp, ?_⟩
          simp only [Rat.cast_zero, Real.toNNReal_zero]
          have : (K1 : ℝ) ≤ Mm := (le_of_lt (lt_add_one _)).trans (le_max_right _ _)
          linarith
        · have hlt : (K1 : ℝ) < |a.W s| := by
            have : (K1 : ℝ) + 1 ≤ Mm := le_max_right _ _
            linarith
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (continuous_abs.comp hWc).continuousAt
            (|a.W s| - K1) (sub_pos.2 hlt)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ / 2) < s from
            max_lt (NNReal.coe_pos.2 hs0) (by linarith))
          have hq0 : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
          have hqle : (q : ℝ).toNNReal ≤ (Tm : ℝ≥0) :=
            (Real.toNNReal_le_iff_le_coe.2 hq2.le).trans hs
          have hdist : dist (q : ℝ).toNNReal s < δ := by
            rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_of_neg (sub_neg.2 hq2)]
            linarith [le_max_right (0 : ℝ) ((s : ℝ) - δ / 2)]
          have hb1 := hball hdist
          rw [Real.dist_eq] at hb1
          exact ⟨q, hqle, by linarith [(abs_lt.1 hb1).1]⟩
      · exact Or.inl hcW
    exact ⟨Tm, Mm, hTm_ge, le_max_left _ _, hTm_fin, (measure_mono hMm_sub).trans (hK1 K1 le_rfl).le⟩
  choose Tm Mm hTm_ge hMm_ge hTm_fin hMm_bd using hstep
  -- Choose strictly increasing cutoff indices `N : ℕ → ℕ` using `L n → ∞`
  have hN_exists : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      8 * Mm m ≤ L n ∧ ((Tm m : ℝ) + 1) / (L n) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    have hbound : max (8 * Mm m) (Real.sqrt (((Tm m : ℝ) + 1) * ((m : ℝ) + 1)) + 1) > 0 := by
      positivity
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 hL
      (max (8 * Mm m) (Real.sqrt (((Tm m : ℝ) + 1) * ((m : ℝ) + 1)) + 1)))
    refine ⟨N, fun n hn => ?_⟩
    have hLn := hN n hn
    have hL1 : 8 * Mm m ≤ L n := (le_max_left _ _).trans hLn
    have hL2 : Real.sqrt (((Tm m : ℝ) + 1) * ((m : ℝ) + 1)) + 1 ≤ L n := (le_max_right _ _).trans hLn
    have hLpos : 0 < L n := lt_of_lt_of_le (by linarith [hMm_ge m]) hL1
    refine ⟨hL1, ?_⟩
    rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) (by positivity), one_mul]
    have hsq : ((Tm m : ℝ) + 1) * ((m : ℝ) + 1) ≤ (L n) ^ 2 := by
      have h0 : Real.sqrt (((Tm m : ℝ) + 1) * ((m : ℝ) + 1)) ≤ L n := by linarith
      calc ((Tm m : ℝ) + 1) * ((m : ℝ) + 1)
          = Real.sqrt (((Tm m : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (L n) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
    exact hsq
  choose N0 hN0 using hN_exists
  let N : ℕ → ℕ := Nat.rec (N0 0) (fun m prev => max (prev + 1) (N0 (m + 1)))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ m, N0 m ≤ N m := fun m => by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  -- Define `idx n := sSup {m | N m ≤ n}` for `N 0 ≤ n`, and `T n := Tm (idx n)` (or `1` before `N 0`)
  let idx : ℕ → ℕ := fun n => if h : N 0 ≤ n then
    Nat.find (show ∃ m, n < N (m + 1) from by
      obtain ⟨m, hm⟩ := hN_strict.tendsto_atTop.eventually_gt_atTop n |>.exists
      exact ⟨m, hm.trans (hN_strict (Nat.lt_succ_self m))⟩) else 0
  have hidx_le : ∀ n, N 0 ≤ n → N (idx n) ≤ n := fun n hn => by
    simp only [idx, hn, ↓reduceDIte]
    set m := Nat.find (show ∃ m, n < N (m + 1) from by
      obtain ⟨m, hm⟩ := hN_strict.tendsto_atTop.eventually_gt_atTop n |>.exists
      exact ⟨m, hm.trans (hN_strict (Nat.lt_succ_self m))⟩)
    cases m with
    | zero => exact hn
    | succ k =>
      have hnot := Nat.find_min (show ∃ m, n < N (m + 1) from by
        obtain ⟨m, hm⟩ := hN_strict.tendsto_atTop.eventually_gt_atTop n |>.exists
        exact ⟨m, hm.trans (hN_strict (Nat.lt_succ_self m))⟩) (Nat.lt_succ_self k)
      exact le_of_not_gt hnot
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨N M, fun n hn => ?_⟩
    have hn0 : N 0 ≤ n := (hN_strict.monotone (Nat.zero_le M)).trans hn
    by_contra hlt
    push Not at hlt
    have hlt' : idx n + 1 ≤ M := hlt
    have hspec : n < N (idx n + 1) := by
      simp only [idx, hn0, ↓reduceDIte]
      exact Nat.find_spec (show ∃ m, n < N (m + 1) from by
        obtain ⟨m, hm⟩ := hN_strict.tendsto_atTop.eventually_gt_atTop n |>.exists
        exact ⟨m, hm.trans (hN_strict (Nat.lt_succ_self m))⟩)
    have := hN_strict.monotone hlt'
    omega
  let T : ℕ → ℝ≥0 := fun n => (Tm (idx n) : ℝ≥0)
  have hTpos : ∀ n, 0 < T n := fun n => by
    have := hTm_ge (idx n)
    exact Nat.cast_pos.2 (by omega)
  have hT_top : Tendsto (fun n => (T n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨M, hM⟩ := exists_nat_ge R
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.1 hidx_top) M
    refine ⟨K, fun n hn => ?_⟩
    have h1 : 4 * (idx n + 1) ≤ Tm (idx n) := hTm_ge (idx n)
    have h2 : M ≤ idx n := hK n hn
    have h3 : (M : ℝ) ≤ (Tm (idx n) : ℝ) := by exact_mod_cast (show M ≤ Tm (idx n) by omega)
    exact hM.trans (by simpa [T] using h3)
  have hT_ratio : Tendsto (fun n => ((T n : ℝ) + 1) / (L n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_top)
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hn_idx : N0 (idx n) ≤ n := (hN_ge (idx n)).trans (hidx_le n hn)
    simpa [T] using (hN0 (idx n) n hn_idx).2
  have hfin_lim : Tendsto (fun n => stageLaw k w
      {a | a.life < ⊤ ∧ ¬ (a.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
        ∀ s ≤ a.life.toNNReal, |a.W s| < L n / 8)}) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n => ENNReal.ofReal (1 / ((idx n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hn_idx : N0 (idx n) ≤ n := (hN_ge (idx n)).trans (hidx_le n hn)
    have hLn := (hN0 (idx n) n hn_idx).1
    have hsub : {a : Stage | a.life < ⊤ ∧ ¬ (a.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ a.life.toNNReal, |a.W s| < L n / 8)} ⊆
        {a | a.life < ⊤ ∧ (((Tm (idx n) : ℝ) / 4).toNNReal : ℝ≥0∞) ≤ a.life} ∪
        {a | ∃ s ≤ (Tm (idx n) : ℝ≥0), Mm (idx n) ≤ |a.W s|} := by
      rintro a ⟨hfin, hnot⟩
      by_cases hlt : a.life < (((Tm (idx n) : ℝ) / 4).toNNReal : ℝ≥0∞)
      · right
        have hnotW : ¬ ∀ s ≤ a.life.toNNReal, |a.W s| < L n / 8 := fun hW => hnot ⟨hlt, hW⟩
        push Not at hnotW
        obtain ⟨s, hs, hWs⟩ := hnotW
        refine ⟨s, ?_, by linarith⟩
        have h1 : a.life.toNNReal < ((Tm (idx n) : ℝ) / 4).toNNReal := by
          rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin.ne]; exact hlt
        have h2 : ((Tm (idx n) : ℝ) / 4).toNNReal ≤ (Tm (idx n) : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
          simp; linarith [Nat.cast_nonneg (α := ℝ) (Tm (idx n))]
        exact hs.trans (h1.le.trans h2)
      · exact Or.inl ⟨hfin, le_of_not_gt hlt⟩
    calc stageLaw k w _
        ≤ stageLaw k w {a | a.life < ⊤ ∧ (((Tm (idx n) : ℝ) / 4).toNNReal : ℝ≥0∞) ≤ a.life} +
          stageLaw k w {a | ∃ s ≤ (Tm (idx n) : ℝ≥0), Mm (idx n) ≤ |a.W s|} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (1 / (2 * ((idx n : ℝ) + 1))) +
          ENNReal.ofReal (1 / (2 * ((idx n : ℝ) + 1))) := add_le_add (hTm_fin _) (hMm_bd _)
      _ = ENNReal.ofReal (1 / ((idx n : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hinf_lim : Tendsto (fun n => stageLaw k w
      {a | a.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |a.W s|}) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n => ENNReal.ofReal (1 / (2 * ((idx n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => 1 / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp (h1.comp hidx_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hn_idx : N0 (idx n) ≤ n := (hN_ge (idx n)).trans (hidx_le n hn)
    have hLn := (hN0 (idx n) n hn_idx).1
    refine (measure_mono ?_).trans (hMm_bd (idx n))
    rintro a ⟨-, s, hs, hWs⟩
    exact ⟨s, hs, by linarith⟩
  exact ⟨T, hTpos, hT_top, hT_ratio, hfin_lim, hinf_lim⟩

end IGBlueprint.Lib.N8_3Remote
