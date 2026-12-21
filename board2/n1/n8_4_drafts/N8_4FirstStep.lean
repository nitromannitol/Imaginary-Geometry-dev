import IGBlueprint.Lib.N8_4Pocket
import IGBlueprint.Lib.N8_3Remote

/-!
# Node 8.4, Module 2: Rescaled First-Step Girsanov Coupling (`N8_4FirstStep`)

Proves the exact rescaled first-step Girsanov coupling for `u.changeBottom (a n)` (`u.bottom < 0`,
`0 < a n < u.pos i`, `a n → 0`):
1. `appendLeft w tail := ⟨w.left ++ tail, w.right⟩` and `passWord_changeBottom_wdil`:
   `N61_1.wdil (a⁻¹) (passWord k .left (u.changeBottom a))` equals
   `appendLeft (tinyWord k (-u.bottom)) (u.steps.map fun x => (-x.1 / a, x.2))`.
2. `girsanov_appendLeft_tail`: exact stage-level Girsanov coupling of `stageLaw k w` and
   `stageLaw k (appendLeft w tail)` for any finite remote left tail `tail : Marks` with
   `∀ m ∈ tail, m.1 ≤ -L` (`L > 0`, `M_W < L / 2`, `S := (tail.map (fun m => |m.2|)).sum`),
   agreeing identically through `p.1.life` (`Align 0 p.1 p.2`) whenever `p.1.life < M_T` and
   `|p.1.W| < M_W`, with TV-defect at most `√(e * exp e)` (`e = 4 * S^2 * M_T / (k * L^2)`).
3. `first_step_bottom_coupling`: for `u.valid`, `u.bottom < 0`, `0 < a n < u.pos i`, `a n → 0`,
   constructs couplings `J n` of `stageLaw k (tinyWord k (-u.bottom))` and
   `stageLaw k (passWord k .left (u.changeBottom (a n)))` such that with probability `→ 1`,
   `p.1.life < ⊤` and `p.2` is the exact `a n`-rescaling of `p.1`!

Imports ONLY `S07`/`S08`/`S09`-free modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4FirstStep

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_1StageAlign
  IGBlueprint.Lib.N8_3Moving IGBlueprint.Lib.N8_3Remote IGBlueprint.Lib.N8_4Pocket
  IGBlueprint.Lib.StageLaw

/-! ### 1. Algebraic Rescaling of `passWord k .left (u.changeBottom a)` -/

/-- Append a finite list of left marks `tail` to `w.left`. -/
def appendLeft (w : Word) (tail : Marks) : Word :=
  ⟨w.left ++ tail, w.right⟩

theorem appendLeft_ready {w : Word} (hw : w.ready) {tail : Marks}
    (hord : (appendLeft w tail).ordered) (hneg : ∀ m ∈ tail, m.1 < 0) :
    (appendLeft w tail).ready := by
  refine ⟨hord, ?_⟩
  intro hthr
  apply hw.2
  have hL : (∑ i ∈ Finset.univ.filter (fun i => (appendLeft w tail).xL i = 0),
        (appendLeft w tail).ρL i) =
      ∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i := by
    rw [N6_1.sum_filter_eq_msum (appendLeft w tail).left _ 0 id (fun _ => rfl),
      N6_1.sum_filter_eq_msum w.left _ 0 id (fun _ => rfl)]
    change msum (w.left ++ tail) _ = _
    have hms : ∀ l₁ l₂ : Marks, ∀ f : ℝ → ℝ, msum (l₁ ++ l₂) f = msum l₁ f + msum l₂ f := by
      intro l₁ l₂ f
      induction l₂ using List.reverseRecOn with
      | nil => simp [msum]
      | append_singleton l₂ m ih =>
        rw [← List.append_assoc, msum_append_singleton, msum_append_singleton, ih, add_assoc]
    rw [hms]
    have h0 : msum tail (fun x => if x = 0 then (1 : ℝ) else 0) = 0 := by
      unfold msum
      refine Finset.sum_eq_zero fun i _ => ?_
      have hlt := hneg (tail.get i) (List.get_mem tail i)
      simp [hlt.ne]
    linarith
  unfold ForceWord.ThresholdCondition at hthr ⊢
  simpa [appendLeft, hL] using hthr

theorem msum_append (l₁ l₂ : Marks) (f : ℝ → ℝ) :
    msum (l₁ ++ l₂) f = msum l₁ f + msum l₂ f := by
  induction l₂ using List.reverseRecOn with
  | nil => simp [msum]
  | append_singleton l₂ m ih =>
    rw [← List.append_assoc, msum_append_singleton, msum_append_singleton, ih, add_assoc]

/-- Exact rescaling of `passWord k .left (u.changeBottom a)` by `a⁻¹ > 0`:
equals `appendLeft (tinyWord k (-u.bottom)) (u.steps.map fun x => (-x.1 / a, x.2))`! -/
theorem passWord_changeBottom_wdil (k : ℝ) {u : Wall} (hu : u.valid) {a : ℝ} (ha : 0 < a)
    (hlt : ∀ i : u.Idx, a < u.pos i) :
    N61_1.wdil a⁻¹ (passWord k .left (u.changeBottom a)) =
      appendLeft (tinyWord k (-u.bottom)) (u.steps.map fun x => (-x.1 / a, x.2)) := by
  have hv := valid_changeBottom hu ha hlt
  -- Compute `(u.changeBottom a).change (fun x => -2 + x)` explicitly!
  have hchg : ((u.changeBottom a).change fun x => -2 + x) =
      ⟨-2 + (-u.bottom), (a, -2 * (-u.bottom)) :: u.steps⟩ := by
    unfold Wall.change Wall.changeBottom
    congr 1
    simp only [List.map_cons]
    congr 1
    · -- First step at `a`: `val a = u.bottom`, `prior a = -u.bottom`
      have hval_a : (u.changeBottom a).val a = u.bottom := by
        unfold Wall.val Wall.changeBottom
        rw [List.length_cons, Fin.sum_univ_succ]
        have hrest : (∑ i : u.Idx, if (u.changeBottom a).pos i.succ ≤ a then
            (u.changeBottom a).diff i.succ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hgt : ¬ u.pos i ≤ a := not_le.2 (hlt i)
          simpa [Wall.pos, Wall.diff, Wall.changeBottom] using if_neg hgt
        have h0 : (if (u.changeBottom a).pos 0 ≤ a then (u.changeBottom a).diff 0 else 0) = 2 * u.bottom := by
          simp [Wall.pos, Wall.diff, Wall.changeBottom]
        rw [h0, hrest]; ring
      have hprior_a : (u.changeBottom a).prior a = -u.bottom := by
        unfold Wall.prior Wall.changeBottom
        rw [List.length_cons, Fin.sum_univ_succ]
        have hrest : (∑ i : u.Idx, if (u.changeBottom a).pos i.succ < a then
            (u.changeBottom a).diff i.succ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hgt : ¬ u.pos i < a := not_lt.2 (hlt i).le
          simpa [Wall.pos, Wall.diff, Wall.changeBottom] using if_neg hgt
        have h0 : (if (u.changeBottom a).pos 0 < a then (u.changeBottom a).diff 0 else 0) = 0 := by
          simp [Wall.pos, Wall.diff, Wall.changeBottom]
        rw [h0, hrest]; ring
      ext
      · rfl
      · dsimp only; rw [hval_a, hprior_a]; ring
    · -- Remaining steps `x ∈ u.steps`: `val x.1 = u.val x.1` and `prior x.1 = u.prior x.1`, difference `x.2`
      refine List.ext_get (by simp) fun n h1 h2 => ?_
      have hn : n < u.steps.length := by simpa using h2
      let i : u.Idx := ⟨n, hn⟩
      have hsub := N7_2Algebra.Wall.val_sub_prior_pos hu i
      have hval_i : (u.changeBottom a).val (u.pos i) = u.val (u.pos i) := by
        unfold Wall.val Wall.changeBottom
        rw [List.length_cons, Fin.sum_univ_succ]
        have h0 : (if (u.changeBottom a).pos 0 ≤ u.pos i then (u.changeBottom a).diff 0 else 0) = 2 * u.bottom := by
          simp [Wall.pos, Wall.diff, Wall.changeBottom, (hlt i).le]
        rw [h0]
        have hrest : (∑ j : u.Idx, if (u.changeBottom a).pos j.succ ≤ u.pos i then
            (u.changeBottom a).diff j.succ else 0) = ∑ j : u.Idx, if u.pos j ≤ u.pos i then u.diff j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Wall.pos, Wall.diff, Wall.changeBottom]
        rw [hrest]; ring
      have hprior_i : (u.changeBottom a).prior (u.pos i) = u.prior (u.pos i) := by
        unfold Wall.prior Wall.changeBottom
        rw [List.length_cons, Fin.sum_univ_succ]
        have h0 : (if (u.changeBottom a).pos 0 < u.pos i then (u.changeBottom a).diff 0 else 0) = 2 * u.bottom := by
          simp [Wall.pos, Wall.diff, Wall.changeBottom, hlt i]
        rw [h0]
        have hrest : (∑ j : u.Idx, if (u.changeBottom a).pos j.succ < u.pos i then
            (u.changeBottom a).diff j.succ else 0) = ∑ j : u.Idx, if u.pos j < u.pos i then u.diff j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Wall.pos, Wall.diff, Wall.changeBottom]
        rw [hrest]; ring
      simp only [List.get_eq_getElem, List.getElem_map]
      ext
      · rfl
      · change (-2 + (u.changeBottom a).val (u.pos i)) - (-2 + (u.changeBottom a).prior (u.pos i)) = u.diff i
        rw [hval_i, hprior_i]; linarith
  -- Now expand `N61_1.wdil a⁻¹ (passWord k .left (u.changeBottom a))`!
  unfold N61_1.wdil passWord Side.select Wall.marks appendLeft tinyWord
  rw [hchg]
  ext
  · simp only [Side.sign, neg_one_mul, List.map_cons, List.map_map, List.cons_append, List.nil_append,
      mul_zero, mul_neg, inv_mul_cancel₀ ha.ne', Function.comp_def]
    congr 2
    refine List.map_congr_left fun x _ => ?_
    ext
    · dsimp only; ring
    · rfl
  · simp [mul_zero]

/-! ### 2. Multi-mark Remote Left Tail Girsanov Coupling -/

/-- Total absolute weight of a list of marks. -/
def absWeightSum (tail : Marks) : ℝ :=
  (tail.map fun m => |m.2|).sum

theorem absWeightSum_nonneg (tail : Marks) : 0 ≤ absWeightSum tail := by
  unfold absWeightSum
  induction tail with
  | nil => simp
  | cons m tl ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg m.2]

theorem wdrift_appendLeft_sub (w : Word) (tail : Marks) (g : ℝ → ℝ) (s : ℝ) :
    wdrift w g s - wdrift (appendLeft w tail) g s =
      -msum tail (fun x => (g s - limg g x s)⁻¹) := by
  unfold wdrift appendLeft
  rw [msum_append]
  ring

theorem abs_msum_le (tail : Marks) (f : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ m ∈ tail, |f m.1| ≤ B) :
    |msum tail f| ≤ absWeightSum tail * B := by
  unfold msum absWeightSum
  induction tail with
  | nil => simp
  | cons m tl ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, List.map_cons, List.sum_cons]
    have h1 := ih (fun x hx => hf x (List.mem_cons_of_mem m hx))
    have h2 : |m.2 * f m.1| ≤ |m.2| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf m (List.mem_cons_self ..)) (abs_nonneg _)
    calc |m.2 * f m.1 + ∑ i : Fin tl.length, (tl[i.1]).2 * f (tl[i.1]).1|
        ≤ |m.2 * f m.1| + |∑ i : Fin tl.length, (tl[i.1]).2 * f (tl[i.1]).1| := abs_add_le _ _
      _ ≤ |m.2| * B + (tl.map fun x => |x.2|).sum * B := add_le_add h2 h1
      _ = (|m.2| + (tl.map fun x => |x.2|).sum) * B := by ring

/-- Deterministic energy bound for any finite remote left tail `tail` (`∀ m ∈ tail, m.1 ≤ -L`). -/
theorem remote_tail_energy_le {k L M_T M_W : ℝ} (hk : 0 < k) (hL : 0 < L) (hMW : M_W ≤ L / 2)
    {w : Word} {tail : Marks} (htail : ∀ m ∈ tail, m.1 ≤ -L)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ M_T) (hW : ∀ u : ℝ≥0, u ≤ t → |g u| ≤ M_W) :
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w (appendLeft w tail) g u ^ 2) ≤
      ENNReal.ofReal (4 * absWeightSum tail ^ 2 * M_T / (k * L ^ 2)) := by
  set S := absWeightSum tail with hS
  set C := 4 * S ^ 2 / (k * L ^ 2) with hC
  have hS0 : 0 ≤ S := absWeightSum_nonneg tail
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ u ∈ Ioc (0 : ℝ) t,
      ENNReal.ofReal (thetaRaw k w (appendLeft w tail) g u ^ 2) ≤ ENNReal.ofReal C := by
    intro u hu
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_nn : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hgu : |g u| ≤ M_W := by
      have := hW u.toNNReal hu_nn; rwa [Real.coe_toNNReal _ hu.1.le] at this
    have hbd : ∀ m ∈ tail, |(g u - limg g m.1 u)⁻¹| ≤ 2 / L := fun m hm => by
      have hmL : 0 < -m.1 := by linarith [htail m hm]
      have hlimg : limg g m.1 u ≤ m.1 := by
        have := limg_le_neg hg hg0 hmL u.toNNReal
        rw [neg_neg, Real.coe_toNNReal _ hu.1.le] at this; exact this
      have hgap : L / 2 ≤ g u - limg g m.1 u := by linarith [(abs_le.1 hgu).1, htail m hm]
      have hgap_pos : 0 < g u - limg g m.1 u := by linarith
      rw [abs_of_pos (inv_pos.2 hgap_pos), inv_le_iff_one_le_mul₀' hgap_pos]
      have : (2 / L) * (L / 2) = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 / L)]
    have hms := abs_msum_le tail (fun x => (g u - limg g x u)⁻¹) (by positivity) hbd
    rw [thetaRaw, wdrift_appendLeft_sub, neg_div, neg_sq, div_pow, Real.sq_sqrt hk.le]
    have hsq : msum tail (fun x => (g u - limg g x u)⁻¹) ^ 2 ≤ (S * (2 / L)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hms 2
    calc msum tail (fun x => (g u - limg g x u)⁻¹) ^ 2 / k
        ≤ (S * (2 / L)) ^ 2 / k := div_le_div_of_nonneg_right hsq hk.le
      _ = C := by simp only [hC]; field_simp; ring
  calc ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w (appendLeft w tail) g u ^ 2)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal C := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal C * volume (Ioc (0 : ℝ) t) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal C * ENNReal.ofReal t := by rw [Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal (C * t) := (ENNReal.ofReal_mul hC0).symm
    _ ≤ ENNReal.ofReal (4 * S ^ 2 * M_T / (k * L ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc C * (t : ℝ) ≤ C * M_T := mul_le_mul_of_nonneg_left ht hC0
          _ = 4 * S ^ 2 * M_T / (k * L ^ 2) := by simp only [hC]; ring

theorem remote_tail_thr_iff {w : Word} {tail : Marks} {L : ℝ} (hL : 0 < L)
    (htail : ∀ m ∈ tail, m.1 ≤ -L) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    {T₀ : ℝ≥0} (hW : |g T₀| < L) :
    ForceWord.ThresholdCondition (appendLeft w tail).ρL (appendLeft w tail).ρR (g T₀)
        (fun i => limg g ((appendLeft w tail).xL i) T₀)
        (fun j => rightImg g ((appendLeft w tail).xR j) T₀) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (g T₀)
        (fun i => limg g (w.xL i) T₀) (fun j => rightImg g (w.xR j) T₀) := by
  have hLsum : (∑ i ∈ Finset.univ.filter (fun i => limg g ((appendLeft w tail).xL i) T₀ = g T₀),
        (appendLeft w tail).ρL i) =
      ∑ i ∈ Finset.univ.filter (fun i => limg g (w.xL i) T₀ = g T₀), w.ρL i := by
    rw [N6_1.sum_filter_eq_msum (appendLeft w tail).left _ (g T₀) (fun x => limg g x T₀) (fun _ => rfl),
      N6_1.sum_filter_eq_msum w.left _ (g T₀) (fun x => limg g x T₀) (fun _ => rfl)]
    change msum (w.left ++ tail) _ = _
    rw [msum_append]
    have h0 : msum tail (fun x => if limg g x T₀ = g T₀ then (1 : ℝ) else 0) = 0 := by
      unfold msum
      refine Finset.sum_eq_zero fun i _ => ?_
      have hm := htail (tail.get i) (List.get_mem tail i)
      have hmL : 0 < -(tail.get i).1 := by linarith
      have hlimg : limg g (tail.get i).1 T₀ ≤ (tail.get i).1 := by
        have := limg_le_neg hg hg0 hmL T₀; rwa [neg_neg] at this
      have hne : limg g (tail.get i).1 T₀ ≠ g T₀ := by linarith [(abs_lt.1 hW).1]
      simp [hne]
    linarith
  unfold ForceWord.ThresholdCondition
  rw [hLsum]; rfl

/-- Local path of `v = appendLeft w tail` along a sample of `w` before `|W|` reaches `M_W < L / 2`. -/
theorem vpath_remote_tail {k L M_W : ℝ} (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2)
    {w : Word} {tail : Marks} (htail : ∀ m ∈ tail, m.1 ≤ -L)
    (hord_v : (appendLeft w tail).ordered) {a : Stage} (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {σ : ℝ≥0∞} (hσ : σ ≤ a.life)
    (hWbd : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → |a.W s| ≤ M_W) {b : ℝ≥0 → ℝ}
    (hp : IsSLEPathUpTo k w.xL w.xR w.ρL w.ρR a.W (imgL w a.realDriver) (imgR w a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0) :
    IsSLEPathUpTo k (appendLeft w tail).xL (appendLeft w tail).xR
      (appendLeft w tail).ρL (appendLeft w tail).ρR
      a.W (imgL (appendLeft w tail) a.realDriver) (imgR (appendLeft w tail) a.realDriver)
      (btil k w (appendLeft w tail) a.realDriver b) σ := by
  set v := appendLeft w tail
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
    have hT := remote_tail_thr_iff hL htail hgc hg0 hWt
    rw [← hWg t] at hT
    intro hv
    exact hp.not_threshold ht (hT.1 hv)

theorem drift_thDrift_remote_tail_eq {k L M_T M_W : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hMW : M_W ≤ L / 2) {w : Word} {tail : Marks} (htail : ∀ m ∈ tail, m.1 ≤ -L)
    {Ω : Type} {X : Ω → Drive} (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω} {a : Stage}
    (ha : a.toDrive = X ω) (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (htM : (t : ℝ) ≤ M_T) (hWbd : ∀ s : ℝ≥0, s ≤ t → |a.W s| ≤ M_W) :
    drift (thDrift k w (appendLeft w tail) X
        (4 * absWeightSum tail ^ 2 * M_T / (k * L ^ 2))) t ω =
      ∫ s in (0 : ℝ)..t, thetaRaw k w (appendLeft w tail) a.realDriver s := by
  set v := appendLeft w tail
  set e := 4 * absWeightSum tail ^ 2 * M_T / (k * L ^ 2)
  have hr : a.realDriver = (X ω).realDriver := by show a.toDrive.realDriver = _; rw [ha]
  have hWc : Continuous a.W := by show Continuous a.toDrive.W; rw [ha]; exact hXc ω
  have hlife : a.life = (X ω).life := by show a.toDrive.life = _; rw [ha]
  have hae := ae_gridLim_eq (q := k) (w := w) (v := v) hXc ω (hlife ▸ ht)
  rw [← hr] at hae
  have hE : eAcc (gridLim (thInt k w v X)) t ω ≤ ENNReal.ofReal e := by
    unfold eAcc
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc (hae.mono fun u hu hu' => by rw [hu hu'])]
    exact remote_tail_energy_le hk hL hMW htail (continuous_realDriver hWc) (realDriver_zero hW0) htM
      (fun u hu => by rw [realDriver_coe]; exact hWbd u hu)
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [hae] with u hu hut
  have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut.2
  rw [thDrift, eCut_eq (mem_univ ω) hE hle, hu hut]

/-- Deterministic pathwise agreement data for a remote-tail pair `(a, a')` up to `(M_T, M_W)`. -/
structure RemoteTailPair (k L M_T M_W : ℝ) (w : Word) (tail : Marks) (a a' : Stage)
    (b b' : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop where
  hg : a.generated
  hg' : a'.generated
  hW : Continuous a.W
  hW0 : a.W 0 = 0
  hW' : Continuous a'.W
  hη : Continuous a.η
  hη' : Continuous a'.η
  pw : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life
  pv : IsIntegratedSLEPath k (appendLeft w tail).xL (appendLeft w tail).xR
    (appendLeft w tail).ρL (appendLeft w tail).ρR
    a'.W (a'.toDrive.left (appendLeft w tail)) (a'.toDrive.right (appendLeft w tail)) b' a'.life
  T0 : 0 < T
  Tl : (T : ℝ≥0∞) < a.life
  TM : (T : ℝ) < M_T
  TW : ∀ s ≤ T, |a.W s| < M_W
  ag : ∀ t < T, (t : ℝ≥0∞) < a'.life → a'.W t = a.W t ∧
    (∀ i, a'.toDrive.left (appendLeft w tail) i t = imgL (appendLeft w tail) a.realDriver i t) ∧
    ∀ j, a'.toDrive.right (appendLeft w tail) j t = imgR (appendLeft w tail) a.realDriver j t
  hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (t : ℝ) ≤ M_T → (∀ s ≤ t, |a.W s| ≤ M_W) →
    b' t = btil k w (appendLeft w tail) a.realDriver b t
  sR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
    (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0
  sL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0

namespace RemoteTailPair

variable {k L M_T M_W : ℝ} {w : Word} {tail : Marks} {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}

theorem agree_at (hP : RemoteTailPair k L M_T M_W w tail a a' b b' T) {T₀ : ℝ≥0} (hT0 : 0 < T₀)
    (hT₀' : (T₀ : ℝ≥0∞) < a'.life)
    (hag : ∀ t < T₀, a'.W t = a.W t ∧
      (∀ i, a'.toDrive.left (appendLeft w tail) i t = imgL (appendLeft w tail) a.realDriver i t) ∧
      ∀ j, a'.toDrive.right (appendLeft w tail) j t = imgR (appendLeft w tail) a.realDriver j t) :
    a'.W T₀ = a.W T₀ ∧
      (∀ i, a'.toDrive.left (appendLeft w tail) i T₀ = imgL (appendLeft w tail) a.realDriver i T₀) ∧
      ∀ j, a'.toDrive.right (appendLeft w tail) j T₀ = imgR (appendLeft w tail) a.realDriver j T₀ := by
  have hsub : Iic T₀ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < a'.life} := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast (show t ≤ T₀ from ht)) hT₀'
  have hgc := continuous_realDriver hP.hW
  have hpv := hP.pv.isSLEPathUpTo le_rfl
  refine ⟨Assembly.eq_of_eqOn_Iio hT0 hP.hW'.continuousOn hP.hW.continuousOn
    fun t ht => (hag t ht).1, fun i => ?_, fun j => ?_⟩
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hpv.continuousOn_vL i).mono hsub)
      (continuous_imgL hgc (appendLeft w tail) i).continuousOn fun t ht => (hag t ht).2.1 i
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hpv.continuousOn_vR j).mono hsub)
      (continuous_imgR hgc (appendLeft w tail) j).continuousOn fun t ht => (hag t ht).2.2 j

theorem agree (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2)
    (htail : ∀ m ∈ tail, m.1 ≤ -L) (hord_v : (appendLeft w tail).ordered)
    (hP : RemoteTailPair k L M_T M_W w tail a a' b b' T) {t : ℝ≥0} (hta : (t : ℝ≥0∞) < a.life)
    (hta' : (t : ℝ≥0∞) < a'.life) (htM : (t : ℝ) < M_T) (hWlt : ∀ s ≤ t, |a.W s| < M_W) :
    a'.W t = a.W t ∧
      (∀ i, a'.toDrive.left (appendLeft w tail) i t = imgL (appendLeft w tail) a.realDriver i t) ∧
      ∀ j, a'.toDrive.right (appendLeft w tail) j t = imgR (appendLeft w tail) a.realDriver j t := by
  rcases le_or_gt t T with htT | hTt
  · rcases lt_or_eq_of_le htT with htT' | rfl
    · exact hP.ag t htT' hta'
    · exact hP.agree_at hP.T0 hta' fun s hs => hP.ag s hs (lt_trans (by exact_mod_cast hs) hta')
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ) < M_T ∧ |a.W s| < M_W} :=
    (isOpen_lt NNReal.continuous_coe continuous_const).inter
      (isOpen_lt (continuous_abs.comp hP.hW) continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t ⟨htM, hWlt t le_rfl⟩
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
  have hv := vpath_remote_tail hk hL hMW htail hord_v hP.hW hP.hW0 hσl
    (fun s hs => (hlt1 s hs).2.le) hgeo
    (fun s hs => hP.sR s (hs.trans_le hσl)) (fun s hs => hP.sL s (hs.trans_le hσl))
  have hv' : IsSLEPathUpTo k (appendLeft w tail).xL (appendLeft w tail).xR
      (appendLeft w tail).ρL (appendLeft w tail).ρR
      a.W (imgL (appendLeft w tail) a.realDriver) (imgR (appendLeft w tail) a.realDriver)
      b' σ := hv.congr_b fun s hs => hP.hb s (hs.trans_le hσl) (hlt1 s hs).1.le
        fun r hr => (hlt1 r (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hs)).2.le
  have hTt' : (T : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 hTt.le
  have hTσ : (T : ℝ≥0∞) < σ := lt_of_le_of_lt hTt' htσ
  have hTa' : (T : ℝ≥0∞) < a'.life := lt_of_le_of_lt hTt' hta'
  obtain ⟨e0, eL, eR⟩ := hP.agree_at hP.T0 hTa' fun s hs =>
    hP.ag s hs (lt_trans (by exact_mod_cast hs) hTa')
  have s1 := hv'.shift hTσ
  have s2 := (hP.pv.isSLEPathUpTo le_rfl).shift hTa'
  have e1 : (fun i => a'.toDrive.left (appendLeft w tail) i T - a'.W T) =
      fun i => imgL (appendLeft w tail) a.realDriver i T - a.W T := funext fun i => by rw [eL i, e0]
  have e2 : (fun j => a'.toDrive.right (appendLeft w tail) j T - a'.W T) =
      fun j => imgR (appendLeft w tail) a.realDriver j T - a.W T := funext fun j => by rw [eR j, e0]
  rw [e1, e2] at s2
  have hsep : ∀ i j, imgL (appendLeft w tail) a.realDriver i T - a.W T <
      imgR (appendLeft w tail) a.realDriver j T - a.W T := fun i j => by
    have := imgL_lt_imgR (continuous_realDriver hP.hW) hord_v hP.T0 i j
    linarith
  have hlt : ((t - T : ℝ≥0) : ℝ≥0∞) < min (σ - T) (a'.life - T) := by
    rw [lt_min_iff, Assembly2.coe_lt_sub_iff, Assembly2.coe_lt_sub_iff,
      add_tsub_cancel_of_le hTt.le]
    exact ⟨htσ, hta'⟩
  obtain ⟨hA0, hAL, hAR⟩ := UpTo.agree_of_lt_min hsep s1 s1.driverEq s2 s2.driverEq hlt
  simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hTt.le] at hA0 hAL hAR
  exact ⟨by linarith, fun i => by have := hAL i; linarith, fun j => by have := hAR j; linarith⟩

theorem align0_of_finite_before (hk : 0 < k) (hL : 0 < L) (hMW : M_W < L / 2)
    (htail : ∀ m ∈ tail, m.1 ≤ -L) (hready_v : (appendLeft w tail).ready)
    (hP : RemoteTailPair k L M_T M_W w tail a a' b b' T)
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
          (∀ i, a'.toDrive.left (appendLeft w tail) i t = imgL (appendLeft w tail) a.realDriver i t) ∧
          ∀ j, a'.toDrive.right (appendLeft w tail) j t = imgR (appendLeft w tail) a.realDriver j t :=
        fun t ht => hP.agree hk hL hMW htail hready_v.1 (lt_trans (ENNReal.coe_lt_coe.2 ht) hT₀a)
          (by rw [← hT₀e]; exact ENNReal.coe_lt_coe.2 ht)
          (lt_trans (NNReal.coe_lt_coe.2 (ht.trans hT₀ℓ)) hℓM)
          (fun s hs => hWlt s (hs.trans (ht.le.trans hT₀ℓ.le)))
      have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL (appendLeft w tail) a.realDriver i t,
          fun j => imgR (appendLeft w tail) a.realDriver j t) :=
        hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc (appendLeft w tail) i).prodMk
          (continuous_pi fun j => continuous_imgR hgc (appendLeft w tail) j))
      have htend : Tendsto (fun t => (a'.W t, fun i => a'.toDrive.left (appendLeft w tail) i t,
          fun j => a'.toDrive.right (appendLeft w tail) j t)) (𝓝[<] T₀)
          (𝓝 (a.W T₀, fun i => imgL (appendLeft w tail) a.realDriver i T₀,
            fun j => imgR (appendLeft w tail) a.realDriver j T₀)) := by
        refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        obtain ⟨h1, h2, h3⟩ := hag t ht
        exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm))
      have hthv := hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _ htend
      have hWT₀ : |a.realDriver T₀| < L := by
        rw [realDriver_coe]; exact lt_trans (hWlt T₀ hT₀ℓ.le) (by linarith)
      have hthw := (remote_tail_thr_iff hL htail hgc hg0 hWT₀).1 (by rwa [realDriver_coe])
      apply hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T₀ hT₀a
      have e1 : (fun i => a.toDrive.left w i T₀) = fun i => imgL w a.realDriver i T₀ :=
        funext fun i => path_imgL (hP.pw.isSLEPathUpTo le_rfl) hP.hW hT₀a i
      have e2 : (fun j => a.toDrive.right w j T₀) = fun j => imgR w a.realDriver j T₀ :=
        funext fun j => path_imgR (hP.pw.isSLEPathUpTo le_rfl) hP.hW hT₀a j
      rw [e1, e2, ← realDriver_coe a.toDrive T₀]; exact hthw
    · have hℓa' : (ℓ : ℝ≥0∞) < a'.life := hℓe.symm ▸ hlt
      have hag : ∀ t < ℓ, a'.W t = a.W t ∧
          (∀ i, a'.toDrive.left (appendLeft w tail) i t = imgL (appendLeft w tail) a.realDriver i t) ∧
          ∀ j, a'.toDrive.right (appendLeft w tail) j t = imgR (appendLeft w tail) a.realDriver j t :=
        fun t ht => hP.agree hk hL hMW htail hready_v.1 (by rw [← hℓe]; exact ENNReal.coe_lt_coe.2 ht)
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
      have hthv := (remote_tail_thr_iff hL htail hgc hg0 hWℓ).2 (by rwa [realDriver_coe])
      obtain ⟨e0, eL, eR⟩ := hP.agree_at hℓ0 hℓa' hag
      apply hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ hℓa'
      rw [e0, funext eL, funext eR, ← realDriver_coe a.toDrive ℓ]; exact hthv
  have hWlt_eq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.W t = a.W t := fun t ht => by
    have htℓ : t < ℓ := ENNReal.coe_lt_coe.1 (ht.trans_eq hℓe.symm)
    exact (hP.agree hk hL hMW htail hready_v.1 ht (hlife ▸ ht) (lt_trans (NNReal.coe_lt_coe.2 htℓ) hℓM)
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

end RemoteTailPair

/-- **Exact stage-level Girsanov coupling for appending a remote left tail `tail`**:
for `M_T > 0`, `M_W ∈ (0, L / 2)` with `∀ m ∈ tail, m.1 ≤ -L`, produces a coupling `J` of
`stageLaw k w` and `stageLaw k (appendLeft w tail)` with TV-defect `≤ √(e * exp e)`
(`e = 4 * absWeightSum tail ^ 2 * M_T / (k * L ^ 2)`), satisfying `Align 0 p.1 p.2` whenever
`p.1.life < M_T` and `|p.1.W| < M_W` through `p.1.life`. -/
theorem girsanov_appendLeft_tail {k L M_T M_W : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hMT : 0 < M_T) (hMW0 : 0 < M_W) (hMW : M_W < L / 2)
    {w : Word} (hw : w.ready) {tail : Marks} (htail : ∀ m ∈ tail, m.1 ≤ -L)
    (hord_v : (appendLeft w tail).ordered) :
    let e := 4 * absWeightSum tail ^ 2 * M_T / (k * L ^ 2)
    ∃ J : Measure (Stage × Stage),
      Coupling J (stageLaw k w) (stageLaw k (appendLeft w tail)) ∧
      J {p | ¬ ((p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < M_W) → Align 0 p.1 p.2)} ≤
      ENNReal.ofReal (√(e * Real.exp e)) := by
  intro e
  set v := appendLeft w tail with hvdef
  have hwo : w.ordered := hw.1
  have hwr : ¬ ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := hw.2
  have hv_ready : v.ready := appendLeft_ready hw hord_v fun m hm => by linarith [htail m hm]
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
    rw [Real.coe_toNNReal _ (by positivity)] at h1; linarith
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r0 (X ω).life (X ω).W :=
    fun ω hω => by
      have h1 : (Tn ω : WithTop ℝ≥0) ≤ (Tn0 ω : WithTop ℝ≥0) := WithTop.coe_le_coe.2 (min_le_left _ _)
      rw [hTn0, LocalExt.localStop_of_mem hω] at h1; exact h1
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
    rw [drift_thDrift_remote_tail_eq (a := ⟨X ω, η ω⟩) hk hL hMW.le htail hXc rfl hW0 ht htM hWbd]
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
      exact (LocalExt.abs_le_of_le_localStopPath (hXc ω).continuousOn hW0 hr0.le hs1 hsl).trans_lt hrW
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
    have hpv_full := vpath_remote_tail (a := ⟨X ω, η ω⟩) hk hL hMW htail hvo (hXc ω) hW0 hσl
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
  let Aw : Ω → Stage := fun ω => ⟨X ω, η ω⟩
  let Av : Ω → Stage := fun ω => ⟨Xv ω, ηv ω⟩
  have hAwm : Measurable Aw := by
    refine measurable_of_comap ?_; simp only [Function.comp_def]
    refine hXm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1; funext ω; exact decide_eq_true (hηc ω)
  have hAvm : Measurable Av := by
    refine measurable_of_comap ?_; simp only [Function.comp_def]
    refine hXvm.prodMk (hηvm.prodMk ?_)
    convert measurable_const (a := true) using 1; funext ω; exact decide_eq_true (hηvc ω)
  have hLawW : P.map Aw = stageLaw k w :=
    N2_3.isStageLaw_unique hk hwo
      ⟨⟨Ω, mΩ, P⟩, Aw, ⟨hAwm, ⟨𝓗, B, hEv⟩, by filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩⟩,
        hAwm.aemeasurable, rfl⟩ (N2_6.isStageLaw_stageLaw hk hwo)
  have hLawV : Q.map Av = stageLaw k v :=
    N2_3.isStageLaw_unique hk hvo
      ⟨⟨Ω, mΩ, Q⟩, Av, ⟨hAvm, ⟨_, _, hEvV⟩, by filter_upwards [hfrzV, hgenv] with ω h1 h2 using ⟨h1, h2⟩⟩,
        hAvm.aemeasurable, rfl⟩ (N2_6.isStageLaw_stageLaw hk hvo)
  have hpair_ae : ∀ᵐ ω ∂Q, RemoteTailPair k L M_T M_W w tail (Aw ω) (Av ω) (B · ω)
      (girsanovProcess B θ · ω) (Tn ω) := by
    filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hQP.ae_le hsample, hgenv,
      hEvV.2.2.2.2.2, ae_driveOf_eq hk hEvv] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω hsm hg' hp' hag
    exact
      { hg := hg, hg' := hg', hW := hXc ω, hW0 := hW0, hW' := (continuous_driveOf ω).1,
        hη := hηc ω, hη' := hηvc ω, pw := hp, pv := hp', T0 := hT0 ω, Tl := hTl ω hω,
        TM := hTM ω, TW := hsm.1,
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
        sR := hsR, sL := hsL }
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
  have htv : tv P Q ≤ √(e * Real.exp e) := by
    have h1 := tv_weight_le P hZ0 hZi hZ2 hZ1
    have h2 : ∫ ω, Z ω ^ 2 ∂P - 1 ≤ e * Real.exp e := by
      have h3 := exp_sub_one_le e; linarith
    exact h1.trans (Real.sqrt_le_sqrt h2)
  have hdef_enn : 1 - J_match univ ≤ ENNReal.ofReal (√(e * Real.exp e)) := by
    have hJm_u : J_match univ = μ_inf univ := by
      rw [Measure.map_apply (hAwm.prodMk hAvm) MeasurableSet.univ, preimage_univ]
    rw [hJm_u]
    have hfin : μ_inf univ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (infMeasure_le_left univ)
    have hdef_real : 1 - (μ_inf univ).toReal ≤ tv P Q := by
      simpa [measure_univ] using N8_1StageAlign.sub_infMeasure_univ_le_tv (μ := P) (ν := Q)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (hdef_real.trans htv)
  have hWm : ∀ t : ℝ≥0, Measurable fun a : Stage => a.W t := fun t => by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp N2_3.measurable_toDrive))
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
  let E_meas : Set (Stage × Stage) := (ContAll ×ˢ ContAll) ∩ (E_finᶜ ∪ E_fin_ok)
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
  have hE_meas_m : MeasurableSet E_meas :=
    (hContAll_m.prod hContAll_m).inter (hE_fin_m.compl.union hE_fin_ok_m)
  set E : Set (Stage × Stage) := {p | (p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
      ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < M_W) → Align 0 p.1 p.2} with hEdef
  have hsubE : E_meas ⊆ E := by
    rintro ⟨a, b⟩ ⟨⟨hcA, hcB⟩, hfin_or⟩ ⟨hfin, hWlt⟩
    have haW : Continuous a.W := (of_decide_eq_true hcA.1).1
    have haη : Continuous a.η := of_decide_eq_true hcA.2
    have hbW : Continuous b.W := (of_decide_eq_true hcB.1).1
    have hbη : Continuous b.η := of_decide_eq_true hcB.2
    have hfin_ne : a.life ≠ ⊤ := (hfin.trans ENNReal.coe_lt_top).ne
    have hmem_fin : (a, b) ∈ E_fin := by
      refine ⟨hfin, ?_⟩
      obtain ⟨m, hm⟩ := (N8_3.abs_lt_iff_rat haW M_W a.life.toNNReal).1 hWlt
      exact ⟨m, fun q hq => hm q (by rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin_ne])⟩
    rcases hfin_or with hnot | hok
    · exact absurd hmem_fin hnot
    · refine ⟨1, one_pos, by simp, by simp [hok.1], fun t ht => ?_⟩
      simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one]
      have ht_le : t ≤ a.life.toNNReal := by rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin_ne]
      have hηq := N8_3.eq_of_rat_le hbη haη (fun q hq => (hok.2 q (by
        rw [← ENNReal.coe_toNNReal hfin_ne]; exact ENNReal.coe_le_coe.2 hq)).1) t ht_le
      have hWq := N8_3.eq_of_rat_le hbW haW (fun q hq => (hok.2 q (by
        rw [← ENNReal.coe_toNNReal hfin_ne]; exact ENNReal.coe_le_coe.2 hq)).2) t ht_le
      exact ⟨hηq, hWq⟩
  have hJ_zero : J_match E_measᶜ = 0 := by
    rw [Measure.map_apply (hAwm.prodMk hAvm) hE_meas_m.compl]
    refine measure_mono_null ?_ (ae_iff.1 (Measure.ae_of_le infMeasure_le_right hpair_ae))
    intro ω hω hP
    apply hω
    refine ⟨⟨⟨decide_eq_true (continuous_driveOf ω), decide_eq_true (hηc ω)⟩,
      ⟨decide_eq_true (continuous_driveOf ω), decide_eq_true (hηvc ω)⟩⟩, ?_⟩
    by_cases hfin : (Aw ω, Av ω) ∈ E_fin
    · right
      have hfin_ne : (Aw ω).life ≠ ⊤ := (hfin.1.trans ENNReal.coe_lt_top).ne
      obtain ⟨m, hm⟩ := hfin.2
      have hWlt : ∀ s ≤ (Aw ω).life.toNNReal, |(Aw ω).W s| < M_W :=
        (N8_3.abs_lt_iff_rat hP.hW M_W (Aw ω).life.toNNReal).2
          ⟨m, fun q hq => hm q (by rw [← ENNReal.coe_toNNReal hfin_ne]; exact ENNReal.coe_le_coe.2 hq)⟩
      obtain ⟨d, hd0, hd1, hdl, hdeq⟩ := hP.align0_of_finite_before hk hL hMW htail hv_ready hfin.1 hMT hWlt
      have hd_eq : d = 1 := by
        have : |(d : ℝ) - 1| ≤ 0 := hd1
        have h0 : (d : ℝ) - 1 = 0 := abs_nonpos_iff.1 this
        exact NNReal.coe_injective (by linarith)
      subst hd_eq
      simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one] at hdl hdeq
      exact ⟨hdl, fun q hq => hdeq _ hq⟩
    · exact Or.inl hfin
  refine ⟨J, hJc, ?_⟩
  calc J Eᶜ ≤ J E_measᶜ := measure_mono (compl_subset_compl.2 hsubE)
    _ ≤ J_match E_measᶜ + (1 - J_match univ) := hJerr E_measᶜ hE_meas_m.compl
    _ = 1 - J_match univ := by rw [hJ_zero, zero_add]
    _ ≤ ENNReal.ofReal (√(e * Real.exp e)) := hdef_enn

/-! ### 3. Coupled Rescaled First Active Step for `u.changeBottom (a n)` -/

/-- Exact rescaled first-step coupling for `u.changeBottom (a n)`:
couples `a₀ ~ stageLaw k (tinyWord k (-u.bottom))` with
`b_n ~ stageLaw k (passWord k .left (u.changeBottom (a n)))` such that with probability `→ 1`,
`a₀.life < ⊤` and `b_n` is the exact `(a n)`-rescaling of `a₀`! -/
theorem first_step_bottom_coupling {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid)
    (hbot : u.bottom < 0) {a : ℕ → ℝ} (hc : ∀ n, 0 < a n ∧ ∀ i : u.Idx, a n < u.pos i)
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ J : ℕ → Measure (Stage × Stage),
      (∀ n, Coupling (J n) (stageLaw k (tinyWord k (-u.bottom)))
        (stageLaw k (passWord k .left (u.changeBottom (a n))))) ∧
      Tendsto (fun n => J n {p | ¬ (p.1.life < ⊤ ∧
        p.2.life = (((a n).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 * p.1.life ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ p.1.life →
          p.2.η ((a n).toNNReal ^ 2 * t) = ((a n : ℝ) : ℂ) * p.1.η t ∧
          p.2.W ((a n).toNNReal ^ 2 * t) = a n * p.1.W t)}) atTop (𝓝 0) := by
  have hw_pos : 0 < -u.bottom := by linarith
  have hrdy0 := tinyWord_ready hk hw_pos
  have hfin0 := tinyWord_finite_life hk hw_pos
  haveI : IsProbabilityMeasure (stageLaw k (tinyWord k (-u.bottom))) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hrdy0.1)
  -- For each `n`, let `tail n := u.steps.map fun x => (-x.1 / a n, x.2)`,
  -- so `N61_1.wdil (a n)⁻¹ (passWord k .left (u.changeBottom (a n))) = appendLeft (tinyWord k (-u.bottom)) (tail n)`.
  let tail : ℕ → Marks := fun n => u.steps.map fun x => (-x.1 / a n, x.2)
  have hwdil_eq : ∀ n, N61_1.wdil (a n)⁻¹ (passWord k .left (u.changeBottom (a n))) =
      appendLeft (tinyWord k (-u.bottom)) (tail n) := fun n =>
    passWord_changeBottom_wdil k hu (hc n).1 (hc n).2
  have hord_v : ∀ n, (passWord k .left (u.changeBottom (a n))).ordered := fun n => by
    have hv := valid_changeBottom hu (hc n).1 (hc n).2
    have hchg := N7_2Algebra.Wall.valid_change hv (fun x => -2 + x)
    have hL := N7_2Algebra.marks_ordered_left hchg
    refine ⟨hL.1, hL.2, fun i j _ => ?_, fun i => ?_⟩
    · fin_cases i; fin_cases j; simp [passWord]
    · fin_cases i; simp [passWord]
  have hord_res : ∀ n, (appendLeft (tinyWord k (-u.bottom)) (tail n)).ordered := fun n => by
    rw [← hwdil_eq n]; exact N61_1.ordered_wdil (inv_pos.2 (hc n).1) (hord_v n)
  -- Define `r0 := if h : u.steps.length = 0 then 1 else u.pos ⟨0, ...⟩ > 0`, so every `m ∈ tail n` has `m.1 ≤ -r0 / a n`!
  let r0 : ℝ := if h : 0 < u.steps.length then u.pos ⟨0, h⟩ else 1
  have hr0_pos : 0 < r0 := by
    by_cases h : 0 < u.steps.length
    · simp only [r0, dif_pos h]; exact hu.2 ⟨0, h⟩
    · simp only [r0, dif_neg h]; exact one_pos
  have htail_le : ∀ n, ∀ m ∈ tail n, m.1 ≤ -(r0 / a n) := fun n m hm => by
    rw [List.mem_map] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    have hlen : 0 < u.steps.length := Nat.pos_of_ne_zero (by intro h0; have := i.2; omega)
    have h0le : u.pos ⟨0, hlen⟩ ≤ u.pos i := hu.1.monotone (Fin.zero_le i)
    simp only [r0, dif_pos hlen]
    have hpos : 0 < a n := (hc n).1
    have : r0 / a n ≤ u.pos i / a n := by
      simp only [r0, dif_pos hlen]; exact div_le_div_of_nonneg_right h0le hpos.le
    show -(u.pos i) / a n ≤ -(u.pos ⟨0, hlen⟩ / a n)
    rw [neg_div]; linarith [div_le_div_of_nonneg_right h0le hpos.le]
  let L : ℕ → ℝ := fun n => r0 / a n
  have hL_pos : ∀ n, 0 < L n := fun n => div_pos hr0_pos (hc n).1
  have hL_top : Tendsto L atTop atTop := by
    have h1 : Tendsto (fun n => (a n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
        (Eventually.of_forall fun n => (hc n).1))
    simpa [L, div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hr0_pos h1
  have hS_const : ∀ n, absWeightSum (tail n) = absWeightSum u.steps := fun n => by
    unfold absWeightSum tail; simp [List.map_map, Function.comp_def]
  -- Choose slowly growing `(M_T n, M_W n)` via `N8_3Remote.exists_slow_cut_seq`!
  obtain ⟨T, hT0, hT_top, hT_slow, hfin_over, -⟩ :=
    N8_3Remote.exists_slow_cut_seq hk.1 hrdy0 hL_top
  -- For each `n`, define `M_T n := max 1 ((T n : ℝ) / 4)` and `M_W n := L n / 4` (Wait: need `|W| < L n / 8 < L n / 4 < L n / 2`!)
  -- Apply `girsanov_appendLeft_tail` at `(M_T n, M_W n)` and unscale second coordinate by `N61_1.sdil ((a n).toNNReal⁻¹ ^ 2)`!
  have hstep : ∀ n : ℕ, ∃ J₀ : Measure (Stage × Stage),
      Coupling J₀ (stageLaw k (tinyWord k (-u.bottom)))
        (stageLaw k (appendLeft (tinyWord k (-u.bottom)) (tail n))) ∧
      J₀ {p | ¬ ((p.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < L n / 8) → Align 0 p.1 p.2)} ≤
      ENNReal.ofReal (√((4 * absWeightSum u.steps ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2)) *
        Real.exp (4 * absWeightSum u.steps ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2)))) := fun n => by
    have hTn_pos : 0 < (T n : ℝ) / 4 := div_pos (NNReal.coe_pos.2 (hT0 n)) (by norm_num)
    have hMW_pos : 0 < L n / 8 := div_pos (hL_pos n) (by norm_num)
    have hMW_lt : L n / 8 < L n / 2 := by linarith [hL_pos n]
    obtain ⟨J₀, hJc, hJbd⟩ := girsanov_appendLeft_tail hk.1 (hL_pos n) hTn_pos hMW_pos hMW_lt
      hrdy0 (htail_le n) (hord_res n)
    rw [hS_const n] at hJbd
    exact ⟨J₀, hJc, hJbd⟩
  choose J₀ hJ₀c hJ₀bd using hstep
  -- Push the second coordinate forward by `N61_1.sdil ((a n).toNNReal⁻¹ ^ 2)` to get `stageLaw k (passWord k .left (u.changeBottom (a n)))`!
  let Φ : ℕ → Stage × Stage → Stage × Stage := fun n p =>
    (p.1, N61_1.sdil ((a n).toNNReal⁻¹ ^ 2) p.2)
  have hΦm : ∀ n, Measurable (Φ n) := fun n =>
    measurable_fst.prodMk ((N61_1.measurable_sdil _).comp measurable_snd)
  refine ⟨fun n => (J₀ n).map (Φ n), fun n => ?_, ?_⟩
  · have ha_nn : 0 < (a n).toNNReal := Real.toNNReal_pos.2 (hc n).1
    have hmap_law : (stageLaw k (appendLeft (tinyWord k (-u.bottom)) (tail n))).map
        (N61_1.sdil ((a n).toNNReal⁻¹ ^ 2)) = stageLaw k (passWord k .left (u.changeBottom (a n))) := by
      rw [map_sdil_inv_sq_stageLaw hk.1 (hord_res n) ha_nn, Real.coe_toNNReal _ (hc n).1.le,
        ← hwdil_eq n]
      congr 1
      unfold N61_1.wdil
      ext <;> simp [List.map_map, Function.comp_def, mul_inv_cancel_left₀ (hc n).1.ne']
    refine ⟨?_, ?_⟩
    · rw [Measure.map_map measurable_fst (hΦm n)]; exact (hJ₀c n).1
    · rw [Measure.map_map measurable_snd (hΦm n)]
      show (J₀ n).map (N61_1.sdil ((a n).toNNReal⁻¹ ^ 2) ∘ Prod.snd) = _
      rw [← Measure.map_map (N61_1.measurable_sdil _) measurable_snd, (hJ₀c n).2, hmap_law]
  · -- Bound the bad set via `hfin0` + `hfin_over` + `hJ₀bd`!
    set S_tot := absWeightSum u.steps
    have hEn_lim : Tendsto (fun n => 4 * S_tot ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (T n : ℝ) / (L n) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) hT_slow
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have hEq : (fun n => 4 * S_tot ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2)) =
          fun n => (S_tot ^ 2 / k) * ((T n : ℝ) / (L n) ^ 2) := funext fun n => by ring
      rw [hEq]; simpa using h1.const_mul (S_tot ^ 2 / k)
    have herr_lim : Tendsto (fun n =>
        ENNReal.ofReal (√((4 * S_tot ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2)) *
          Real.exp (4 * S_tot ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2))))) atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ => ENNReal.ofReal (√(x * Real.exp x)) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_id.mul Real.continuous_exp))
      simpa using (hcont.tendsto 0).comp hEn_lim
    have hbad_lim : Tendsto (fun n =>
        stageLaw k (tinyWord k (-u.bottom))
          {b | b.life < ⊤ ∧ ¬ (b.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
            ∀ s ≤ b.life.toNNReal, |b.W s| < L n / 8)} +
        ENNReal.ofReal (√((4 * S_tot ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2)) *
          Real.exp (4 * S_tot ^ 2 * ((T n : ℝ) / 4) / (k * (L n) ^ 2))))) atTop (𝓝 0) := by
      simpa using hfin_over.add herr_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad_lim (fun _ => zero_le _) fun n => ?_
    have hinf_zero : J₀ n {p | ¬ p.1.life < ⊤} = 0 := by
      have hmeas : MeasurableSet {a : Stage | ¬ a.life < ⊤} :=
        (measurableSet_lt PathMeasurable.measurable_life measurable_const).compl
      have h1 : J₀ n (Prod.fst ⁻¹' {a : Stage | ¬ a.life < ⊤}) =
          stageLaw k (tinyWord k (-u.bottom)) {a : Stage | ¬ a.life < ⊤} := by
        rw [← (hJ₀c n).1, Measure.map_apply measurable_fst hmeas]
      exact h1.trans (ae_iff.1 hfin0)
    set B_tgt : Set (Stage × Stage) := {p | ¬ (p.1.life < ⊤ ∧
      p.2.life = (((a n).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 * p.1.life ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ p.1.life →
        p.2.η ((a n).toNNReal ^ 2 * t) = ((a n : ℝ) : ℂ) * p.1.η t ∧
        p.2.W ((a n).toNNReal ^ 2 * t) = a n * p.1.W t)}
    have hsub : Φ n ⁻¹' B_tgt ⊆ {p | ¬ p.1.life < ⊤} ∪
        (Prod.fst ⁻¹' {b | b.life < ⊤ ∧ ¬ (b.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ b.life.toNNReal, |b.W s| < L n / 8)}) ∪
        {p | ¬ ((p.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < L n / 8) → Align 0 p.1 p.2)} := by
      intro p hp
      by_cases h1 : p.1.life < ⊤
      · by_cases h2 : p.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
            ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < L n / 8
        · right
          intro hal
          obtain ⟨d, -, hd1, hdl, hdeq⟩ := hal h2
          have hd_eq : d = 1 := NNReal.coe_injective (by linarith [abs_nonpos_iff.1 hd1])
          subst hd_eq
          simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one] at hdl hdeq
          apply hp
          have ha_nn : 0 < (a n).toNNReal := Real.toNNReal_pos.2 (hc n).1
          have hc_ne : ((a n).toNNReal⁻¹ ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 (inv_ne_zero ha_nn.ne')
          refine ⟨h1, ?_, fun t ht => ?_⟩
          · -- `(sdil (a_n⁻¹^2) p.2).life = a_n^2 * p.2.life = a_n^2 * p.1.life`
            show p.2.life / (((a n).toNNReal⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) = _
            rw [hdl, ENNReal.div_eq_inv_mul]
            congr 1
            rw [← ENNReal.coe_inv hc_ne, inv_pow, inv_inv, ENNReal.coe_pow]
          · have hinv_sq : (√((((a n).toNNReal⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ = a n := by
              rw [inv_sqrt_inv_sq ha_nn, Real.coe_toNNReal _ (hc n).1.le]
            have hmul_t : ((a n).toNNReal⁻¹ ^ 2) * ((a n).toNNReal ^ 2 * t) = t := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha_nn.ne', one_pow, one_mul]
            constructor
            · show (((√((((a n).toNNReal⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ : ℝ) : ℂ) *
                p.2.η (((a n).toNNReal⁻¹ ^ 2) * ((a n).toNNReal ^ 2 * t)) = _
              rw [hmul_t, hinv_sq, (hdeq t ht).1]
            · show (√((((a n).toNNReal⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ *
                p.2.W (((a n).toNNReal⁻¹ ^ 2) * ((a n).toNNReal ^ 2 * t)) = _
              rw [hmul_t, hinv_sq, (hdeq t ht).2]
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h1)
    let M₁ : Set (Stage × Stage) := {p | ¬ p.1.life < ⊤}
    let M₂ : Set (Stage × Stage) := Prod.fst ⁻¹' {b | b.life < ⊤ ∧
      ¬ (b.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
        ∀ s ≤ b.life.toNNReal, |b.W s| < L n / 8)}
    let M₃ : Set (Stage × Stage) := {p | ¬ ((p.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
        ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < L n / 8) → Align 0 p.1 p.2)}
    have hsdil_inv : ∀ (c : ℝ≥0), c ≠ 0 → ∀ s : Stage, N61_1.sdil c⁻¹ (N61_1.sdil c s) = s := by
      intro c hc_ne s
      cases s with
      | mk d η =>
        cases d with
        | mk W V life =>
          simp only [N61_1.sdil]
          congr 1
          · congr 1
            · exact N61_1.dilPath_inv_dilPath hc_ne W
            · funext s' i; exact N61_1.dilPath_inv_dilPath hc_ne (V s' i)
            · rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
                ← ENNReal.coe_inv (inv_ne_zero hc_ne), inv_inv,
                ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc_ne) ENNReal.coe_ne_top, one_mul]
          · exact N61_1.cdil_inv hc_ne η
    have hmap_eq_pre : ((J₀ n).map (Φ n)) B_tgt = J₀ n (Φ n ⁻¹' B_tgt) := by
      have ha_nn : 0 < (a n).toNNReal := Real.toNNReal_pos.2 (hc n).1
      have hc1 : ((a n).toNNReal ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 ha_nn.ne'
      have hc2 : ((a n).toNNReal⁻¹ ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 (inv_ne_zero ha_nn.ne')
      have hcinv : ((a n).toNNReal⁻¹ ^ 2 : ℝ≥0)⁻¹ = (a n).toNNReal ^ 2 := by
        rw [inv_pow, inv_inv]
      let eΦ : Stage × Stage ≃ᵐ Stage × Stage :=
        { toFun := Φ n
          invFun := fun q => (q.1, N61_1.sdil ((a n).toNNReal ^ 2) q.2)
          left_inv := fun ⟨x, y⟩ => by
            ext1; · rfl
            · simp only [Φ, ← hcinv]; exact hsdil_inv _ hc2 y
          right_inv := fun ⟨x, y⟩ => by
            ext1; · rfl
            · simp only [Φ]
              have h := hsdil_inv ((a n).toNNReal ^ 2) hc1 y
              rwa [inv_pow] at h
          measurable_toFun := hΦm n
          measurable_invFun := measurable_fst.prodMk ((N61_1.measurable_sdil hc1).comp measurable_snd) }
      exact eΦ.map_apply B_tgt
    rw [hmap_eq_pre]
    have hM2_le : J₀ n M₂ ≤ stageLaw k (tinyWord k (-u.bottom))
        {b | b.life < ⊤ ∧ ¬ (b.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ b.life.toNNReal, |b.W s| < L n / 8)} := by
      have h1 := Measure.le_map_apply measurable_fst
        {b | b.life < ⊤ ∧ ¬ (b.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ b.life.toNNReal, |b.W s| < L n / 8)}
      -- Wait: `Measure.le_map_apply` is `μ (f ⁻¹' s) ≤ (μ.map f) s`!
      rw [← (hJ₀c n).1]; exact h1
    calc J₀ n (Φ n ⁻¹' B_tgt)
        ≤ J₀ n (M₁ ∪ M₂ ∪ M₃) := measure_mono hsub
      _ ≤ J₀ n M₁ + J₀ n M₂ + J₀ n M₃ := (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ = J₀ n M₂ + J₀ n M₃ := by rw [hinf_zero, zero_add]
      _ ≤ _ := add_le_add hM2_le (hJ₀bd n)

end IGBlueprint.Lib.N8_4FirstStep