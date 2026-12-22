import IGBlueprint.S08Data
import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N6_1Seed
import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N8_2FarPath
import IGBlueprint.Lib.N8_3Balance
import IGBlueprint.Lib.N8_3TraceBound
import IGBlueprint.Lib.N8_3Slices
import InteractingSLE.Spec.Sec2.TerminalPath
import InteractingSLE.Spec.Sec2.AddMarksPath
import InteractingSLE.Spec.Supplement.GW2SdgNear

/-!
# Node 8.3, piece D: one walk has a later live cut

If a walk of `v` reaches radius `√L`, lives for ever, and its driving Brownian motion has no
large increment in a short time, then at some rational time the slice `testSet` holds and the
trace has stayed inside radius `3 b L` slightly beyond that time.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow
  IGBlueprint.Lib.N6_1

/-- The trace reaches radius `D` while alive. -/
def reachSet (D : ℝ) : Set Stage :=
  {c | ∃ t : ℝ≥0, (t : ℝ≥0∞) < c.life ∧ ‖c.η t‖ = D ∧ ∀ u < t, ‖c.η u‖ < D}

set_option maxHeartbeats 600000 in
theorem later_sample {k : ℝ} (hk0 : 0 < k) (v : Word) (a : Stage) (ha : a ∈ N4_6Gen.Gen)
    (htop : a.life = ⊤) (β : ℝ≥0 → ℝ)
    (hp : IsIntegratedSLEPath k v.xL v.xR v.ρL v.ρR a.toDrive.W (a.toDrive.left v)
      (a.toDrive.right v) β a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      forceDefect (fun t : ℝ≥0 => a.toDrive.realDriver t)
        (fun t : ℝ≥0 => rightImg a.toDrive.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      forceDefect (fun t : ℝ≥0 => -a.toDrive.realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -a.toDrive.realDriver s) 0 t) t = 0)
    (A B b lam m L : ℝ) (hA0 : 0 < A) (hA : Beyond v A) (hL : 0 < L) (hb : 0 < b)
    (hAD : A + 1 ≤ Real.sqrt L) (hbD : 40 ≤ b * Real.sqrt L)
    (hl : 0 < lam) (hl1 : lam ≤ 1 / 32)
    (hl2 : (2 + 4 * (|∑ j, v.ρR j| + |∑ i, v.ρL i|)) * lam ≤ m / 16)
    (hm0 : 0 < m) (hmR : m ≤ 1 + (∑ j, v.ρR j) / 2) (hmL : m ≤ 1 + (∑ i, v.ρL i) / 2)
    (hbig : A * ((∑ j, |v.ρR j|) + ∑ i, |v.ρL i|) / 2 ≤ m * (b * L) / 16)
    (hreach : a ∈ reachSet (Real.sqrt L))
    (htail : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → ‖a.η s‖ = Real.sqrt L →
      (∀ u < s, ‖a.η u‖ < Real.sqrt L) → ∀ u : ℝ≥0, s ≤ u → 4 * B < ‖a.η u‖)
    (hβ : ∀ s t : ℝ≥0, (s : ℝ) ≤ (b * L) ^ 2 / 8 → (t : ℝ) ≤ (b * L) ^ 2 / 8 →
      |(s : ℝ) - t| < 2 * lam * (b * L) ^ 2 → |β s - β t| ≤ m / (16 * Real.sqrt k) * (b * L)) :
    ∃ q q' : ℚ, (q : ℝ).toNNReal < (q' : ℝ).toNNReal ∧
      a ∈ testSet B b lam A L (q : ℝ).toNNReal ∧
      ∀ u ≤ (q' : ℝ).toNNReal, ‖a.η u‖ ≤ 3 * b * L := by
  obtain ⟨hW, hW0, hη, hη0⟩ := gen_data ha
  have hg : a.generated := N4_6Gen.generated_of_mem ha
  set g : ℝ → ℝ := a.toDrive.realDriver with hgdef
  have hgc : Continuous g := hW.comp continuous_real_toNNReal
  have hg0 : g 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hW0
  have hgn : ∀ s : ℝ≥0, g s = a.W s := fun s => by
    show a.W (s : ℝ).toNNReal = a.W s
    rw [Real.toNNReal_coe]
  have halive : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life := fun s => htop ▸ ENNReal.coe_lt_top
  set D := Real.sqrt L with hDdef
  have hD0 : 0 < D := Real.sqrt_pos.2 hL
  have hDD : D ^ 2 = L := Real.sq_sqrt hL.le
  have hD1 : 1 ≤ D := by linarith
  set H := b * L with hHdef
  have hH0 : 0 < H := mul_pos hb hL
  have hHD : 40 * D ≤ H := by
    calc 40 * D ≤ b * D * D := mul_le_mul_of_nonneg_right hbD hD0.le
      _ = H := by rw [hHdef, ← hDD]; ring
  have h4A : 4 * A < H := by linarith
  set T : ℝ := H ^ 2 / 8 with hTdef
  have hT0 : 0 ≤ T := by positivity
  set P : ℝ → ℝ := fun s => rightImg g A s.toNNReal with hPdef
  set N : ℝ → ℝ := fun s => limg g (-A) s.toNNReal with hNdef
  have hcast : ∀ s : ℝ, 0 ≤ s → ((s.toNNReal : ℝ≥0) : ℝ) = s := fun s hs => Real.coe_toNNReal s hs
  have flow : Flow A T g P N := by
    refine
      { cW := hgc
        cP := (continuous_rightImg_nn hgc A).comp continuous_real_toNNReal
        cN := (continuous_limg_nn hgc (-A)).comp continuous_real_toNNReal
        iP := ?_
        iN := ?_
        eP := ?_
        eN := ?_
        leP := ?_
        leN := ?_
        zP := ?_
        zN := ?_ }
    · have h := (intervalIntegrable_gapInv hgc A T.toNNReal).const_mul (-2)
      rw [hcast T hT0] at h
      refine h.congr fun s hs => ?_
      have hs0 : 0 ≤ s := by
        rw [uIoc_of_le hT0] at hs; exact hs.1.le
      simp only [gapInv, hPdef, hcast s hs0]
      rw [show rightImg g A s - g s = -(g s - rightImg g A s) by ring, div_neg, div_eq_mul_inv]
      ring
    · have h := (intervalIntegrable_limgInv hgc (-A) T.toNNReal).const_mul 2
      rw [hcast T hT0] at h
      refine h.congr fun s hs => ?_
      have hs0 : 0 ≤ s := by
        rw [uIoc_of_le hT0] at hs; exact hs.1.le
      simp only [hNdef, hcast s hs0]
      rw [div_eq_mul_inv]
    · intro t ht
      have h := img_eq hgc hg0 hA0.le (T := t.toNNReal) fun u _ => hsR u (halive u)
      rw [hcast t ht.1] at h
      show rightImg g A (t.toNNReal : ℝ) = _
      rw [hcast t ht.1, h]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [hPdef, hcast s hs.1]
    · intro t ht
      have h := limg_eq hgc hg0 (neg_nonpos.2 hA0.le) (T := t.toNNReal) fun u _ => hsL u (halive u)
      rw [hcast t ht.1] at h
      show limg g (-A) (t.toNNReal : ℝ) = _
      rw [hcast t ht.1, h, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [hNdef, hcast s hs.1]
      rw [← div_neg, neg_sub]
    · intro t ht
      have h := le_rightImg hgc A (t := (t.toNNReal : ℝ)) (NNReal.coe_nonneg _)
      simp only [hPdef]
      rwa [hcast t ht.1] at h ⊢
    · intro t ht
      have h := le_rightImg hgc.neg A (t := (t.toNNReal : ℝ)) (NNReal.coe_nonneg _)
      simp only [hNdef, limg, neg_neg]
      rw [hcast t ht.1] at h ⊢
      simp only [Pi.neg_apply] at h
      exact neg_le.1 h
    · refine measure_mono_null (fun s hs => ?_) (isForcePath_rightImg hgc A).2.2.2
      obtain ⟨hs1, hs2⟩ := hs
      refine ⟨hs1.1, ?_⟩
      show rightImg g A (s.toNNReal : ℝ) = g (s.toNNReal : ℝ)
      simp only [hPdef] at hs2
      rw [hcast s hs1.1] at hs2 ⊢
      exact hs2.symm
    · refine measure_mono_null (fun s hs => ?_) (isForcePath_limg hgc (-A)).2.2.2
      obtain ⟨hs1, hs2⟩ := hs
      refine ⟨hs1.1, ?_⟩
      show limg g (-A) (s.toNNReal : ℝ) = g (s.toNNReal : ℝ)
      simp only [hNdef] at hs2
      rw [hcast s hs1.1] at hs2 ⊢
      exact hs2.symm
  -- the force processes of the marks of `v`
  have hmarkR : ∀ j, |v.xR j| < A := fun j =>
    hA _ (mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩))
  have hmarkL : ∀ i, |v.xL i| < A := fun i =>
    hA _ (mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
  have hp' := hp.isSLEPathUpTo le_rfl
  have hr' := hp.reflect.isSLEPathUpTo le_rfl
  have hxR : ∀ j, 0 ≤ v.xR j := fun j => by
    have := hp'.w_le_vR (t := 0) (halive 0) j
    rwa [hp'.w_zero, hp'.vR_zero] at this
  have hxL : ∀ i, v.xL i ≤ 0 := fun i => by
    have := hp'.vL_le_w (t := 0) (halive 0) i
    rwa [hp'.w_zero, hp'.vL_zero] at this
  have hvR : ∀ (j) (t : ℝ≥0), a.toDrive.right v j t = rightImg g (v.xR j) t := fun j t => by
    rw [InteractingSLE.Theorem14.GW2Sdg.vR_eq_rightImg_upTo hp' (halive t) j]
    refine InteractingSLE.Supp8.GB6.rightImg_congr hgc t.2 fun r hr => ?_
    exact InteractingSLE.frozenDrive_eq hr
  have hvL : ∀ (i) (t : ℝ≥0), a.toDrive.left v i t = limg g (v.xL i) t := fun i t => by
    have h := InteractingSLE.Theorem14.GW2Sdg.vR_eq_rightImg_upTo hr' (halive t) i
    simp only [Pi.neg_apply] at h
    unfold limg
    rw [← neg_neg (a.toDrive.left v i t), h]
    congr 1
    refine InteractingSLE.Supp8.GB6.rightImg_congr hgc.neg t.2 fun r hr => ?_
    exact InteractingSLE.frozenDrive_eq hr
  set VR : Fin v.right.length → ℝ → ℝ := fun j s => rightImg g (v.xR j) s.toNNReal with hVRdef
  set VL : Fin v.left.length → ℝ → ℝ := fun i s => limg g (v.xL i) s.toNNReal with hVLdef
  have hVR : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, VR j t - v.xR j - (P t - A) ∈ Icc 0 A := fun t _ j => by
    have hxA : v.xR j ≤ A := (le_abs_self _).trans (hmarkR j).le
    have ht0 : (0 : ℝ) ≤ (t.toNNReal : ℝ) := NNReal.coe_nonneg _
    have h1 := rightImg_mono_index hgc ht0 hxA
    have h2 := InteractingSLE.Sec7.R5Fresh.rightImg_le_add_index hgc ht0 hxA
    have h3 := hxR j
    simp only [hVRdef, hPdef]
    constructor <;> linarith
  have hVL : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, VL i t - v.xL i - (N t + A) ∈ Icc (-A) 0 := fun t _ i => by
    have hxA : -v.xL i ≤ A := (neg_le_abs _).trans (hmarkL i).le
    have ht0 : (0 : ℝ) ≤ (t.toNNReal : ℝ) := NNReal.coe_nonneg _
    have h1 := rightImg_mono_index hgc.neg ht0 hxA
    have h2 := InteractingSLE.Sec7.R5Fresh.rightImg_le_add_index hgc.neg ht0 hxA
    have h3 := hxL i
    have e : (-g) = fun s => -g s := rfl
    rw [e] at h1 h2
    simp only [hVLdef, hNdef, limg, neg_neg]
    constructor <;> linarith
  set sb : ℝ → ℝ := fun t => Real.sqrt k * β t.toNNReal with hsbdef
  have hid : ∀ t ∈ Icc (0 : ℝ) T, sb t = g t + (∑ j, v.ρR j * (VR j t - v.xR j) / 2) +
      ∑ i, v.ρL i * (VL i t - v.xL i) / 2 := fun t ht => by
    have h13 := hp'.w_eq (t := t.toNNReal) (halive _)
    have h14 := hp'.vL_eq (t := t.toNNReal) (halive _)
    have h15 := hp'.vR_eq (t := t.toNNReal) (halive _)
    have key : ∀ (x ρ : ℝ) (V : ℝ≥0 → ℝ),
        V t.toNNReal = x + ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
          2 / (V s.toNNReal - a.toDrive.W s.toNNReal) →
        ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), ρ / (a.toDrive.W s.toNNReal - V s.toNNReal) =
          -(ρ * (V t.toNNReal - x) / 2) := fun x ρ V hV => by
      have e : ∀ s : ℝ, ρ / (a.toDrive.W s.toNNReal - V s.toNNReal) =
          -(ρ / 2) * (2 / (V s.toNNReal - a.toDrive.W s.toNNReal)) := fun s => by
        rw [← neg_sub (V s.toNNReal) (a.toDrive.W s.toNNReal), div_neg]
        ring
      rw [intervalIntegral.integral_congr fun s _ => e s, intervalIntegral.integral_const_mul, hV]
      ring
    have eR : ∀ j, ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
        v.ρR j / (a.toDrive.W s.toNNReal - a.toDrive.right v j s.toNNReal) =
          -(v.ρR j * (VR j t - v.xR j) / 2) := fun j => by
      rw [key (v.xR j) (v.ρR j) (a.toDrive.right v j) (h15 j), hvR]
    have eL : ∀ i, ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
        v.ρL i / (a.toDrive.W s.toNNReal - a.toDrive.left v i s.toNNReal) =
          -(v.ρL i * (VL i t - v.xL i) / 2) := fun i => by
      rw [key (v.xL i) (v.ρL i) (a.toDrive.left v i) (h14 i), hvL]
    rw [Finset.sum_congr rfl fun i _ => eL i, Finset.sum_congr rfl fun j _ => eR j,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib] at h13
    have e0 : g t = a.toDrive.W t.toNNReal := rfl
    simp only [hsbdef]
    rw [e0, h13]
    ring
  obtain ⟨t1, t2, ht10, ht12, ht2T, hG1, hG2, hcase⟩ :=
    balance_or_increment (A := A) (T := T) (H := H) (lam := lam) (m := m) (sb := sb) flow hA0 hid
      hVR hVL hm0 hmR hmL h4A le_rfl hl hl1 hl2 hbig
  rcases hcase with ⟨u, hu, huR, huL⟩ | ⟨hdt, hinc⟩
  swap
  · exfalso
    have ht20 : 0 ≤ t2 := ht10.trans ht12
    have h := hβ t2.toNNReal t1.toNNReal (by rw [hcast t2 ht20]; exact ht2T)
      (by rw [hcast t1 ht10]; exact ht12.trans ht2T) (by
        rw [hcast t2 ht20, hcast t1 ht10, abs_of_nonneg (sub_nonneg.2 ht12)]
        refine lt_of_le_of_lt hdt ?_
        linarith only [mul_pos hl (pow_pos hH0 2)])
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
    have h2 : |sb t2 - sb t1| ≤ m * H / 16 := by
      simp only [hsbdef]
      rw [← mul_sub, abs_mul, abs_of_pos hsk]
      refine (mul_le_mul_of_nonneg_left h hsk.le).trans (le_of_eq ?_)
      field_simp
    linarith [mul_pos hm0 hH0]
  · -- the good time
    have huT : u ∈ Icc (0 : ℝ) T := ⟨ht10.trans hu.1, hu.2.trans ht2T⟩
    have ht1T : t1 ∈ Icc (0 : ℝ) T := ⟨ht10, ht12.trans ht2T⟩
    have ht2I : t2 ∈ Icc (0 : ℝ) T := ⟨ht10.trans ht12, ht2T⟩
    have hGl : H / 2 ≤ P u - N u := by
      have h1 := flow.mono_P ht1T huT hu.1
      have h2 := flow.mono_N ht1T huT hu.1
      linarith
    have hGu : P u - N u ≤ H := by
      have h1 := flow.mono_P huT ht2I hu.2
      have h2 := flow.mono_N huT ht2I hu.2
      linarith
    obtain ⟨τ, hτl, hτD, hτb⟩ := hreach
    have hτR : ∀ s ≤ τ, ‖a.η s‖ ≤ D := fun s hs => by
      rcases hs.lt_or_eq with h | h
      · exact (hτb s h).le
      · rw [h, hτD]
    obtain ⟨h2τ, hWτ⟩ := N8_2FarPath.window_bounds hg hgc hg0 hτl hD0 hτR
    have hτT : (τ : ℝ) ∈ Icc (0 : ℝ) T := by
      refine ⟨τ.2, ?_⟩
      have h1600 : (40 * D) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) hHD 2
      rw [hTdef]; linarith only [h1600, h2τ, sq_nonneg D, sq_nonneg H, mul_pow (40 : ℝ) D 2]
    have hτu : (τ : ℝ) < u := by
      by_contra hc
      push Not at hc
      have h1 := flow.mono_P huT hτT hc
      have h2 := flow.mono_N huT hτT hc
      have h3 := flow.gap_le hA0 hτT (M := 7 * D) hWτ
      have h4 : √(τ : ℝ) ≤ 3 / 4 * D := by
        rw [Real.sqrt_le_left (by positivity)]
        linarith only [h2τ, sq_nonneg D,
          show (3 / 4 * D) ^ 2 = 9 / 16 * D ^ 2 by ring]
      linarith only [h1, h2, h3, h4, hGl, hHD, hAD, hD0]
    -- the trace stays in radius `3 H` near `u`
    have hnu : ∀ s : ℝ≥0, (s : ℝ) ≤ u → ‖a.η s‖ < 3 * H := fun s hs => by
      have hM : ∀ r ∈ Icc (0 : ℝ) (u.toNNReal : ℝ), |g r| ≤ H := fun r hr => by
        rw [hcast u huT.1] at hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans huT.2⟩
        have h1 := flow.abs_W_le hA0.le hrT
        have h2 := flow.mono_P hrT huT hr.2
        have h3 := flow.mono_N hrT huT hr.2
        linarith
      have hsu : s ≤ u.toNNReal := by
        rw [← NNReal.coe_le_coe, hcast u huT.1]; exact hs
      have h := norm_eta_le hg hgc hg0 (halive u.toNNReal) hM hsu
      rw [hcast u huT.1] at h
      have hsq : √u ≤ 3 / 8 * H := by
        rw [Real.sqrt_le_left (by positivity)]
        have := huT.2
        rw [hTdef] at this
        linarith only [this, sq_nonneg H, show (3 / 8 * H) ^ 2 = 9 / 64 * H ^ 2 by ring]
      linarith
    set U : Set ℝ := {s | lam * (P s - N s) < P s - g s ∧ lam * (P s - N s) < g s - N s ∧
      H / 3 < P s - N s ∧ P s - N s < 2 * H ∧ ‖a.η s.toNNReal‖ < 3 * H} with hUdef
    have hUo : IsOpen U := by
      have hP := flow.cP
      have hN := flow.cN
      have hηc : Continuous fun s : ℝ => ‖a.η s.toNNReal‖ :=
        (hη.comp continuous_real_toNNReal).norm
      exact (isOpen_lt (continuous_const.mul (hP.sub hN)) (hP.sub hgc)).inter
        ((isOpen_lt (continuous_const.mul (hP.sub hN)) (hgc.sub hN)).inter
        ((isOpen_lt continuous_const (hP.sub hN)).inter
        ((isOpen_lt (hP.sub hN) continuous_const).inter (isOpen_lt hηc continuous_const))))
    have huU : u ∈ U := by
      have hG0 : 0 < P u - N u := lt_of_lt_of_le (by positivity) hGl
      have hlG := mul_pos hl hG0
      refine ⟨by linarith only [huR, hlG], by linarith only [huL, hlG], by linarith only [hGl, hH0],
        by linarith only [hGu, hH0], ?_⟩
      exact hnu _ (by rw [hcast u huT.1])
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo u huU
    have hmem : ∀ s : ℝ, u ≤ s → s < u + δ → s ∈ U := fun s h1 h2 => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u < u + δ / 2 by linarith)
    obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn (show (q : ℝ) < u + δ by linarith)
    have hq0 : (0 : ℝ) ≤ q := huT.1.trans hq1.le
    have hq0' : (0 : ℝ) ≤ q' := hq0.trans hq1'.le
    have htr : ∀ s : ℝ≥0, (s : ℝ) ≤ q' → ‖a.η s‖ < 3 * H := fun s hs => by
      rcases le_or_gt (s : ℝ) u with h | h
      · exact hnu s h
      · have h5 := (hmem s h.le (lt_of_le_of_lt hs hq2')).2.2.2.2
        rwa [Real.toNNReal_coe] at h5
    obtain ⟨c1, c2, c3, c4, -⟩ := hmem q hq1.le (by linarith)
    have eP : passR A a (q : ℝ).toNNReal = P q := rfl
    have eN : passL A a (q : ℝ).toNNReal = N q := rfl
    have eW : a.W (q : ℝ).toNNReal = g q := rfl
    refine ⟨q, q', ?_, ?_, fun s hs => ?_⟩
    · rw [← NNReal.coe_lt_coe, hcast _ hq0, hcast _ hq0']; exact hq1'
    · have hτq : τ ≤ (q : ℝ).toNNReal := by
        rw [← NNReal.coe_le_coe, hcast _ hq0]; exact (hτu.trans hq1).le
      refine ⟨halive _, ⟨τ, hτq, hτD, hτb, fun s hs _ => htail τ hτl hτD hτb s hs⟩, ?_⟩
      rw [eP, eN, eW]
      have hHb : b * L / 3 = H / 3 := by rw [hHdef]
      have hHb2 : 2 * b * L = 2 * H := by rw [hHdef]; ring
      rw [hHb, hHb2]
      exact ⟨c3, c4, c1, c2⟩
    · have h := htr s (by
        have := NNReal.coe_le_coe.2 hs
        rwa [hcast _ hq0'] at this)
      have e : 3 * b * L = 3 * H := by rw [hHdef]; ring
      rw [e]; exact h.le

end IGBlueprint.Lib.N8_3
