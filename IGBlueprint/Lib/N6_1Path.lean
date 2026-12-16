import IGBlueprint.Lib.N6_1Word
import InteractingSLE.Spec.Sec2.MartingaleSingularCover
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec2.AddMarksPath
import InteractingSLE.Spec.Supplement.GB6LifeBase

/-!
# Node 6.1: the path of `v` read off a run of `w`, before the entry

Let `a` be a generated stage with continuous driver `g = a.realDriver`, `g 0 = 0`, and let the
geometric images of the marks of `w` (`rightImg g x`, `limg g x`) solve the integrated equations
of `w` before a time `σ ≤ a.life` at which the trace has not entered the union of the boxes. If the
two seed images `0⁺`, `0⁻` move without singular part before `σ`, then the geometric images of the
marks of `v` solve the integrated equations of `v` before `σ`, with the Brownian path
`b + ∫ (D_w − D_v)/√q` (`vpath`). The marks of `v` have no singular part since they merge with the
seed image below them (`defect_zero_of_anchor`), the threshold condition of `v` is that of `w`
(`thr_iff`), and the drift identity is the bookkeeping of `wdrift`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow

/-! ### Zero defect from an anchor below -/

/-- A force path above an anchor path with no defect, merging with it on contact, has no defect. -/
theorem defect_zero_of_anchor {w V₀ V : ℝ≥0 → ℝ} (hp₀ : IsForcePath w V₀) (hp : IsForcePath w V)
    (hw₀ : ∀ t, w t ≤ V₀ t) (h₀ : ∀ t, V₀ t ≤ V t)
    (hmerge : ∀ s t, s ≤ t → V s = V₀ s → V t = V₀ t) {T : ℝ≥0}
    (h0 : ∀ u ≤ T, forceDefect w V₀ u = 0) : forceDefect w V T = 0 := by
  have hz : forceDefect w V 0 = 0 := by simp [forceDefect]
  have hcolm : ∀ r, V r = w r → V r = V₀ r := fun r hcol =>
    le_antisymm (by rw [hcol]; exact hw₀ r) (h₀ r)
  by_cases hm : ∃ r ≤ T, V r = V₀ r
  · obtain ⟨r, hrT, hr⟩ := hm
    set M : Set ℝ≥0 := {r : ℝ≥0 | V r = V₀ r} with hM
    have hMc : IsClosed M := isClosed_eq hp.1 hp₀.1
    have hmM : sInf M ∈ M := hMc.csInf_mem ⟨r, hr⟩ (OrderBot.bddBelow _)
    have hmT : sInf M ≤ T := (csInf_le (OrderBot.bddBelow M) (show r ∈ M from hr)).trans hrT
    have h1 : forceDefect w V (sInf M) = forceDefect w V 0 :=
      hp.forceDefect_eq_of_forall_ne_Ico (zero_le : (0 : ℝ≥0) ≤ sInf M)
        fun r _ hrm hcol => notMem_of_lt_csInf hrm (OrderBot.bddBelow M) (hcolm r hcol)
    have h2 : forceDefect w V T - forceDefect w V (sInf M)
        = forceDefect w V₀ T - forceDefect w V₀ (sInf M) :=
      hp₀.forceDefect_sub_eq_of_eqOn hp hmT fun r hmr _ => hmerge _ r hmr hmM
    have h3 := h0 T le_rfl
    have h4 := h0 _ hmT
    linarith
  · push Not at hm
    rw [hp.forceDefect_eq_of_forall_ne (zero_le : (0 : ℝ≥0) ≤ T)
      fun r hr hcol => hm r hr.2 (hcolm r hcol), hz]

/-! ### Geometric images of a continuous driver -/

section Img

variable {g : ℝ → ℝ}

theorem coe_toNNReal_of {s : ℝ} (hs : 0 ≤ s) : ((s.toNNReal : ℝ≥0) : ℝ) = s :=
  Real.coe_toNNReal s hs

/-- **A right image has no defect** if the seed image `0⁺` has none. -/
theorem img_defect_zero (hg : Continuous g) {y : ℝ} (hy : 0 ≤ y) {T : ℝ≥0}
    (h0 : ∀ u ≤ T, forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) u = 0) :
    forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g y t) T = 0 := by
  rcases hy.eq_or_lt with rfl | hy'
  · exact h0 T le_rfl
  refine defect_zero_of_anchor (isForcePath_rightImg hg 0) (isForcePath_rightImg hg y)
    (fun t => le_rightImg hg 0 t.2) (fun t => rightImg_mono_index hg t.2 hy)
    (fun s t hst he => ?_) h0
  exact (rightImg_eq_of_eq hg s.2 (NNReal.coe_le_coe.2 hst) hy' he.symm).symm

/-- The integrated equation of a right image. -/
theorem img_eq (hg : Continuous g) (hg0 : g 0 = 0) {y : ℝ} (hy : 0 ≤ y) {T : ℝ≥0}
    (h0 : ∀ u ≤ T, forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) u = 0) :
    rightImg g y T = y + ∫ s in (0 : ℝ)..T,
      2 / (rightImg g y (s.toNNReal : ℝ) - g (s.toNNReal : ℝ)) := by
  have h := img_defect_zero hg hy h0
  have hz : rightImg g y ((0 : ℝ≥0) : ℝ) = y := by
    rw [NNReal.coe_zero]; exact rightImg_zero hg hg0 hy
  unfold forceDefect at h
  simp only at h
  rw [hz] at h
  linarith

/-- The integrated equation of a left image. -/
theorem limg_eq (hg : Continuous g) (hg0 : g 0 = 0) {x : ℝ} (hx : x ≤ 0) {T : ℝ≥0}
    (h0 : ∀ u ≤ T, forceDefect (fun t : ℝ≥0 => -g t)
      (fun t : ℝ≥0 => rightImg (fun s => -g s) 0 t) u = 0) :
    limg g x T = x + ∫ s in (0 : ℝ)..T,
      2 / (limg g x (s.toNNReal : ℝ) - g (s.toNNReal : ℝ)) := by
  have h := img_eq (g := fun s => -g s) hg.neg (by simp [hg0]) (neg_nonneg.2 hx) h0
  unfold limg
  rw [h]
  have e : ∀ s : ℝ, 2 / (-rightImg (fun s => -g s) (-x) (s.toNNReal : ℝ) - g (s.toNNReal : ℝ)) =
      -(2 / (rightImg (fun s => -g s) (-x) (s.toNNReal : ℝ) - -g (s.toNNReal : ℝ))) := fun s => by
    rw [show -rightImg (fun s => -g s) (-x) (s.toNNReal : ℝ) - g (s.toNNReal : ℝ) =
      -(rightImg (fun s => -g s) (-x) (s.toNNReal : ℝ) - -g (s.toNNReal : ℝ)) by ring, div_neg]
  simp only [e, intervalIntegral.integral_neg]
  ring

theorem isForcePath_limg (hg : Continuous g) (x : ℝ) :
    IsForcePath (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => limg g x t) := by
  have h := isForcePath_rightImg hg.neg (-x)
  refine ⟨h.1.neg, ?_, fun u hu hne => ?_, ?_⟩
  · rcases h.2.1 with hm | hm
    · exact Or.inr fun a b hab => neg_le_neg (hm hab)
    · exact Or.inl fun a b hab => neg_le_neg (hm hab)
  · have hne' : rightImg (fun s => -g s) (-x) (u.toNNReal : ℝ) ≠ -g (u.toNNReal : ℝ) := by
      intro he; apply hne; show limg g x _ = g _; simp only [limg]; rw [he, neg_neg]
    have hd := (h.2.2.1 u hu hne').neg
    have hval : 2 / (limg g x (u.toNNReal : ℝ) - g (u.toNNReal : ℝ)) =
        -(2 / (rightImg (fun s => -g s) (-x) (u.toNNReal : ℝ) - -g (u.toNNReal : ℝ))) := by
      simp only [limg]
      rw [show -rightImg (fun s => -g s) (-x) (u.toNNReal : ℝ) - g (u.toNNReal : ℝ) =
        -(rightImg (fun s => -g s) (-x) (u.toNNReal : ℝ) - -g (u.toNNReal : ℝ)) by ring, div_neg]
    show HasDerivAt _ (2 / (limg g x (u.toNNReal : ℝ) - g (u.toNNReal : ℝ))) u
    rw [hval]
    exact hd
  · refine measure_mono_null ?_ h.2.2.2
    intro u hu
    refine ⟨hu.1, ?_⟩
    have e : limg g x (u.toNNReal : ℝ) = g (u.toNNReal : ℝ) := hu.2
    simp only [limg] at e
    show rightImg (fun s => -g s) (-x) (u.toNNReal : ℝ) = -g (u.toNNReal : ℝ)
    linarith

theorem intervalIntegrable_gapInv (hg : Continuous g) (y : ℝ) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => gapInv g y s) volume 0 t := by
  have h := (isForcePath_rightImg hg y).intervalIntegrable_inv_sub t
  refine h.congr ?_
  intro s hs
  have hs0 : 0 < s := by
    rcases Set.mem_uIoc.1 hs with h' | h'
    · exact h'.1
    · exact absurd (h'.1.trans_le h'.2) (not_lt.2 t.2)
  simp only [gapInv, coe_toNNReal_of hs0.le]

theorem intervalIntegrable_limgInv (hg : Continuous g) (x : ℝ) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => (g s - limg g x s)⁻¹) volume 0 t := by
  have h := (isForcePath_limg hg x).intervalIntegrable_inv_sub t
  refine h.congr ?_
  intro s hs
  have hs0 : 0 < s := by
    rcases Set.mem_uIoc.1 hs with h' | h'
    · exact h'.1
    · exact absurd (h'.1.trans_le h'.2) (not_lt.2 t.2)
  simp only [coe_toNNReal_of hs0.le]

end Img

/-! ### The drift bookkeeping -/

/-- The left geometric images of a word. -/
def imgL (u : Word) (g : ℝ → ℝ) : Fin u.left.length → ℝ≥0 → ℝ := fun i t => limg g (u.xL i) t

/-- The right geometric images of a word. -/
def imgR (u : Word) (g : ℝ → ℝ) : Fin u.right.length → ℝ≥0 → ℝ :=
  fun j t => rightImg g (u.xR j) t

/-- The raw drift `(D_w − D_v)/√q`. -/
def thetaRaw (q : ℝ) (w v : Word) (g : ℝ → ℝ) (s : ℝ) : ℝ := (wdrift w g s - wdrift v g s) / √q

/-- The Brownian path of `v`: `b + ∫ (D_w − D_v)/√q`. -/
def btil (q : ℝ) (w v : Word) (g : ℝ → ℝ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  b t + ∫ s in (0 : ℝ)..t, thetaRaw q w v g s

section Drift

variable {g : ℝ → ℝ}

theorem intervalIntegrable_msum {l : Marks} {F : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∀ x, IntervalIntegrable (F x) volume 0 t) :
    IntervalIntegrable (fun s => msum l (fun x => F x s)) volume 0 t := by
  have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := t) (Finset.univ : Finset (Fin l.length))
    (f := fun i s => (l.get i).2 * F (l.get i).1 s) fun i _ => (h _).const_mul _
  have e : (fun s => msum l (fun x => F x s)) =
      ∑ i : Fin l.length, fun s => (l.get i).2 * F (l.get i).1 s := by
    funext s; simp [msum, Finset.sum_apply]
  rw [e]; exact this

theorem intervalIntegrable_wdrift (hg : Continuous g) (u : Word) (t : ℝ≥0) :
    IntervalIntegrable (wdrift u g) volume 0 t :=
  (intervalIntegrable_msum fun x => intervalIntegrable_limgInv hg x t).add
    (intervalIntegrable_msum fun x => intervalIntegrable_gapInv hg x t)

theorem integral_msum {l : Marks} {F : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∀ x, IntervalIntegrable (F x) volume 0 t) :
    ∫ s in (0 : ℝ)..t, msum l (fun x => F x s) =
      ∑ i : Fin l.length, (l.get i).2 * ∫ s in (0 : ℝ)..t, F (l.get i).1 s := by
  unfold msum
  rw [intervalIntegral.integral_finsetSum fun i _ => (h _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact intervalIntegral.integral_const_mul _ _

/-- **The drift integrals of a word with geometric images.** -/
theorem sum_integral_eq_wdrift (hg : Continuous g) (u : Word) {W : ℝ≥0 → ℝ}
    (hWg : ∀ s : ℝ≥0, W s = g s) (t : ℝ≥0) :
    (∑ i, ∫ s in (0 : ℝ)..t, u.ρL i / (W s.toNNReal - imgL u g i s.toNNReal)) +
      (∑ j, ∫ s in (0 : ℝ)..t, u.ρR j / (W s.toNNReal - imgR u g j s.toNNReal)) =
      ∫ s in (0 : ℝ)..t, wdrift u g s := by
  have hcL : ∀ i, ∫ s in (0 : ℝ)..t, u.ρL i / (W s.toNNReal - imgL u g i s.toNNReal) =
      u.ρL i * ∫ s in (0 : ℝ)..t, (g s - limg g (u.xL i) s)⁻¹ := fun i => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : 0 ≤ s := (Set.mem_uIcc.1 hs).elim (fun h' => h'.1) (fun h' => le_trans t.2 h'.1)
    simp only [imgL, hWg, coe_toNNReal_of hs0, div_eq_mul_inv]
  have hcR : ∀ j, ∫ s in (0 : ℝ)..t, u.ρR j / (W s.toNNReal - imgR u g j s.toNNReal) =
      u.ρR j * ∫ s in (0 : ℝ)..t, gapInv g (u.xR j) s := fun j => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : 0 ≤ s := (Set.mem_uIcc.1 hs).elim (fun h' => h'.1) (fun h' => le_trans t.2 h'.1)
    simp only [imgR, gapInv, hWg, coe_toNNReal_of hs0, div_eq_mul_inv]
  simp only [hcL, hcR]
  unfold wdrift
  rw [intervalIntegral.integral_add (intervalIntegrable_msum fun x => intervalIntegrable_limgInv hg x t)
    (intervalIntegrable_msum fun x => intervalIntegrable_gapInv hg x t),
    integral_msum fun x => intervalIntegrable_limgInv hg x t,
    integral_msum fun x => intervalIntegrable_gapInv hg x t]
  rfl

end Drift

/-! ### The path of `v` -/

section VPath

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ} {a : Stage}

theorem realDriver_coe (a : Drive) (t : ℝ≥0) : a.realDriver t = a.W t := by
  show a.W ((t : ℝ).toNNReal) = a.W t
  rw [Real.toNNReal_coe]

theorem realDriver_fun (a : Drive) : (fun t : ℝ≥0 => a.realDriver t) = a.W :=
  funext (realDriver_coe a)

/-- **The path of `v` before the entry**, from the path of `w` with geometric images and the two
seed images without singular part. -/
theorem vpath (hq : 0 < q) (h : L.comparison w v δ) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {σ : ℝ≥0∞} (hσ : σ ≤ a.life)
    (hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ L.union) {b : ℝ≥0 → ℝ}
    (hp : IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR a.W (imgL w a.realDriver) (imgR w a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0) :
    IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      (btil q w v a.realDriver b) σ := by
  set g := a.realDriver with hgdef
  have hgc : Continuous g := continuous_realDriver hW
  have hg0 : g 0 = 0 := realDriver_zero hW0
  have hWg : ∀ t : ℝ≥0, a.W t = g t := fun t => (realDriver_coe a.toDrive t).symm
  have hWf : (fun t : ℝ≥0 => g t) = a.W := realDriver_fun a.toDrive
  have hord := h.2.2.2.2.1.1
  have hxL : ∀ i, v.xL i ≤ 0 := hord.2.1
  have hxR : ∀ j, 0 ≤ v.xR j := hord.2.2.2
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
  · -- vL_zero
    show limg g (v.xL i) ((0 : ℝ≥0) : ℝ) = v.xL i
    rw [NNReal.coe_zero, limg, rightImg_zero (w := fun s => -g s) hgc.neg (by simp [hg0])
      (neg_nonneg.2 (hxL i)), neg_neg]
  · show rightImg g (v.xR j) ((0 : ℝ≥0) : ℝ) = v.xR j
    rw [NNReal.coe_zero, rightImg_zero hgc hg0 (hxR j)]
  · -- antitone_vL
    show limg g (v.xL j) t ≤ limg g (v.xL i) t
    simp only [limg]
    exact neg_le_neg (rightImg_mono_index hgc.neg t.2 (neg_le_neg (hord.1 hij)))
  · show limg g (v.xL i) t ≤ a.W t
    rw [hWg]; simp only [limg]
    have : -g t ≤ rightImg (fun s => -g s) (-v.xL i) t := le_rightImg hgc.neg (-v.xL i) t.2
    linarith
  · show a.W t ≤ rightImg g (v.xR j) t
    rw [hWg]; exact le_rightImg hgc _ t.2
  · show rightImg g (v.xR i) t ≤ rightImg g (v.xR j) t
    exact rightImg_mono_index hgc t.2 (hord.2.2.1 hij)
  · exact (hpL _).intervalIntegrable_inv_sub t
  · exact (hpR _).intervalIntegrable_inv_sub t
  · -- w_eq
    have hw := hp.w_eq ht
    rw [add_assoc, sum_integral_eq_wdrift hgc w hWg t] at hw
    have e2 := sum_integral_eq_wdrift hgc v hWg t
    rw [add_assoc, e2]
    have hsq : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hθ : √q * ∫ s in (0 : ℝ)..t, thetaRaw q w v g s =
        (∫ s in (0 : ℝ)..t, wdrift w g s) - ∫ s in (0 : ℝ)..t, wdrift v g s := by
      unfold thetaRaw
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (intervalIntegrable_wdrift hgc w t) (intervalIntegrable_wdrift hgc v t)]
      field_simp
    unfold btil
    rw [mul_add, hθ]
    linarith
  · -- vL_eq
    have e := limg_eq hgc hg0 (hxL i) fun u hu => hsL u (hlt ht u hu)
    show limg g (v.xL i) t = v.xL i + ∫ s in (0 : ℝ)..t,
      2 / (limg g (v.xL i) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]
    exact e
  · have e := img_eq hgc hg0 (hxR j) fun u hu => hsR u (hlt ht u hu)
    show rightImg g (v.xR j) t = v.xR j + ∫ s in (0 : ℝ)..t,
      2 / (rightImg g (v.xR j) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]
    exact e
  · refine measure_mono_null ?_ (hpL (v.xL i)).2.2.2
    intro s hs
    exact ⟨hs.1, hs.2.2.symm⟩
  · refine measure_mono_null ?_ (hpR (v.xR j)).2.2.2
    intro s hs
    exact ⟨hs.1, hs.2.2.symm⟩
  · -- not_threshold
    have hlife : (t : ℝ≥0∞) < a.life := lt_of_lt_of_le ht hσ
    have hT := thr_iff h hg hW hW0 hlife fun s hs => hU s (hlt ht s hs)
    rw [realDriver_coe] at hT
    intro hv
    exact hp.not_threshold ht (hT.1 hv)

end VPath

end IGBlueprint.Lib.N6_1
