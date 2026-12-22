import IGBlueprint.Lib.N6_1Input
import IGBlueprint.Lib.N6_1Law
import IGBlueprint.Lib.N6_1Thru
import IGBlueprint.Lib.N6_1Tilt
import IGBlueprint.Lib.N6_1Seed
import InteractingSLE.Spec.Sec2.Assembly3Entr

/-!
# Node 8.2: the comparison of node 6.1 with a general stopping set

`Cmp q A w v e`: two ready words and a closed set `A` away from `0`, such that along every generated
stage which has not met `A` the threshold conditions of `w` and `v` agree and the drift difference
has energy at most `e q`. Node 6.1 is the case of small boxes; the case used here is a set of
remote marks added to `w`, with `A` the outside of a ball. The proofs are those of node 6.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Cmp

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N6_1

/-- **The comparison data** of two words with a closed stopping set `A`. -/
structure Cmp (q : ℝ) (A : Set Sph) (w v : Word) (e : ℝ) : Prop where
  wr : w.ready
  vr : v.ready
  closed : IsClosed A
  far : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, pt z ∈ A → ρ < ‖z‖
  e0 : 0 ≤ e
  thr : ∀ a : Stage, a.generated → Continuous a.W → a.W 0 = 0 → ∀ T₀ : ℝ≥0, 0 < T₀ →
    (T₀ : ℝ≥0∞) ≤ a.life → (∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ A) →
    (ForceWord.ThresholdCondition v.ρL v.ρR (a.realDriver T₀)
        (fun i => limg a.realDriver (v.xL i) T₀) (fun i => rightImg a.realDriver (v.xR i) T₀) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (a.realDriver T₀)
        (fun i => limg a.realDriver (w.xL i) T₀) (fun i => rightImg a.realDriver (w.xR i) T₀))
  energy : ∀ a : Stage, a.generated → Continuous a.W → a.W 0 = 0 → ∀ t : ℝ≥0,
    (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ A) →
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((wdrift w a.realDriver s - wdrift v a.realDriver s) ^ 2) ≤
      ENNReal.ofReal (e * q)

/-- The law of the chord stopped on first reaching `A`. -/
def stopA (A : Set Sph) (q : ℝ) (w : Word) : Measure Curve :=
  (chordal q w).map fun c => c.through A

section VPath

variable {q : ℝ} {A : Set Sph} {w v : Word} {e : ℝ} {a : Stage}

theorem vpath (hq : 0 < q) (h : Cmp q A w v e) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {σ : ℝ≥0∞} (hσ : σ ≤ a.life)
    (hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ A) {b : ℝ≥0 → ℝ}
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
  have hord := h.vr.1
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
    intro hv
    rcases eq_or_ne t 0 with rfl | ht0
    · refine h.vr.2 ?_
      have e1 : (fun i => limg g (v.xL i) ((0 : ℝ≥0) : ℝ)) = v.xL := funext fun i => by
        rw [NNReal.coe_zero, limg, rightImg_zero (w := fun s => -g s) hgc.neg (by simp [hg0])
          (neg_nonneg.2 (hxL i)), neg_neg]
      have e2 : (fun j => rightImg g (v.xR j) ((0 : ℝ≥0) : ℝ)) = v.xR := funext fun j => by
        rw [NNReal.coe_zero, rightImg_zero hgc hg0 (hxR j)]
      have hv' : ForceWord.ThresholdCondition v.ρL v.ρR (a.W 0)
          (fun i => limg g (v.xL i) ((0 : ℝ≥0) : ℝ))
          (fun j => rightImg g (v.xR j) ((0 : ℝ≥0) : ℝ)) := hv
      rw [e1, e2, hW0] at hv'
      exact hv'
    · have hT := h.thr a hg hW hW0 t (pos_iff_ne_zero.2 ht0) hlife.le fun s hs =>
        hU s (hlt ht s hs.le)
      rw [realDriver_coe] at hT
      exact hp.not_threshold ht (hT.1 hv)

end VPath

/-! ### The first entry -/

theorem exists_entry {a : Stage} {A : Set Sph} (hA : IsClosed A) (hη : Continuous a.η) {t : ℝ≥0}
    (htU : ∀ s ≤ t, pt (a.η s) ∉ A) :
    ∃ σ : ℝ≥0∞, (t : ℝ≥0∞) < σ ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ A := by
  set E := {s : ℝ≥0 | pt (a.η s) ∈ A} with hEdef
  have hE : IsClosed E := hA.preimage (OnePoint.continuous_coe.comp hη)
  rcases E.eq_empty_or_nonempty with he | hne
  · refine ⟨⊤, ENNReal.coe_lt_top, fun s _ hs => ?_⟩
    have : s ∈ E := hs
    rw [he] at this
    exact this
  · have hmem : sInf E ∈ E := hE.csInf_mem hne (OrderBot.bddBelow E)
    refine ⟨(sInf E : ℝ≥0), ?_, fun s hs hsE => ?_⟩
    · by_contra hle
      push Not at hle
      exact htU _ (by exact_mod_cast hle) hmem
    · exact not_le.2 (by exact_mod_cast hs) (csInf_le (OrderBot.bddBelow E) hsE)

/-! ### The data of one sample -/

/-- **The comparison data along one sample.** -/
structure Pair (q : ℝ) (A : Set Sph) (w v : Word) (a a' : Stage) (b b' : ℝ≥0 → ℝ) (T : ℝ≥0) :
    Prop where
  hg : a.generated
  hg' : a'.generated
  hW : Continuous a.W
  hW0 : a.W 0 = 0
  hW' : Continuous a'.W
  hη : Continuous a.η
  hη' : Continuous a'.η
  pw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
    a.life
  pv : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR a'.W (a'.toDrive.left v) (a'.toDrive.right v) b'
    a'.life
  T0 : 0 < T
  Tl : (T : ℝ≥0∞) < a.life
  TU : ∀ s ≤ T, pt (a.η s) ∉ A
  ag : ∀ t < T, (t : ℝ≥0∞) < a'.life → a'.W t = a.W t ∧
    (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
    ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t
  hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ A) →
    b' t = btil q w v a.realDriver b t
  sR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
    (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0
  sL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0

namespace Pair

variable {q : ℝ} {A : Set Sph} {w v : Word} {e : ℝ} {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}

theorem pw_upTo (hP : Pair q A w v a a' b b' T) :
    IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life :=
  hP.pw.isSLEPathUpTo le_rfl

theorem pv_upTo (hP : Pair q A w v a a' b b' T) :
    IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a'.W (a'.toDrive.left v) (a'.toDrive.right v) b'
      a'.life :=
  hP.pv.isSLEPathUpTo le_rfl

/-- The state of `a'` at a time `T₀` before its lifetime, after agreement before `T₀`. -/
theorem agree_at (hP : Pair q A w v a a' b b' T) {T₀ : ℝ≥0} (hT0 : 0 < T₀)
    (hT₀' : (T₀ : ℝ≥0∞) < a'.life)
    (hag : ∀ t < T₀, a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t) :
    a'.W T₀ = a.W T₀ ∧ (∀ i, a'.toDrive.left v i T₀ = imgL v a.realDriver i T₀) ∧
      ∀ j, a'.toDrive.right v j T₀ = imgR v a.realDriver j T₀ := by
  have hsub : Iic T₀ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < a'.life} := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast (show t ≤ T₀ from ht)) hT₀'
  have hgc := continuous_realDriver hP.hW
  refine ⟨Assembly.eq_of_eqOn_Iio hT0 hP.hW'.continuousOn hP.hW.continuousOn
    fun t ht => (hag t ht).1, fun i => ?_, fun j => ?_⟩
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hP.pv_upTo.continuousOn_vL i).mono hsub)
      (continuous_imgL hgc v i).continuousOn fun t ht => (hag t ht).2.1 i
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hP.pv_upTo.continuousOn_vR j).mono hsub)
      (continuous_imgR hgc v j).continuousOn fun t ht => (hag t ht).2.2 j

/-- **Agreement before the entry and both lifetimes.** -/
theorem agree (hq : 0 < q) (h : Cmp q A w v e) (hP : Pair q A w v a a' b b' T) {t : ℝ≥0}
    (hta : (t : ℝ≥0∞) < a.life) (hta' : (t : ℝ≥0∞) < a'.life)
    (htU : ∀ s ≤ t, pt (a.η s) ∉ A) :
    a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t := by
  rcases le_or_gt t T with htT | hTt
  · rcases lt_or_eq_of_le htT with htT' | rfl
    · exact hP.ag t htT' hta'
    · exact hP.agree_at hP.T0 hta' fun s hs => hP.ag s hs (lt_trans (by exact_mod_cast hs) hta')
  obtain ⟨σe, htσe, hσU⟩ := exists_entry h.closed hP.hη htU
  set σ := min a.life σe with hσdef
  have hσl : σ ≤ a.life := min_le_left _ _
  have htσ : (t : ℝ≥0∞) < σ := lt_min hta htσe
  have hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ A := fun s hs =>
    hσU s (hs.trans_le (min_le_right _ _))
  have hσ0 : 0 < σ := lt_of_le_of_lt bot_le htσ
  have hgeo := geom_path (hP.pw.isSLEPathUpTo hσl) hP.hW hσ0
  have hv := vpath hq h hP.hg hP.hW hP.hW0 hσl hU hgeo
    (fun s hs => hP.sR s (hs.trans_le hσl)) (fun s hs => hP.sL s (hs.trans_le hσl))
  have hv' : IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      b' σ := hv.congr_b fun s hs => hP.hb s (hs.trans_le hσl) fun r hr =>
        hU r (lt_of_le_of_lt (by exact_mod_cast hr) hs)
  have hTt' : ((T : ℝ≥0) : ℝ≥0∞) ≤ t := by exact_mod_cast hTt.le
  have hTσ : (T : ℝ≥0∞) < σ := lt_of_le_of_lt hTt' htσ
  have hTa' : (T : ℝ≥0∞) < a'.life := lt_of_le_of_lt hTt' hta'
  obtain ⟨e0, eL, eR⟩ := hP.agree_at hP.T0 hTa' fun s hs =>
    hP.ag s hs (lt_trans (by exact_mod_cast hs) hTa')
  have s1 := hv'.shift hTσ
  have s2 := hP.pv_upTo.shift hTa'
  have e1 : (fun i => a'.toDrive.left v i T - a'.W T) =
      fun i => imgL v a.realDriver i T - a.W T := funext fun i => by rw [eL i, e0]
  have e2 : (fun j => a'.toDrive.right v j T - a'.W T) =
      fun j => imgR v a.realDriver j T - a.W T := funext fun j => by rw [eR j, e0]
  rw [e1, e2] at s2
  have hsep : ∀ i j, imgL v a.realDriver i T - a.W T < imgR v a.realDriver j T - a.W T := by
    intro i j
    have := imgL_lt_imgR (continuous_realDriver hP.hW) h.vr.1 hP.T0 i j
    linarith
  have hlt : ((t - T : ℝ≥0) : ℝ≥0∞) < min (σ - T) (a'.life - T) := by
    rw [lt_min_iff, Assembly2.coe_lt_sub_iff, Assembly2.coe_lt_sub_iff,
      add_tsub_cancel_of_le hTt.le]
    exact ⟨htσ, hta'⟩
  have hA := UpTo.agree_of_lt_min hsep s1 s1.driverEq s2 s2.driverEq hlt
  obtain ⟨hA0, hAL, hAR⟩ := hA
  simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hTt.le] at hA0 hAL hAR
  refine ⟨by linarith, fun i => ?_, fun j => ?_⟩
  · have := hAL i
    linarith
  · have := hAR j
    linarith

/-- The marks of `a` tend to the geometric images at a time `T₀ ≤ ζ`. -/
theorem tendsto_w (hP : Pair q A w v a a' b b' T) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ≥0∞) ≤ a.life) :
    Tendsto (fun t => (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t))
      (𝓝[<] T₀) (𝓝 (a.W T₀, fun i => imgL w a.realDriver i T₀,
        fun j => imgR w a.realDriver j T₀)) := by
  have hgc := continuous_realDriver hP.hW
  have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL w a.realDriver i t,
      fun j => imgR w a.realDriver j t) :=
    hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc w i).prodMk
      (continuous_pi fun j => continuous_imgR hgc w j))
  refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hta : (t : ℝ≥0∞) < a.life := lt_of_lt_of_le (by exact_mod_cast (show t < T₀ from ht)) hT₀
  have hgeo := hP.pw_upTo
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact (path_imgL hgeo hP.hW hta i).symm
  · exact (path_imgR hgeo hP.hW hta j).symm

/-- The marks of `a'` tend to the geometric images of `v` at a time `T₀ ≤ ζ'`, after agreement. -/
theorem tendsto_v (hP : Pair q A w v a a' b b' T) {T₀ : ℝ≥0}
    (hag : ∀ t < T₀, a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t) :
    Tendsto (fun t => (a'.W t, fun i => a'.toDrive.left v i t, fun j => a'.toDrive.right v j t))
      (𝓝[<] T₀) (𝓝 (a.W T₀, fun i => imgL v a.realDriver i T₀,
        fun j => imgR v a.realDriver j T₀)) := by
  have hgc := continuous_realDriver hP.hW
  have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL v a.realDriver i t,
      fun j => imgR v a.realDriver j t) :=
    hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc v i).prodMk
      (continuous_pi fun j => continuous_imgR hgc v j))
  refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨h1, h2, h3⟩ := hag t ht
  exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm))

end Pair

end IGBlueprint.Lib.N8_2Cmp
