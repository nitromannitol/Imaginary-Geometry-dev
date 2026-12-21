import IGBlueprint.Lib.N6_1Setup
import IGBlueprint.Lib.N8_2FarDrift
import IGBlueprint.Lib.N8_2FarAgree
import IGBlueprint.Lib.N8_2FarTilt

/-!
# Node 8.2, C1: the far-mark Girsanov setup and row 10 (`FarStage`)

IG.tex 3285-3300. The measure-level item (M) of row 10, ported from Lib
`N6_1Setup.girsanovSetup`:

* the sample space is an evolution of `w` with continuous Brownian paths, its frozen drive `X` and
  its trace `η` (as in Lib);
* the drift is Lib `thDrift q w v X e` for `v = farLeft w x c`, with the cut
  `e = (R²/2 + 2) (c/d)² / q`. While the driver stays right of `x + d` up to time `R²/2 + 2`, the
  raw energy is at most `e q` (`N8_2FarDrift.farLeft_energy_le`), so the Girsanov process is
  `btil` (`N8_2FarDrift.drift_thDrift_eq_of_energy`);
* the stop is `min (localStop r) 1` for a radius `r` that seeds both words and has `r/4 ≤ 7R`;
  before it the images of `v` form a local solution with a good word
  (`N8_2FarAgree.sample_far`), continued by Lib's strong Markov continuation;
* the two samples agree within radius `R` (`N8_2FarAgree.agreeWithin_far`).

`farStage` then closes row 10 (`N8_2Up.FarStage q`) through
`N8_2FarTilt.farStage_of_farSetup_eventually`, with `d_n = -x_n/2` and `R' = max R 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarSetup

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N6_1

open scoped Classical in
/-- A drive and a measurable continuous trace give a measurable stage. -/
theorem measurable_stageMk {Ω : Type} [MeasurableSpace Ω] {X : Ω → Drive} {η : Ω → ℝ≥0 → ℂ}
    (hXm : Measurable X) (hηm : Measurable η) (hηc : ∀ ω, Continuous (η ω)) :
    Measurable fun ω => ({ toDrive := X ω, η := η ω } : Stage) := by
  refine StageLaw.measurable_of_comap ?_
  simp only [Function.comp_def]
  refine hXm.prodMk (hηm.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext ω
  exact decide_eq_true (hηc ω)

/-- A setup within a radius is a setup within any smaller radius. -/
theorem farSetup_mono {k : ℝ} {w v : Word} {R R' e : ℝ} (hRR : R ≤ R')
    (h : N8_2FarTilt.FarSetup k w v R' e) : N8_2FarTilt.FarSetup k w v R e := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, B, θ, X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨Ω, mΩ, P, hP, 𝓕, B, θ, X, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun Z hZm hZ0 hZ1 hZpos hZB => ?_⟩
  obtain ⟨Y, hYm, hYlaw, hY⟩ := h10 Z hZm hZ0 hZ1 hZpos hZB
  refine ⟨Y, hYm, hYlaw, hY.mono fun ω hω => ⟨hω.1, ?_⟩⟩
  intro t ht hb
  exact hω.2 t ht fun u hu => (hb u hu).trans hRR

variable {q : ℝ}

/-- **Item (M) of row 10: the far-mark Girsanov setup.** -/
theorem farSetup (hq : 0 < q) {w : Word} (hw : w.ready) {x c R d : ℝ}
    (hv : (N8_2Up.farLeft w x c).ready) (hx0 : x ≤ 0) (hd : 1 ≤ d) (hR : 0 < R)
    (hxR : x + d + 1 ≤ -(7 * R)) :
    N8_2FarTilt.FarSetup q w (N8_2Up.farLeft w x c) R ((R ^ 2 / 2 + 2) * (c / d) ^ 2 / q) := by
  set v := N8_2Up.farLeft w x c with hvdef
  set e := (R ^ 2 / 2 + 2) * (c / d) ^ 2 / q with hedef
  have hwo : w.ordered := hw.1
  have hwr := hw.2
  have hvo : v.ordered := hv.1
  have hvr := hv.2
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  have he : 0 ≤ e := div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hq.le
  have heq : e * q = (R ^ 2 / 2 + 2) * (c / d) ^ 2 := div_mul_cancel₀ _ hq.ne'
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hq w.xL w.xR w.ρL w.ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hq hE
  set X := driveOf w W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  have hXV : ∀ ω, ∀ s i, Continuous ((X ω).V s i) := fun ω => (continuous_driveOf ω).2
  obtain ⟨η, hηm, hηc, hgen⟩ := traceStep hq hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  obtain ⟨hθp, hθr, hθi, hθq⟩ := thDrift_props (P := P) (q := q) (w := w) (v := v) hXa hXc he
  refine ⟨Ω, mΩ, P, hP, 𝓗, B, thDrift q w v X e, fun ω => { toDrive := X ω, η := η ω },
    hEv.2.1, ae_of_all _ hBc, hθp, hθr, hθi, hθq, measurable_stageMk hXm hηm hηc,
    N8_2FarTilt.map_eq_stageLaw hq hwo hXm hEv hfrz hηm hηc hgen,
    ae_of_all _ fun ω => ⟨hηc ω, hXc ω, hXV ω⟩, ?_⟩
  intro Z _ _ _ _ hZB
  set θ := thDrift q w v X e with hθdef
  set Q := weight P Z with hQdef
  haveI hQ : IsProbabilityMeasure Q :=
    hZB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- the good event
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hEv.2 hq
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓖) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  -- the radius: a seed radius of both words, with `r/4 ≤ 7R`
  set r := min (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR)) (28 * R)
    with hrdef
  have hr0 : 0 < r :=
    lt_min (lt_min (LocalExt.seedRadius_pos _ _) (LocalExt.seedRadius_pos _ _)) (by linarith)
  have hrw : LocalExt.IsSeedRadius w.xL w.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0
      ((min_le_left _ _).trans (min_le_left _ _))
  have hrv : LocalExt.IsSeedRadius v.xL v.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr7 : r / 4 ≤ 7 * R := by
    have := min_le_right (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR))
      (28 * R)
    linarith
  -- the stop: the local stop of `w`, capped at `1`
  set Ts : Ω → ℝ≥0 := fun ω =>
    (LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop
      LocalExt.localStop_ne_top with hTsdef
  have hTs' : ∀ ω, (Ts ω : WithTop ℝ≥0) =
      LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω := fun ω =>
    WithTop.coe_untop _ _
  set Tn : Ω → ℝ≥0 := fun ω => min (Ts ω) 1 with hTndef
  have hTst : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0) := by
    have h1 : IsStoppingTime 𝓗 fun ω => (Ts ω : WithTop ℝ≥0) := by
      simp only [hTs']
      exact LocalExt.isStoppingTime_localStop hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hG𝓗 hGg r
    have e : (fun ω => (Tn ω : WithTop ℝ≥0)) =
        fun ω => min (Ts ω : WithTop ℝ≥0) ((1 : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => WithTop.coe_min _ _
    rw [e]
    exact h1.min_const 1
  have hT0 : ∀ ω, 0 < Tn ω := fun ω => by
    have := LocalExt.localStop_pos hGg hwr hrw.1 ω
    rw [← hTs'] at this
    exact lt_min (by exact_mod_cast this) one_pos
  have hT1 : ∀ ω, Tn ω ≤ 1 := fun ω => min_le_right _ _
  have hTl : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := fun ω hω => by
    have := LocalExt.localStop_lt hGg hwo hrw hwr hω
    rw [← hTs'] at this
    have h2 : (Ts ω : ℝ≥0∞) < (X ω).life := this
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) h2
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r (X ω).life (X ω).W :=
    fun ω hω => by
      refine (WithTop.coe_le_coe.2 (min_le_left (Ts ω) 1)).trans ?_
      rw [hTs', LocalExt.localStop_of_mem hω]; rfl
  -- before the stop the driver stays right of `-(r/4)`
  have hlow : ∀ ω ∈ G, (X ω).W 0 = 0 → ∀ s ∈ Icc (0 : ℝ) (Tn ω),
      -(r / 4) ≤ (X ω).realDriver s := by
    intro ω hω hW0 s hs
    have hsT : s.toNNReal ≤ Tn ω := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h := LocalExt.abs_le_of_le_localStopPath (hXc ω).continuousOn hW0 hr0.le
      ((WithTop.coe_le_coe.2 hsT).trans (hTs ω hω))
      (lt_of_le_of_lt (by exact_mod_cast hsT) (hTl ω hω))
    exact (abs_le.1 h).1
  -- the good samples of `w`
  have hgoodP : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧
      IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W ((X ω).left w) ((X ω).right w) (B · ω)
        (X ω).life ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => (X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (X ω).realDriver 0 t) t = 0) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0 := by
    filter_upwards [hgen, hEv.2.2.2.2.2, ae_seedR hq hwo hEv.2, ae_seedL hq hwo hEv.2]
      with ω hg hp hsR hsL
    have hgc : Continuous (X ω).realDriver :=
      continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    exact ⟨hg, hp.1, hp, hsR _ hgc (fun t _ => realDriver_coe _ t),
      hsL _ hgc (fun t _ => realDriver_coe _ t)⟩
  -- the Girsanov process is `btil` while the driver stays right of `x + d`
  have hbt : ∀ ω, (X ω).W 0 = 0 →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0) →
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < (X ω).life →
      (∀ u ∈ Icc (0 : ℝ) s, x + d ≤ (X ω).realDriver u) → (s : ℝ) ≤ R ^ 2 / 2 + 2 →
      girsanovProcess B θ s ω = btil q w v (X ω).realDriver (B · ω) s := by
    intro ω hW0 hsL s hs hfar hsm
    have hgc : Continuous (X ω).realDriver := continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    show B s ω + drift θ s ω = B s ω + _
    rw [N8_2FarDrift.drift_thDrift_eq_of_energy (a := ⟨X ω, η ω⟩) hq he hXc rfl hs ?_]
    rw [heq]
    refine (N8_2FarDrift.farLeft_energy_le w hd0 fun u hu => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsm (sq_nonneg _)))
    have h1 := hfar u ⟨hu.1.le, hu.2⟩
    have hus : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h3 := N8_2FarPath.limg_le_start hgc (realDriver_zero (a := ⟨X ω, η ω⟩) hW0) hx0
      (T := u.toNNReal) fun u' hu' => hsL u' (lt_of_le_of_lt (by exact_mod_cast hu'.trans hus) hs)
    rw [Real.coe_toNNReal u hu.1.le] at h3
    show d ≤ (X ω).realDriver u - limg (X ω).realDriver x u
    linarith
  -- one sample up to the stop
  have hsample : ∀ᵐ ω ∂P,
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => Win X Tn G t ω)
        (fun i t => VLin v X Tn G i t ω) (fun j t => VRin v X Tn G j t ω)
        (fun t => girsanovProcess B θ t ω) (Tn ω) ∧
      Assembly2.GoodWord v.ρL v.ρR (Assembly2.contWord (Win X Tn G) (VLin v X Tn G)
        (VRin v X Tn G) Tn ω) := by
    filter_upwards [hgoodP, hGae] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω
    obtain ⟨-, hpv, hgw⟩ := N8_2FarAgree.sample_far (a := ⟨X ω, η ω⟩) hq hvo hvr hx0
      (by linarith) hrv (hXc ω) hW0 hp hsR hsL (hT0 ω) (hTl ω hω) (hTs ω hω)
      fun t ht => hbt ω hW0 hsL t (lt_trans (by exact_mod_cast ht) (hTl ω hω))
        (fun u hu => by
          have := hlow ω hω hW0 u ⟨hu.1, hu.2.trans (by exact_mod_cast ht.le)⟩
          linarith)
        (by
          have : (t : ℝ) ≤ 1 := by exact_mod_cast ht.le.trans (hT1 ω)
          nlinarith [sq_nonneg R])
    have eW : (fun t => Win X Tn G t ω) = fun t => (X ω).W (min t (Tn ω)) :=
      funext fun t => by simp only [Win, hω, ↓reduceIte]
    have eL : (fun i t => VLin v X Tn G i t ω) =
        fun i t => imgL v (X ω).realDriver i (min t (Tn ω)) :=
      funext fun i => funext fun t => by simp only [VLin, hω, ↓reduceIte]
    have eR : (fun j t => VRin v X Tn G j t ω) =
        fun j t => imgR v (X ω).realDriver j (min t (Tn ω)) :=
      funext fun j => funext fun t => by simp only [VRin, hω, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [eW, eL, eR]; exact hpv
    · have ec : Assembly2.contWord (Win X Tn G) (VLin v X Tn G) (VRin v X Tn G) Tn ω =
          ((fun i => imgL v (X ω).realDriver i (Tn ω) - (X ω).W (Tn ω)),
            (fun j => imgR v (X ω).realDriver j (Tn ω) - (X ω).W (Tn ω))) := by
        simp only [Assembly2.contWord, Win, VLin, VRin, hω, ↓reduceIte, min_self]
      rw [ec]; exact hgw
  have hGT : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := hTl
  -- the evolution of `v` under `Q`
  have hBtc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθp hθi ω)
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := v.xL) (xR := v.xR) (ρL := v.ρL) (ρR := v.ρR) hq hZB hBtc
    (measurable_Win hXa hXc hTst hG𝓗 hGT) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hGT i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hGT j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun ω hω => hω.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun ω hω => hω.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hq hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, hηvm, hηvc, hgenv⟩ := traceStep hq hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  refine ⟨_, measurable_stageMk hXvm hηvm hηvc,
    N8_2FarTilt.map_eq_stageLaw hq hvo hXvm hEvV hfrzV hηvm hηvc hgenv, ?_⟩
  filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hgenv, hEvV.2.2.2.2.2, ae_driveOf_eq hq hEvv]
    with ω hgP hω hg' hp' hag
  obtain ⟨hg, hW0, hp, hsR, hsL⟩ := hgP
  set Xv := driveOf v _ _ _ _ with hXvdef
  have hXvC : Continuous (Xv ω).W ∧ ∀ s i, Continuous ((Xv ω).V s i) := by
    first
      | exact continuous_driveOf ω
      | (rw [hXvdef]; exact continuous_driveOf ω)
  refine ⟨⟨hηvc ω, hXvC.1, hXvC.2⟩, ?_⟩
  refine N8_2FarAgree.agreeWithin_far (a := ⟨X ω, η ω⟩) (b := ⟨Xv ω, ηv ω⟩) (B := (B · ω))
    (B' := (girsanovProcess B θ · ω)) (T := Tn ω) (Tmax := R ^ 2 / 2 + 2) hq hvdef hvo hvr hx0
    hd0 hR hxR hg (hXc ω) hW0 (hηc ω) (hXV ω) hp hsR hsL hg'
    (continuous_driveOf ω).1 hp'.1 (hηvc ω) (continuous_driveOf ω).2 hp' (hT0 ω) (hTl ω hω)
    (fun s hs => ?_) (fun t htT ht => ?_) ?_ (by linarith) (fun s hs hfar hsm => ?_)
  · -- the driver stays right of `x + d + 1` before the stop
    have := hlow ω hω hW0 s hs
    show x + d + 1 ≤ (X ω).realDriver s
    linarith
  · -- the splice before the stop
    obtain ⟨e1, e2, e3⟩ := hag t ht
    refine ⟨?_, fun i => ?_, fun j => ?_⟩
    · show (Xv ω).W t = (X ω).W t
      rw [e1]
      show concatAt (Tn ω) (fun t => Win X Tn G t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [Win, hω, ↓reduceIte, min_eq_left htT.le]
    · show (Xv ω).left v i t = _
      rw [e2 i]
      show concatAt (Tn ω) (fun t => VLin v X Tn G i t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [VLin, hω, ↓reduceIte, min_eq_left htT.le]
    · show (Xv ω).right v j t = _
      rw [e3 j]
      show concatAt (Tn ω) (fun t => VRin v X Tn G j t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [VRin, hω, ↓reduceIte, min_eq_left htT.le]
  · -- the stop is at most `1`
    have : (Tn ω : ℝ) ≤ 1 := by exact_mod_cast hT1 ω
    nlinarith [sq_nonneg R]
  · exact hbt ω hW0 hsL s hs hfar hsm

/-- **Row 10 of node 8.2: `FarStage`.** -/
theorem farStage (hq : 0 < q) : N8_2Up.FarStage q := by
  refine N8_2FarTilt.farStage_of_farSetup_eventually hq fun w c x hw hv hx R => ?_
  obtain ⟨R', hRR, hR'⟩ : ∃ R' : ℝ, R ≤ R' ∧ 0 < R' :=
    ⟨max R 1, le_max_left _ _, lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hd : Tendsto (fun n => -x n / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const two_pos (tendsto_neg_atBot_atTop.comp hx)
  have h1 : Tendsto (fun n => c / (-x n / 2)) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hd
  have h2 := ((h1.pow 2).const_mul (R' ^ 2 / 2 + 2)).div_const q
  have h0 : (R' ^ 2 / 2 + 2) * (0 : ℝ) ^ 2 / q = 0 := by simp
  rw [h0] at h2
  refine ⟨fun n => (R' ^ 2 / 2 + 2) * (c / (-x n / 2)) ^ 2 / q, h2, ?_⟩
  filter_upwards [hx.eventually_le_atBot (-(14 * R') - 2)] with n hn
  exact farSetup_mono hRR (farSetup hq hw (hv n) (by linarith) (by linarith) hR' (by linarith))

end IGBlueprint.Lib.N8_2FarSetup
