import IGBlueprint.Lib.N6_1Setup
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N4_1PartsDefs

/-!
# Node 40.1: evolutions of two near words on one sample space

`exists_twin`: for a comparison `(L, w, v, δ)` of node 6.1 there are a sample space, an evolution `X`
of `w` under `P` and an evolution `Y` of `v` under `Q = D · P` which agree before the boxes, where `D`
has `E D² ≤ e^e` and the two Brownian motions differ by `∫ θ` with `∫ θ² ≤ e`,
`e = distC * (mass)² δ² / q`. This is the construction of `N6_1.girsanovSetup` with the two samples
kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N6_1
  IGBlueprint.Lib.N4_1Parts

/-- A constant of the distortion bound. -/
def distC : ℝ := Classical.choose IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le

theorem distortion_distC : Distortion distC :=
  (Classical.choose_spec IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le).2

/-- The energy of a comparison. -/
def eng (q : ℝ) (w v : Word) (δ : ℝ) : ℝ := 4 * distC * massTot w v ^ 2 * δ ^ 2 / q

theorem eng_nonneg {q : ℝ} (hq : 0 < q) (w v : Word) (δ : ℝ) : 0 ≤ eng q w v δ :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (distortion_nonneg distortion_distC)) (sq_nonneg _)) (sq_nonneg _)) hq.le

/-- Evolutions of two words on one space, equal before the boxes `L`. -/
structure Twin (q : ℝ) (L : Boxes) (w v : Word) (e : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ) (F F' : Filtration ℝ≥0 mΩ) (X Y : Ω → Stage)
    (B θ : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  Dm : Measurable D
  D0 : ∀ ω, 0 ≤ D ω
  Di : Integrable D P
  D1 : ∫ ω, D ω ∂P = 1
  D2i : Integrable (fun ω => D ω ^ 2) P
  D2 : ∫ ω, D ω ^ 2 ∂P ≤ Real.exp e
  gX : Good q w P F X B
  gY : Good q v (weight P D) F' Y (girsanovProcess B θ)
  cX : ∀ ω, Continuous (X ω).W ∧ Continuous (X ω).η
  cY : ∀ ω, Continuous (Y ω).W ∧ Continuous (Y ω).η
  θi : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t
  θe : ∀ ω t, quadInt θ t ω ≤ e
  θp : IsStronglyProgressive F θ
  pair : ∀ᵐ ω ∂(weight P D), ∃ T : ℝ≥0, Pair q L w v (X ω) (Y ω) (B · ω)
    (girsanovProcess B θ · ω) T

theorem measurable_stage {Ω : Type} [MeasurableSpace Ω] {X : Ω → Drive} {η : Ω → ℝ≥0 → ℂ}
    (hX : Measurable X) (hη : Measurable η) (hc : ∀ ω, Continuous (η ω)) :
    Measurable fun ω => ({ toDrive := X ω, η := η ω } : Stage) := by
  refine StageLaw.measurable_of_comap ?_
  simp only [Function.comp_def]
  refine hX.prodMk (hη.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext ω
  simp only [hc ω, decide_true]

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ}

/-- **Two near words on one space.** -/
theorem exists_twin (hq : 0 < q) (h : L.comparison w v δ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (D : Ω → ℝ) (F F' : Filtration ℝ≥0 mΩ)
      (X Y : Ω → Stage) (B θ : ℝ≥0 → Ω → ℝ), Twin q L w v (eng q w v δ) P D F F' X Y B θ := by
  have hK := distortion_distC
  have hK0 := distortion_nonneg hK
  have hwo : w.ordered := h.2.2.2.1.1
  have hwr := h.2.2.2.1.2
  have hvo : v.ordered := h.2.2.2.2.1.1
  have he : 0 ≤ 4 * distC * massTot w v ^ 2 * δ ^ 2 / q := eng_nonneg hq w v δ
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hq w.xL w.xR w.ρL w.ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hq hE
  set X := driveOf w W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  obtain ⟨η, hηm, hηc, hgen⟩ := traceStep hq hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  obtain ⟨hθp, hθr, hθi, hθq⟩ := thDrift_props (P := P) (q := q) (w := w) (v := v) hXa hXc he
  obtain ⟨Z, hZm, hZ0, hZi, hZ1, hZ2, hZb, -, hZB⟩ :=
    girsanov_energy hEv.2.1 (ae_of_all _ hBc) hθp hθr hθi hθq
  set θ := thDrift q w v X (4 * distC * massTot w v ^ 2 * δ ^ 2 / q) with hθdef
  set Q := weight P Z with hQdef
  have hQ : IsProbabilityMeasure Q :=
    hZB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- the good event and the stop
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hEv.2 hq
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓖) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  obtain ⟨r, hrw, hrv, hfar⟩ := exists_radius h.1 w v
  set Tn : Ω → ℝ≥0 := fun ω =>
    (LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop
      LocalExt.localStop_ne_top with hTndef
  have hTn : ∀ ω, (Tn ω : WithTop ℝ≥0) =
      LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω := fun ω =>
    WithTop.coe_untop _ _
  have hTst : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0) := by
    simp only [hTn]
    exact LocalExt.isStoppingTime_localStop hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hG𝓗 hGg r
  have hT0 : ∀ ω, 0 < Tn ω := fun ω => by
    have := LocalExt.localStop_pos hGg hwr hrw.1 ω
    rw [← hTn] at this
    exact_mod_cast this
  have hTl : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := fun ω hω => by
    have := LocalExt.localStop_lt hGg hwo hrw hwr hω
    rw [← hTn] at this
    exact this
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r (X ω).life (X ω).W :=
    fun ω hω => by rw [hTn, LocalExt.localStop_of_mem hω]; rfl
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
  have hbt : ∀ ω, Stage.generated ⟨X ω, η ω⟩ → (X ω).W 0 = 0 → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < (X ω).life → (∀ s ≤ t, pt (η ω s) ∉ L.union) →
      girsanovProcess B θ t ω = btil q w v (X ω).realDriver (B · ω) t := fun ω hg hW0 t ht hU => by
    show B t ω + drift θ t ω = B t ω + _
    rw [drift_thDrift_eq (a := ⟨X ω, η ω⟩) hq hK hK0 h hXc rfl hg hW0 ht hU]
  have hsample : ∀ᵐ ω ∂P, (∀ s ≤ Tn ω, pt (η ω s) ∉ L.union) ∧
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => Win X Tn G t ω)
        (fun i t => VLin v X Tn G i t ω) (fun j t => VRin v X Tn G j t ω)
        (fun t => girsanovProcess B θ t ω) (Tn ω) ∧
      Assembly2.GoodWord v.ρL v.ρR (Assembly2.contWord (Win X Tn G) (VLin v X Tn G)
        (VRin v X Tn G) Tn ω) := by
    filter_upwards [hgoodP, hGae] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω
    obtain ⟨hTU, hpv, hgw⟩ := sample_v (a := ⟨X ω, η ω⟩) hq h hg (hXc ω) hW0 (hηc ω) hp hsR hsL
      hrv hfar (hT0 ω) (hTl ω hω) (hTs ω hω) (hbt ω hg hW0)
    have eW : (fun t => Win X Tn G t ω) = fun t => (X ω).W (min t (Tn ω)) :=
      funext fun t => by simp only [Win, hω, ↓reduceIte]
    have eL : (fun i t => VLin v X Tn G i t ω) =
        fun i t => imgL v (X ω).realDriver i (min t (Tn ω)) :=
      funext fun i => funext fun t => by simp only [VLin, hω, ↓reduceIte]
    have eR : (fun j t => VRin v X Tn G j t ω) =
        fun j t => imgR v (X ω).realDriver j (min t (Tn ω)) :=
      funext fun j => funext fun t => by simp only [VRin, hω, ↓reduceIte]
    refine ⟨hTU, ?_, ?_⟩
    · rw [eW, eL, eR]; exact hpv
    · have ec : Assembly2.contWord (Win X Tn G) (VLin v X Tn G) (VRin v X Tn G) Tn ω =
          ((fun i => imgL v (X ω).realDriver i (Tn ω) - (X ω).W (Tn ω)),
            (fun j => imgR v (X ω).realDriver j (Tn ω) - (X ω).W (Tn ω))) := by
        simp only [Assembly2.contWord, Win, VLin, VRin, hω, ↓reduceIte, min_self]
      rw [ec]; exact hgw
  -- the evolution of `v` under `Q`
  have hBtc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθp hθi ω)
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := v.xL) (xR := v.xR) (ρL := v.ρL) (ρR := v.ρR) hq hZB hBtc
    (measurable_Win hXa hXc hTst hG𝓗 hTl) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hTl i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hTl j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hq hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, hηvm, hηvc, hgenv⟩ := traceStep hq hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  set Xv := driveOf v _ _ _ _ with hXvdef
  refine ⟨Ω, mΩ, P, Z, 𝓗, usualAugmentation 𝓗 Q, fun ω => ⟨X ω, η ω⟩, fun ω => ⟨Xv ω, ηv ω⟩,
    B, θ, ?_⟩
  refine
    { prob := hP
      Dm := hZm
      D0 := hZ0
      Di := hZi
      D1 := hZ1
      D2i := hZ2
      D2 := hZb
      gX := ⟨measurable_stage hXm hηm hηc, hEv, ?_⟩
      gY := ⟨measurable_stage hXvm hηvm hηvc, hEvV, ?_⟩
      cX := fun ω => ⟨hXc ω, hηc ω⟩
      cY := fun ω => ⟨(continuous_driveOf ω).1, hηvc ω⟩
      θi := hθi
      θe := hθq
      θp := hθp
      pair := ?_ }
  · filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩
  · filter_upwards [hfrzV, hgenv] with ω h1 h2 using ⟨h1, h2⟩
  filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hQP.ae_le hsample, hgenv,
    hEvV.2.2.2.2.2, ae_driveOf_eq hq hEvv] with ω hgP hω hsm hg'
    hp' hag
  obtain ⟨hg, hW0, hp, hsR, hsL⟩ := hgP
  exact ⟨Tn ω,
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
      TU := hsm.1
      ag := fun t htT ht => by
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
      hb := hbt ω hg hW0
      sR := hsR
      sL := hsL }⟩

end IGBlueprint.Lib.N40_1Fin
