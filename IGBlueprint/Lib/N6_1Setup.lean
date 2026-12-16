import IGBlueprint.Lib.N6_1Input
import IGBlueprint.Lib.N6_1Law
import IGBlueprint.Lib.N6_1Thru
import IGBlueprint.Lib.N6_1Tilt
import IGBlueprint.Lib.N6_1Seed
import InteractingSLE.Spec.Sec2.Assembly3Entr

/-!
# Node 6.1, item 1: the stopped Girsanov density

For a comparison `(L, w, v, δ)` and a distortion constant `K` (item 2, a hypothesis here), the
stopped law of `v` is the stopped law of `w` tilted by a Girsanov density of energy at most
`e = 4 K m² δ² / q` (`girsanovSetup`):

* the sample space is an evolution of `w` with continuous Brownian paths, its frozen drive `X` and
  its trace `η`;
* the drift is `thDrift`, the cut-off of `(D_w − D_v)/√q` along `X`;
* under a measure `Q` where `B + ∫ θ` is a Brownian motion, the processes of `v` are the
  geometric images of `v` along `X` up to the local stop `T` of `w` (before the lifetime and the
  boxes), continued after `T` by the strong Markov continuation of Leo's library;
* the two samples form a `Pair`, so their paths through the boxes agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1

/-- A distortion constant is nonnegative (test the identity map). -/
theorem distortion_nonneg {K : ℝ} (hK : Distortion K) : 0 ≤ K := by
  have h := hK id differentiableOn_id (injOn_id _) rfl (by simp) ((1 : ℂ) / 2) (by norm_num)
    (by norm_num)
  have e : (id ((1 : ℂ) / 2)) ^ 2 / (((1 : ℂ) / 2) ^ 2 * deriv id ((1 : ℂ) / 2)) - 1 = 0 := by
    rw [deriv_id]; norm_num
  rw [e, norm_zero] at h
  have h2 : ‖(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
  rw [h2] at h
  nlinarith

/-! ### One sample of `w` up to the stop -/

section Sample

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ} {a : Stage} {b b' : ℝ≥0 → ℝ} {r : ℝ}
  {T : ℝ≥0}

/-- **One sample up to the stop**: no entry, the local path of `v`, the good word at `T`. -/
theorem sample_v (hq : 0 < q) (h : L.comparison w v δ) (hg : a.generated)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hη : Continuous a.η)
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    (hr : LocalExt.IsSeedRadius v.xL v.xR r) (hfar : ∀ p ∈ L.union, 5 * r / 8 < ‖value p‖)
    (hT0 : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hTs : (T : WithTop ℝ≥0) ≤ LocalExt.localStopPath r a.life a.W)
    (hb' : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ L.union) →
      b' t = btil q w v a.realDriver b t) :
    (∀ s ≤ T, pt (a.η s) ∉ L.union) ∧
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => a.W (min t T))
        (fun i t => imgL v a.realDriver i (min t T)) (fun j t => imgR v a.realDriver j (min t T))
        b' T ∧
      Assembly2.GoodWord v.ρL v.ρR
        ((fun i => imgL v a.realDriver i T - a.W T), (fun j => imgR v a.realDriver j T - a.W T)) := by
  have hTU : ∀ s ≤ T, pt (a.η s) ∉ L.union := fun s hs =>
    notMem_union_of_le hg hW hW0 hr.1 hfar ((WithTop.coe_le_coe.2 hs).trans hTs)
      (lt_of_le_of_lt (by exact_mod_cast hs) hTl)
  obtain ⟨σ, hTσ, -, -, hv⟩ := vpath_beyond hq h hg hW hW0 hη hpw hsR hsL hTl hTU
  have hWT : |a.W T| ≤ r / 4 :=
    LocalExt.abs_le_of_le_localStopPath hW.continuousOn hW0 hr.1.le hTs hTl
  refine ⟨hTU, path_in hTσ hv fun t ht => hb' t ?_ fun s hs => hTU s (hs.trans ht.le),
    goodWord_in h hW hT0 hTσ hv hr hWT⟩
  exact lt_trans (by exact_mod_cast ht) hTl

end Sample

/-! ### The setup -/

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ}

/-- **Item 1 of node 6.1: the stopped Girsanov setup**, under the distortion bound (item 2). -/
theorem girsanovSetup (hq : 0 < q) {K : ℝ} (hK : Distortion K) (h : L.comparison w v δ) :
    GirsanovSetup q L w v (4 * K * massTot w v ^ 2 * δ ^ 2 / q) := by
  have hK0 := distortion_nonneg hK
  have hwo : w.ordered := h.2.2.2.1.1
  have hwr := h.2.2.2.1.2
  have hvo : v.ordered := h.2.2.2.2.1.1
  have he : 0 ≤ 4 * K * massTot w v ^ 2 * δ ^ 2 / q :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _))
      (sq_nonneg _)) hq.le
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hq w.xL w.xR w.ρL w.ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hq hE
  set X := driveOf w W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  obtain ⟨η, -, hηc, hgen⟩ := traceStep hq hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  obtain ⟨hθp, hθr, hθi, hθq⟩ := thDrift_props (P := P) (q := q) (w := w) (v := v) hXa hXc he
  have hfm : Measurable fun ω => (pathOf ((X ω).killed w)).through L.union :=
    (N6_1C.measurable_through (isClosed_union L)).comp
      (measurable_pathOf.comp (N2_1.measurable_killed w hXm fun ω => continuous_driveOf ω))
  refine ⟨Ω, mΩ, P, hP, 𝓗, B, thDrift q w v X (4 * K * massTot w v ^ 2 * δ ^ 2 / q),
    fun ω => (pathOf ((X ω).killed w)).through L.union, hEv.2.1, ae_of_all _ hBc, hθp, hθr, hθi,
    hθq, hfm, stopped_eq_map hq hwo hEv L, ?_⟩
  intro Z _ _ _ _ hZB
  set θ := thDrift q w v X (4 * K * massTot w v ^ 2 * δ ^ 2 / q) with hθdef
  set Q := weight P Z with hQdef
  haveI hQ : IsProbabilityMeasure Q :=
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
  have hGT : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := hTl
  -- the evolution of `v` under `Q`
  have hBtc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθp hθi ω)
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := v.xL) (xR := v.xR) (ρL := v.ρL) (ρR := v.ρR) hq hZB hBtc
    (measurable_Win hXa hXc hTst hG𝓗 hGT) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hGT i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hGT j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hq hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, -, hηvc, hgenv⟩ := traceStep hq hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  rw [stopped_eq_map hq hvo hEvV L]
  refine Measure.map_congr ?_
  filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hQP.ae_le hsample, hgenv,
    hEvV.2.2.2.2.2, ae_driveOf_eq hq hEvv] with ω hgP hω hsm hg'
    hp' hag
  obtain ⟨hg, hW0, hp, hsR, hsL⟩ := hgP
  have hTU := hsm.1
  set Xv := driveOf v _ _ _ _ with hXvdef
  have hPair : Pair q L w v ⟨X ω, η ω⟩ ⟨Xv ω, ηv ω⟩ (B · ω) (girsanovProcess B θ · ω) (Tn ω) :=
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
      TU := hTU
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
      sL := hsL }
  show (pathOf ((Xv ω).killed v)).through L.union = (pathOf ((X ω).killed w)).through L.union
  rw [pathOf_killed (a := ⟨Xv ω, ηv ω⟩) v hg' (continuous_driveOf ω).1 hp'.1,
    pathOf_killed (a := ⟨X ω, η ω⟩) w hg (hXc ω) hW0]
  exact hPair.through_eq hq h

end IGBlueprint.Lib.N6_1
