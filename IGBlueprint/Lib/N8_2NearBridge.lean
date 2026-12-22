import IGBlueprint.Lib.N8_2JacobiFrom
import IGBlueprint.Lib.N8_2NearHit

/-!
# Node 8.2, D1b: the angle of the marks `(0⁻, e)` is a Jacobi diffusion after the time `log e`

Leo's proof of `TwoSeed.exists_isJacobiMP_logAngle` (marks `0⁻, 0⁺`), carried out for a right mark
started at `e > 0`. The definitions on the good event are his; the pathwise input is `N8_2NearHit`,
and the levels used are those above `log e`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.TwoSeed
open IGBlueprint.Lib.N8_2NearPath IGBlueprint.Lib.N8_2NearHit IGBlueprint.Lib.N8_2JacobiFrom

namespace IGBlueprint.Lib.N8_2NearBridge

section Path

variable {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞}

/-- **The generator integral between two hitting times above `log e`** is the logarithmic-clock
integral of the Jacobi generator. -/
theorem near_integral_itoGen_angleObs (he : 0 < e) (hκ : 0 < κ) (hρL : -2 < ρL 0)
    (hρR : -2 < ρR 0)
    (h : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => e) ρL ρR w vL vR b ζ) (hb : Continuous b)
    {w₀ v₀ : ℝ} (hw₀ : log e ≤ w₀) (hwv : w₀ ≤ v₀) (n : ℕ) :
    ∫ s in (hitTime vL vR ζ w₀ : ℝ)..(hitTime vL vR ζ v₀ : ℝ),
        Ito.itoGen (angleObs κ (exp w₀) n) (acCoord κ w vL vR b s.toNNReal, b s.toNNReal)
          (acDens ρL ρR w vL vR s) =
      ∫ x in w₀..v₀, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n) (logAngle w vL vR ζ x) := by
  have hv₀ : log e ≤ v₀ := hw₀.trans hwv
  have hmono : hitTime vL vR ζ w₀ ≤ hitTime vL vR ζ v₀ := near_hitTime_mono he hκ hρL hρR h hb hwv
  obtain ⟨-, hsw, hhw⟩ := near_hitTime_spec he hκ hρL hρR h hb hw₀
  obtain ⟨hvζ, -, hhv⟩ := near_hitTime_spec he hκ hρL hρR h hb hv₀
  have hc := near_cat he hκ hρL hρR h
  have hcb := continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb
  obtain ⟨hlt, hs⟩ := hitTime_lt_and_sepN hc hcb hρL hρR v₀
  have hint := integral_itoGen_angleObs hc hκ.le hwv hlt hs.ge
    (logAngle_spec hc hcb (fin1 hρL) (fin1 hρR)).1 n
  have hR : ∫ x in w₀..v₀, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
      (logAngle (catW e w) (catL e vL) (catR e vR) (preT e + ζ) x) =
      ∫ x in w₀..v₀, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
        (logAngle w vL vR ζ x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hwv] at hx
    simp only [near_logAngle_of_ge he hκ hρL hρR h hb (hw₀.trans hx.1)]
  rw [← hR, ← hint, hhw, hhv, NNReal.coe_add, NNReal.coe_add,
    ← intervalIntegral.integral_comp_add_left (fun s => Ito.itoGen (angleObs κ (exp w₀) n)
      (acCoord κ (catW e w) (catL e vL) (catR e vR) (catB κ ρL ρR e b) s.toNNReal,
        catB κ ρL ρR e b s.toNNReal) (acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s))]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hmono)] at hr
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
  have hle : exp w₀ ≤ sepN vL vR r.toNNReal := by
    rw [← hsw]
    exact near_le_sepN_of_le he hκ hρL hρR h hvζ (le_toNNReal hr.1)
      (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hq : exp w₀ / 2 < (acCoord κ w vL vR b r.toNNReal).2 :=
    lt_of_lt_of_le (by linarith [exp_pos w₀]) hle
  simp only [toNNReal_add_coe hr0, acCoord_cat he h, catB_add, acDens_cat he h hr0]
  exact (itoGen_angleObs_shift (exp_pos _) n _ _ _ hq _).symm

end Path

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {κ : ℝ} {ρL ρR : Fin 1 → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G : Set Ω} {e : ℝ}

/-- The good paths: the pathwise conditions hold with marks `(0⁻, e)`, `B` is continuous and starts
at `0`; the standing signs of `e` and `κ` are recorded with them. -/
def IsGoodNear (κ e : ℝ) (ρL ρR : Fin 1 → ℝ) (W : ℝ≥0 → Ω → ℝ) (VL VR : Fin 1 → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Prop :=
  IsIntegratedSLEPath κ (fun _ => 0) (fun _ => e) ρL ρR (W · ω) (fun i t => VL i t ω)
    (fun i t => VR i t ω) (B · ω) (ζ ω) ∧ Continuous (B · ω) ∧ B 0 ω = 0 ∧ 0 < e ∧ 0 < κ

variable (hE : IsIntegratedSLEEvolution κ (fun _ => 0) (fun _ => e) ρL ρR P 𝓕 W VL VR B ζ)
  (hρL : -2 < ρL 0) (hρR : -2 < ρR 0) (hGm : MeasurableSet G) (hGc : P Gᶜ = 0)
  (hgood : ∀ ω ∈ G, IsGoodNear κ e ρL ρR W VL VR B ζ ω)

include hE hρL hρR hGm hGc hgood in
/-- The hitting times are stopping times of the null-augmented filtration. -/
theorem isStoppingTime_hitG_near (u : ℝ) :
    IsStoppingTime (Ito.nullAugmented 𝓕 P) fun ω => (hitG G VL VR ζ u ω : WithTop ℝ≥0) := by
  obtain ⟨-, -, hVLa, hVRa, -⟩ := hE
  intro t
  set kL := fun ω => if (t : ℝ≥0∞) < ζ ω then VL 0 t ω else 0
  set kR := fun ω => if (t : ℝ≥0∞) < ζ ω then VR 0 t ω else 0
  have hkL : Measurable[𝓕 t] kL := measurable_killed (hVLa 0) t
  have hkR : Measurable[𝓕 t] kR := measurable_killed (hVRa 0) t
  have hζt : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    simpa using hVLa 0 t univ MeasurableSet.univ
  have hlev : MeasurableSet[𝓕 t] {ω | exp u ≤ kR ω - kL ω} :=
    measurableSet_le measurable_const (hkR.sub hkL)
  have heq : {ω | (hitG G VL VR ζ u ω : WithTop ℝ≥0) ≤ t} =
      Gᶜ ∪ (G ∩ (({ω | (t : ℝ≥0∞) < ζ ω} ∩ {ω | exp u ≤ kR ω - kL ω}) ∪
        {ω | (t : ℝ≥0∞) < ζ ω}ᶜ)) := by
    ext ω
    by_cases hω : ω ∈ G
    · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
      simp only [mem_ofPred_eq, hitG, hω, ↓reduceIte, WithTop.coe_le_coe, mem_union, mem_compl_iff,
        not_true_eq_false, mem_inter_iff, true_and, false_or, not_lt]
      rw [near_hitTime_le_iff he hκ' hρL hρR hP hBc u t]
      by_cases ht : (t : ℝ≥0∞) < ζ ω
      · simp [kL, kR, ht, sepN]
      · simp [ht, not_lt.1 ht]
    · simp only [hitG, hω, ↓reduceIte, mem_ofPred_eq, WithTop.coe_zero, mem_union, mem_compl_iff,
        not_false_eq_true, true_or, iff_true]
      exact_mod_cast (zero_le (a := t))
  rw [heq]
  have hG' := measurableSet_good_nullAugmented hGm hGc (𝓕 := 𝓕) t
  exact hG'.compl.union (hG'.inter (((Ito.le_nullAugmented 𝓕 P t _ hζt).inter
    (Ito.le_nullAugmented 𝓕 P t _ hlev)).union (Ito.le_nullAugmented 𝓕 P t _ hζt).compl))

/-! #### Pathwise facts on the good event -/

section GoodFacts

variable {v : ℝ} {ω : Ω}

include hρL hρR hgood

theorem lt_of_le_hitG_near (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ hitG G VL VR ζ v ω) : (t : ℝ≥0∞) < ζ ω := by
  obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
  simp only [hitG, hω, ↓reduceIte] at ht
  exact lt_of_le_of_lt (by exact_mod_cast ht) (near_hitTime_lt he hκ' hρL hρR hP hBc v)

theorem sepN_le_of_le_hitG_near (hv : log e ≤ v) (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ hitG G VL VR ζ v ω) :
    sepN (fun i t => VL i t ω) (fun i t => VR i t ω) t ≤ exp v := by
  obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
  simp only [hitG, hω, ↓reduceIte] at ht
  obtain ⟨hlt, hs, -⟩ := near_hitTime_spec he hκ' hρL hρR hP hBc hv
  rw [← hs]
  exact near_le_sepN_of_le he hκ' hρL hρR hP hlt ht le_rfl

theorem coordG_mem_near (hv : log e ≤ v) (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ hitG G VL VR ζ v ω) :
    (coordG κ G W VL VR B t ω).2 ∈ Icc 0 (exp v) ∧
      W t ω - VL 0 t ω ∈ Icc 0 ((coordG κ G W VL VR B t ω).2) := by
  obtain ⟨hP, -, -, -, -⟩ := hgood ω hω
  have htζ := lt_of_le_hitG_near hρL hρR hgood hω ht
  have h1 := near_vL_le_w hP htζ
  have h2 := near_w_le_vR hP htζ
  simp only [coordG, hω, ↓reduceIte, acCoord, sepN]
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, by linarith⟩⟩
  have := sepN_le_of_le_hitG_near hρL hρR hgood hv hω ht
  simpa [sepN] using this

end GoodFacts

/-! #### The localized Itô martingale of the angle -/

include hgood in
theorem continuous_brownG_near (ω : Ω) : Continuous (brownG G B · ω) := by
  by_cases hω : ω ∈ G
  · simpa only [brownG, hω, ↓reduceIte] using (hgood ω hω).2.1
  · simp only [brownG, hω, ↓reduceIte]; exact continuous_const

include hE hGm hGc hgood in
theorem isFilteredBrownianReal_brownG_near :
    IsFilteredBrownianReal (Ito.nullAugmented 𝓕 P) (brownG G B) P :=
  (Ito.isFilteredBrownianReal_modify hE.1 hGm hGc fun ω hω => (hgood ω hω).2.1).1

include hE hρL hρR hGm hGc hgood in
theorem isStoppingTime_locTime_near (v : ℝ) (N : ℕ) :
    IsStoppingTime (Ito.nullAugmented 𝓕 P) fun ω => (locTime G VL VR ζ B v N ω : WithTop ℝ≥0) :=
  isStoppingTime_capTime (isStoppingTime_hitG_near hE hρL hρR hGm hGc hgood v)
    (MathFin.isStoppingTime_exitTime_of_measurable
      (isFilteredBrownianReal_brownG_near hE hGm hGc hgood).2.1 (continuous_brownG_near hgood) N)

include hgood in
theorem abs_brownG_le_near {N : ℕ} {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ MathFin.exitTime (brownG G B) N ω) : |brownG G B t ω| ≤ N := by
  rcases (zero_le (a := t)).eq_or_lt with rfl | ht0
  · simp only [brownG, hω, ↓reduceIte, (hgood ω hω).2.2.1, abs_zero]; exact Nat.cast_nonneg N
  · exact MathFin.abs_le_N_of_le_exitTime (continuous_brownG_near hgood) ht0 ht

include hE hρL hρR hGm hGc hgood in
/-- The coordinates stopped at a stopping time before `τ_v` are adapted. -/
theorem measurable_coordG_stopped_near {v : ℝ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (Ito.nullAugmented 𝓕 P) fun ω => (σ ω : WithTop ℝ≥0))
    (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω) (t : ℝ≥0) :
    Measurable[Ito.nullAugmented 𝓕 P t] fun ω => coordG κ G W VL VR B (min t (σ ω)) ω := by
  obtain ⟨hB, hWa, hVLa, hVRa, -⟩ := hE
  set 𝓖 := Ito.nullAugmented 𝓕 P
  have hG0 := measurableSet_good_nullAugmented hGm hGc (𝓕 := 𝓕) 0
  set Kp : ℝ≥0 → Ω → ℝ × ℝ := fun s ω =>
    ((if (s : ℝ≥0∞) < ζ ω then W s ω else 0) - Real.sqrt κ * B s ω -
        (if (s : ℝ≥0∞) < ζ ω then VL 0 s ω else 0),
      (if (s : ℝ≥0∞) < ζ ω then VR 0 s ω else 0) - (if (s : ℝ≥0∞) < ζ ω then VL 0 s ω else 0))
    with hKp
  have hKpm : ∀ s, Measurable[𝓖 s] (Kp s) := fun s => by
    have hw := (measurable_killed hWa s).mono (Ito.le_nullAugmented 𝓕 P s) le_rfl
    have hl := (measurable_killed (hVLa 0) s).mono (Ito.le_nullAugmented 𝓕 P s) le_rfl
    have hr := (measurable_killed (hVRa 0) s).mono (Ito.le_nullAugmented 𝓕 P s) le_rfl
    have hb := (hB.2.1 s).mono (Ito.le_nullAugmented 𝓕 P s) le_rfl
    exact ((hw.sub (measurable_const.mul hb)).sub hl).prodMk (hr.sub hl)
  refine Ito.measurable_stopped_of_agree (X := fun s ω => acCoord κ (W · ω) (fun i t => VL i t ω)
    (fun i t => VR i t ω) (B · ω) s) hσ hKpm hG0 (0 : ℝ × ℝ) (fun ω hω s hs => ?_)
    (fun ω hω => ?_) t
  · have hsζ := lt_of_le_hitG_near hρL hρR hgood hω (hs.trans (hσhit ω))
    simp only [hKp, hsζ, ↓reduceIte, acCoord, sepN]
  · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
    have hsub : Iic (σ ω) ⊆ {t | (t : ℝ≥0∞) < ζ ω} := fun s hs =>
      lt_of_le_hitG_near hρL hρR hgood hω ((mem_Iic.1 hs).trans (hσhit ω))
    have hW := (near_continuousOn_w hP).mono hsub
    have hL := (near_continuousOn_vL hP).mono hsub
    have hR := (near_continuousOn_vR hP).mono hsub
    exact ((hW.sub (continuous_const.mul hBc).continuousOn).sub hL).prodMk (hR.sub hL)

include hρL hρR hgood in
/-- The coordinates stopped before `τ_v` have continuous paths. -/
theorem continuous_coordG_stopped_near {v : ℝ} {σ : Ω → ℝ≥0} (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω)
    (ω : Ω) : Continuous fun t : ℝ≥0 => coordG κ G W VL VR B (min t (σ ω)) ω := by
  by_cases hω : ω ∈ G
  · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
    have hsub : Iic (σ ω) ⊆ {t | (t : ℝ≥0∞) < ζ ω} := fun s hs =>
      lt_of_le_hitG_near hρL hρR hgood hω ((mem_Iic.1 hs).trans (hσhit ω))
    have hW := (near_continuousOn_w hP).mono hsub
    have hL := (near_continuousOn_vL hP).mono hsub
    have hR := (near_continuousOn_vR hP).mono hsub
    have hX : ContinuousOn (fun s => acCoord κ (W · ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (B · ω) s) (Iic (σ ω)) :=
      ((hW.sub (continuous_const.mul hBc).continuousOn).sub hL).prodMk (hR.sub hL)
    simp only [coordG, hω, ↓reduceIte]
    exact hX.comp_continuous (continuous_id.min continuous_const) fun t => mem_Iic.2 (min_le_right _ _)
  · simp only [coordG, hω, ↓reduceIte]; exact continuous_const

include hE hGm hGc hgood in
/-- The Brownian motion stopped at a stopping time is adapted. -/
theorem measurable_brownG_stopped_near {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (Ito.nullAugmented 𝓕 P) fun ω => (σ ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[Ito.nullAugmented 𝓕 P t] fun ω => brownG G B (min t (σ ω)) ω := by
  have hG0 := measurableSet_good_nullAugmented hGm hGc (𝓕 := 𝓕) 0
  have hB' := isFilteredBrownianReal_brownG_near hE hGm hGc hgood
  have h := Ito.measurable_stopped_of_agree (X := brownG G B) hσ hB'.2.1 hG0 (0 : ℝ)
    (fun ω _ s _ => rfl) (fun ω _ => (continuous_brownG_near hgood ω).continuousOn) t
  convert h using 2 with ω
  by_cases hω : ω ∈ G <;> simp [brownG, hω]

include hE hρL hρR hGm hGc hgood in
/-- **The localized Itô martingale of the angle.** -/
theorem martingale_angle_near (v : ℝ) (hv : log e ≤ v) {c : ℝ} (hc : 0 < c) (n N : ℕ) :
    Martingale (fun t ω =>
      angleObs κ c n (coordG κ G W VL VR B (min t (locTime G VL VR ζ B v N ω)) ω,
        brownG G B (min t (locTime G VL VR ζ B v N ω)) ω) -
      ∫ s in (0 : ℝ)..(min t (locTime G VL VR ζ B v N ω) : ℝ≥0),
        Ito.itoGen (angleObs κ c n) (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω)
          (densG ρL ρR G W VL VR s ω)) (Ito.nullAugmented 𝓕 P) P := by
  have hE' := hE
  obtain ⟨hB, hWa, hVLa, hVRa, -⟩ := hE'
  set 𝓖 := Ito.nullAugmented 𝓕 P
  set σ := locTime G VL VR ζ B v N
  have hσ := isStoppingTime_locTime_near hE hρL hρR hGm hGc hgood v N
  have hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω := locTime_le_hitG v N
  have hG0 := measurableSet_good_nullAugmented hGm hGc (𝓕 := 𝓕) 0
  have hΛm : ∀ t, Measurable[𝓖 t] fun ω => coordG κ G W VL VR B (min t (σ ω)) ω :=
    measurable_coordG_stopped_near hE hρL hρR hGm hGc hgood hσ hσhit
  -- pathwise hypotheses
  have hlam : ∀ ω, IntervalIntegrable (densG ρL ρR G W VL VR · ω) volume 0 (σ ω) := fun ω => by
    by_cases hω : ω ∈ G
    · simpa only [densG, hω, ↓reduceIte] using near_intervalIntegrable_acDens (hgood ω hω).2.2.2.1 (hgood ω hω).2.2.2.2 hρL hρR (hgood ω hω).1
        (lt_of_le_hitG_near hρL hρR hgood hω (hσhit ω))
    · simp only [densG, hω, ↓reduceIte]; exact intervalIntegrable_const
  have hΛ : ∀ ω (t : ℝ≥0), t ≤ σ ω → coordG κ G W VL VR B t ω =
      coordG κ G W VL VR B 0 ω + ∫ s in (0 : ℝ)..t, densG ρL ρR G W VL VR s ω := by
    intro ω t ht
    by_cases hω : ω ∈ G
    · simp only [coordG, densG, hω, ↓reduceIte]
      exact near_acCoord_eq_add_integral (hgood ω hω).2.2.2.1 (hgood ω hω).2.2.2.2 hρL hρR (hgood ω hω).1
        (lt_of_le_hitG_near hρL hρR hgood hω (ht.trans (hσhit ω)))
    · simp only [coordG, densG, hω, ↓reduceIte, intervalIntegral.integral_zero, add_zero]
  set Kb := (|ρL 0 + 2| + |ρR 0| + 2) / 2 * exp v with hKbdef
  have hKb0 : 0 ≤ Kb := by positivity
  have hKb : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖densG ρL ρR G W VL VR s ω‖ ≤ Kb := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [densG, hω, ↓reduceIte]
      refine (near_integral_norm_acDens_le (hgood ω hω).2.2.2.1 (hgood ω hω).2.2.2.2 hρL hρR (hgood ω hω).1
        (lt_of_le_hitG_near hρL hρR hgood hω (hσhit ω))).trans ?_
      exact mul_le_mul_of_nonneg_left (sepN_le_of_le_hitG_near hρL hρR hgood hv hω (hσhit ω))
        (by positivity)
    · simp only [densG, hω, ↓reduceIte, norm_zero, intervalIntegral.integral_zero]; exact hKb0
  have hK : ∀ ω (t : ℝ≥0), t ≤ σ ω →
      (coordG κ G W VL VR B t ω, brownG G B t ω) ∈ boxK κ v N := by
    intro ω t ht
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hsq := Real.sqrt_nonneg κ
    by_cases hω : ω ∈ G
    · have hth := ht.trans (hσhit ω)
      obtain ⟨⟨h20, h2v⟩, hX0, hXℓ⟩ := coordG_mem_near hρL hρR hgood hv (κ := κ) hω hth
      have hBN : |brownG G B t ω| ≤ N := abs_brownG_le_near hgood hω
        ((WithTop.coe_le_coe.2 ht).trans (capTime_le_right _ _ ω))
      have hBN' : |B t ω| ≤ N := by simpa only [brownG, hω, ↓reduceIte] using hBN
      have h1 : (coordG κ G W VL VR B t ω).1 = (W t ω - VL 0 t ω) - Real.sqrt κ * B t ω := by
        simp only [coordG, hω, ↓reduceIte, acCoord]; ring
      have hsB : |Real.sqrt κ * B t ω| ≤ Real.sqrt κ * N := by
        rw [abs_mul, abs_of_nonneg hsq]; exact mul_le_mul_of_nonneg_left hBN' hsq
      refine ⟨⟨⟨?_, ?_⟩, h20, h2v⟩, abs_le.1 hBN⟩
      · rw [h1]; linarith [(abs_le.1 hsB).2]
      · rw [h1]; linarith [(abs_le.1 hsB).1]
    · simp only [coordG, brownG, hω, ↓reduceIte, boxK]
      refine ⟨⟨⟨?_, ?_⟩, le_rfl, (exp_pos v).le⟩, ?_, hN0⟩
      · simp only [Prod.fst_zero]; nlinarith [exp_pos v]
      · simp only [Prod.fst_zero]; nlinarith [exp_pos v]
      · linarith
  exact Ito.martingale_itoLocalized (isFilteredBrownianReal_brownG_near hE hGm hGc hgood)
    (continuous_brownG_near hgood) isOpen_univ (contDiff_angleObs κ hc n).contDiffOn
    (isCompact_boxK κ v N) (subset_univ _) hσ hΛm hlam hΛ hKb hK

include hρL hρR hgood in
theorem intervalIntegrable_densG_near {v : ℝ} {σ : Ω → ℝ≥0} (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω)
    (ω : Ω) : IntervalIntegrable (densG ρL ρR G W VL VR · ω) volume 0 (σ ω) := by
  by_cases hω : ω ∈ G
  · simpa only [densG, hω, ↓reduceIte] using near_intervalIntegrable_acDens (hgood ω hω).2.2.2.1 (hgood ω hω).2.2.2.2 hρL hρR (hgood ω hω).1
      (lt_of_le_hitG_near hρL hρR hgood hω (hσhit ω))
  · simp only [densG, hω, ↓reduceIte]; exact intervalIntegrable_const

include hρL hρR hgood in
/-- The Itô generator along a good path is integrable up to a time before `τ_v`. -/
theorem intervalIntegrable_itoGen_angleG_near {v c : ℝ} (hc : 0 < c) (n : ℕ) {σ : Ω → ℝ≥0}
    (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω) (ω : Ω) :
    IntervalIntegrable (fun s => Ito.itoGen (angleObs κ c n)
      (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω) (densG ρL ρR G W VL VR s ω))
      volume 0 (σ ω) := by
  have hF := contDiff_angleObs κ hc n
  have hq : Continuous fun t : ℝ≥0 => (coordG κ G W VL VR B (min t (σ ω)) ω,
      brownG G B (min t (σ ω)) ω) :=
    (continuous_coordG_stopped_near hρL hρR hgood hσhit ω).prodMk
      ((continuous_brownG_near hgood ω).comp (continuous_id.min continuous_const))
  have hpc : ContinuousOn (fun s : ℝ => (coordG κ G W VL VR B s.toNNReal ω,
      brownG G B s.toNNReal ω)) (uIcc 0 (σ ω : ℝ)) := by
    refine (hq.comp continuous_real_toNNReal).continuousOn.congr fun s hs => ?_
    rw [uIcc_of_le (σ ω).coe_nonneg] at hs
    have : min s.toNNReal (σ ω) = s.toNNReal :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)
    simp only [Function.comp_apply, this]
  have hF1 : ContDiff ℝ 2 (fderiv ℝ (angleObs κ c n)) := hF.fderiv_right (by norm_num)
  have hPFc : Continuous (Ito.partialFst (angleObs κ c n)) :=
    (hF.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hPSSc : Continuous (Ito.partialSndSnd (angleObs κ c n)) :=
    ((hF1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const
  exact (Ito.intervalIntegrable_clm_apply (hPFc.comp_continuousOn hpc)
      (intervalIntegrable_densG_near hρL hρR hgood hσhit ω)).add
      (ContinuousOn.intervalIntegrable (u := fun s => 1 / 2 * Ito.partialSndSnd (angleObs κ c n)
        (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω))
        (continuousOn_const.mul (hPSSc.comp_continuousOn hpc)))

include hρL hρR hgood in
/-- The localized Itô martingale of the angle has continuous paths. -/
theorem continuous_martingale_angle_near (v : ℝ) {c : ℝ} (hc : 0 < c) (n N : ℕ) (ω : Ω) :
    Continuous fun t : ℝ≥0 =>
      angleObs κ c n (coordG κ G W VL VR B (min t (locTime G VL VR ζ B v N ω)) ω,
        brownG G B (min t (locTime G VL VR ζ B v N ω)) ω) -
      ∫ s in (0 : ℝ)..(min t (locTime G VL VR ζ B v N ω) : ℝ≥0),
        Ito.itoGen (angleObs κ c n) (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω)
          (densG ρL ρR G W VL VR s ω) := by
  set σ := locTime G VL VR ζ B v N
  have hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω := locTime_le_hitG v N
  have hq : Continuous fun t : ℝ≥0 => (coordG κ G W VL VR B (min t (σ ω)) ω,
      brownG G B (min t (σ ω)) ω) :=
    (continuous_coordG_stopped_near hρL hρR hgood hσhit ω).prodMk
      ((continuous_brownG_near hgood ω).comp (continuous_id.min continuous_const))
  refine ((contDiff_angleObs κ hc n).continuous.comp hq).sub ?_
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_itoGen_angleG_near hρL hρR hgood hc n hσhit ω) left_mem_uIcc
  refine hprim.comp_continuous (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
    fun t => ?_
  rw [uIcc_of_le (σ ω).coe_nonneg]
  exact ⟨(min t (σ ω)).coe_nonneg, NNReal.coe_le_coe.2 (min_le_right _ _)⟩

/-! #### Bounds, stabilization of the localization, measurability of the angle -/

include hρL hρR hgood in
theorem angleObs_coordG_mem_near {v c : ℝ} (hv : log e ≤ v) (hc : 0 < c) {ω : Ω} {t : ℝ≥0}
    (ht : t ≤ hitG G VL VR ζ v ω) :
    (Real.sqrt κ * brownG G B t ω + (coordG κ G W VL VR B t ω).1) /
      cutψ c (coordG κ G W VL VR B t ω).2 ∈ Icc (0 : ℝ) 2 := by
  by_cases hω : ω ∈ G
  · obtain ⟨-, hX0, hXℓ⟩ := coordG_mem_near hρL hρR hgood hv (κ := κ) (B := B) (W := W) hω ht
    have h1 : Real.sqrt κ * brownG G B t ω + (coordG κ G W VL VR B t ω).1 = W t ω - VL 0 t ω := by
      simp only [brownG, coordG, hω, ↓reduceIte, acCoord]; ring
    rw [h1]
    exact div_cutψ_mem hc hX0 hXℓ
  · simp only [brownG, coordG, hω, ↓reduceIte, mul_zero, Prod.fst_zero, Prod.snd_zero, add_zero,
      zero_div]
    exact ⟨le_rfl, zero_le_two⟩

include hρL hρR hgood in
theorem abs_angleObs_coordG_le_near {v c : ℝ} (hv : log e ≤ v) (hc : 0 < c) (n : ℕ) {ω : Ω} {t : ℝ≥0}
    (ht : t ≤ hitG G VL VR ζ v ω) :
    |angleObs κ c n (coordG κ G W VL VR B t ω, brownG G B t ω)| ≤ 2 ^ n := by
  obtain ⟨h0, h2⟩ := angleObs_coordG_mem_near hρL hρR hgood hv (W := W) (B := B) (κ := κ) hc ht
  simp only [angleObs]
  rw [abs_pow, abs_of_nonneg h0]
  exact pow_le_pow_left₀ h0 h2 n

include hgood in
/-- For a good path, the localization `σ_N` equals `τ_v` for all large `N`. -/
theorem eventually_locTime_eq_near (v : ℝ) (ω : Ω) :
    ∀ᶠ N : ℕ in atTop, locTime G VL VR ζ B v N ω = hitG G VL VR ζ v ω := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := hitG G VL VR ζ v ω)).exists_bound_of_continuousOn
    (continuous_brownG_near hgood ω).continuousOn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine capTime_eq_of_le ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0, MathFin.exitTime (brownG G B) N ω = e :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt) |>.imp fun _ h => h.symm
  rw [he] at hlt
  obtain ⟨s, hs, hNs⟩ := (MathFin.exitTime_le_iff (continuous_brownG_near hgood) N e ω).1 he.le
  have hsle : s ≤ hitG G VL VR ζ v ω := hs.2.trans (WithTop.coe_le_coe.1 hlt.le)
  have := hM s ⟨zero_le, hsle⟩
  rw [Real.norm_eq_abs] at this
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  linarith

include hE hρL hρR hGm hGc hgood in
/-- **The modified angle is measurable** at each logarithmic time. -/
theorem measurable_angleG_near (u : ℝ) : Measurable (angleG G W VL VR ζ u) := by
  rcases le_total u (log e) with hu | hu
  · have h0 : angleG G W VL VR ζ u = fun _ => 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · obtain ⟨hP, -, -, he, -⟩ := hgood ω hω
        simp only [angleG, hω, ↓reduceIte]
        exact near_logAngle_of_le he hρL hρR hP hu
      · simp only [angleG, hω, ↓reduceIte]
    rw [h0]; exact measurable_const
  set T : ℝ≥0 := Real.toNNReal (exp u ^ 2 / 8)
  have hhitT : ∀ ω, hitG G VL VR ζ u ω ≤ T := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
      simp only [hitG, hω, ↓reduceIte]
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have := near_eight_mul_hitTime_le he hκ' hρL hρR hP hBc u
      linarith
    · simp only [hitG, hω, ↓reduceIte]; exact zero_le
  have hτ := isStoppingTime_hitG_near hE hρL hρR hGm hGc hgood u
  have h1 := measurable_coordG_stopped_near hE hρL hρR hGm hGc hgood hτ (fun ω => le_rfl) T
  have h2 := measurable_brownG_stopped_near hE hGm hGc hgood hτ T
  have h3 : Measurable[Ito.nullAugmented 𝓕 P T] fun ω => angleObs κ (exp u) 1
      (coordG κ G W VL VR B (min T (hitG G VL VR ζ u ω)) ω,
        brownG G B (min T (hitG G VL VR ζ u ω)) ω) :=
    (contDiff_angleObs κ (exp_pos u) 1).continuous.measurable.comp (h1.prodMk h2)
  have heq : angleG G W VL VR ζ u = fun ω => angleObs κ (exp u) 1
      (coordG κ G W VL VR B (min T (hitG G VL VR ζ u ω)) ω,
        brownG G B (min T (hitG G VL VR ζ u ω)) ω) := by
    funext ω
    rw [min_eq_right (hhitT ω)]
    by_cases hω : ω ∈ G
    · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
      have := near_angleObs_hitTime he hκ' hρL hρR hP hBc (exp_pos u) 1 (c := exp u) (u := u) hu
        (by linarith [exp_pos u])
      simp only [coordG, brownG, hitG, angleG, hω, ↓reduceIte, pow_one] at this ⊢
      exact this.symm
    · simp [coordG, brownG, angleG, hω, angleObs]
  rw [heq]
  exact h3.mono ((Ito.nullAugmented 𝓕 P).le T) le_rfl


include hρL hρR hgood in
/-- The generator integral between `τ_w ∧ σ_N` and `σ_N` is bounded uniformly in `N` and `ω`. -/
theorem abs_integral_itoGen_angleG_le_near {w v : ℝ} (hw : log e ≤ w) (hwv : w ≤ v) (n N : ℕ) (ω : Ω) :
    |∫ s in (min (hitG G VL VR ζ w ω) (locTime G VL VR ζ B v N ω) : ℝ≥0)..
        (locTime G VL VR ζ B v N ω : ℝ),
      Ito.itoGen (angleObs κ (exp w) n) (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω)
        (densG ρL ρR G W VL VR s ω)| ≤
      (v - w) * (|Jacobi.dcoef κ (ρL 0 + 2) n| + |Jacobi.ccoef κ (ρL 0 + 2) (ρR 0 + 2) n|) := by
  have hC : 0 ≤ (v - w) * (|Jacobi.dcoef κ (ρL 0 + 2) n| + |Jacobi.ccoef κ (ρL 0 + 2) (ρR 0 + 2) n|) :=
    mul_nonneg (sub_nonneg.2 hwv) (by positivity)
  set σ := locTime G VL VR ζ B v N ω
  by_cases hle : σ ≤ hitG G VL VR ζ w ω
  · rw [min_eq_right hle, intervalIntegral.integral_same, abs_zero]; exact hC
  rw [not_le] at hle
  rw [min_eq_left hle.le]
  by_cases hω : ω ∈ G
  · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
    have hσv : σ ≤ hitG G VL VR ζ v ω := locTime_le_hitG v N ω
    simp only [hitG, hω, ↓reduceIte] at hle hσv
    obtain ⟨u₂, hwu, huv, heq⟩ := near_integral_itoGen_angleObs_upTo he hκ' hρL hρR hP hBc hw hle hσv n
    simp only [coordG, brownG, densG, hitG, hω, ↓reduceIte]
    rw [heq]
    refine (abs_integral_gen_le κ _ _ n (near_logAngle_mem he hκ' hρL hρR hP hBc) hwu).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exfalso
    have := locTime_le_hitG (G := G) (VL := VL) (VR := VR) (ζ := ζ) (B := B) v N ω
    simp only [hitG, hω, ↓reduceIte] at this hle
    exact absurd (lt_of_lt_of_le hle this) (lt_irrefl 0)

/-! #### The martingale increment between `τ_w ∧ σ_N` and `σ_N` -/

include hρL hρR hgood in
theorem hitG_le_bound_near (u : ℝ) (ω : Ω) : hitG G VL VR ζ u ω ≤ Real.toNNReal (exp u ^ 2 / 8) := by
  by_cases hω : ω ∈ G
  · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
    simp only [hitG, hω, ↓reduceIte]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    have := near_eight_mul_hitTime_le he hκ' hρL hρR hP hBc u
    linarith
  · simp only [hitG, hω, ↓reduceIte]; exact zero_le

include hρL hρR hgood in
theorem angleMart_sub_near {v c : ℝ} (hc : 0 < c) (n : ℕ) {σ : Ω → ℝ≥0}
    (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω) (ω : Ω) {t₁ t₂ : ℝ≥0} (h1 : t₁ ≤ σ ω)
    (h2 : σ ω ≤ t₂) :
    angleMart κ c n ρL ρR G W VL VR B σ t₂ ω - angleMart κ c n ρL ρR G W VL VR B σ t₁ ω =
      angleObs κ c n (coordG κ G W VL VR B (σ ω) ω, brownG G B (σ ω) ω) -
        angleObs κ c n (coordG κ G W VL VR B t₁ ω, brownG G B t₁ ω) -
        ∫ s in (t₁ : ℝ)..(σ ω : ℝ), Ito.itoGen (angleObs κ c n)
          (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω) (densG ρL ρR G W VL VR s ω) := by
  have hint := intervalIntegrable_itoGen_angleG_near hρL hρR hgood (W := W) (B := B) (κ := κ) hc n
    hσhit ω
  have hint1 : IntervalIntegrable (fun s => Ito.itoGen (angleObs κ c n)
      (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω) (densG ρL ρR G W VL VR s ω))
      volume 0 (t₁ : ℝ) :=
    hint.mono_set (by
      rw [uIcc_of_le t₁.coe_nonneg, uIcc_of_le (σ ω).coe_nonneg]
      exact Icc_subset_Icc le_rfl (by exact_mod_cast h1))
  simp only [angleMart, min_eq_right h2, min_eq_left h1]
  rw [← intervalIntegral.integral_interval_sub_left hint hint1]
  ring

include hρL hρR hgood in
/-- The increment is bounded uniformly in `N` and `ω`. -/
theorem abs_angleMart_sub_le_near {w v : ℝ} (hw : log e ≤ w) (hwv : w ≤ v) (n N : ℕ) (ω : Ω) {T : ℝ≥0}
    (hT : locTime G VL VR ζ B v N ω ≤ T) :
    |angleMart κ (exp w) n ρL ρR G W VL VR B (locTime G VL VR ζ B v N) T ω -
      angleMart κ (exp w) n ρL ρR G W VL VR B (locTime G VL VR ζ B v N)
        (min (hitG G VL VR ζ w ω) (locTime G VL VR ζ B v N ω)) ω| ≤
      2 ^ n + 2 ^ n +
        (v - w) * (|Jacobi.dcoef κ (ρL 0 + 2) n| + |Jacobi.ccoef κ (ρL 0 + 2) (ρR 0 + 2) n|) := by
  have hσhit : ∀ ω, locTime G VL VR ζ B v N ω ≤ hitG G VL VR ζ v ω := locTime_le_hitG v N
  have hv := hw.trans hwv
  rw [angleMart_sub_near hρL hρR hgood (exp_pos w) n hσhit ω (min_le_right _ _) hT]
  have h1 := abs_angleObs_coordG_le_near hρL hρR hgood hv (W := W) (B := B) (κ := κ) (exp_pos w) n
    (hσhit ω)
  have h2 := abs_angleObs_coordG_le_near hρL hρR hgood hv (W := W) (B := B) (κ := κ) (exp_pos w) n
    ((min_le_right (hitG G VL VR ζ w ω) _).trans (hσhit ω))
  have h3 := abs_integral_itoGen_angleG_le_near hρL hρR hgood (W := W) (B := B) hw hwv n N ω
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)

include hρL hρR hgood in
theorem hitG_mono_near {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (ω : Ω) : hitG G VL VR ζ u₁ ω ≤ hitG G VL VR ζ u₂ ω := by
  by_cases hω : ω ∈ G
  · obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
    simp only [hitG, hω, ↓reduceIte]
    exact near_hitTime_mono he hκ' hρL hρR hP hBc hu
  · simp only [hitG, hω, ↓reduceIte]; exact le_rfl

include hρL hρR hgood in
/-- **On a good path the increment is the Jacobi martingale-problem increment** of the angle. -/
theorem increment_eq_of_good_near {w v : ℝ} (hw : log e ≤ w) (hwv : w ≤ v) (n : ℕ) {ω : Ω} (hω : ω ∈ G) :
    angleObs κ (exp w) n (coordG κ G W VL VR B (hitG G VL VR ζ v ω) ω,
        brownG G B (hitG G VL VR ζ v ω) ω) -
      angleObs κ (exp w) n (coordG κ G W VL VR B (hitG G VL VR ζ w ω) ω,
        brownG G B (hitG G VL VR ζ w ω) ω) -
      ∫ s in (hitG G VL VR ζ w ω : ℝ)..(hitG G VL VR ζ v ω : ℝ), Ito.itoGen (angleObs κ (exp w) n)
        (coordG κ G W VL VR B s.toNNReal ω, brownG G B s.toNNReal ω) (densG ρL ρR G W VL VR s ω) =
    angleG G W VL VR ζ v ω ^ n - angleG G W VL VR ζ w ω ^ n -
      ∫ x in w..v, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n) (angleG G W VL VR ζ x ω) := by
  obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
  have hv := hw.trans hwv
  have hcv : exp w / 2 ≤ exp v := by linarith [exp_le_exp.2 hwv, exp_pos w]
  have hcw : exp w / 2 ≤ exp w := by linarith [exp_pos w]
  simp only [coordG, brownG, densG, hitG, angleG, hω, ↓reduceIte]
  rw [near_angleObs_hitTime he hκ' hρL hρR hP hBc (exp_pos w) n (u := v) hv hcv,
    near_angleObs_hitTime he hκ' hρL hρR hP hBc (exp_pos w) n (u := w) hw hcw,
    near_integral_itoGen_angleObs he hκ' hρL hρR hP hBc hw hwv n]

include hE hρL hρR hGm hGc hgood in
theorem isStronglyProgressive_angleFac_near {v c : ℝ} (hc : 0 < c) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (Ito.nullAugmented 𝓕 P) fun ω => (σ ω : WithTop ℝ≥0))
    (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω) :
    IsStronglyProgressive (Ito.nullAugmented 𝓕 P) (angleFac κ c G W VL VR B σ) := by
  refine isStronglyProgressive_of_rightContinuous (fun t => ?_) (fun ω t => ?_)
  · exact ((contDiff_angleObs κ hc 1).continuous.measurable.comp
      ((measurable_coordG_stopped_near hE hρL hρR hGm hGc hgood hσ hσhit t).prodMk
        (measurable_brownG_stopped_near hE hGm hGc hgood hσ t))).stronglyMeasurable
  · exact (((contDiff_angleObs κ hc 1).continuous.comp
      ((continuous_coordG_stopped_near hρL hρR hgood hσhit ω).prodMk
        ((continuous_brownG_near hgood ω).comp (continuous_id.min continuous_const))))).continuousWithinAt

include hρL hρR hgood in
theorem abs_angleFac_le_near {v c : ℝ} (hv : log e ≤ v) (hc : 0 < c) {σ : Ω → ℝ≥0} (hσhit : ∀ ω, σ ω ≤ hitG G VL VR ζ v ω)
    (t : ℝ≥0) (ω : Ω) : |angleFac κ c G W VL VR B σ t ω| ≤ 2 := by
  have := abs_angleObs_coordG_le_near hρL hρR hgood hv (W := W) (B := B) (κ := κ) hc 1
    ((min_le_right t (σ ω)).trans (hσhit ω))
  rw [pow_one] at this
  exact this

include hρL hρR hgood in
theorem angleObs_hitG_eq_near {c : ℝ} (hc : 0 < c) (n : ℕ) {u : ℝ} (hu : log e ≤ u) (hcu : c / 2 ≤ exp u) {ω : Ω}
    (hω : ω ∈ G) :
    angleObs κ c n (coordG κ G W VL VR B (hitG G VL VR ζ u ω) ω, brownG G B (hitG G VL VR ζ u ω) ω) =
      angleG G W VL VR ζ u ω ^ n := by
  obtain ⟨hP, hBc, -, he, hκ'⟩ := hgood ω hω
  simp only [coordG, brownG, hitG, angleG, hω, ↓reduceIte]
  exact near_angleObs_hitTime he hκ' hρL hρR hP hBc hc n hu hcu

include hE hρL hρR hGm hGc hgood in
/-- **The martingale-problem identity** of `IsJacobiMP` for the modified angle. -/
theorem integral_jacobiIncrement_eq_zero_near {m : ℕ} (s : Fin m → ℝ) (k : Fin m → ℕ)
    (n : ℕ) {w v : ℝ} (hw : log e ≤ w) (hs : ∀ i, log e ≤ s i) (hsw : ∀ i, s i ≤ w) (hwv : w ≤ v) :
    ∫ ω, (∏ i, angleG G W VL VR ζ (s i) ω ^ k i) *
      (angleG G W VL VR ζ v ω ^ n - angleG G W VL VR ζ w ω ^ n -
        ∫ x in w..v, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
          (angleG G W VL VR ζ x ω)) ∂P = 0 := by
  have hP : IsProbabilityMeasure P := hE.1.isProbabilityMeasure'
  have hv := hw.trans hwv
  set 𝓖 := Ito.nullAugmented 𝓕 P
  set c' : ℝ := exp (-(∑ i, |s i|)) with hc'
  have hc'pos : 0 < c' := exp_pos _
  have hc'le : ∀ i, c' / 2 ≤ exp (s i) := fun i => by
    have h1 : |s i| ≤ ∑ j, |s j| :=
      Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : -(∑ j, |s j|) ≤ s i := by linarith [neg_abs_le (s i)]
    have := exp_le_exp.2 h2
    linarith [exp_pos (-(∑ j, |s j|))]
  set σ : ℕ → Ω → ℝ≥0 := fun N => locTime G VL VR ζ B v N with hσdef
  set T : ℝ≥0 := Real.toNNReal (exp v ^ 2 / 8) with hTdef
  have hσhit : ∀ N ω, σ N ω ≤ hitG G VL VR ζ v ω := fun N => locTime_le_hitG v N
  have hσT : ∀ N ω, σ N ω ≤ T := fun N ω =>
    (hσhit N ω).trans (hitG_le_bound_near hρL hρR hgood v ω)
  have hσst : ∀ N, IsStoppingTime 𝓖 fun ω => (σ N ω : WithTop ℝ≥0) := fun N =>
    isStoppingTime_locTime_near hE hρL hρR hGm hGc hgood v N
  set M : ℕ → ℝ≥0 → Ω → ℝ := fun N => angleMart κ (exp w) n ρL ρR G W VL VR B (σ N) with hMdef
  have hM : ∀ N, Martingale (M N) 𝓖 P := fun N =>
    martingale_angle_near hE hρL hρR hGm hGc hgood v hv (exp_pos w) n N
  have hMc : ∀ N ω, Continuous fun t => M N t ω := fun N ω =>
    continuous_martingale_angle_near hρL hρR hgood v (exp_pos w) n N ω
  set r : ℕ → Ω → ℝ≥0 := fun N ω => min (hitG G VL VR ζ w ω) (σ N ω) with hrdef
  have hr : ∀ N, IsStoppingTime 𝓖 fun ω => (r N ω : WithTop ℝ≥0) := fun N => by
    simp_rw [hrdef, WithTop.coe_min]
    exact (isStoppingTime_hitG_near hE hρL hρR hGm hGc hgood w).min (hσst N)
  -- the bounded factor
  set Z : ℕ → Ω → ℝ := fun N ω => ∏ i, angleFac κ c' G W VL VR B (σ N)
    (min (hitG G VL VR ζ (s i) ω) (σ N ω)) ω ^ k i with hZdef
  have hZm : ∀ N, StronglyMeasurable[(hr N).measurableSpace] (Z N) := by
    intro N
    have hprog := isStronglyProgressive_angleFac_near hE hρL hρR hGm hGc hgood hc'pos (hσst N)
      (hσhit N)
    have hfac : ∀ i, Measurable[(hr N).measurableSpace] fun ω => angleFac κ c' G W VL VR B (σ N)
        (min (hitG G VL VR ζ (s i) ω) (σ N ω)) ω := by
      intro i
      have hτ : IsStoppingTime 𝓖 fun ω =>
          ((min (hitG G VL VR ζ (s i) ω) (σ N ω) : ℝ≥0) : WithTop ℝ≥0) := by
        simp_rw [WithTop.coe_min]
        exact (isStoppingTime_hitG_near hE hρL hρR hGm hGc hgood (s i)).min (hσst N)
      have h1 := measurable_stoppedValue hprog hτ
      rw [stoppedValue_coe] at h1
      refine h1.mono (hτ.measurableSpace_mono (hr N) fun ω => ?_) le_rfl
      exact WithTop.coe_le_coe.2 (min_le_min_right _ (hitG_mono_near hρL hρR hgood (hsw i) ω))
    exact (Finset.measurable_prod _ fun i _ => (hfac i).pow_const (k i)).stronglyMeasurable
  have hZb : ∀ N ω, |Z N ω| ≤ 2 ^ (∑ i, k i) := by
    intro N ω
    simp only [hZdef]
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_angleFac_le_near hρL hρR hgood hv hc'pos (hσhit N) _ ω) _
  -- optional sampling: each approximating integral vanishes
  have h0 : ∀ N, ∫ ω, Z N ω * (M N T ω - M N (r N ω) ω) ∂P = 0 := fun N => by
    have := integral_mul_sub_stoppedValue_eq_zero (hM N) (hMc N) (hr N) (T := T)
      (fun ω => WithTop.coe_le_coe.2 ((min_le_right _ _).trans (hσT N ω))) (hZm N) (hZb N)
    rwa [stoppedValue_coe] at this
  -- domination
  set Cg := |Jacobi.dcoef κ (ρL 0 + 2) n| + |Jacobi.ccoef κ (ρL 0 + 2) (ρR 0 + 2) n|
  set Cb : ℝ := 2 ^ (∑ i, k i) * (2 ^ n + 2 ^ n + (v - w) * Cg)
  have hbound : ∀ N ω, ‖Z N ω * (M N T ω - M N (r N ω) ω)‖ ≤ Cb := by
    intro N ω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hZb N ω)
      (abs_angleMart_sub_le_near hρL hρR hgood hw hwv n N ω (hσT N ω)) (abs_nonneg _)
      (by positivity)
  have hmeas : ∀ N, AEStronglyMeasurable (fun ω => Z N ω * (M N T ω - M N (r N ω) ω)) P := by
    intro N
    have hZ : AEStronglyMeasurable (Z N) P :=
      ((hZm N).mono (hr N).measurableSpace_le).aestronglyMeasurable
    have hMT : AEStronglyMeasurable (M N T) P := (((hM N).1 T).mono (𝓖.le T)).aestronglyMeasurable
    have hprog := isStronglyProgressive_of_rightContinuous (hM N).1
      (fun ω t => (hMc N ω).continuousWithinAt)
    have hMr := (measurable_stoppedValue hprog (hr N)).mono (hr N).measurableSpace_le le_rfl
    rw [stoppedValue_coe] at hMr
    exact hZ.mul (hMT.sub (hMr.aestronglyMeasurable (μ := P)))
  -- the limit on the good event
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => Z N ω * (M N T ω - M N (r N ω) ω)) atTop
      (𝓝 ((∏ i, angleG G W VL VR ζ (s i) ω ^ k i) *
        (angleG G W VL VR ζ v ω ^ n - angleG G W VL VR ζ w ω ^ n -
          ∫ x in w..v, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
            (angleG G W VL VR ζ x ω)))) := by
    filter_upwards [show ∀ᵐ ω ∂P, ω ∈ G from by rw [ae_iff]; exact hGc] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_locTime_eq_near hgood v ω] with N hN
    have hN' : σ N ω = hitG G VL VR ζ v ω := hN
    have hwv' := hitG_mono_near hρL hρR hgood hwv ω
    have hrN : r N ω = hitG G VL VR ζ w ω := by simp only [hrdef, hN', min_eq_left hwv']
    have hinc : M N T ω - M N (r N ω) ω =
        angleG G W VL VR ζ v ω ^ n - angleG G W VL VR ζ w ω ^ n -
          ∫ x in w..v, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
            (angleG G W VL VR ζ x ω) := by
      simp only [hMdef]
      rw [angleMart_sub_near hρL hρR hgood (exp_pos w) n (hσhit N) ω (min_le_right _ _) (hσT N ω)]
      rw [show r N ω = min (hitG G VL VR ζ w ω) (σ N ω) from rfl] at hrN
      rw [hrN, hN']
      exact increment_eq_of_good_near hρL hρR hgood hw hwv n hω
    have hZN : Z N ω = ∏ i, angleG G W VL VR ζ (s i) ω ^ k i := by
      simp only [hZdef, angleFac]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hle : hitG G VL VR ζ (s i) ω ≤ σ N ω :=
        hN' ▸ hitG_mono_near hρL hρR hgood ((hsw i).trans hwv) ω
      rw [min_eq_left hle, min_eq_left hle, angleObs_hitG_eq_near hρL hρR hgood hc'pos 1 (hs i) (hc'le i) hω,
        pow_one]
    rw [hZN, hinc]
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => Cb) hmeas (integrable_const Cb)
    (fun N => ae_of_all _ (hbound N)) hlim
  simp only [h0] at hDCT
  exact tendsto_nhds_unique hDCT tendsto_const_nhds

include hE in
/-- A measurable full-measure event of good paths. -/
theorem exists_good_near (he : 0 < e) (hκ : 0 < κ) : ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧
    ∀ ω ∈ G, IsGoodNear κ e ρL ρR W VL VR B ζ ω := by
  have hae : ∀ᵐ ω ∂P, IsGoodNear κ e ρL ρR W VL VR B ζ ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, hE.1.1.eval_zero_ae_eq_zero] with ω h1 h2 h3
    exact ⟨h1, h2, h3, he, hκ⟩
  refine ⟨(toMeasurable P {ω | ¬ IsGoodNear κ e ρL ρR W VL VR B ζ ω})ᶜ,
    (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hae
  · by_contra h; exact hω (subset_toMeasurable _ _ h)

end Process

/-- **The angle of an evolution with marks `(0⁻, e)` is a Jacobi diffusion after the time `log e`**,
started from `0`: it agrees almost surely, at all levels, with a process solving `IsJacobiFrom`. -/
theorem exists_isJacobiFrom_logAngle {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ (fun _ => 0) (fun _ => e) ρL ρR P 𝓕 W VL VR B ζ)
    (he : 0 < e) (hκ : 0 < κ) (hρL : -2 < ρL 0) (hρR : -2 < ρR 0) :
    ∃ U : ℝ → Ω → ℝ, IsJacobiFrom κ (ρL 0 + 2) (ρR 0 + 2) P U (log e) ∧
      (∀ u ≤ log e, ∀ ω, U u ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ u, U u ω = logAngle (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (ζ ω) u := by
  obtain ⟨G, hGm, hGc, hgood⟩ := exists_good_near hE he hκ
  refine ⟨angleG G W VL VR ζ, ⟨fun u ω => ?_, fun ω => ?_,
    measurable_angleG_near hE hρL hρR hGm hGc hgood, fun m s k n w v hw hs hwv => ?_⟩,
    fun u hu ω => ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · obtain ⟨hP, hBc, -⟩ := hgood ω hω
      simp only [angleG, hω, ↓reduceIte]
      exact near_logAngle_mem he hκ hρL hρR hP hBc u
    · simp only [angleG, hω, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases hω : ω ∈ G
    · obtain ⟨hP, hBc, -⟩ := hgood ω hω
      simp only [angleG, hω, ↓reduceIte]
      exact near_continuous_logAngle he hκ hρL hρR hP hBc
    · simp only [angleG, hω, ↓reduceIte]; exact continuous_const
  · exact integral_jacobiIncrement_eq_zero_near hE hρL hρR hGm hGc hgood s k n hw
      (fun i => (hs i).1) (fun i => (hs i).2) hwv
  · by_cases hω : ω ∈ G
    · simp only [angleG, hω, ↓reduceIte]
      exact near_logAngle_of_le he hρL hρR (hgood ω hω).1 hu
    · simp only [angleG, hω, ↓reduceIte]
  · filter_upwards [show ∀ᵐ ω ∂P, ω ∈ G from by rw [ae_iff]; exact hGc] with ω hω u
    simp only [angleG, hω, ↓reduceIte]

end IGBlueprint.Lib.N8_2NearBridge
