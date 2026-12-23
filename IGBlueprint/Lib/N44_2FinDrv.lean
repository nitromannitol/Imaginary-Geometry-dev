import IGBlueprint.Lib.N44_2FinMod
import IGBlueprint.Lib.N29_8FinEn
import IGBlueprint.Lib.N29_8FinGlob

/-!
# Node 44.2, step `EdgeStep`: the continuous driver

`Law`: at countably many observed times the field given the past of the path is a zero boundary field with the force mean of the node.
`Law.driver`: the coefficients at the observed times are the values of one continuous driver.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE

section det
variable {a : HalfPath} {t : ℝ≥0} {q b W : ℝ} {w : Word} {φ ψ : HTest}

/-- The tested force mean. -/
def Fm (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (W : ℝ) (φ : HTest) : ℝ := ∫ z, a.forceMean q w b t W 0 z * φ z

theorem fm_smul (l : ℝ) (φ : HTest) : Fm a q w b t W (l • φ) = l * Fm a q w b t W φ := by
  unfold Fm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * (l * φ z) = _
  ring

theorem fm_int (ha : a.valid) (hs : a.survives φ t) : Integrable fun z => a.forceMean q w b t W 0 z * φ z := by
  have hc := Nz_space (q := q) (w := w) (b := b) (e := 0) ha t W
  have hO : IsOpen (QuantumZipper.H \ Kf a t) := (hull ha t).isOpen
  have hs' : tsupport φ ⊆ QuantumZipper.H \ Kf a t := by
    have : tsupport φ ⊆ a.exterior t := hs
    rwa [ext_eq ha] at this
  have h1 : Continuous fun z => Nz a q w b t W 0 z * φ z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact ((hc z (hs' hz)).continuousAt (hO.mem_nhds (hs' hz))).mul φ.contDiff.continuous.continuousAt
    · have h2 : ∀ᶠ y in 𝓝 z, Nz a q w b t W 0 y * φ y = 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => hy.symm)
  refine (h1.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).congr (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [forceMean_eq ha q w b _ 0 (hs hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem fm_add (ha : a.valid) (hs : a.survives φ t) (hs' : a.survives ψ t) :
    Fm a q w b t W (φ + ψ) = Fm a q w b t W φ + Fm a q w b t W ψ := by
  unfold Fm
  rw [← integral_add (fm_int ha hs) (fm_int ha hs')]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * (φ z + ψ z) = _
  ring

theorem ext_win (ha : a.valid) (t : ℝ≥0) : (⟨a.exterior t, isOpen_ext ha t⟩ : Window) ≤ hWin := ext_sub ha t

theorem gr_smul (ha : a.valid) (l : ℝ) : greenCov (a.exterior t) (l • φ : HTest) (l • φ : HTest) = l ^ 2 * greenCov (a.exterior t) φ φ := by
  have h1 := ext_win ha t
  have h2 := N26_1Fin.greenCov_smul_left N29_8Fin.adm h1 l φ (l • φ)
  have h3 := N26_1Fin.greenCov_smul_left N29_8Fin.adm h1 l φ φ
  rw [N26_1Fin.greenCov_comm N29_8Fin.adm h1 φ (l • φ), h3] at h2
  exact h2.trans (by ring_nf; rfl)

theorem gr_add (ha : a.valid) : greenCov (a.exterior t) (φ + ψ : HTest) (φ + ψ : HTest) =
    greenCov (a.exterior t) φ φ + greenCov (a.exterior t) ψ ψ + 2 * greenCov (a.exterior t) φ ψ := by
  have h2 := N26_1Fin.greenCov_quad N29_8Fin.adm (ext_win ha t) 1 φ ψ
  rw [one_smul] at h2
  refine h2.trans ?_
  show 1 ^ 2 * greenCov (a.exterior t) φ φ + 2 * 1 * greenCov (a.exterior t) φ ψ + greenCov (a.exterior t) ψ ψ = _
  ring

theorem gr_nonneg (ha : a.valid) (hs : a.survives φ t) : 0 ≤ greenCov (a.exterior t) φ φ :=
  N29_8Fin.green_nonneg (isOpen_ext ha t) (ext_sub ha t) φ hs

theorem fm_tst (ha : a.valid) {z : ℂ} (h : closedBall z 1 ⊆ (hWin : Set ℂ)) (hz : closedBall z 1 ⊆ a.exterior t) :
    Fm a q w b t W (tst z h) = Nz a q w b t W 0 z * N29_4Fin.mass := integral_mean ha q w b W 0 h hz

theorem im_k (k : ℕ) : (((k : ℝ) : ℂ) * Complex.I).im = k := by simp

theorem bump_mid (z : ℂ) : 0 < GFF.bumpFun z 1 z := by
  unfold GFF.bumpFun LQGMetric.GM.radProf
  simp only [sub_self, zero_div, norm_zero, expNegInvGlue]
  rw [ite_eq_right (by norm_num)]; positivity

end det

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **The field given the past of the path at countably many observed times.** -/
structure Law (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (q : ℝ) (w : Word) (b : ℝ)
    (f : Ω → HField) (W : ℕ → Ω → ℝ) : Prop where
  lab : Lab P 𝒢 B τ X
  gff : ∃ μ, GFF P f μ
  wm : ∀ i, Measurable[𝒢 i] ((B i).indicator (W i))
  mem : ∀ i ω, ω ∈ B i → W i ω ∈ Icc ((X ω).edge .left (τ i ω)) ((X ω).edge .right (τ i ω))
  law : ∀ i (φ : HTest), ∀ᵐ ω ∂P, ω ∈ B i → (X ω).survives φ (τ i ω) →
    condExp (𝒢 i) P (fun ω => cis (f ω φ)) ω = charGaussian (Fm (X ω) q w b (τ i ω) (W i ω) φ) (greenCov ((X ω).exterior (τ i ω)) φ φ)

variable {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {q b : ℝ} {w : Word}
  {f : Ω → HField} {W : ℕ → Ω → ℝ}

section
variable (h : Law P 𝒢 B τ X q w b f W)
include h

theorem Law.two [IsProbabilityMeasure P] (φ : HTest) : MemLp (fun ω => f ω φ) 2 P := by
  obtain ⟨μ, hμ⟩ := h.gff; exact N29_8Fin.memLp_gff hμ φ

theorem Law.kn (i : ℕ) (φ : HTest) : Kn P (𝒢 i) (B i ∩ {ω | (X ω).survives φ (τ i ω)}) (fun ω => f ω φ) (fun ω => Fm (X ω) q w b (τ i ω) (W i ω) φ)
    fun ω => greenCov ((X ω).exterior (τ i ω)) φ φ := fun l => by
  have h1 := h.law i (l • φ)
  simp only [map_smul, smul_eq_mul] at h1
  refine h1.mono fun ω h2 hω => ?_
  rw [h2 hω.1 (N29_8Fin.surv_smul hω.2 l), fm_smul, gr_smul (h.lab.val ω)]

/-- Every tested mean of a high bump is continuous along the path. -/
theorem Law.high [IsProbabilityMeasure P] (hq : 0 < q) (k : ℕ) (hk : (50 : ℝ) ≤ k) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun r => Y r ω) ∧
    ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ (k : ℝ) / 50) →
      Y ((X ω).cap (τ i ω)) ω = Nz (X ω) q w b (τ i ω) (W i ω) 0 (((k : ℝ) : ℂ) * Complex.I) * N29_4Fin.mass := by
  set z : ℂ := ((k : ℝ) : ℂ) * Complex.I with hz
  have hi : z.im = k := by simp [hz]
  have hbw := ball_win (z := z) (by linarith)
  have hm : 0 < N29_4Fin.mass := GFF.bumpMass_pos
  have hE : ∀ i ω, (∀ s ≤ τ i ω, ‖(X ω).η s‖ < z.im / 49) → closedBall z 1 ⊆ (X ω).exterior (τ i ω) := fun i ω h1 =>
    ball_ext (h.lab.val ω) (M := z.im / 49) (by linarith) (fun s hs => (h1 s hs).le) (by linarith)
  obtain ⟨Y, hY, hY'⟩ := label_cont h.lab (z := z) (by linarith) (h.two (tst z hbw))
    (M := fun i ω => Nz (X ω) q w b (τ i ω) (W i ω) 0 z * N29_4Fin.mass) (L := Lb q w b * N29_4Fin.mass)
    (mul_nonneg (by
      have := cc_pos hq
      unfold Lb
      have h3 : 0 ≤ ∑ i, |rr w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have := Real.pi_pos
      positivity) hm.le)
    (fun i => ((h.kn i (tst z hbw)).mono fun ω hω => ⟨hω.1, tst_survives hbw (hE i ω hω.2)⟩).congr
      (ae_of_all _ fun ω hω => (fm_tst (h.lab.val ω) hbw (hE i ω hω.2)).symm))
    (fun i ω _ h1 => by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_right (mean_le hq (h.lab.val ω) (M := z.im / 49) (by linarith) (fun s hs => (h1 s hs).le) (by linarith)) hm.le)
  rw [hi] at hY'
  exact ⟨Y, hY, hY'⟩

/-- **The continuous driver.** -/
theorem Law.driver [IsProbabilityMeasure P] (hw : w.legal) (hq : 0 < q) :
    ∃ D : Ω → (ℝ≥0 → HTest → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ), ∀ᵐ ω ∂P,
      Rd (X ω) q w b 0 (D ω).1 {t | ∃ i, ω ∈ B i ∧ τ i ω = t} (D ω).2.1 (fun _ => 0) (D ω).2.2 0 ∧
      (∀ i, ω ∈ B i → (D ω).2.2 (τ i ω) = W i ω) ∧
      ∀ t, (D ω).2.2 t ∈ Icc ((X ω).edge .left t) ((X ω).edge .right t) := by
  classical
  have key : ∀ k : ℕ, ∃ Y : ℝ≥0 → Ω → ℝ, (50 : ℝ) ≤ k → (∀ ω, Continuous fun r => Y r ω) ∧
      ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ (k : ℝ) / 50) →
        Y ((X ω).cap (τ i ω)) ω = Nz (X ω) q w b (τ i ω) (W i ω) 0 (((k : ℝ) : ℂ) * Complex.I) * N29_4Fin.mass := fun k => by
    by_cases hk : (50 : ℝ) ≤ k
    · obtain ⟨Y, hY⟩ := h.high hq k hk; exact ⟨Y, fun _ => hY⟩
    · exact ⟨fun _ _ => 0, fun h1 => absurd h1 hk⟩
  choose Y hY using key
  have hY' : ∀ᵐ ω ∂P, ∀ k : ℕ, (50 : ℝ) ≤ k → ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ (k : ℝ) / 50) →
      Y k ((X ω).cap (τ i ω)) ω = Nz (X ω) q w b (τ i ω) (W i ω) 0 (((k : ℝ) : ℂ) * Complex.I) * N29_4Fin.mass :=
    ae_all_iff.2 fun k => by
      by_cases hk : (50 : ℝ) ≤ k
      · exact (hY k hk).2.mono fun ω h1 _ => h1
      · exact ae_of_all _ fun ω h1 => absurd h1 hk
  have ex : ∀ᵐ ω ∂P, ∃ D : (ℝ≥0 → HTest → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
      Rd (X ω) q w b 0 D.1 {t | ∃ i, ω ∈ B i ∧ τ i ω = t} D.2.1 (fun _ => 0) D.2.2 0 ∧ (∀ i, ω ∈ B i → D.2.2 (τ i ω) = W i ω) ∧
      ∀ t, D.2.2 t ∈ Icc ((X ω).edge .left t) ((X ω).edge .right t) := by
    filter_upwards [hY'] with ω hω
    have ha := h.lab.val ω
    -- the coefficients and the mean field at all times
    set S : Set ℝ≥0 := {t | ∃ i, ω ∈ B i ∧ τ i ω = t} with hS
    set Wt : ℝ≥0 → ℝ := fun t => if ht : ∃ i, ω ∈ B i ∧ τ i ω = t then W ht.choose ω else 0 with hWt
    have hWi : ∀ i, ω ∈ B i → Wt (τ i ω) = W i ω := fun i hi => by
      have ht : ∃ j, ω ∈ B j ∧ τ j ω = τ i ω := ⟨i, hi, rfl⟩
      simp only [hWt, dite_eq_left ht]
      rw [h.lab.inj ω _ i ht.choose_spec.1 hi ht.choose_spec.2]
    set m : ℝ≥0 → HTest → ℝ := fun t φ => if t ∈ S then Fm (X ω) q w b t (Wt t) φ else
      if hφ : ∃ k : ℕ, ∃ hk : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ), φ = tst _ hk then Y hφ.choose ((X ω).cap t) ω else 0 with hm
    have hSd : Dense S := by
      refine dense_of_exists_between fun s t hst => ?_
      obtain ⟨i, h1, h2, h3⟩ := h.lab.dense ω s t hst
      exact ⟨τ i ω, ⟨i, h1, rfl⟩, h2, h3⟩
    have hform : ∀ t ∈ S, (X ω).formula q w b t (Wt t) 0 (m t) := fun t ht => by
      obtain ⟨i, hi, rfl⟩ := ht
      refine ⟨by rw [hWi i hi]; exact h.mem i ω hi, fun φ _ => ?_⟩
      simp only [hm, ite_eq_left (show τ i ω ∈ S from ⟨i, hi, rfl⟩)]; rfl
    have hinj : ∀ (k l : ℕ) (hk : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ))
        (hl : closedBall (((l : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ)), tst _ hk = tst _ hl → k = l := fun k l hk hl hkl => by
      by_contra hne
      have h1 : (1 : ℝ) ≤ dist (((k : ℝ) : ℂ) * Complex.I) (((l : ℝ) : ℂ) * Complex.I) := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : (1 : ℤ) ≤ |(k : ℤ) - l| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
        exact_mod_cast this
      have h2 := congrArg (fun φ : HTest => φ (((k : ℝ) : ℂ) * Complex.I)) hkl
      have h3 : GFF.bumpFun (((k : ℝ) : ℂ) * Complex.I) 1 (((k : ℝ) : ℂ) * Complex.I) = GFF.bumpFun (((l : ℝ) : ℂ) * Complex.I) 1 (((k : ℝ) : ℂ) * Complex.I) := h2
      rw [GFF.bumpFun_eq_zero one_pos h1] at h3
      exact (bump_mid _).ne' h3
    have hc : ∀ k : ℕ, HighCont (X ω) m (((k : ℝ) : ℂ) * Complex.I) := fun k T M hM0 hM hk => by
      have hk' : 50 * M ≤ (k : ℝ) := by rwa [im_k] at hk
      have hk50 : (50 : ℝ) ≤ k := by linarith
      have hbw := ball_win (z := ((k : ℝ) : ℂ) * Complex.I) (by rw [im_k]; linarith)
      have h1 : ContinuousOn (fun t => Y k ((X ω).cap t) ω / N29_4Fin.mass) (Iic T) :=
        ((((hY k hk50).1 ω).comp (cap_cont ha)).div_const _).continuousOn
      refine h1.congr fun t ht => ?_
      simp only [Mb, dite_eq_left hbw]
      congr 1
      by_cases hts : t ∈ S
      · simp only [hm, ite_eq_left hts]
        obtain ⟨i, hi, rfl⟩ := hts
        have hM' : ∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ M := fun s hs => hM s (hs.trans ht)
        rw [hω k hk50 i hi fun s hs => (hM' s hs).trans (by linarith), hWi i hi]
        exact fm_tst ha hbw (ball_ext ha hM0 hM' (by rw [im_k]; linarith))
      · have hφ : ∃ k' : ℕ, ∃ hk : closedBall (((k' : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ), tst _ hbw = tst _ hk := ⟨k, hbw, rfl⟩
        simp only [hm, ite_eq_right hts, dite_eq_left hφ]
        obtain ⟨hk1, hk2⟩ := hφ.choose_spec
        rw [← hinj _ _ hbw hk1 hk2]
    obtain ⟨h1, h2⟩ := W0_spec (et := fun _ => 0) ha hw hq hSd hform (fun _ _ => rfl) hc
    refine ⟨(m, Wt, _), ⟨h1, h2, ⟨0, by simp, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun t => ?_, hSd, fun t ht => ?_, hc⟩,
      fun i hi => (h2 _ ⟨i, hi, rfl⟩).trans (hWi i hi), mem_all ha hSd hform h1 h2⟩
    · show Abar q w b (m t) = Ap (X ω) w t (W0 (X ω) q w b (m t) t) 0
      unfold W0 Ap AA; ring
    · simpa using hform t ht
  refine ⟨fun ω => if hω : ∃ D : (ℝ≥0 → HTest → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
      Rd (X ω) q w b 0 D.1 {t | ∃ i, ω ∈ B i ∧ τ i ω = t} D.2.1 (fun _ => 0) D.2.2 0 ∧ (∀ i, ω ∈ B i → D.2.2 (τ i ω) = W i ω) ∧
      ∀ t, D.2.2 t ∈ Icc ((X ω).edge .left t) ((X ω).edge .right t) then hω.choose else (fun _ _ => 0, fun _ => 0, fun _ => 0),
    ex.mono fun ω hω => ?_⟩
  simp only [dite_eq_left hω]
  exact hω.choose_spec

end

end IGBlueprint.Lib.N44_2Fin
