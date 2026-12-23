import IGBlueprint.Lib.N48_3FinLbc
import IGBlueprint.Lib.N44_2FinGlo

/-!
# Node 48.3, `StageStep`: the label laws with an integer mass at the edges

`LawN`: the law `Law` of node 44.2 with an additional mass `n p` at the edges, where nothing is known about the integer `n`.
The conditional moments at every random time are as for `Law`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_2Fin IGBlueprint.Lib.N29_4Fin InteractingSLE

section det
variable {a : HalfPath} {t : ℝ≥0} {q b W e : ℝ} {w : Word} {φ ψ : HTest}

/-- The tested force mean. -/
def Fe (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (W e : ℝ) (φ : HTest) : ℝ := ∫ z, a.forceMean q w b t W e z * φ z

theorem fe_smul (l : ℝ) (φ : HTest) : Fe a q w b t W e (l • φ) = l * Fe a q w b t W e φ := by
  unfold Fe
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * (l * φ z) = _
  ring

theorem fe_int (ha : a.valid) (hs : a.survives φ t) : Integrable fun z => a.forceMean q w b t W e z * φ z := by
  have hc := Nz_space (q := q) (w := w) (b := b) (e := e) ha t W
  have hO : IsOpen (QuantumZipper.H \ Kf a t) := (hull ha t).isOpen
  have hs' : tsupport φ ⊆ QuantumZipper.H \ Kf a t := by
    have : tsupport φ ⊆ a.exterior t := hs
    rwa [ext_eq ha] at this
  have h1 : Continuous fun z => Nz a q w b t W e z * φ z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact ((hc z (hs' hz)).continuousAt (hO.mem_nhds (hs' hz))).mul φ.contDiff.continuous.continuousAt
    · have h2 : ∀ᶠ y in 𝓝 z, Nz a q w b t W e y * φ y = 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => hy.symm)
  refine (h1.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).congr (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [forceMean_eq ha q w b _ e (hs hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem fe_add (ha : a.valid) (hs : a.survives φ t) (hs' : a.survives ψ t) :
    Fe a q w b t W e (φ + ψ) = Fe a q w b t W e φ + Fe a q w b t W e ψ := by
  unfold Fe
  rw [← integral_add (fe_int ha hs) (fe_int ha hs')]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * (φ z + ψ z) = _
  ring

theorem fe_tst (ha : a.valid) {z : ℂ} (h : closedBall z 1 ⊆ (hWin : Set ℂ)) (hz : closedBall z 1 ⊆ a.exterior t) :
    Fe a q w b t W e (tst z h) = Nz a q w b t W e z * N29_4Fin.mass := integral_mean ha q w b W e h hz

/-- At capacity `0` the mass at the edges has no effect. -/
theorem nz_shift (ha : a.valid) {e' : ℝ} (h : 0 < a.cap t → e = e') (W : ℝ) (z : ℂ) : Nz a q w b t W e z = Nz a q w b t W e' z := by
  rcases eq_or_ne (a.cap t) 0 with h1 | h1
  · exact Nz_flat ha h1 _ _
  · rw [h (pos_iff_ne_zero.2 h1)]

end det

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **The field given the past of the path at the observed times**, with an integer multiple of `p` at the edges. -/
structure LawN (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (q : ℝ) (w : Word) (b p : ℝ)
    (f : Ω → HField) (W : ℕ → Ω → ℝ) (n : ℕ → Ω → ℤ) : Prop where
  lab : Lab P 𝒢 B τ X
  gff : ∃ μ, GFF P f μ
  wm : ∀ i, Measurable[𝒢 i] ((B i).indicator (W i))
  nm : ∀ i, Measurable[𝒢 i] ((B i).indicator fun ω => (n i ω : ℝ) * p)
  mem : ∀ i ω, ω ∈ B i → W i ω ∈ Icc ((X ω).edge .left (τ i ω)) ((X ω).edge .right (τ i ω))
  law : ∀ i (φ : HTest), ∀ᵐ ω ∂P, ω ∈ B i → (X ω).survives φ (τ i ω) →
    condExp (𝒢 i) P (fun ω => cis (f ω φ)) ω = charGaussian (Fe (X ω) q w b (τ i ω) (W i ω) (n i ω * p) φ) (greenCov ((X ω).exterior (τ i ω)) φ φ)

variable {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {q b p : ℝ} {w : Word}
  {f : Ω → HField} {W : ℕ → Ω → ℝ} {n : ℕ → Ω → ℤ} {S : Ω → ℝ≥0}

section
variable (h : LawN P 𝒢 B τ X q w b p f W n)
include h

theorem LawN.two [IsProbabilityMeasure P] (φ : HTest) : MemLp (fun ω => f ω φ) 2 P := by
  obtain ⟨μ, hμ⟩ := h.gff; exact N29_8Fin.memLp_gff hμ φ

theorem LawN.kn (i : ℕ) (φ : HTest) : Kn P (𝒢 i) (B i ∩ {ω | (X ω).survives φ (τ i ω)}) (fun ω => f ω φ) (fun ω => Fe (X ω) q w b (τ i ω) (W i ω) (n i ω * p) φ)
    fun ω => greenCov ((X ω).exterior (τ i ω)) φ φ := fun l => by
  have h1 := h.law i (l • φ)
  simp only [map_smul, smul_eq_mul] at h1
  refine h1.mono fun ω h2 hω => ?_
  rw [h2 hω.1 (N29_8Fin.surv_smul hω.2 l), fe_smul, gr_smul (h.lab.val ω)]

/-- Every tested mean of a high bump is continuous along the path. -/
theorem LawN.high [IsProbabilityMeasure P] (k : ℕ) (hk : (50 : ℝ) ≤ k) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun r => Y r ω) ∧
    ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ (k : ℝ) / 50) →
      Y ((X ω).cap (τ i ω)) ω = Nz (X ω) q w b (τ i ω) (W i ω) (n i ω * p) (((k : ℝ) : ℂ) * Complex.I) * N29_4Fin.mass := by
  set z : ℂ := ((k : ℝ) : ℂ) * Complex.I with hz
  have hi : z.im = k := by simp [hz]
  have hbw := ball_win (z := z) (by linarith)
  have hE : ∀ i ω, (∀ s ≤ τ i ω, ‖(X ω).η s‖ < z.im / 49) → closedBall z 1 ⊆ (X ω).exterior (τ i ω) := fun i ω h1 =>
    ball_ext (h.lab.val ω) (M := z.im / 49) (by linarith) (fun s hs => (h1 s hs).le) (by linarith)
  obtain ⟨Y, hY, hY'⟩ := label_cont' h.lab (z := z) (by linarith) (h.two (tst z hbw))
    (M := fun i ω => Nz (X ω) q w b (τ i ω) (W i ω) (n i ω * p) z * N29_4Fin.mass)
    (fun i => ((h.kn i (tst z hbw)).mono fun ω hω => ⟨hω.1, tst_survives hbw (hE i ω hω.2)⟩).congr
      (ae_of_all _ fun ω hω => (fe_tst (h.lab.val ω) hbw (hE i ω hω.2)).symm))
  rw [hi] at hY'
  exact ⟨Y, hY, hY'⟩

/-- **The conditional law at every random time.** -/
theorem LawN.at [IsProbabilityMeasure P] (hS : Stp 𝒢 B τ S) (φ : HTest) : Kn P (gs hS) {ω | (X ω).survives φ (S ω)} (fun ω => f ω φ)
    (condExp (gs hS) P fun ω => f ω φ) fun ω => greenCov ((X ω).exterior (S ω)) φ φ :=
  (Kn.lim h.lab hS (h.lab.live_surv φ.hasCompactSupport.isCompact) (h.two φ) (V := fun ω t => greenCov ((X ω).exterior t) φ φ)
    (fun ω _ ht => gr_nonneg (h.lab.val ω) ht) (fun ω t _ => gr_right (h.lab.val ω) t φ) fun i => h.kn i φ).1

theorem LawN.sq [IsProbabilityMeasure P] (hS : Stp 𝒢 B τ S) (φ : HTest) : ∀ᵐ ω ∂P, (X ω).survives φ (S ω) →
    condExp (gs hS) P (fun ω => f ω φ ^ 2) ω = condExp (gs hS) P (fun ω => f ω φ) ω ^ 2 + greenCov ((X ω).exterior (S ω)) φ φ :=
  ((h.at hS φ).mean (h.lab.gs_le hS) ((h.lab.live_surv φ.hasCompactSupport.isCompact).seen h.lab hS) (h.two φ)
    fun ω hω => gr_nonneg (h.lab.val ω) hω).2

/-- **The conditional covariance at every random time.** -/
theorem LawN.cov [IsProbabilityMeasure P] (hS : Stp 𝒢 B τ S) (φ ψ : HTest) : ∀ᵐ ω ∂P, (X ω).survives φ (S ω) → (X ω).survives ψ (S ω) →
    condExp (gs hS) P (fun ω => f ω φ * f ω ψ) ω = condExp (gs hS) P (fun ω => f ω φ) ω * condExp (gs hS) P (fun ω => f ω ψ) ω +
      greenCov ((X ω).exterior (S ω)) φ ψ := by
  have i1 := (h.two φ).integrable one_le_two
  have i2 := (h.two ψ).integrable one_le_two
  have i3 := (h.two φ).integrable_sq
  have i4 := (h.two ψ).integrable_sq
  have i5 : Integrable (fun ω => f ω φ * f ω ψ) P := (h.two φ).integrable_mul (h.two ψ)
  have e1 : (fun ω => f ω (φ + ψ)) = (fun ω => f ω φ) + fun ω => f ω ψ := by funext ω; simp
  have e2 : (fun ω => f ω (φ + ψ) ^ 2) = ((fun ω => f ω φ ^ 2) + fun ω => f ω ψ ^ 2) + (2 : ℝ) • fun ω => f ω φ * f ω ψ := by
    funext ω; simp; ring
  have h3 := h.sq hS (φ + ψ)
  rw [e1, e2] at h3
  filter_upwards [h.sq hS φ, h.sq hS ψ, h3, condExp_add i1 i2 (gs hS), condExp_add (i3.add i4) (i5.smul (2 : ℝ)) (gs hS),
    condExp_add i3 i4 (gs hS), condExp_smul (2 : ℝ) (fun ω => f ω φ * f ω ψ) (gs hS)] with ω h4 h5 h6 h7 h8 h9 h10 hs hs'
  have h11 := h6 (N29_8Fin.surv_add hs hs')
  rw [h7, h8, Pi.add_apply, Pi.add_apply, h9, h10, Pi.add_apply, Pi.smul_apply, h4 hs, h5 hs', gr_add (h.lab.val ω), smul_eq_mul] at h11
  linarith

theorem LawN.adapted (t : ℝ≥0) : Measurable[labF h.lab t] fun ω => (X ω).η t := fun C hC i => by
  have h1 := @MeasurableSet.inter _ (𝒢 i) _ _ (h.lab.path i t hC) (h.lab.const t i)
  convert h1 using 1
  ext ω
  simp only [mem_inter_iff, mem_preimage]
  refine and_congr_left fun hω => ?_
  rw [indicator_of_mem hω.1, min_eq_left (le_of_lt hω.2)]

end

end IGBlueprint.Lib.N48_3Fin
