import IGBlueprint.Lib.ExtYuOneWord
import IGBlueprint.Lib.ExtYuOneNear

/-!
# A mark moving to infinity

`far_ratio`, `far_der`: when the last mark of the word `(a, b, a)` at `0, 1, R` moves to infinity, the side ratios
and the side derivative at `1` converge in probability to those of the word `(a, b)` at `0, 1`, all words being
driven by the same Brownian path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM)
open IGBlueprint.Lib.N7_2Fin
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

/-- The comparison of two solutions of one force system (the step `close`). -/
def CloseS (κ : ℝ) (μ : Measure CPath) : Prop :=
  ∀ r₀ r₁ : ℝ, 0 ≤ r₀ → ∀ u v : ℝ, 0 < u → u < v → ∀ η : ℝ, 0 < η →
    ∃ (E : Set CPath) (T δ : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ 0 < T ∧ 0 < δ ∧
      ∀ c ∈ E, ∀ (p W U V Yu Yv W' U' V' Yu' Yv' : ℝ → ℝ) (x₀ x₁ u' v' : ℝ),
        Pushed (drive κ canonBM c) (fun s => r₀ / U s + r₁ / V s + p s) W → Tk W x₀ U → Tk W x₁ V →
        Tk W u' Yu → Tk W v' Yv →
        Pushed (drive κ canonBM c) (fun s => r₀ / U' s + r₁ / V' s) W' → Tk W' 0 U' → Tk W' 1 V' →
        Tk W' u Yu' → Tk W' v Yv' →
        IntervalIntegrable p volume 0 T → ∫ s in (0 : ℝ)..T, |p s| ≤ δ →
        0 ≤ x₀ → x₀ ≤ δ → |x₁ - 1| ≤ δ → |u' - u| ≤ δ → |v' - v| ≤ δ →
        ∀ t, T ≤ t → |rq U Yu Yv t - rq U' Yu' Yv' t| ≤ η ∧
          (x₀ = 0 → u' = u → |dq U Yu t - dq U' Yu' t| ≤ η)

/-- A functional of the curve along the Brownian path, zero off the good set. -/
def val (Y : CPath → Stage) (G : Set CPath) (φ : Curve → ℝ) (f : CPath) : ℝ :=
  open Classical in if f ∈ G then φ (Y f).path else 0

theorem val_of {Y : CPath → Stage} {G : Set CPath} {φ : Curve → ℝ} {f : CPath} (hf : f ∈ G) :
    val Y G φ f = φ (Y f).path := by simp [val, hf]

theorem val_mem {Y : CPath → Stage} {G : Set CPath} {φ : Curve → ℝ}
    (h : ∀ f ∈ G, φ (Y f).path ∈ Icc (0 : ℝ) 1) (f : CPath) : val Y G φ f ∈ Icc (0 : ℝ) 1 := by
  by_cases hf : f ∈ G
  · rw [val_of hf]; exact h f hf
  · simp [val, hf]

section Along

variable {n : ℕ} {p : Fin n → ℝ} {σ : Fin (n + 1) → ℝ} {k : ℝ} {a : Stage} {f : CPath}

theorem At.tk0 (h : At k p σ a f) : Tk (drR a) 0 (vj a 0) := h.tk 0

theorem At.ratio_mem (h : At k p σ a f) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    sideRatio a.path u v ∈ Icc (0 : ℝ) 1 := by
  have hv := hu.trans huv
  refine ⟨abs_nonneg _, ?_⟩
  have := h.nrm.ratio (ray_pos hu) (ray_pos hv) (by rwa [abs_of_pos hu, abs_of_pos hv])
  linarith

theorem At.der_mem (h : At k p σ a f) {x : ℝ} (hx : 0 < x) : (sideD a.path x)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨inv_nonneg.2 (abs_nonneg _), ?_⟩
  refine le_of_tendsto (dq_lim h.shore h.nrm h.mk0 h.tk0 hx) (Eventually.of_forall fun t => ?_)
  exact Tk.dq_le h.tk0 hx (tk_fx h.shore hx) t.coe_nonneg

end Along

theorem limit_le {g h : ℝ → ℝ} {l m η T : ℝ} (hg : Tendsto (fun t : ℝ≥0 => g t) atTop (𝓝 l))
    (hh : Tendsto (fun t : ℝ≥0 => h t) atTop (𝓝 m)) (H : ∀ t, T ≤ t → |g t - h t| ≤ η) : |l - m| ≤ η := by
  refine le_of_tendsto (hg.sub hh).abs ?_
  filter_upwards [eventually_ge_atTop T.toNNReal] with t ht
  exact H t (Real.toNNReal_le_iff_le_coe.1 ht)

theorem drive_meas (κ t : ℝ) : Measurable fun f : CPath => drive κ canonBM f t :=
  (measurable_canonBM _).const_mul _

theorem drive_cont (κ : ℝ) (f : CPath) : Continuous (drive κ canonBM f) :=
  continuous_const.mul (f.2.comp continuous_real_toNNReal)

/-- The positions of the far word. -/
def farP (m : ℕ) : Fin 2 → ℝ := ![1, (m : ℝ) + 2]

theorem farP_pos (m : ℕ) : Pos (farP m) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact one_pos
    · show (0 : ℝ) < m + 2; positivity
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · show (1 : ℝ) < m + 2
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

theorem oneP_pos : Pos (![1] : Fin 1 → ℝ) :=
  ⟨fun i => by fin_cases i; exact one_pos, fun i j hij => absurd hij (by
    rw [Subsingleton.elim i j]; exact lt_irrefl _)⟩

variable {μ : Measure CPath} {k a b : ℝ}

/-- The force of a word with one separated mark. -/
theorem force_one (a b : ℝ) (A : Stage) :
    (fun s => ∑ j : Fin 2, Shp.wgt (![a, b] : Fin 2 → ℝ) j / vj A j s) =
      fun s => a / vj A 0 s + (b - a) / vj A 1 s := by
  funext s
  rw [Fin.sum_univ_two]; rfl

/-- The force of a word with two separated marks. -/
theorem force_two (a b c : ℝ) (A : Stage) :
    (fun s => ∑ j : Fin 3, Shp.wgt (![a, b, c] : Fin 3 → ℝ) j / vj A j s) =
      fun s => a / vj A 0 s + (b - a) / vj A 1 s + (c - b) / vj A 2 s := by
  funext s
  rw [Fin.sum_univ_three]; rfl

/-- **The common step.** -/
theorem far_step (hcl : CloseS k μ) (hμ : IsBrownianReal canonBM μ) (ha : 0 ≤ a)
    {Y : CPath → Stage} {G : Set CPath} (hY : Run μ k ![1] ![a, b] Y G)
    {Z : ℕ → CPath → Stage} {H : ℕ → Set CPath} (hZ : ∀ m, Run μ k (farP m) ![a, b, a] (Z m) (H m))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∃ E : Set CPath, MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ ∀ f ∈ E, f ∈ G ∧ f ∈ H m ∧
      |sideRatio (Z m f).path u v - sideRatio (Y f).path u v| ≤ η ∧
      |(sideD (Z m f).path u)⁻¹ - (sideD (Y f).path u)⁻¹| ≤ η := by
  have := bm_prob hμ
  have hv := hu.trans huv
  obtain ⟨E, T, δ, hE, hE1, hT, hδ, key⟩ := hcl a (b - a) ha u v hu huv (η / 2) (by linarith)
  obtain ⟨S, hS, E', hE', hE1', hb⟩ := ExtZhan.box (μ := μ) (Y := fun t f => drive k canonBM f t) hT.le
    (fun t _ => drive_meas k t) (fun f => (drive_cont k f).continuousOn) (ε := η / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (S + |a - b| * T / δ + 1)
  filter_upwards [eventually_ge_atTop N] with m hm
  refine ⟨E ∩ E' ∩ G ∩ H m, ((hE.inter hE').inter hY.setG).inter (hZ m).setG, ?_, fun f hf => ?_⟩
  · have h1 := union_le (μ := μ) hE1 hE1'
    exact (null_inter (null_inter h1 hY.null) (hZ m).null).trans (by linarith)
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hf
  refine ⟨f3, f4, ?_⟩
  have A := hY.at_ f f3
  have B := (hZ m).at_ f f4
  have PA := A.pushed
  have PB := B.pushed
  rw [force_one] at PA
  rw [force_two] at PB
  have t2 : Tk (drR (Z m f)) ((m : ℝ) + 2) (vj (Z m f) 2) := B.tk 2
  have hR : ∀ s ∈ Icc 0 T, |a - b| * T / δ + 1 ≤ vj (Z m f) 2 s := fun s hs => by
    have h1 := t2.eq s hs.1
    have h2 := PB.eq s hs.1
    have h3 : 0 ≤ ∫ r in (0 : ℝ)..s, 1 / vj (Z m f) 2 r :=
      intervalIntegral.integral_nonneg hs.1 fun r hr => by
        rcases hr.1.eq_or_lt with h | h
        · rw [← h, t2.zero]; positivity
        · exact (one_div_pos.2 (t2.pos r h)).le
    have h4 : 0 ≤ ∫ r in (0 : ℝ)..s, (a / vj (Z m f) 0 r + (b - a) / vj (Z m f) 1 r +
        (a - b) / vj (Z m f) 2 r) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hs.1 ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr hrs
      exact PB.nn r (lt_of_le_of_ne hrs.1 (Ne.symm hr))
    have h5 := hb f f2 s hs
    have h6 : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hM : 0 ≤ |a - b| * T / δ := by positivity
  have hp : ∫ s in (0 : ℝ)..T, |(a - b) / vj (Z m f) 2 s| ≤ δ := by
    have h1 : ∀ s ∈ Ioc 0 T, |(a - b) / vj (Z m f) 2 s| ≤ |a - b| / (|a - b| * T / δ + 1) := fun s hs => by
      have h2 := hR s ⟨hs.1.le, hs.2⟩
      rw [abs_div, abs_of_pos (a := vj (Z m f) 2 s) (by linarith)]
      gcongr
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun s => |(a - b) / vj (Z m f) 2 s|) (C := |a - b| / (|a - b| * T / δ + 1)) fun s hs => by
        rw [uIoc_of_le hT.le] at hs
        rw [Real.norm_eq_abs, abs_abs]; exact h1 s hs
    refine (le_abs_self _).trans (h2.trans ?_)
    rw [sub_zero, abs_of_pos hT, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : δ * (|a - b| * T / δ) = |a - b| * T := by field_simp
    nlinarith
  have ip : IntervalIntegrable (fun s => (a - b) / vj (Z m f) 2 s) volume 0 T := by
    simpa [div_eq_mul_inv] using (t2.int T hT.le).const_mul (a - b)
  have K := key f f1 _ _ _ _ _ _ _ _ _ _ _ 0 1 u v PB B.tk0 (B.tk 1) (tk_fx B.shore hu) (tk_fx B.shore hv)
    PA A.tk0 (A.tk 1) (tk_fx A.shore hu) (tk_fx A.shore hv) ip hp le_rfl hδ.le (by simpa using hδ.le)
    (by simpa using hδ.le) (by simpa using hδ.le)
  constructor
  · have := limit_le (rq_lim B.shore B.nrm B.mk0 hu hv) (rq_lim A.shore A.nrm A.mk0 hu hv) fun t ht => (K t ht).1
    linarith
  · have := limit_le (dq_lim B.shore B.nrm B.mk0 B.tk0 hu) (dq_lim A.shore A.nrm A.mk0 A.tk0 hu)
      fun t ht => (K t ht).2 rfl rfl
    linarith

theorem far_ratio (hcl : CloseS k μ) (hμ : IsBrownianReal canonBM μ) (ha : 0 ≤ a)
    {Y : CPath → Stage} {G : Set CPath} (hY : Run μ k ![1] ![a, b] Y G)
    {Z : ℕ → CPath → Stage} {H : ℕ → Set CPath} (hZ : ∀ m, Run μ k (farP m) ![a, b, a] (Z m) (H m))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    Small μ atTop (fun m => val (Z m) (H m) fun c => sideRatio c u v)
      fun _ => val Y G fun c => sideRatio c u v := fun η hη => by
  filter_upwards [far_step hcl hμ ha hY hZ hu huv hη] with m ⟨E, h1, h2, h3⟩
  refine ⟨E, h1, h2, fun f hf => ?_⟩
  obtain ⟨g1, g2, g3, -⟩ := h3 f hf
  rw [val_of g1, val_of g2]; exact g3

theorem far_der (hcl : CloseS k μ) (hμ : IsBrownianReal canonBM μ) (ha : 0 ≤ a)
    {Y : CPath → Stage} {G : Set CPath} (hY : Run μ k ![1] ![a, b] Y G)
    {Z : ℕ → CPath → Stage} {H : ℕ → Set CPath} (hZ : ∀ m, Run μ k (farP m) ![a, b, a] (Z m) (H m)) :
    Small μ atTop (fun m => val (Z m) (H m) fun c => (sideD c 1)⁻¹)
      fun _ => val Y G fun c => (sideD c 1)⁻¹ := fun η hη => by
  filter_upwards [far_step hcl hμ ha hY hZ one_pos one_lt_two hη] with m ⟨E, h1, h2, h3⟩
  refine ⟨E, h1, h2, fun f hf => ?_⟩
  obtain ⟨g1, g2, -, g4⟩ := h3 f hf
  rw [val_of g1, val_of g2]; exact g4

end IGBlueprint.Lib.ExtYuOne
