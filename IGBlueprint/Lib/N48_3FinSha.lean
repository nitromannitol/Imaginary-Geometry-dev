import IGBlueprint.Lib.N48_3FinShf

/-!
# Node 48.3, `StageStep`: the driver and the mean process

`LawN.driver`: given a continuous extension of the marks, the integer is constant after the capacity `0`.
`LawN.mp_mean`, `mp_high`, `mp_cov`: the mean process of the field with the constant mass.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_2Fin IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

variable {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {q b p : ℝ} {w : Word}
  {f : Ω → HField} {W : ℕ → Ω → ℝ} {n : ℕ → Ω → ℤ} {S : Ω → ℝ≥0}

/-- The data read off from one outcome: the means, the marks, the integers, the driver and the mass. -/
abbrev Dt := (ℝ≥0 → HTest → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℤ) × (ℝ≥0 → ℝ) × ℝ

/-- The driver `D.2.2.2.1` and the mass `D.2.2.2.2` fit the observations. -/
def Fits (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (q : ℝ) (w : Word) (b p : ℝ) (W : ℕ → Ω → ℝ) (n : ℕ → Ω → ℤ) (ω : Ω) (D : Dt) : Prop :=
  Rd (X ω) q w b p D.1 {t | ∃ i, ω ∈ B i ∧ τ i ω = t} D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2 ∧
  (∀ i, ω ∈ B i → D.2.2.2.1 (τ i ω) = W i ω ∧ (0 < (X ω).cap (τ i ω) → (n i ω : ℝ) * p = D.2.2.2.2)) ∧
  (∀ t, D.2.2.2.1 t ∈ Icc ((X ω).edge .left t) ((X ω).edge .right t)) ∧ ∀ s t, (X ω).cap s = (X ω).cap t → D.2.2.2.1 s = D.2.2.2.1 t

section
variable (h : LawN P 𝒢 B τ X q w b p f W n)
include h

/-- **The continuous driver and the constant mass.** -/
theorem LawN.driver [IsProbabilityMeasure P] (hw : w.legal) (hq : 0 < q) (hp : 0 < p)
    (hYY : ∀ᵐ ω ∂P, ∃ Y : ℝ≥0 → ℝ, (X ω).capContinuous Y ∧ ∀ i, ω ∈ B i → Y (τ i ω) = W i ω) :
    ∃ D : Ω → Dt, ∀ᵐ ω ∂P, Fits B τ X q w b p W n ω (D ω) := by
  classical
  have key : ∀ k : ℕ, ∃ Y : ℝ≥0 → Ω → ℝ, (50 : ℝ) ≤ k → (∀ ω, Continuous fun r => Y r ω) ∧
      ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ (k : ℝ) / 50) →
        Y ((X ω).cap (τ i ω)) ω = Nz (X ω) q w b (τ i ω) (W i ω) (n i ω * p) (((k : ℝ) : ℂ) * Complex.I) * N29_4Fin.mass := fun k => by
    by_cases hk : (50 : ℝ) ≤ k
    · obtain ⟨Y, hY⟩ := h.high k hk; exact ⟨Y, fun _ => hY⟩
    · exact ⟨fun _ _ => 0, fun h1 => absurd h1 hk⟩
  choose Y hY using key
  have hY' : ∀ᵐ ω ∂P, ∀ k : ℕ, (50 : ℝ) ≤ k → ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ (k : ℝ) / 50) →
      Y k ((X ω).cap (τ i ω)) ω = Nz (X ω) q w b (τ i ω) (W i ω) (n i ω * p) (((k : ℝ) : ℂ) * Complex.I) * N29_4Fin.mass :=
    ae_all_iff.2 fun k => by
      by_cases hk : (50 : ℝ) ≤ k
      · exact (hY k hk).2.mono fun ω h1 _ => h1
      · exact ae_of_all _ fun ω h1 => absurd h1 hk
  have ex : ∀ᵐ ω ∂P, ∃ D : Dt, Fits B τ X q w b p W n ω D := by
    filter_upwards [hY', hYY] with ω hω ⟨Yb, hYb, hYW⟩
    have ha := h.lab.val ω
    -- the coefficients and the mean field at all times
    set S : Set ℝ≥0 := {t | ∃ i, ω ∈ B i ∧ τ i ω = t} with hS
    set Wt : ℝ≥0 → ℝ := fun t => if ht : ∃ i, ω ∈ B i ∧ τ i ω = t then W ht.choose ω else 0 with hWt
    have hWi : ∀ i, ω ∈ B i → Wt (τ i ω) = W i ω := fun i hi => by
      have ht : ∃ j, ω ∈ B j ∧ τ j ω = τ i ω := ⟨i, hi, rfl⟩
      simp only [hWt, dite_eq_left ht]
      rw [h.lab.inj ω _ i ht.choose_spec.1 hi ht.choose_spec.2]
    set nt : ℝ≥0 → ℤ := fun t => if ht : ∃ i, ω ∈ B i ∧ τ i ω = t then n ht.choose ω else 0 with hnt
    have hni : ∀ i, ω ∈ B i → nt (τ i ω) = n i ω := fun i hi => by
      have ht : ∃ j, ω ∈ B j ∧ τ j ω = τ i ω := ⟨i, hi, rfl⟩
      simp only [hnt, dite_eq_left ht]
      rw [h.lab.inj ω _ i ht.choose_spec.1 hi ht.choose_spec.2]
    set m : ℝ≥0 → HTest → ℝ := fun t φ => if t ∈ S then Fe (X ω) q w b t (Wt t) (nt t * p) φ else
      if hφ : ∃ k : ℕ, ∃ hk : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ), φ = tst _ hk then Y hφ.choose ((X ω).cap t) ω else 0 with hm
    have hSd : Dense S := by
      refine dense_of_exists_between fun s t hst => ?_
      obtain ⟨i, h1, h2, h3⟩ := h.lab.dense ω s t hst
      exact ⟨τ i ω, ⟨i, h1, rfl⟩, h2, h3⟩
    have hform : ∀ t ∈ S, (X ω).formula q w b t (Wt t) (nt t * p) (m t) := fun t ht => by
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
        rw [hω k hk50 i hi fun s hs => (hM' s hs).trans (by linarith), hWi i hi, hni i hi]
        exact fe_tst ha hbw (ball_ext ha hM0 hM' (by rw [im_k]; linarith))
      · have hφ : ∃ k' : ℕ, ∃ hk : closedBall (((k' : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ), tst _ hbw = tst _ hk := ⟨k, hbw, rfl⟩
        simp only [hm, ite_eq_right hts, dite_eq_left hφ]
        obtain ⟨hk1, hk2⟩ := hφ.choose_spec
        rw [← hinj _ _ hbw hk1 hk2]
    have hYc : Continuous Yb := capCont ha hYb
    have hYS : ∀ t ∈ S, Yb t = Wt t := fun t ht => by obtain ⟨i, hi, rfl⟩ := ht; rw [hYW i hi, hWi i hi]
    obtain ⟨ν, h1, h2⟩ := int_const ha hw hq hSd hp hform hc hYc hYS
    refine ⟨(m, Wt, nt, Yb, ν * p), ⟨hYc, hYS, ⟨ν, rfl, h1⟩, fun h0 => absurd h0 hp.ne', h2, hSd, hform, hc⟩,
      fun i hi => ⟨hYW i hi, fun h0 => ?_⟩, mem_all ha hSd hform hYc hYS, fun s t hst => ?_⟩
    · show (n i ω : ℝ) * p = ν * p
      rw [← hni i hi, h1 _ ⟨i, hi, rfl⟩ h0]
    · obtain ⟨c, -, hcY⟩ := hYb
      show Yb s = Yb t
      rw [hcY, Function.comp_apply, Function.comp_apply, hst]
  refine ⟨fun ω => if hω : ∃ D : Dt, Fits B τ X q w b p W n ω D then hω.choose else (fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0),
    ex.mono fun ω hω => ?_⟩
  simp only [dite_eq_left hω]
  exact hω.choose_spec

end

open scoped Classical in
/-- The mean process: the driven mean for far bumps, the conditional mean otherwise. -/
def Me (h : Lab P 𝒢 B τ X) (q b : ℝ) (w : Word) (f : Ω → HField) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) : ChordMeans Ω := fun ω t φ =>
  if Far (X ω) t φ then Fe (X ω) q w b t (Wb ω t) (e ω) φ else condExp (labF h t) P (fun ω => f ω φ) ω

section
variable (h : LawN P 𝒢 B τ X q w b p f W n)
include h

theorem LawN.mp_mean [IsProbabilityMeasure P] (hw : w.legal) {Wb : Ω → ℝ≥0 → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (Wb ω))
    (he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω)
    {e : Ω → ℝ} (hn : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → 0 < (X ω).cap (τ i ω) → (n i ω : ℝ) * p = e ω) : IsMeanProcess P (labF h.lab) X f (Me h.lab q b w f Wb e) := fun t φ => by
  classical
  by_cases hφ : ∃ z : ℂ, ∃ hb : closedBall z 1 ⊆ (hWin : Set ℂ), φ = tst z hb ∧ 100 ≤ z.im
  swap
  · refine ae_of_all _ fun ω _ => ?_
    unfold Me
    rw [ite_eq_right]
    rintro ⟨z, hb, h1, h2, -⟩; exact hφ ⟨z, hb, h1, h2⟩
  obtain ⟨z, hb, rfl, hz⟩ := hφ
  have hA := h.lab.live_disc (z.im / 99)
  have hS := h.lab.const t
  have hR : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ < z.im / 99) →
      condExp (𝒢 i) P (fun ω => f ω (tst z hb)) ω = Fe (X ω) q w b (τ i ω) (W i ω) (n i ω * p) (tst z hb) := fun i => by
    have h1 := ((h.kn i (tst z hb)).mean (h.lab.le i) (h.lab.surv i (tst z hb).hasCompactSupport.isCompact) (h.two _)
      fun ω hω => gr_nonneg (h.lab.val ω) hω.2).1
    refine h1.mono fun ω h2 h3 h4 => h2 ⟨h3, tst_survives hb ?_⟩
    exact ball_ext (h.lab.val ω) (M := z.im / 99) (by linarith) (fun s hs => (h4 s hs).le) (by linarith)
  have h1 := h.lab.levy_lim hS hA (h.two (tst z hb)) hR (r := fun ω => Nz (X ω) q w b t (Wb ω t) (e ω) z * N29_4Fin.mass) (by
    filter_upwards [hc, he, hn] with ω h2 h3 hne h4
    have ha := h.lab.val ω
    have hnr := hA.right ω t h4
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 hnr
    obtain ⟨v, hv1, hv2⟩ := exists_between (show t < u from hu)
    have hb1 : ∀ s ≤ v, ‖(X ω).η s‖ ≤ z.im / 99 := fun s hs => (hu' ⟨hv1, hv2⟩ s hs).le
    have h5 := (Nz_cont (q := q) (b := b) ha hw (M := z.im / 99) (by linarith) hb1 (z := z) (by linarith) h2 (e ω)).mul_const N29_4Fin.mass
    have h6 : Tendsto (fun s => Nz (X ω) q w b s (Wb ω s) (e ω) z * N29_4Fin.mass) (𝓝[>] t) (𝓝 (Nz (X ω) q w b t (Wb ω t) (e ω) z * N29_4Fin.mass)) :=
      ((h5 t hv1.le).tendsto).mono_left (nhdsWithin_le_iff.2 (by
        filter_upwards [Ioo_mem_nhdsGT hv1] with s hs using hs.2.le))
    refine (h6.comp (nx_right (B := B) (τ := τ) (fun _ => t) ω)).congr' ?_
    filter_upwards [nx_mem (B := B) (τ := τ) (fun _ => t) ω, (nx_right (B := B) (τ := τ) (fun _ => t) ω).eventually hnr] with i hi hi'
    simp only [Function.comp_apply]
    rw [h3 i hi, ← nz_shift (w := w) (q := q) (b := b) ha (hne i hi) (W i ω) z]
    exact (fe_tst ha hb (ball_ext ha (M := z.im / 99) (by linarith) (fun s hs => (hi' s hs).le) (by linarith))).symm)
  filter_upwards [h1] with ω h2 _
  unfold Me
  by_cases hF : Far (X ω) t (tst z hb)
  · rw [ite_eq_left hF]
    obtain ⟨z', hb', h3, h4, h5⟩ := hF
    have hzz : z'.im / 100 < z.im / 99 := by
      -- the two bumps have the same centre up to one unit
      by_contra hc'
      have h6 : z.im + 1 < z'.im := by linarith
      have h7 : (1 : ℝ) ≤ dist z' z := by
        rw [dist_eq_norm]
        have := Complex.abs_im_le_norm (z' - z)
        rw [Complex.sub_im] at this
        linarith [le_abs_self (z'.im - z.im)]
      have h8 : GFF.bumpFun z 1 z' = GFF.bumpFun z' 1 z' := congrArg (fun φ : HTest => φ z') h3
      rw [GFF.bumpFun_eq_zero one_pos h7] at h8
      exact (bump_mid z').ne h8
    have h6 : ∀ s ≤ t, ‖(X ω).η s‖ < z.im / 99 := fun s hs => (h5 s hs).trans_lt hzz
    refine Eq.trans ?_ (h2 h6).symm
    exact fe_tst (h.lab.val ω) hb (ball_ext (h.lab.val ω) (M := z.im / 99) (by linarith) (fun s hs => (h6 s hs).le) (by linarith))
  · rw [ite_eq_right hF]

theorem LawN.mp_high {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} : High P X q w b Wb e (Me h.lab q b w f Wb e) := fun z => ae_of_all _ fun ω t M hM0 hM hz => by
  have hb := ball_win (z := z) (by linarith)
  have hF : Far (X ω) t (tst z hb) := ⟨z, hb, rfl, by linarith, fun s hs => (hM s hs).trans (by linarith)⟩
  simp only [Mb, dite_eq_left hb, Me, ite_eq_left hF]
  rw [fe_tst (h.lab.val ω) hb (ball_ext (h.lab.val ω) hM0 hM (by linarith)), mul_div_cancel_right₀ _ GFF.bumpMass_pos.ne']

theorem LawN.mp_cov [IsProbabilityMeasure P] {Mf : ChordMeans Ω} (hm : IsMeanProcess P (labF h.lab) X f Mf) :
    ExteriorCovariance P (labF h.lab) X f Mf := fun t φ ψ => by
  filter_upwards [h.cov (h.lab.const t) φ ψ, hm t φ, hm t ψ] with ω h1 h2 h3 h4 h5
  rw [h2 h4, h3 h5]; exact h1 h4 h5

/-- The driver is known in the clock filtration. -/
theorem LawN.ver {Wb : Ω → ℝ≥0 → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (Wb ω)) (he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω) (t : ℝ≥0) :
    Ver P (labF h.lab) t fun ω => Wb ω t := by
  obtain ⟨r, h1, h2⟩ := lim_meas h.lab (h.lab.const t) h.wm
  refine ⟨r, h1.mono (le_nullAugmented (labF h.lab) P t) le_rfl, ?_⟩
  filter_upwards [hc, he] with ω h3 h4
  refine (h2 ω _ ?_).symm
  refine ((((h3.tendsto t).mono_left nhdsWithin_le_nhds).comp (nx_right (B := B) (τ := τ) (fun _ => t) ω))).congr' ?_
  filter_upwards [nx_mem (B := B) (τ := τ) (fun _ => t) ω] with i hi using h4 i hi

end

end IGBlueprint.Lib.N48_3Fin
