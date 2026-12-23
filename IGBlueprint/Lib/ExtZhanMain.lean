import IGBlueprint.Lib.ExtZhanLaw
import IGBlueprint.Lib.ExtZhanLimQ

/-! # The tilted laws converge to the one force point law -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM toCPath measurable_toCPath measurable_canonBM continuous_canonBM
  map_toCPath_eq)
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

variable {κ l : ℝ} {μ : Measure CPath} {ι : Type} [Fintype ι] [DecidableEq ι] {r : CPath → CPath}

/-- The product of two-point invariants at time infinity. -/
def Ai (W : ℝ → ℝ) (m : ι → ι → ℝ) (z : ι → ℝ) : ℝ := ⨅ n : ℕ, Real.exp (-acc W z (lamR m) n)

omit [DecidableEq ι] in
theorem measurable_lamR (m : ι → ι → ℝ) : Measurable (lamR m) := by
  unfold lamR; fun_prop

omit [DecidableEq ι] in
theorem LimR.measurable_X (hκ : 0 < κ) (hl : lc κ ≤ l) (hr : LimR κ l μ r) {x t : ℝ} (hx : 0 < x)
    (ht : 0 ≤ t) : Measurable fun c => X (WP κ l (r c)) x t :=
  measurable_X_of (fun c => (hr.good c).alive) ht
    (fun q _ => (measurable_WP hκ hl q).comp hr.meas) hx

omit [DecidableEq ι] in
theorem LimR.measurable_acc (hκ : 0 < κ) (hl : lc κ ≤ l) (hr : LimR κ l μ r) (m : ι → ι → ℝ)
    {z : ι → ℝ} (hz : ∀ i, 0 < z i) {T : ℝ} (hT : 0 ≤ T) :
    Measurable fun c => acc (WP κ l (r c)) z (lamR m) T :=
  measurable_integral_of_cont hT (fun c => ((hr.good c).alive.contOn_comp hz (contOn_lamR m)).mono
    Icc_subset_Ici_self) fun s hs => (measurable_lamR m).comp
      (measurable_pi_iff.2 fun i => hr.measurable_X hκ hl (hz i) hs.1)

omit [DecidableEq ι] in
theorem acc_mono_time {W : ℝ → ℝ} (h : Alive W) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    acc W z (lamR m) s ≤ acc W z (lamR m) t :=
  intervalIntegral.integral_mono_interval le_rfl hs hst (ae_of_all _ fun _ => lamR_nonneg hm _)
    (intervalIntegrable_of_Ici (h.contOn_comp hz (contOn_lamR m)) le_rfl (hs.trans hst))

omit [DecidableEq ι] in
theorem tendsto_Ai {W : ℝ → ℝ} (h : Alive W) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) :
    Tendsto (fun n : ℕ => Real.exp (-acc W z (lamR m) n)) atTop (𝓝 (Ai W m z)) :=
  tendsto_atTop_ciInf (fun n k hnk => Real.exp_le_exp.2 (neg_le_neg
    (acc_mono_time h hm hz n.cast_nonneg (by exact_mod_cast hnk)))) ⟨0, by
      rintro _ ⟨n, rfl⟩; exact (Real.exp_pos _).le⟩

omit [DecidableEq ι] in
theorem expacc_mem {W : ℝ → ℝ} (h : Alive W) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (z : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-acc W z (lamR m) t) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (h.acc_nonneg hm z ht))⟩

omit [DecidableEq ι] in
theorem LimR.tendsto_int [IsProbabilityMeasure μ] (hκ : 0 < κ) (hl : lc κ ≤ l) (hr : LimR κ l μ r)
    {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    Tendsto (fun n : ℕ => ∫ c, Real.exp (-acc (WP κ l (r c)) z (lamR m) n) ∂μ) atTop
      (𝓝 (∫ c, Ai (WP κ l (r c)) m z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n =>
    (Real.measurable_exp.comp (hr.measurable_acc hκ hl m hz n.cast_nonneg).neg).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun c => ?_)
    (ae_of_all _ fun c => tendsto_Ai (hr.good c).alive hm hz)
  have := expacc_mem (hr.good c).alive hm z n.cast_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem int_bd {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {f : Ω → ℝ}
    (hf : Measurable f) (h01 : ∀ ω, f ω ∈ Icc (0 : ℝ) 1) {A : Set Ω} (hA : MeasurableSet A) {e : ℝ}
    (he : 0 ≤ e) (h : ∀ᵐ ω ∂Q, ω ∈ A → f ω ≤ e) : ∫ ω, f ω ∂Q ≤ e + Q.real Aᶜ := by
  have hi : Integrable (Aᶜ.indicator fun _ => (1 : ℝ)) Q := (integrable_const _).indicator hA.compl
  have h1 : ∫ ω, f ω ∂Q ≤ ∫ ω, (e + Aᶜ.indicator (fun _ => (1 : ℝ)) ω) ∂Q := by
    refine integral_mono_ae (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_))
      ((integrable_const _).add hi) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]; exact (h01 ω).2
    · filter_upwards [h] with ω hω
      by_cases hωA : ω ∈ A
      · simpa [hωA] using hω hωA
      · simpa [hωA] using (h01 ω).2.trans (by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) hi, integral_indicator_const _ hA.compl]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {a b c : ι}

/-- One step of the limit: everything is close once the parameters are good. -/
theorem TFrame.step (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l)
    (hr : LimR κ l μ r) {K l' : ℝ} (hK : 0 ≤ K) (hp : Par κ K l') {m : ι → ι → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) (hmid : Mid a b m) {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hca : c ≠ a) (hcb : c ≠ b)
    {y : ι → ℝ} (hy : y ∈ Cfg a b) (hyz : ∀ i, i ≠ a → i ≠ b → y i = z i)
    {T : ℝ≥0} {S : ℝ} (hS : 0 < S) {E : Set CPath} (hE : MeasurableSet E)
    (hbox : ∀ p ∈ E, ∀ t ∈ Icc (0 : ℝ) T, |WP κ l (r p) t| ≤ S ∧ UP κ l (r p) t ≤ S ∧
      ∀ i, i ≠ a → i ≠ b → 1 / X (WP κ l (r p)) (z i) t ≤ S) {A ε R s : ℝ}
    (hA : y a + κ * |l' - l| * S + 2 * cE' κ K * T / y b ≤ A) (hA1 : A ≤ 1)
    (hL1 : 2 * (S + 2 + 8 / κ) < y b) (hL2 : 2 * (S + 1) < cZ κ K * y b)
    (hA2 : 4 * ((2 + 8 / κ) * A) * S ≤ 1) (hA3 : 2 * ((2 + 8 / κ) * A) ≤ 1)
    (hA4 : (T : ℝ) * (wt m * (48 * S ^ 3 * ((2 + 8 / κ) * A))) ≤ ε) (hR : 1 < R) (hs : 0 ≤ s) :
    |∫ ω, Real.exp (-acc (drive κ B ω) y (lamR m) T) ∂Qm κ l' P B a b y -
      ∫ p, Real.exp (-acc (WP κ l (r p)) z (lamR m) T) ∂μ| ≤ ε + μ.real Eᶜ ∧
    ∫ ω, gapF s a c (Xv (drive κ B ω) y T) ∂Qm κ l' P B a b y ≤
      (z c / (R - 1)) ^ s + (μ.real Eᶜ + μ.real {p | UP κ l p T ≤ R}) := by
  have hl' := hp.lt
  have hy0 := Cfg.pos hy
  have hac := (hy.2.2 c hca hcb).1
  have hQ := tf.isProb hκ hκ4 hl' hy
  have hμP : IsProbabilityMeasure μ := hr.bm.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hsκ := Real.sqrt_pos.2 hκ
  have hT := T.coe_nonneg
  set Q := Qm κ l' P B a b y with hQd
  have hBc := Bh_cont hκ hκ4 hl' hy tf.toFrame
  have hBm : ∀ t, Measurable (Bh κ l' a b y B t) := fun t =>
    (Bh_meas hκ hκ4 hl' hy tf.toFrame t).mono (𝓕.le t) le_rfl
  have hBM := tf.girsanov hκ hκ4 hl' hy
  set p := toCPath (Bh κ l' a b y B) hBc with hpd
  have hpm : Measurable p := measurable_toCPath hBm hBc
  have hlaw : Q.map p = μ := by
    have h1 := map_toCPath_eq hBM.1.toIsPreBrownianReal hr.bm.toIsPreBrownianReal hBm measurable_canonBM
      hBc continuous_canonBM
    rw [h1]
    have : toCPath canonBM continuous_canonBM = id := by funext f; rfl
    rw [this, Measure.map_id]
  have hrae : ∀ᵐ ω ∂Q, r (p ω) = p ω := ae_of_ae_map hpm.aemeasurable (by rw [hlaw]; exact hr.ae)
  have hreal : ∀ A : Set CPath, MeasurableSet A → Q.real (p ⁻¹' A) = μ.real A := fun A hA => by
    rw [measureReal_def, measureReal_def, ← hlaw, Measure.map_apply hpm hA]
  set δ := (2 + 8 / κ) * A with hδ
  have hA0 : 0 ≤ A := by
    refine le_trans ?_ hA
    have h1 := hy.1.le
    have h2 := hy0 b
    have h3 : 0 ≤ cE' κ K := by have := cM_ge (κ := κ) hK; unfold cE'; positivity
    positivity
  have hclose : ∀ᵐ ω ∂Q, p ω ∈ E → ∀ t ∈ Icc (0 : ℝ) T,
      |drive κ B ω t - WP κ l (r (p ω)) t| ≤ δ := by
    filter_upwards [hrae] with ω hω hωE
    have hg := hr.good (p ω)
    have hdr : ∀ t, 0 ≤ t → drive κ canonBM (r (p ω)) t = Wh κ l' a b y (drive κ B ω) t := fun t ht => by
      rw [hω]
      show √κ * (Wh κ l' a b y (drive κ B ω) (t.toNNReal : ℝ) / √κ) = _
      rw [Real.coe_toNNReal t ht]; field_simp
    have hb := hbox (p ω) hωE
    refine couple (l0 := l) (tf.alive ω) hκ hκ4 hl' hK hp.le hy hT (fun t ht => hg.nonneg ht.1)
      (ae_of_all _ fun t ht => hg.pos t ht.1) (hg.int T hT) (fun t ht => ?_) (fun t ht => hg.eqW t ht.1)
      (fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩) (J := S) ?_ hA hA1 hL1 hL2
    · rw [hg.eqU t ht.1, hdr t ht.1]
    · have h1 := hg.eqW T hT
      obtain ⟨h2, h3, -⟩ := hb T ⟨hT, le_rfl⟩
      have := le_abs_self (WP κ l (r (p ω)) T)
      linarith
  have mA : Measurable fun ω => Real.exp (-acc (drive κ B ω) y (lamR m) T) :=
    Real.measurable_exp.comp ((tf.toFrame.measurable_acc hy0 (contOn_lamR m) T).mono (𝓕.le T) le_rfl).neg
  have mg : Measurable fun q => Real.exp (-acc (WP κ l (r q)) z (lamR m) T) :=
    Real.measurable_exp.comp (hr.measurable_acc hκ hl m hz hT).neg
  have bA := fun ω => expacc_mem (tf.alive ω) hm y hT
  have bg := fun q => expacc_mem (hr.good q).alive hm z hT
  have ibd : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, f ω ∈ Icc (0 : ℝ) 1) → Integrable f Q :=
    fun {f} hf hb => Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  have hε0 : 0 ≤ ε := le_trans (by have := wt_nonneg m; positivity) hA4
  constructor
  · have e : ∫ q, Real.exp (-acc (WP κ l (r q)) z (lamR m) T) ∂μ =
        ∫ ω, Real.exp (-acc (WP κ l (r (p ω))) z (lamR m) T) ∂Q := by
      rw [← hlaw, integral_map hpm.aemeasurable mg.aestronglyMeasurable]
    have mgp : Measurable fun ω => Real.exp (-acc (WP κ l (r (p ω))) z (lamR m) T) := mg.comp hpm
    rw [e, ← integral_sub (ibd mA bA) (ibd mgp fun ω => bg (p ω))]
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← hreal _ hE.compl, preimage_compl]
    refine int_bd (mA.sub mgp).abs (fun ω => ⟨abs_nonneg _, ?_⟩) (hpm hE) hε0 ?_
    · have h1 := bA ω; have h2 := bg (p ω)
      exact abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith [h1.1, h2.2],
        by simp only [Pi.sub_apply]; linarith [h1.2, h2.1]⟩
    · filter_upwards [hclose] with ω hω hωE
      refine exp_close ((tf.alive ω).acc_nonneg hm y hT) ((hr.good _).alive.acc_nonneg hm z hT) ?_
      exact (acc_close (tf.alive ω) (hr.good _).alive hy0 hz hyz hmid hT (hω hωE) hS hA2
        fun i h1 h2 t ht => (hbox _ hωE t ht).2.2 i h1 h2).trans hA4
  · have mU : MeasurableSet {q | UP κ l q T ≤ R} := measurableSet_le (measurable_UP hκ hl _) measurable_const
    have mG : Measurable fun ω => gapF s a c (Xv (drive κ B ω) y T) := by
      have := fun i => (tf.toFrame.measurable_X (hy0 i) T).mono (𝓕.le T) le_rfl
      exact (((this c).sub (this a)).div (this c)).pow_const s
    have bG : ∀ ω, gapF s a c (Xv (drive κ B ω) y T) ∈ Icc (0 : ℝ) 1 := fun ω =>
      gapF_mem hs ((tf.alive ω).X_pos (hy0 a) hT) ((tf.alive ω).X_lt (hy0 a) hac hT)
    have h1 := int_bd (Q := Q) mG bG (hpm (hE.inter mU.compl)) (e := (z c / (R - 1)) ^ s)
      (Real.rpow_nonneg (div_nonneg (hz c).le (by linarith)) s) ?_
    · refine h1.trans (add_le_add le_rfl ?_)
      rw [← preimage_compl, hreal _ (hE.inter mU.compl).compl, compl_inter, compl_compl]
      exact measureReal_union_le _ _
    · filter_upwards [hclose, hrae] with ω hω hrω hωE
      have h2 := hω hωE.1
      have h3 : R < UP κ l (p ω) T := not_le.1 hωE.2
      have hal := tf.alive ω
      have hg := hr.good (p ω)
      have h4 := hg.le_X (hz c) hT
      have h5 := (abs_le.1 (hal.X_lip hg.alive (hz c) h2 T ⟨hT, le_rfl⟩)).1
      rw [hrω] at h4 h5
      have hc := hyz c hca hcb
      have h6 : R - 1 ≤ X (drive κ B ω) (y c) T := by rw [hc]; linarith
      have h7 : X (drive κ B ω) (y c) T - X (drive κ B ω) (y a) T ≤ z c := by
        rw [hal.X_sub (hy0 a) (hy0 c) hT, hc]
        have h8 : Real.exp (-∫ s in (0 : ℝ)..T, 2 / (X (drive κ B ω) (z c) s * X (drive κ B ω) (y a) s)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hT fun s hs =>
            (div_pos two_pos (mul_pos (hal.X_pos (hz c) hs.1) (hal.X_pos (hy0 a) hs.1))).le))
        have h9 : 0 ≤ z c - y a := by rw [← hc]; linarith
        have := hy0 a
        nlinarith
      have h10 : 0 ≤ X (drive κ B ω) (y c) T - X (drive κ B ω) (y a) T :=
        sub_nonneg.2 (hal.X_lt (hy0 a) hac hT).le
      show ((X (drive κ B ω) (y c) T - X (drive κ B ω) (y a) T) / X (drive κ B ω) (y c) T) ^ s ≤ _
      have hR1 : 0 < R - 1 := by linarith
      exact Real.rpow_le_rpow (div_nonneg h10 (hR1.le.trans h6))
        (div_le_div₀ (hz c).le h7 hR1 h6) hs

end IGBlueprint.Lib.ExtZhan
