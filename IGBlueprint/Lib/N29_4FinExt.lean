import IGBlueprint.Lib.N29_4FinPathN

/-! # Node 29.4: extension of the first coefficient from the dense set of times -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
local notation "QH" => QuantumZipper.H

/-- The mean tested against the normalized unit bump at `z`. -/
def Mb (m : HTest → ℝ) (z : ℂ) : ℝ :=
  if h : closedBall z 1 ⊆ (hWin : Set ℂ) then m (tst z h) / mass else 0

theorem ball_im {z v : ℂ} (hv : v ∈ closedBall z 1) : z.im - 1 ≤ v.im := by
  have h1 := (Complex.abs_im_le_norm (v - z)).trans (by simpa [dist_eq_norm] using hv)
  rw [Complex.sub_im] at h1
  linarith [(abs_le.1 h1).1]

theorem ball_win {z : ℂ} (hz : 1 < z.im) : closedBall z 1 ⊆ (hWin : Set ℂ) := fun v hv => by
  have := ball_im hv
  change 0 < v.im
  linarith

variable {a : HalfPath} {w : Word} {t T : ℝ≥0} {M q b W e : ℝ} {z : ℂ}

theorem ball_ext (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) (hz : 2 * M < z.im) :
    closedBall z 1 ⊆ a.exterior t := fun v hv => by
  have := ball_im hv
  exact mem_ext' ha (by linarith) hM (by linarith) (by linarith [im_le_norm (z := v)])

/-- The formula read at a high point. -/
theorem Mb_eq (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) (hz : 2 * M < z.im)
    {m : HTest → ℝ} (h : a.formula q w b t W e m) : Mb m z = Nz a q w b t W e z := by
  have hw := ball_win (z := z) (by linarith)
  have hb := ball_ext ha hM0 hM hz
  unfold Mb
  rw [dif_pos hw, h.2 _ (tst_survives hw hb), integral_mean ha q w b W e hw hb,
    mul_div_cancel_right₀ _ GFF.bumpMass_pos.ne']

theorem lt_lifetime {φ ψ : HTest} {T' : ℝ≥0} (hT : T < T')
    (h : ∀ t < T', a.survives φ t ∧ a.survives ψ t) : (T : WithTop ℝ≥0) < a.lifetime φ ψ := by
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hT) ?_
  unfold HalfPath.lifetime
  refine le_iInf fun t => le_iInf fun ht => ?_
  by_contra hlt
  exact ht (h t (by exact_mod_cast not_le.1 hlt))

/-- A bound on the path up to `T` persists, doubled, for a short time. -/
theorem bound_after (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M) :
    ∃ T' > T, ∀ s < T', ‖a.η s‖ ≤ 2 * M := by
  have h1 : ∀ᶠ s in 𝓝 T, ‖a.η s‖ < 2 * M :=
    (ha.1.norm.tendsto T).eventually_lt_const (by linarith [hM T le_rfl])
  obtain ⟨T', hT', h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨T + 1, lt_add_one T⟩
  refine ⟨T', hT', fun s hs => ?_⟩
  rcases le_total s T with h | h
  · linarith [hM s h]
  · exact (show ‖a.η s‖ < 2 * M from h2 ⟨h, hs⟩).le

/-- High bumps survive beyond `T`. -/
theorem high_lifetime (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M) {v : ℂ}
    (hz : 4 * M < z.im) (hv : 4 * M < v.im) (h1 : closedBall z 1 ⊆ (hWin : Set ℂ))
    (h2 : closedBall v 1 ⊆ (hWin : Set ℂ)) :
    (T : WithTop ℝ≥0) < a.lifetime (tst z h1) (tst v h2) := by
  obtain ⟨T', hT', hb⟩ := bound_after ha hM0 hM
  refine lt_lifetime hT' fun t ht => ⟨tst_survives h1 ?_, tst_survives h2 ?_⟩
  · exact ball_ext ha (M := 2 * M) (by linarith) (fun s hs => hb s (hs.trans_lt ht)) (by linarith)
  · exact ball_ext ha (M := 2 * M) (by linarith) (fun s hs => hb s (hs.trans_lt ht)) (by linarith)

/-- Continuity of the tested means at high points. -/
def HighCont (a : HalfPath) (m : ℝ≥0 → HTest → ℝ) (z : ℂ) : Prop :=
  ∀ (T : ℝ≥0) (M : ℝ), 1 ≤ M → (∀ s ≤ T, ‖a.η s‖ ≤ M) → 50 * M ≤ z.im →
    ContinuousOn (fun t => Mb (m t) z) (Iic T)

theorem highCont_of (ha : a.valid) {m : ℝ≥0 → HTest → ℝ} (h1 : closedBall z 1 ⊆ (hWin : Set ℂ))
    (h : ContinuousOn (fun t => m t (tst z h1)) {t | (t : WithTop ℝ≥0) < a.lifetime (tst z h1) (tst z h1)}) :
    HighCont a m z := by
  intro T M hM0 hM hz
  have h2 := (h.mono (t := Iic T) fun t (ht : t ≤ T) =>
    lt_of_le_of_lt (WithTop.coe_le_coe.2 ht)
      (high_lifetime ha hM0 hM (by linarith) (by linarith) h1 h1)).div_const mass
  refine h2.congr fun t _ => ?_
  simp only [Mb, dif_pos h1]

/-! ### The first coefficient -/

/-- The approximation of the first coefficient from height `k`. -/
def Fk (q : ℝ) (w : Word) (b : ℝ) (m : HTest → ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) * (Mb m (((k : ℝ) : ℂ) * Complex.I) - K0 q w b)) / (2 * cc q)

/-- The first coefficient at every time. -/
def Abar (q : ℝ) (w : Word) (b : ℝ) (m : HTest → ℝ) : ℝ := limUnder atTop (Fk q w b m)

theorem Pk_low {y : ℂ} (hy : 1 ≤ y.im) {u D : ℝ} (hD : ‖y‖ + |u| ≤ D) : 1 / D ^ 2 ≤ Pk y u := by
  have hy0 : 0 < y.im := by linarith
  have h1 : y.im ≤ ‖y - u‖ := im_le_norm_sub u
  have h2 : ‖y - u‖ ≤ D := (norm_sub_le _ _).trans (by simpa using hD)
  have h3 : 0 < ‖y - u‖ := by linarith
  have e : Pk y u = y.im / ‖y - u‖ ^ 2 := by
    unfold Pk
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp; ring
  rw [e]
  calc 1 / D ^ 2 ≤ 1 / ‖y - u‖ ^ 2 := by gcongr
    _ ≤ _ := by gcongr

/-- A bound on one tested mean bounds the extra mass. -/
theorem e_bound (ha : a.valid) (hq : 0 < q) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M)
    (hz : 50 * M ≤ z.im) {B : ℝ} (hB : |Nz a q w b t W e z| ≤ B) :
    |e| * (a.edge .right t - a.edge .left t) ≤
      (‖z‖ + M + 6 * M) ^ 2 * ((B + |b| + |chi q|) / cc q + (2 + Sw w) * π) := by
  have hc := cc_pos hq
  have hM' : 0 < M := by linarith
  set y := Gf a t z with hy
  set L := a.edge .left t with hL
  set R := a.edge .right t with hR
  have hLR : L ≤ R := LR ha t
  have hyi : 1 ≤ y.im := by linarith [im_far' ha hM0 hM le_rfl hz]
  have hyn : ‖y‖ ≤ ‖z‖ + M := by
    have := far_sub ha hM' hM (z := z) (by linarith) (by linarith [im_le_norm (z := z)])
    calc ‖y‖ = ‖z + (y - z)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  obtain ⟨x, hx, he⟩ := arg_mvt (by linarith : 0 < y.im) hLR
  have hx6 : |x| ≤ 6 * M := abs_le.2
    ⟨(abs_le.1 (edge_le ha hM' hM (s := .left))).1.trans hx.1,
      hx.2.trans (abs_le.1 (edge_le ha hM' hM (s := .right))).2⟩
  set D := ‖z‖ + M + 6 * M with hD
  have hD0 : 0 < D := by have := norm_nonneg z; positivity
  have hP := Pk_low hyi (u := x) (D := D) (by linarith)
  have hp : ∀ u : ℝ, |Complex.arg (y - u)| ≤ π := fun u => Complex.abs_arg_le_pi _
  have hsum : |∑ i, rr w i * Complex.arg (y - VV a w t i)| ≤ Sw w * π := by
    unfold Sw; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)
  have hDa : |(Lf a t z).im| ≤ 1 := by
    refine (im_Lf_le ha hM0 hM hz).trans ?_
    have : 0 < z.im := by linarith
    rw [div_le_one (by positivity)]
    nlinarith
  have key : cc q * (e * (Complex.arg (y - R) - Complex.arg (y - L))) =
      b - Nz a q w b t W e z - cc q * (2 * Complex.arg (y - W) +
        ∑ i, rr w i * Complex.arg (y - VV a w t i)) - chi q * (Lf a t z).im := by
    unfold Nz NN; rw [← hy]; ring
  have h1 : cc q * (|e| * (Pk y x * (R - L))) ≤ B + |b| + |chi q| + cc q * ((2 + Sw w) * π) := by
    have e1 : cc q * (|e| * (Pk y x * (R - L))) =
        |cc q * (e * (Complex.arg (y - R) - Complex.arg (y - L)))| := by
      rw [he, abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (mul_nonneg _ (sub_nonneg.2 hLR))]
      exact le_trans (by positivity) hP
    rw [e1, key]
    have h2 : |cc q * (2 * Complex.arg (y - W) + ∑ i, rr w i * Complex.arg (y - VV a w t i))| ≤
        cc q * ((2 + Sw w) * π) := by
      rw [abs_mul, abs_of_pos hc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]; linarith [hp W]
    have h3 : |chi q * (Lf a t z).im| ≤ |chi q| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hDa
    have := abs_le.1 hB
    have := neg_abs_le b; have := le_abs_self b
    have := abs_le.1 h2; have := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith
  have h4 : |e| * (R - L) * (1 / D ^ 2) ≤ |e| * (Pk y x * (R - L)) := by
    have : 0 ≤ R - L := sub_nonneg.2 hLR
    calc _ = |e| * (1 / D ^ 2 * (R - L)) := by ring
      _ ≤ _ := by gcongr
  have h5 : |e| * (Pk y x * (R - L)) ≤ (B + |b| + |chi q|) / cc q + (2 + Sw w) * π := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hc]
    linarith
  have h6 := h4.trans h5
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h6
  linarith

section
variable {S : Set ℝ≥0} {Wt et : ℝ≥0 → ℝ} {m : ℝ≥0 → HTest → ℝ}

theorem approx (ha : a.valid) (hw : w.legal) (hq : 0 < q)
    (hS : ∀ t ∈ S, a.formula q w b t (Wt t) (et t) (m t))
    (hc : ∀ k : ℕ, HighCont a m (((k : ℝ) : ℂ) * Complex.I)) (T : ℝ≥0) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ 1 ≤ K ∧ (∀ k ≥ K, ContinuousOn (fun t => Mb (m t) (((k : ℝ) : ℂ) * Complex.I)) (Iic T)) ∧
      ∀ t ∈ S, t ≤ T → ∀ k ≥ K, |Fk q w b (m t) k - Ap a w t (Wt t) (et t)| ≤ C / k := by
  have hcc := cc_pos hq
  obtain ⟨M₀, hM₀⟩ := (N29_3.isCompact_image ha.1 T).isBounded.exists_norm_le
  set M := max M₀ 1 with hMd
  have hM0 : 1 ≤ M := le_max_right _ _
  have hM : ∀ s ≤ T, ‖a.η s‖ ≤ M := fun s hs =>
    (hM₀ _ ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (50 * M)
  have him : ∀ k : ℕ, ((((k : ℝ) : ℂ) * Complex.I)).im = k := fun k => by simp
  have hc0 := hc k₀ T M hM0 hM (by rw [him]; exact hk₀)
  have hcomp : IsCompact (Iic T) := by
    have : Iic T = Icc 0 T := by ext x; simp
    rw [this]; exact isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hc0
  set z₀ : ℂ := ((k₀ : ℝ) : ℂ) * Complex.I
  set E := (‖z₀‖ + M + 6 * M) ^ 2 * ((B + |b| + |chi q|) / cc q + (2 + Sw w) * π) with hE
  set M' := max M E with hM'
  have hMM : M ≤ M' := le_max_left _ _
  have hM'0 : 1 ≤ M' := hM0.trans hMM
  have hEE : E ≤ EE w M' := by
    have h1 : E ≤ M' := le_max_right _ _
    have := mul_nonneg (Sw_nonneg w) (UU_nonneg w (by linarith : 0 ≤ M'))
    unfold EE; linarith
  obtain ⟨K, hK⟩ := exists_nat_ge (100 * M')
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hCA : 0 ≤ CA q w M' := by
    have := UU_nonneg w (by linarith : 0 ≤ M')
    have := EE_nonneg w (by linarith : 0 ≤ M')
    have := Sw_nonneg w
    unfold CA; positivity
  refine ⟨CA q w M' / (2 * cc q), K, by positivity, hK1, fun k hk => ?_, fun t ht htT k hk => ?_⟩
  · have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    exact hc k T M hM0 hM (by rw [him]; linarith)
  · have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    have hMt : ∀ s ≤ t, ‖a.η s‖ ≤ M := fun s hs => hM s (hs.trans htT)
    have hMt' : ∀ s ≤ t, ‖a.η s‖ ≤ M' := fun s hs => (hMt s hs).trans hMM
    have hf := hS t ht
    have hB' := hB t htT
    rw [Real.norm_eq_abs, Mb_eq ha hM0 hMt (by rw [him]; linarith) hf] at hB'
    have h1 := (e_bound ha hq hM0 hMt (z := z₀) (by rw [him]; exact hk₀) hB').trans hEE
    have h2 := N_read ha hw hM'0 hMt' hq hf.1 h1 (b := b) (k := k) (by linarith)
    have h3 := Mb_eq ha hM0 hMt (z := ((k : ℝ) : ℂ) * Complex.I) (by rw [him]; linarith) hf
    have e1 : Fk q w b (m t) k - Ap a w t (Wt t) (et t) = -((k : ℝ) *
        (Nz a q w b t (Wt t) (et t) (((k : ℝ) : ℂ) * Complex.I) - K0 q w b) +
          2 * cc q * Ap a w t (Wt t) (et t)) / (2 * cc q) := by
      unfold Fk; rw [h3]; field_simp; ring
    rw [e1, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * cc q), div_right_comm]
    gcongr

theorem Abar_spec (ha : a.valid) (hw : w.legal) (hq : 0 < q) (hSd : Dense S)
    (hS : ∀ t ∈ S, a.formula q w b t (Wt t) (et t) (m t))
    (hc : ∀ k : ℕ, HighCont a m (((k : ℝ) : ℂ) * Complex.I)) :
    (∀ t, Tendsto (Fk q w b (m t)) atTop (𝓝 (Abar q w b (m t)))) ∧
      Continuous (fun t => Abar q w b (m t)) ∧
      ∀ t ∈ S, Abar q w b (m t) = Ap a w t (Wt t) (et t) := by
  have key : ∀ T : ℝ≥0, ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ 1 ≤ K ∧
      (∀ k ≥ K, ContinuousOn (fun t => Fk q w b (m t) k) (Iio T)) ∧
      (∀ t < T, ∀ k ≥ K, ∀ j ≥ K, |Fk q w b (m t) k - Fk q w b (m t) j| ≤ C / k + C / j) := by
    intro T
    obtain ⟨C, K, hC, hK, hco, happ⟩ := approx ha hw hq hS hc T
    have hco' : ∀ k ≥ K, ContinuousOn (fun t => Fk q w b (m t) k) (Iio T) := fun k hk => by
      have h1 := (hco k hk).mono Iio_subset_Iic_self
      exact ((continuousOn_const.mul (h1.sub continuousOn_const)).neg).div_const _
    refine ⟨C, K, hC, hK, hco', fun t ht k hk j hj => ?_⟩
    have hcl : t ∈ closure (Iio T ∩ S) := hSd.open_subset_closure_inter isOpen_Iio ht
    refine ContinuousWithinAt.closure_le hcl
      ((((hco' k hk).sub (hco' j hj)).abs t ht).mono inter_subset_left) continuousWithinAt_const ?_
    rintro s ⟨hs, hsS⟩
    have h1 := happ s hsS (le_of_lt hs) k hk
    have h2 := happ s hsS (le_of_lt hs) j hj
    change |Fk q w b (m s) k - Fk q w b (m s) j| ≤ _
    calc _ = |(Fk q w b (m s) k - Ap a w s (Wt s) (et s)) - (Fk q w b (m s) j - Ap a w s (Wt s) (et s))| := by
          congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h2)
  have hlim0 : ∀ C : ℝ, Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat
  have hten : ∀ t, Tendsto (Fk q w b (m t)) atTop (𝓝 (Abar q w b (m t))) := by
    intro t
    obtain ⟨C, K, hC, hK, -, h⟩ := key (t + 1)
    have hcau : CauchySeq (Fk q w b (m t)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      have h1 := (hlim0 C).eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 h1
      refine ⟨max N K, fun n hn => ?_⟩
      have h2 := h t (lt_add_one t) n ((le_max_right _ _).trans hn) (max N K) (le_max_right _ _)
      rw [Real.dist_eq]
      have h3 := hN n ((le_max_left _ _).trans hn)
      have h4 := hN (max N K) (le_max_left _ _)
      linarith
    exact hcau.tendsto_limUnder
  have hrate : ∀ T : ℝ≥0, ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ 1 ≤ K ∧
      (∀ k ≥ K, ContinuousOn (fun t => Fk q w b (m t) k) (Iio T)) ∧
      ∀ t < T, ∀ k ≥ K, |Fk q w b (m t) k - Abar q w b (m t)| ≤ C / k := by
    intro T
    obtain ⟨C, K, hC, hK, hco, h⟩ := key T
    refine ⟨C, K, hC, hK, hco, fun t ht k hk => ?_⟩
    have h1 : Tendsto (fun j => |Fk q w b (m t) k - Fk q w b (m t) j|) atTop
        (𝓝 |Fk q w b (m t) k - Abar q w b (m t)|) := (tendsto_const_nhds.sub (hten t)).abs
    have h2 : Tendsto (fun j : ℕ => C / k + C / (j : ℝ)) atTop (𝓝 (C / k + 0)) :=
      tendsto_const_nhds.add (hlim0 C)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto h1 h2 ((eventually_ge_atTop K).mono fun j hj => h t ht k hk j hj)
  refine ⟨hten, ?_, fun t ht => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨C, K, hC, hK, hco, h⟩ := hrate (t + 1)
    have hu : TendstoUniformlyOn (fun (k : ℕ) t => Fk q w b (m t) k) (fun t => Abar q w b (m t))
        atTop (Iio (t + 1)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(hlim0 C).eventually_lt_const hε, eventually_ge_atTop K] with k hk hkK s hs
      rw [dist_comm, Real.dist_eq]
      exact (h s hs k hkK).trans_lt hk
    exact (hu.continuousOn ((eventually_ge_atTop K).mono fun k hk => hco k hk).frequently).continuousAt
      (isOpen_Iio.mem_nhds (lt_add_one t))
  · obtain ⟨C, K, hC, hK, -, h⟩ := approx ha hw hq hS hc t
    refine tendsto_nhds_unique (hten t) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hlim0 C)
    filter_upwards [eventually_ge_atTop K] with k hk
    exact h t ht le_rfl k hk

end

end IGBlueprint.Lib.N29_4Fin
