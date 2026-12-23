import IGBlueprint.Lib.N79_1DkfStubEvB

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubEvent.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 2039 to 2894). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical


noncomputable section Proof_GoodNullRel

/-! Part (rel) of piece (c): on a measurable set of full measure the branches of a piece are Borel functions of the
chart, and `Rel` is one equation on the window of the code. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)

/-! ### logarithms and derivatives as limits -/

def segPt (c v : ℂ) (n k : ℕ) : ℂ := c + ((k : ℝ) / n : ℝ) * (v - c)

def liftSum (h : ℂ → ℂ) (c v : ℂ) : ℂ :=
  limUnder atTop fun n => ∑ k ∈ Finset.range n, Complex.log (h (segPt c v n (k + 1)) / h (segPt c v n k))

def dlim (f : ℂ → ℂ) (w : ℂ) : ℂ := limUnder atTop fun n : ℕ => (f (w + (n : ℂ)⁻¹) - f w) * n

theorem segPt_mem {c v : ℂ} {r : ℝ} (hv : v ∈ ball c r) {n k : ℕ} (hk : k ≤ n) : segPt c v n k ∈ ball c r := by
  rw [mem_ball, dist_eq_norm] at hv ⊢
  have h1 : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)
  have h0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  rw [segPt, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hv

theorem liftSum_eq {ℓ h : ℂ → ℂ} {c v : ℂ} {r : ℝ} (hℓ : ContinuousOn ℓ (ball c r))
    (he : ∀ z ∈ ball c r, Complex.exp (ℓ z) = h z) (hv : v ∈ ball c r) : liftSum h c v = ℓ v - ℓ c := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  set γ : ℝ → ℂ := fun s => c + (s : ℂ) * (v - c) with hγ
  have hγm : MapsTo γ (Icc 0 1) (ball c r) := fun s hs => by
    rw [mem_ball, dist_eq_norm, hγ]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    rw [mem_ball, dist_eq_norm] at hv
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hv
  have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    (hℓ.comp hγc.continuousOn hγm)
  obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < d :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (Iio_mem_nhds hd)
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hmem : ∀ k ≤ n, (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩
  have hstep : ∀ k ∈ Finset.range n, Complex.log (h (segPt c v n (k + 1)) / h (segPt c v n k)) =
      ℓ (segPt c v n (k + 1)) - ℓ (segPt c v n k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdist : dist (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) < d := by
      have e : ((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n = 1 / n := by push_cast; ring
      rw [Real.dist_eq, e, abs_of_nonneg (by positivity)]
      exact hn
    have h1 := hdu _ (hmem _ hk) _ (hmem _ hk.le) hdist
    rw [dist_eq_norm] at h1
    change ‖ℓ (segPt c v n (k + 1)) - ℓ (segPt c v n k)‖ < π at h1
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm _) h1
    rw [abs_lt] at h2
    rw [← he _ (segPt_mem hv hk), ← he _ (segPt_mem hv hk.le), ← Complex.exp_sub,
      Complex.log_exp h2.1 h2.2.le]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => ℓ (segPt c v n k))]
  have e1 : segPt c v n n = v := by
    rw [segPt, div_self hn']
    push_cast
    ring
  have e0 : segPt c v n 0 = c := by
    simp [segPt]
  rw [e0, e1]

theorem dlim_eq {f : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ f w) : dlim f w = deriv f w := by
  refine Tendsto.limUnder_eq ?_
  have h1 := h.hasDerivAt.tendsto_slope_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (by exact_mod_cast hn.ne')
  refine (h1.comp h2).congr fun n => ?_
  show ((n : ℂ)⁻¹)⁻¹ • (f (w + (n : ℂ)⁻¹) - f w) = _
  rw [inv_inv, smul_eq_mul, mul_comm]

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}

theorem measurable_liftSum (hF : ∀ w, Measurable fun ω => F ω w) (c v : ℂ) :
    Measurable fun ω => liftSum (F ω) c v := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (ω : Ω) =>
    ∑ k ∈ Finset.range n, Complex.log (F ω (segPt c v n (k + 1)) / F ω (segPt c v n k))) fun n => ?_).measurable
  exact (Finset.measurable_sum _ fun k _ => Complex.measurable_log.comp ((hF _).div (hF _))).stronglyMeasurable

theorem measurable_dlim (hF : ∀ w, Measurable fun ω => F ω w) (w : ℂ) : Measurable fun ω => dlim (F ω) w := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (ω : Ω) =>
    (F ω (w + (n : ℂ)⁻¹) - F ω w) * n) fun n => ?_).measurable
  exact (((hF _).sub (hF _)).mul_const _).stronglyMeasurable

end Meas

/-! ### the canonical branches of a code -/

def L1 (G : ℂ → ℂ) (j : Code) (v : ℂ) : ℂ :=
  Complex.log (j.c0 / G j.c0) + (j.2.2.2.1 : ℂ) * (2 * π * Complex.I) + liftSum (fun w => w / G w) j.c0 v

def L2 (G : ℂ → ℂ) (j : Code) (v : ℂ) : ℂ :=
  -Complex.log (dlim G j.c0) + (j.2.2.2.2 : ℂ) * (2 * π * Complex.I) - liftSum (dlim G) j.c0 v

def gfun (k s : ℝ) (G : ℂ → ℂ) (j : Code) (v : ℂ) : ℝ := chi k * (L2 G j v).im - s * (L1 G j v).im

theorem has_G {f : ℂ → ℂ} {j : Code} {P : Piece} (hP : Has f j P) : P.G f = fun w => f w / (j.R : ℂ) := by
  funext w
  simp only [Piece.G, hP.2.1]

theorem has_B {f : ℂ → ℂ} {j : Code} {P : Piece} (hP : Has f j P) : P.B = j.B := by
  obtain ⟨-, -, hc, hr, -⟩ := hP
  show ball P.c0 (P.r0 : ℝ) = ball j.c0 (j.r0 : ℝ)
  rw [hc, hr]

theorem has_L {f : ℂ → ℂ} {j : Code} {P : Piece} (hP : Has f j P) {v : ℂ} (hv : v ∈ j.B) :
    P.ℓ1 v = L1 (fun w => f w / (j.R : ℂ)) j v ∧ P.ℓ2 v = L2 (fun w => f w / (j.R : ℂ)) j v := by
  have hG := has_G hP
  have hB := has_B hP
  obtain ⟨hPok, -, -, -, h1, h2⟩ := hP
  obtain ⟨-, -, -, -, d1, d2, e1, e2⟩ := hPok
  rw [hB] at d1 d2 e1 e2
  rw [hG] at e1 e2 h1 h2
  set G : ℂ → ℂ := fun w => f w / (j.R : ℂ) with hGdef
  have hc : j.c0 ∈ j.B := mem_ball_self (lt_of_le_of_lt dist_nonneg hv)
  have hd0 : ∀ z ∈ j.B, deriv G z ≠ 0 := fun z hz => by
    rw [e2 z hz]
    exact Complex.exp_ne_zero _
  have hdl : ∀ z ∈ j.B, dlim G z = deriv G z := fun z hz =>
    dlim_eq (differentiableAt_of_deriv_ne_zero (hd0 z hz))
  have l1 := liftSum_eq (ℓ := P.ℓ1) (h := fun w => w / G w) (c := j.c0) (r := j.r0) (v := v)
    d1.continuousOn e1 hv
  have l2 := liftSum_eq (ℓ := fun z => -P.ℓ2 z) (h := dlim G) (c := j.c0) (r := j.r0) (v := v)
    d2.neg.continuousOn (fun z hz => by rw [hdl z hz]; exact (e2 z hz).symm) hv
  constructor
  · rw [L1, l1, ← h1]
    ring
  · rw [L2, l2, hdl _ hc, ← h2]
    ring

/-! ### restriction and pull back -/

theorem window_le {S T : Set ℂ} (h : S ⊆ T) : win S ≤ win T := interior_mono h

theorem restrict_restrict {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T) (hTD : T ⊆ D) (φ : DiskField) :
    restrictField (win S) (restrictField (win T) φ) = restrictField (win S) φ := by
  have hDo : IsOpen (D : Set ℂ) := isOpen_ball
  have h1 : win S ≤ win T := window_le hST
  have h2 : win T ≤ dWin := window_le hTD
  refine DFunLike.ext _ _ fun τ => ?_
  rw [IGBlueprint.Lib.N4_7.restrictField_apply h1, IGBlueprint.Lib.N4_7.restrictField_apply h2,
    IGBlueprint.Lib.N4_7.restrictField_apply (h1.trans h2)]
  congr 1
  ext z
  rw [IGBlueprint.Lib.N4_7.asTest_apply h2, IGBlueprint.Lib.N4_7.asTest_apply h1,
    IGBlueprint.Lib.N4_7.asTest_apply (h1.trans h2)]

theorem restrict_pullAdd {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T) {G : ℂ → ℂ} {g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G T) (hi : InjOn G T) (hm : MapsTo G T D) (hg : ContinuousOn g T) (h : DiskField) :
    restrictField (win S) (pullAdd (win T) G g h) = pullAdd (win S) G g h := by
  have eS : points (win S) = S := interior_win hS
  have eT : points (win T) = T := interior_win hT
  have eD : points dWin = D := interior_win isOpen_ball
  have h1 : win S ≤ win T := window_le hST
  obtain ⟨Q, hQs, hQr, -, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := win T) (f := G)
    (b := g) (by rw [eT]; exact hd) (by rw [eT]; exact hi) (by rw [eT, eD]; exact hm) (by rw [eT]; exact hg)
  obtain ⟨Q', hQs', hQr', -, hQv'⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := win S) (f := G)
    (b := g) (by rw [eS]; exact hd.mono hST) (by rw [eS]; exact hi.mono hST)
    (by rw [eS, eD]; exact hm.mono_left hST) (by rw [eS]; exact hg.mono hST)
  have hd0 : ∀ v ∈ T, deriv G v ≠ 0 := fun v hv => QuantumZipper.CA.deriv_ne_zero_of_injOn hT hd hi hv
  refine DFunLike.ext _ _ fun τ => ?_
  have hτ : ∀ z, asTest (win T) τ z = τ z := fun z => by rw [IGBlueprint.Lib.N4_7.asTest_apply h1]
  have hτ0 : ∀ z, z ∉ S → τ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hh => hz (by
      have := τ.tsupport_subset hh
      rwa [show ((win S : TopologicalSpace.Opens ℂ) : Set ℂ) = S from eS] at this)
  have key : Q (asTest (win T) τ) = Q' τ := by
    ext y
    by_cases hy : y ∈ G '' T
    · obtain ⟨v, hv, rfl⟩ := hy
      have hn : ‖deriv G v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 v hv))
      refine mul_right_cancel₀ hn ?_
      rw [hQv (asTest (win T) τ) v (by rw [eT]; exact hv), hτ]
      by_cases hvS : v ∈ S
      · rw [hQv' τ v (by rw [eS]; exact hvS)]
      · have h0 : Q' τ (G v) = 0 := image_eq_zero_of_notMem_tsupport fun hh => hvS (by
          obtain ⟨u, hu, e⟩ := hQs' τ hh
          rw [eS] at hu
          exact hi (hST hu) hv e ▸ hu)
        rw [h0, zero_mul, hτ0 v hvS]
    · have a : Q (asTest (win T) τ) y = 0 := image_eq_zero_of_notMem_tsupport fun hh => hy (by
        have := hQs (asTest (win T) τ) hh
        rwa [eT] at this)
      have b : Q' τ y = 0 := image_eq_zero_of_notMem_tsupport fun hh => hy (by
        have := hQs' τ hh
        rw [eS] at this
        exact image_mono hST this)
      rw [a, b]
  rw [IGBlueprint.Lib.N4_7.restrictField_apply h1, hQr, hQr', key]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hτ])

/-! ### the measurable form of `relBit` -/

theorem measurable_strength (q : ℝ) : Measurable fun a : CircleWord => a.strength q := by
  have htot : Measurable fun a : CircleWord => a.total := by
    have h := IGBlueprint.Lib.N21_1Pair.measurable_wordSum (a := (id : CircleWord → CircleWord)) measurable_id
      (f := fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
    refine (congrArg Measurable (funext fun a => ?_)).mp h
    simp [CircleWord.total]
  unfold CircleWord.strength
  exact measurable_const.add ((measurable_const.add htot).div_const _)

theorem rel_data (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : Measurable ℓ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) (j : Code) (hBD : j.B ⊆ D \ {0}) :
    ∃ M : Set (Pt p), MeasurableSet M ∧ (∀ u ∈ M, RecConf (chart p Φ u) ∧ okBit p Φ j u ∧ u.2.1 ∈ radGood) ∧
      (∀ᵐ u ∂stubLaw p, RecConf (chart p Φ u) → okBit p Φ j u → u ∈ M) ∧
      ∃ Q : Set (Pt p × DiskField), MeasurableSet Q ∧ (∀ q ∈ Q, q.1 ∈ M) ∧
        ∀ u ∈ M, ∀ P, Has (chart p Φ u) j P → ∀ φ', ((u, φ') ∈ Q ↔ PRel p ℓ Φ u P φ') := by
  have hfin := finite_stubLaw p hp
  set E : Set (Pt p) := ({u | RecConf (chart p Φ u)} ∩ {u | okBit p Φ j u}) ∩ {u | u.2.1 ∈ radGood} with hE
  have hEm : NullMeasurableSet E (stubLaw p) := by
    refine NullMeasurableSet.inter (NullMeasurableSet.inter ?_ (okPart p Φ hp L hL hΦ j))
      (measurable_snd.fst measurableSet_radGood).nullMeasurableSet
    have h := confPart p Φ hp L hL hΦ
    exact (nullMeasurableSet_univ.congr (h.mono fun u hu => propext ⟨fun _ => hu, fun _ => trivial⟩))
  obtain ⟨M, hME, hM, hMae⟩ := hEm.exists_measurable_subset_ae_eq
  have hBo : IsOpen j.B := isOpen_ball
  have eV : points (win j.B) = j.B := interior_win hBo
  have hBD' : j.B ⊆ D := hBD.trans diff_subset
  have eD : points dWin = D := interior_win isOpen_ball
  set G : Pt p → ℂ → ℂ := fun u => if u ∈ M then fun v => Φ (u.1, v) / (j.R : ℂ) else id with hG
  set g : Pt p → ℂ → ℝ := fun u => if u ∈ M then gfun p.q (str p u) (fun v => Φ (u.1, v) / (j.R : ℂ)) j else 0
    with hg
  -- what a point of `M` carries
  have hM' : ∀ u ∈ M, ∃ P, Has (chart p Φ u) j P ∧ DifferentiableOn ℂ (G u) j.B ∧ InjOn (G u) j.B ∧
      MapsTo (G u) j.B D ∧ ContinuousOn (g u) j.B ∧ G u = P.G (chart p Φ u) ∧
      EqOn (g u) (fun v => chi p.q * (P.ℓ2 v).im - str p u * (P.ℓ1 v).im) j.B := by
    intro u hu
    obtain ⟨⟨hconf, P, hP⟩, -⟩ := hME hu
    have hGu : G u = P.G (chart p Φ u) := by
      rw [hG, has_G hP]
      exact if_pos hu
    have hgu : EqOn (g u) (fun v => chi p.q * (P.ℓ2 v).im - str p u * (P.ℓ1 v).im) j.B := by
      intro v hv
      have h := has_L hP hv
      simp only [hg, if_pos hu, gfun, h.1, h.2]
      rfl
    have hPB := has_B hP
    have hPok := hP.1
    obtain ⟨hR, -, hsub, hbound, d1, d2, -, -⟩ := hPok
    rw [hPB] at d1 d2
    have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    refine ⟨P, hP, ?_, ?_, ?_, ?_, hGu, hgu⟩
    · rw [hGu]
      exact (hconf.1.mono hBD).div_const _
    · rw [hGu]
      exact fun a ha b hb hab => hconf.2.1 (hBD ha) (hBD hb) ((div_left_inj' hRc).1 hab)
    · rw [hGu]
      intro v hv
      have hv' : v ∈ closedBall P.c0 (P.r0 : ℝ) := by
        rw [← hPB] at hv
        exact ball_subset_closedBall hv
      show P.G (chart p Φ u) v ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Piece.G, norm_div, Complex.norm_natCast]
      exact (div_lt_one (by exact_mod_cast hR)).2 (hbound v hv')
    · refine ContinuousOn.congr ?_ hgu
      exact ((Complex.continuous_im.comp_continuousOn d2.continuousOn).const_smul (chi p.q)).sub
        ((Complex.continuous_im.comp_continuousOn d1.continuousOn).const_smul (str p u))
  have hGd : ∀ u, DifferentiableOn ℂ (G u) (points (win j.B)) := fun u => by
    rw [eV]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, h, -⟩ := hM' u hu
      exact h
    · rw [hG]
      simp only [if_neg hu]
      exact differentiableOn_id
  have hGi : ∀ u, InjOn (G u) (points (win j.B)) := fun u => by
    rw [eV]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, -, h, -⟩ := hM' u hu
      exact h
    · rw [hG]
      simp only [if_neg hu]
      exact Function.injective_id.injOn
  have hGm : ∀ u, MapsTo (G u) (points (win j.B)) (points dWin) := fun u => by
    rw [eV, eD]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, -, -, h, -⟩ := hM' u hu
      exact h
    · rw [hG]
      simp only [if_neg hu]
      exact fun v hv => hBD' hv
  have hgc : ∀ u, ContinuousOn (g u) (points (win j.B)) := fun u => by
    rw [eV]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, -, -, -, h, -⟩ := hM' u hu
      exact h
    · rw [hg]
      simp only [if_neg hu]
      exact continuousOn_const
  -- measurability of the family
  set F : Pt p → ℂ → ℂ := fun u v => Φ (u.1, v) / (j.R : ℂ) with hF
  have hFm : ∀ v, Measurable fun u => F u v := fun v =>
    (hΦ.1.comp (measurable_fst.prodMk measurable_const)).div_const _
  have hsm : Measurable fun u : Pt p => str p u :=
    (measurable_strength p.q).comp measurable_fst.snd.snd
  have hGmeas : ∀ z ∈ points (win j.B), Measurable fun u => G u z := by
    intro z _
    have e : (fun u => G u z) = fun u => if u ∈ M then F u z else z := by
      funext u
      simp only [hG]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hM (hFm z) measurable_const
  have hL1 : ∀ v, Measurable fun u => L1 (F u) j v := fun v =>
    ((Complex.measurable_log.comp (measurable_const.div (hFm _))).add_const _).add
      (measurable_liftSum (F := fun u w => w / F u w) (fun w => measurable_const.div (hFm w)) _ _)
  have hL2 : ∀ v, Measurable fun u => L2 (F u) j v := fun v =>
    ((Complex.measurable_log.comp (measurable_dlim hFm _)).neg.add_const _).sub
      (measurable_liftSum (F := fun u => dlim (F u)) (fun w => measurable_dlim hFm w) _ _)
  have hgmeas : ∀ z ∈ points (win j.B), Measurable fun u => g u z := by
    intro z _
    have e : (fun u => g u z) = fun u => if u ∈ M then gfun p.q (str p u) (F u) j z else 0 := by
      funext u
      simp only [hg]
      split_ifs <;> rfl
    rw [e]
    refine Measurable.ite hM ?_ measurable_const
    exact ((Complex.measurable_im.comp (hL2 z)).const_mul _).sub (hsm.mul (Complex.measurable_im.comp (hL1 z)))
  have hpull := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := win j.B) G g hGd hGi hGm
    hGmeas hgc hgmeas
  have hstub : Measurable fun u : Pt p => stubField p ℓ u.1 u.2.2 :=
    hℓ.comp (measurable_fst.snd.snd.prodMk measurable_snd.snd)
  set Q : Set (Pt p × DiskField) := {q | q.1 ∈ M ∧ restrictField (win j.B) (stubField p ℓ q.1.1 q.1.2.2) =
    pullAdd (win j.B) (G q.1) (g q.1) q.2} with hQ
  have hQm : MeasurableSet Q := by
    refine (measurable_fst hM).inter (IGBlueprint.Lib.N26_1.measurableSet_fld_eq ?_ ?_)
    · exact (IGBlueprint.Lib.N2_3R.measurable_restrictField (window_le hBD')).comp (hstub.comp measurable_fst)
    · exact hpull.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨M, hM, fun u hu => ⟨(hME hu).1.1, (hME hu).1.2, (hME hu).2⟩, ?_, Q, hQm, fun q hq => hq.1,
    fun u hu P hP φ' => ⟨?_, ?_⟩⟩
  · filter_upwards [ae_stubLaw_radGood p hp L hL, hMae.mem_iff] with u hu hiff h1 h2
    exact hiff.2 ⟨⟨h1, h2⟩, hu⟩
  · rintro ⟨-, heq⟩
    obtain ⟨P1, hP1, hd, hi, hm, hc, hGu, hgu⟩ := hM' u hu
    refine rel_congr (same_of_has hP1 hP) (fun c η hsub => ?_)
    rw [has_B hP1] at hsub
    have h1 := congrArg (restrictField (win (ball c η))) heq
    change restrictField (win (ball c η)) (restrictField (win j.B) (stubField p ℓ u.1 u.2.2)) =
      restrictField (win (ball c η)) (pullAdd (win j.B) (G u) (g u) φ') at h1
    rw [restrict_restrict isOpen_ball hBo hsub hBD',
      restrict_pullAdd isOpen_ball hBo hsub hd hi hm hc] at h1
    rw [h1, ← hGu]
    refine pullAdd_congr_add _ fun z hz => ?_
    rw [interior_win isOpen_ball] at hz
    exact hgu (hsub hz)
  · intro hrel
    obtain ⟨P1, hP1, hd, hi, hm, hc, hGu, hgu⟩ := hM' u hu
    have hrel1 := rel_congr (same_of_has hP hP1) hrel
    refine ⟨hu, ?_⟩
    have h1 := hrel1 j.c0 j.r0 (by rw [has_B hP1]; exact subset_rfl)
    change restrictField (win j.B) (stubField p ℓ u.1 u.2.2) =
      pullAdd (win j.B) (P1.G (chart p Φ u)) _ φ' at h1
    show restrictField (win j.B) (stubField p ℓ u.1 u.2.2) = pullAdd (win j.B) (G u) (g u) φ'
    rw [h1, ← hGu]
    refine pullAdd_congr_add _ fun z hz => ?_
    rw [eV] at hz
    exact (hgu hz).symm

theorem relPart (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : Measurable ℓ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) : RelPart p ℓ Φ := by
  have hfin := finite_stubLaw p hp
  intro j
  by_cases hBD : j.B ⊆ D \ {0}
  swap
  · have e : {u : Pt p | relBit p ℓ Φ j u} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => hBD ?_
      obtain ⟨P, hP, -⟩ := hu
      rw [← has_B hP]
      exact ball_subset_closedBall.trans hP.1.2.2.1
    rw [e]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨M, hM, hME, hae, Q, hQm, hQM, hQ⟩ := rel_data p hp L hL ℓ hℓ Φ hΦ j hBD
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hproj := IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre hQm (stubLaw p)
  refine hproj.congr ?_
  filter_upwards [confPart p Φ hp L hL hΦ, hae] with u hconf hmem
  refine propext ⟨?_, ?_⟩
  · rintro ⟨φ', hφ⟩
    have hu : u ∈ M := hQM _ hφ
    obtain ⟨-, ⟨P, hP⟩, -⟩ := hME u hu
    exact ⟨P, hP, φ', (hQ u hu P hP φ').1 hφ⟩
  · rintro ⟨P, hP, φ', hrel⟩
    have hu : u ∈ M := hmem hconf ⟨P, hP⟩
    exact ⟨φ', (hQ u hu P hP φ').2 hrel⟩

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullRel

noncomputable section Proof_GoodNullEx

/-! Part (ex) of piece (c): the existence of a ray clause for one index is null measurable. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1RadialRay

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem forall_ball_iff {h : unitInterval → ℂ} (hh : Continuous h) (c : ℂ) (r : ℝ) :
    (∀ σ, h σ ∈ ball c r) ↔ ∃ m : ℕ, ∀ k, dist (h (denseSeq unitInterval k)) c ≤ r - 1 / ((m : ℝ) + 1) := by
  constructor
  · intro H
    obtain ⟨σ0, -, hmax⟩ := (isCompact_univ (X := unitInterval)).exists_isMaxOn univ_nonempty
      (hh.dist (continuous_const (y := c))).continuousOn
    have h0 : dist (h σ0) c < r := mem_ball.1 (H σ0)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
    refine ⟨m, fun k => ?_⟩
    have := hmax (mem_univ (denseSeq unitInterval k))
    simp only [mem_setOf_eq] at this
    linarith
  · rintro ⟨m, hm⟩ σ
    have hcl : IsClosed {σ : unitInterval | dist (h σ) c ≤ r - 1 / ((m : ℝ) + 1)} :=
      isClosed_le (hh.dist continuous_const) continuous_const
    have h1 : dist (h σ) c ≤ r - 1 / ((m : ℝ) + 1) :=
      (denseRange_denseSeq unitInterval).induction_on σ hcl hm
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact mem_ball.2 (by linarith)

theorem ball_subset_image_iff {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ G U)
    (hi : InjOn G U) {c0 c : ℂ} {r ε : ℝ} (hε : 0 < ε) (hsub : closedBall c0 r ⊆ U) :
    ball c ε ⊆ G '' ball c0 r ↔ c ∈ G '' ball c0 r ∧ ∀ v ∈ sphere c0 r, ε ≤ dist (G v) c := by
  constructor
  · intro H
    refine ⟨H (mem_ball_self hε), fun v hv => ?_⟩
    by_contra hlt
    obtain ⟨v', hv', e⟩ := H (mem_ball.2 (not_le.1 hlt))
    have := hi (hsub (ball_subset_closedBall hv')) (hsub (sphere_subset_closedBall hv)) e
    rw [this, mem_ball] at hv'
    rw [mem_sphere] at hv
    linarith
  · rintro ⟨hc, hs⟩
    have hbU : ball c0 r ⊆ U := ball_subset_closedBall.trans hsub
    have hW : IsOpen (G '' ball c0 r) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      have han := hd.analyticAt (hU.mem_nhds (hbU hz))
      rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hd hi (hbU hz))]
      exact image_mem_map (isOpen_ball.mem_nhds hz)
    have hK : IsClosed (G '' closedBall c0 r) :=
      ((isCompact_closedBall c0 r).image_of_continuousOn (hd.continuousOn.mono hsub)).isClosed
    refine (convex_ball c ε).isPreconnected.subset_of_closure_inter_subset hW
      ⟨c, mem_ball_self hε, hc⟩ ?_
    rintro y ⟨hy, hyb⟩
    obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hy
    rcases lt_or_eq_of_le (mem_closedBall.1 hv) with h | h
    · exact ⟨v, mem_ball.2 h, rfl⟩
    · exact absurd (mem_ball.1 hyb) (not_lt.2 (hs v (mem_sphere.2 h)))

theorem measurable_liftSum₂ {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hF : Measurable fun q : Ω × ℂ => F q.1 q.2) (c : ℂ) :
    Measurable fun q : Ω × ℂ => liftSum (F q.1) c q.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (q : Ω × ℂ) =>
    ∑ k ∈ Finset.range n, Complex.log (F q.1 (segPt c q.2 n (k + 1)) / F q.1 (segPt c q.2 n k))) fun n => ?_).measurable
  have h : ∀ n k, Measurable fun q : Ω × ℂ => F q.1 (segPt c q.2 n k) := fun n k => by
    have hs : Measurable fun q : Ω × ℂ => segPt c q.2 n k := by
      simp only [segPt]
      fun_prop
    exact hF.comp (measurable_fst.prodMk hs)
  exact (Finset.measurable_sum _ fun k _ => Complex.measurable_log.comp ((h _ _).div (h _ _))).stronglyMeasurable

theorem ofFun_eq_ofRaw (f : ℝ → Sph) (r : RawCurve) (h : ∀ σ : unitInterval, r σ = f σ) :
    Curve.ofFun f = Curve.ofRaw r := by
  unfold Curve.ofFun
  congr 1
  refine ContinuousMap.ext fun σ => ?_
  rw [h]
  exact Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = f u) ⟨r, h⟩ σ

theorem measurable_rays (p : PairParameters) (hp : p.good) (hpg : PlaneGraph (.flow p.q 0 0)) (c : ℂ)
    (δ η ε β : ℝ) (z₀ : ℂ) (hz : z₀ ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (hD : ball c ε ⊆ D)
    (hβ : ∀ ζ ∈ ball c ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) :
    Measurable fun q : Pt p × DiskField =>
      ray p.q (str p q.1) β (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z₀ q.2 := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hex : ∃ F : Fld (around (win (ball c η)) z₀) → Curve, Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun _ => 0) (around (win (ball c δ)) z₀) (around (win (ball c ε)) z₀),
        F (restrictField (around (win (ball c η)) z₀) x.2) = x.1.exitPath (around (win (ball c δ)) z₀) := by
    obtain ⟨F, hF, -, hae⟩ := IGBlueprint.Lib.N79_1.ray_member_of_planeGraph p.q hq hpg c z₀ hz h1 h2
    exact ⟨F, hF, hae⟩
  have hF := (Classical.epsilon_spec hex).1
  have hO : points (win (ball c η)) = ball c η := interior_win isOpen_ball
  have eD : points dWin = D := interior_win isOpen_ball
  have hηD : ball c η ⊆ D := (ball_subset_ball h2.le).trans hD
  have hcont : ContinuousOn (argAt β) (ball c η) := by
    have e : argAt β = fun ζ => β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)) := rfl
    rw [e]
    refine continuousOn_const.add fun ζ hζ => ?_
    have h := hβ ζ (ball_subset_ball h2.le hζ)
    exact ((Complex.continuousAt_arg (Or.inl h)).comp (f := fun u => u * Complex.exp (-(β : ℂ) * Complex.I))
      (by fun_prop)).continuousWithinAt
  have hstr : Measurable fun u : Pt p => str p u := (measurable_strength p.q).comp measurable_fst.snd.snd
  have hpull := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := win (ball c η))
    (fun _ : Pt p => id) (fun u ζ => str p u * argAt β ζ) (fun _ => differentiableOn_id) (fun _ => injOn_id _)
    (fun _ v hv => by rw [hO] at hv; rw [eD]; exact hηD hv) (fun _ _ => measurable_const)
    (fun u => by rw [hO]; exact continuousOn_const.mul hcont) (fun _ _ => hstr.mul_const _)
  have hmv : Measurable (moveField (U := win (ball c η)) (around (win (ball c η)) z₀) z₀ 0) := by
    refine IGBlueprint.Lib.N25_1.measurable_moveField z₀ 0 fun v hv => ?_
    rw [IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc, mem_ball, dist_eq_norm] at hv
    rw [hO, mem_ball, dist_eq_norm]
    rwa [show v + z₀ - c = v - (c - z₀) by ring]
  have htr : Measurable fun a : Curve => a.map (translate z₀) :=
    IGBlueprint.Lib.N26_3Fin.measurable_mapCurve (IGBlueprint.Lib.N30_2Trace.continuous_translate z₀)
  have hsw : Measurable fun q : Pt p × DiskField => (q.2, q.1) := measurable_snd.prodMk measurable_fst
  have hmain : Measurable ((fun x : Fld dWin × Pt p =>
      pullAdd (win (ball c η)) id (fun ζ => str p x.2 * argAt β ζ) x.1) ∘ fun q : Pt p × DiskField => (q.2, q.1)) :=
    Measurable.comp hpull hsw
  have hall := Measurable.comp htr (Measurable.comp hF (Measurable.comp hmv hmain))
  refine Eq.subst (motive := Measurable) (funext fun q => ?_) hall
  simp only [Function.comp_apply]
  unfold ray
  trace_state
  rfl

theorem exPart (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : Measurable ℓ) (w : ℕ → ℂ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) : ExPart p ℓ w Φ := by
  have hfin := finite_stubLaw p hp
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  rintro ⟨j, e, κ, a', b'⟩
  set C : Prop := κ.2.2.1 < κ.2.2.2.1 ∧ κ.2.2.2.1 < κ.ε ∧ ball κ.c (κ.ε : ℝ) ⊆ D ∧
    ∀ ζ ∈ ball κ.c (κ.ε : ℝ), 0 < (ζ * Complex.exp (-((κ.2.2.2.2.2 : ℝ) : ℂ) * Complex.I)).re with hCdef
  have hnec : ∀ u, exBit p ℓ w Φ (j, e, κ, a', b') u → j.B ⊆ D \ {0} ∧ C := by
    rintro u ⟨P, hP, φ', -, a, b, h1, h2, h3, -, -, -, -, -, -, -, -, h12, -⟩
    have hPB := has_B hP
    obtain ⟨⟨hR, -, hsub, hbound, -⟩, hPR, -⟩ := hP
    refine ⟨?_, h1, h2, ?_, h12⟩
    · rw [← hPB]
      exact ball_subset_closedBall.trans hsub
    · refine h3.trans ?_
      rintro _ ⟨v, hv, rfl⟩
      show P.G (chart p Φ u) v ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Piece.G, norm_div, Complex.norm_natCast]
      exact (div_lt_one (by exact_mod_cast hR)).2 (hbound v (ball_subset_closedBall hv))
  by_cases hBC : j.B ⊆ D \ {0} ∧ C
  swap
  · have he : {u : Pt p | exBit p ℓ w Φ (j, e, κ, a', b') u} = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hBC (hnec u hu)
    rw [he]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨hBD, hδη, hηε, hDc, hβ⟩ := hBC
  have hδη' : (κ.2.2.1 : ℝ) < κ.2.2.2.1 := by exact_mod_cast hδη
  have hηε' : (κ.2.2.2.1 : ℝ) < (κ.ε : ℝ) := by exact_mod_cast hηε
  obtain ⟨M, hM, hME, hae, Q, hQm, hQM, hQ⟩ := rel_data p hp L hL ℓ hℓ Φ hΦ j hBD
  set G : Pt p → ℂ → ℂ := fun u v => Φ (u.1, v) / (j.R : ℂ) with hG
  have hΦm : Measurable fun q : Pt p × ℂ => Φ (q.1.1, q.2) := hΦ.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hGm : Measurable fun q : Pt p × ℂ => G q.1 q.2 := hΦm.div_const _
  have hfacts : ∀ u ∈ M, ∃ P, Has (chart p Φ u) j P ∧ 0 < j.R ∧ closedBall j.c0 (j.r0 : ℝ) ⊆ D \ {0} ∧
      DifferentiableOn ℂ (G u) (D \ {0}) ∧ InjOn (G u) (D \ {0}) := by
    intro u hu
    obtain ⟨hconf, ⟨P, hP⟩, -⟩ := hME u hu
    have hP' := hP
    obtain ⟨⟨hR, -, hsub, -⟩, hPR, hc, hr, -⟩ := hP'
    have hR' : 0 < j.R := hPR ▸ hR
    have hRc : (j.R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    refine ⟨P, hP, hR', ?_, hconf.1.div_const _, fun x hx y hy hxy =>
      hconf.2.1 hx hy ((div_left_inj' hRc).1 hxy)⟩
    rw [hc, hr] at hsub
    exact hsub
  -- the image condition
  set B1 : Set (Pt p) := {u | u ∈ M ∧ ball κ.c (κ.ε : ℝ) ⊆ G u '' j.B} with hB1
  have hB1m : NullMeasurableSet B1 (stubLaw p) := by
    by_cases hε : (0 : ℝ) < (κ.ε : ℝ)
    swap
    · have he : B1 = M := by
        ext u
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        rw [ball_eq_empty.2 (not_lt.1 hε)]
        exact empty_subset _
      rw [he]
      exact hM.nullMeasurableSet
    have h1 : NullMeasurableSet {u : Pt p | ∃ v, (u, v) ∈ {q : Pt p × ℂ | q.1 ∈ M ∧ q.2 ∈ j.B ∧ G q.1 q.2 = κ.c}}
        (stubLaw p) := by
      refine IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ (stubLaw p)
      exact (measurable_fst hM).inter ((measurable_snd isOpen_ball.measurableSet).inter
        (measurableSet_eq_fun hGm measurable_const))
    have h2 : NullMeasurableSet {u : Pt p | ∀ v ∈ sphere j.c0 (j.r0 : ℝ), (κ.ε : ℝ) ≤ dist (G u v) κ.c}
        (stubLaw p) :=
      null_all (P := fun (u : Pt p) v => (κ.ε : ℝ) ≤ dist (G u v) κ.c) _
        (measurableSet_le measurable_const (hGm.dist measurable_const)) isClosed_sphere.measurableSet
    refine (hM.nullMeasurableSet.inter (h1.inter h2)).congr (Eventually.of_forall fun u => propext ?_)
    change (u ∈ M ∧ (∃ v, u ∈ M ∧ v ∈ j.B ∧ G u v = κ.c) ∧
      ∀ v ∈ sphere j.c0 (j.r0 : ℝ), (κ.ε : ℝ) ≤ dist (G u v) κ.c) ↔
      (u ∈ M ∧ ball κ.c (κ.ε : ℝ) ⊆ G u '' j.B)
    refine and_congr_right fun hu => ?_
    obtain ⟨-, -, -, hsub, hd, hi⟩ := hfacts u hu
    unfold Code.B
    rw [ball_subset_image_iff isOpen_punct hd hi hε hsub]
    exact and_congr_left' ⟨fun ⟨v, _, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hu, hv, h⟩⟩
  -- whether the base point lies in the piece
  set E1 : Set (Pt p) := {u | ∃ v, (u, v) ∈ {q : Pt p × ℂ | q.1 ∈ M ∧ q.2 ∈ j.B ∧ Φ (q.1.1, q.2) = w κ.1}} with hE1
  have hE1m : NullMeasurableSet E1 (stubLaw p) := by
    refine IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ (stubLaw p)
    exact (measurable_fst hM).inter ((measurable_snd isOpen_ball.measurableSet).inter
      (measurableSet_eq_fun hΦm measurable_const))
  have hpts : ∀ u ∈ M, ∀ P, Has (chart p Φ u) j P →
      P.pts (chart p Φ u) w κ.1 = if u ∈ E1 then w κ.1 / (j.R : ℂ) else 0 := by
    intro u hu P hP
    have hBD' : P.B ⊆ D \ {0} := (has_B hP).symm ▸ hBD
    have hinj : InjOn (chart p Φ u) (D \ {0}) := (hME u hu).1.2.1
    have hE : u ∈ E1 ↔ ∃ v ∈ P.B, chart p Φ u v = w κ.1 := by
      rw [has_B hP]
      exact ⟨fun ⟨v, _, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hu, hv, h⟩⟩
    unfold Piece.pts diskPts
    by_cases h : u ∈ E1
    · obtain ⟨v, hv, hfv⟩ := hE.1 h
      have him : w κ.1 ∈ chart p Φ u '' (D \ {0}) := ⟨v, hBD' hv, hfv⟩
      have hinv : Function.invFunOn (chart p Φ u) (D \ {0}) (w κ.1) = v :=
        hinj (Function.invFunOn_mem him) (hBD' hv) ((Function.invFunOn_eq him).trans hfv.symm)
      rw [if_pos h, if_pos him, hinv, if_pos hv, has_G hP]
      exact congrArg (· / (j.R : ℂ)) hfv
    · rw [if_neg h]
      refine if_neg fun hmem => h (hE.2 ?_)
      by_cases him : w κ.1 ∈ chart p Φ u '' (D \ {0})
      · rw [if_pos him] at hmem
        exact ⟨_, hmem, Function.invFunOn_eq him⟩
      · rw [if_neg him] at hmem
        exact absurd rfl (hBD' hmem).2
  -- the tip stays in the piece
  set d : ℕ → unitInterval := denseSeq unitInterval with hd
  set tm : ℝ × ℝ → unitInterval → ℝ≥0 := fun ab σ => (ab.1 + (ab.2 - ab.1) * σ).toNNReal with htm
  set S : Set (Pt p × ℝ × ℝ) := {x | x.1 ∈ M ∧
    ∃ m : ℕ, ∀ k, dist (tipT (x.1.2.1, tm x.2 (d k))) j.c0 ≤ (j.r0 : ℝ) - 1 / ((m : ℝ) + 1)} with hS
  have htmm : ∀ σ : unitInterval, Measurable fun x : Pt p × ℝ × ℝ => tipT (x.1.2.1, tm x.2 σ) := fun σ =>
    measurable_tipT.comp (measurable_fst.snd.fst.prodMk (Measurable.real_toNNReal (by fun_prop)))
  have hSm : MeasurableSet S := by
    refine (measurable_fst hM).inter ?_
    have he : {x : Pt p × ℝ × ℝ | ∃ m : ℕ, ∀ k, dist (tipT (x.1.2.1, tm x.2 (d k))) j.c0 ≤
        (j.r0 : ℝ) - 1 / ((m : ℝ) + 1)} = ⋃ m : ℕ, ⋂ k : ℕ, {x | dist (tipT (x.1.2.1, tm x.2 (d k))) j.c0 ≤
        (j.r0 : ℝ) - 1 / ((m : ℝ) + 1)} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    refine (congrArg MeasurableSet he).mpr ?_
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k =>
      measurableSet_le ((htmm (d k)).dist measurable_const) measurable_const
  have htipc : ∀ u ∈ M, ∀ ab : ℝ × ℝ, Continuous fun σ => tipT (u.2.1, tm ab σ) := by
    intro u hu ab
    have hr := (hME u hu).2.2
    have hA := allGen_of_radGood hr
    have h0 : IGBlueprint.Lib.RadSew.shiftW u.2.1.W 0 = u.2.1.W := by
      funext s
      simp [IGBlueprint.Lib.RadSew.shiftW]
    have hc : Continuous (radialTip u.2.1.W) := h0 ▸ hA.tip 0
    have e : (fun σ => tipT (u.2.1, tm ab σ)) = fun σ => radialTip u.2.1.W (tm ab σ) :=
      funext fun σ => tipT_eq hr _
    rw [e]
    exact hc.comp (continuous_real_toNNReal.comp (by fun_prop))
  have hSiff : ∀ u ∈ M, ∀ ab : ℝ × ℝ, ((u, ab) ∈ S ↔ ∀ σ, tipT (u.2.1, tm ab σ) ∈ j.B) := by
    intro u hu ab
    unfold Code.B
    rw [forall_ball_iff (htipc u hu ab)]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  -- the path as a curve
  have hrawc : ∀ x ∈ S, Continuous fun σ : unitInterval => pt (G x.1 (tipT (x.1.2.1, tm x.2 σ))) := by
    intro x hx
    have hu : x.1 ∈ M := hx.1
    obtain ⟨-, -, -, -, hdG, -⟩ := hfacts x.1 hu
    exact OnePoint.continuous_coe.comp (hdG.continuousOn.comp_continuous (htipc _ hu _)
      fun σ => hBD ((hSiff _ hu _).1 hx σ))
  set A : Pt p × ℝ × ℝ → Curve := fun x => if h : x ∈ S then Curve.ofRaw ⟨_, hrawc x h⟩ else default with hA
  have hAm : Measurable A := by
    rw [hA]
    refine Measurable.dite (f := fun z : S => Curve.ofRaw ⟨_, hrawc z.1 z.2⟩) ?_ measurable_const hSm
    refine (IGBlueprint.Lib.CurveBorel.continuous_ofRaw).measurable.comp (ContinuousMap.measurable_iff_eval.2 fun σ => ?_)
    have h1 : Measurable fun x : Pt p × ℝ × ℝ => pt (G x.1 (tipT (x.1.2.1, tm x.2 σ))) :=
      OnePoint.continuous_coe.measurable.comp (hGm.comp (measurable_fst.prodMk (htmm σ)))
    exact h1.comp measurable_subtype_coe
  -- the angle
  set Gv : Pt p × ℂ → ℂ := fun q => L1 (G q.1) j q.2 with hGv
  have hGvm : Measurable Gv := by
    have h1 : Measurable fun q : Pt p × ℂ => Complex.log (j.c0 / G q.1 j.c0) :=
      Complex.measurable_log.comp (measurable_const.div (hGm.comp (measurable_fst.prodMk measurable_const)))
    have h2 := measurable_liftSum₂ (F := fun (u : Pt p) v => v / G u v) (measurable_snd.div hGm) j.c0
    exact (h1.add_const _).add h2
  set ang : Pt p × ℝ → ℝ := fun x => coverA (x.1.2.1, x.2.toNNReal) -
    (Gv (x.1, tipT (x.1.2.1, x.2.toNNReal))).im with hang
  have hangm : Measurable ang := by
    have h1 : Measurable fun x : Pt p × ℝ => (x.1.2.1, x.2.toNNReal) :=
      measurable_fst.snd.fst.prodMk measurable_snd.real_toNNReal
    exact (measurable_coverA.comp h1).sub (Complex.measurable_im.comp
      (hGvm.comp (measurable_fst.prodMk (measurable_tipT.comp h1))))
  -- the projected set for a fixed base point
  let R : ℂ → Pt p × DiskField → Curve := fun z₀ q => ray p.q (str p q.1) (κ.2.2.2.2.2 : ℝ)
    (win (ball κ.c (κ.2.2.1 : ℝ))) (win (ball κ.c (κ.2.2.2.1 : ℝ))) (win (ball κ.c (κ.ε : ℝ))) z₀ q.2
  let T : ℂ → Set (Pt p × DiskField × ℝ × ℝ × ℝ × ℝ) := fun z₀ => {x |
    (x.1, x.2.1) ∈ Q ∧ 0 < x.2.2.1 ∧ x.2.2.1 < a' ∧ (b' : ℝ) < x.2.2.2.1 ∧ x.2.2.2.1 - x.2.2.1 < e ∧
    tipT (x.1.2.1, x.2.2.1.toNNReal) ∈ j.B ∧ (x.1, x.2.2.1, x.2.2.2.1) ∈ S ∧
    |(κ.2.2.2.2.2 : ℝ) - ang (x.1, x.2.2.1)| < e ∧ x.2.2.2.2.1 ∈ unitInterval ∧
    x.2.2.2.2.2 ∈ Icc x.2.2.2.2.1 1 ∧
    (R z₀ (x.1, x.2.1)).part x.2.2.2.2.1 x.2.2.2.2.2 = A (x.1, x.2.2.1, x.2.2.2.1)}
  set X : ℂ → Set (Pt p) := fun z₀ => {u | z₀ ∈ ball κ.c (κ.2.2.1 : ℝ) ∧ ∃ y, (u, y) ∈ T z₀} with hX
  have hXm : ∀ z₀, NullMeasurableSet (X z₀) (stubLaw p) := by
    intro z₀
    by_cases hz : z₀ ∈ ball κ.c (κ.2.2.1 : ℝ)
    swap
    · have he : X z₀ = ∅ := eq_empty_of_forall_notMem fun u hu => hz hu.1
      rw [he]
      exact MeasurableSet.empty.nullMeasurableSet
    have he : X z₀ = {u | ∃ y, (u, y) ∈ T z₀} := by
      ext u
      exact and_iff_right hz
    rw [he]
    refine IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ (stubLaw p)
    have hR : Measurable (R z₀) := measurable_rays p hp hpg κ.c _ _ _ _ z₀ hz hδη' hηε' hDc hβ
    have hu : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.1 := measurable_fst
    have ha : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.1 := measurable_snd.snd.fst
    have hb : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.2.1 := measurable_snd.snd.snd.fst
    have hs : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.2.2.1 :=
      measurable_snd.snd.snd.snd.fst
    have ht : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.2.2.2 :=
      measurable_snd.snd.snd.snd.snd
    have huf : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1) := hu.prodMk measurable_snd.fst
    refine MeasurableSet.inter (huf hQm) (MeasurableSet.inter (measurableSet_lt measurable_const ha)
      (MeasurableSet.inter (measurableSet_lt ha measurable_const)
      (MeasurableSet.inter (measurableSet_lt measurable_const hb)
      (MeasurableSet.inter (measurableSet_lt (hb.sub ha) measurable_const)
      (MeasurableSet.inter ?_ (MeasurableSet.inter ((hu.prodMk (ha.prodMk hb)) hSm)
      (MeasurableSet.inter ?_ (MeasurableSet.inter (hs measurableSet_Icc)
      (MeasurableSet.inter ?_ ?_)))))))))
    · exact (measurable_tipT.comp (hu.snd.fst.prodMk ha.real_toNNReal)) isOpen_ball.measurableSet
    · exact measurableSet_lt (measurable_const.sub (hangm.comp (hu.prodMk ha))).norm measurable_const
    · exact (measurableSet_le hs ht).inter (measurableSet_le ht measurable_const)
    · exact measurableSet_eq_fun (IGBlueprint.Lib.CurveMeas.measurable_part.comp
        ((hR.comp huf).prodMk (hs.prodMk ht))) (hAm.comp (hu.prodMk (ha.prodMk hb)))
  -- on a point of `M` the clause is read from `T`
  have key : ∀ u ∈ M, ∀ P, Has (chart p Φ u) j P → ∀ (φ' : DiskField) (a b : ℝ),
      ((u, φ') ∈ Q ∧ Inner p w Φ u P φ' e κ a' b' a b) ↔
      (ball κ.c (κ.ε : ℝ) ⊆ G u '' j.B ∧ P.pts (chart p Φ u) w κ.1 ∈ ball κ.c (κ.2.2.1 : ℝ) ∧
        ∃ s t : ℝ, (u, φ', a, b, s, t) ∈ T (P.pts (chart p Φ u) w κ.1)) := by
    intro u hu P hP φ' a b
    have hr := (hME u hu).2.2
    have hPB := has_B hP
    have hPG : P.G (chart p Φ u) = G u := has_G hP
    have htip : ∀ t : ℝ≥0, radialTip u.2.1.W t = tipT (u.2.1, t) := fun t => (tipT_eq hr t).symm
    have hall : (∀ σ ∈ Icc (0 : ℝ) 1, radialTip u.2.1.W (a + (b - a) * σ).toNNReal ∈ P.B) ↔ (u, a, b) ∈ S := by
      rw [hSiff u hu (a, b), hPB]
      exact ⟨fun h σ => htip _ ▸ h σ σ.2, fun h σ hσ => (htip _).symm ▸ h ⟨σ, hσ⟩⟩
    have hang' : tipT (u.2.1, a.toNNReal) ∈ j.B → P.angle u.2.1 a.toNNReal = ang (u, a) := by
      intro h
      unfold Piece.angle
      rw [htip, (has_L hP h).1]
      simp only [hang, hGv, coverA_eq hr, hG]
      rfl
    have hpath : (u, a, b) ∈ S →
        (Curve.ofFun fun s => pt (P.path (chart p Φ u) u.2.1 (a + (b - a) * s).toNNReal)) = A (u, a, b) := by
      intro h
      simp only [hA, dif_pos h]
      refine ofFun_eq_ofRaw _ _ fun σ => ?_
      show pt (G u (tipT (u.2.1, tm (a, b) σ))) = _
      unfold Piece.path
      rw [hPG, htip]
    unfold Inner
    simp only [hPG]
    constructor
    · rintro ⟨hq, -, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, h13⟩
      have h9S := hall.1 h10
      rw [htip, hPB] at h9
      rw [hang' h9] at h11
      rw [hpath h9S] at h13
      obtain ⟨s, hs, t, ht, hst⟩ := h13
      rw [hPB] at h3
      exact ⟨h3, h4, s, t, hq, h5, h6, h7, h8, h9, h9S, h11, hs, ht, hst⟩
    · rintro ⟨h3, h4, s, t, hq, h5, h6, h7, h8, h9, h9S, h11, hs, ht, hst⟩
      rw [← hang' h9] at h11
      refine ⟨hq, hδη, hηε, hPB.symm ▸ h3, h4, h5, h6, h7, h8, (htip _).symm ▸ hPB.symm ▸ h9, hall.2 h9S,
        h11, hβ, ?_⟩
      rw [hpath h9S]
      exact ⟨s, hs, t, ht, hst⟩
  have hfinal : NullMeasurableSet (B1 ∩ (E1 ∩ X (w κ.1 / (j.R : ℂ)) ∪ E1ᶜ ∩ X 0)) (stubLaw p) :=
    hB1m.inter ((hE1m.inter (hXm _)).union (hE1m.compl.inter (hXm _)))
  refine hfinal.congr ?_
  filter_upwards [confPart p Φ hp L hL hΦ, hae] with u hconf hmem
  have hsplit : ∀ P : Piece, u ∈ M → Has (chart p Φ u) j P →
      (u ∈ E1 ∩ X (w κ.1 / (j.R : ℂ)) ∪ E1ᶜ ∩ X 0 ↔ u ∈ X (P.pts (chart p Φ u) w κ.1)) := by
    intro P hu hP
    rw [hpts u hu P hP]
    by_cases h : u ∈ E1
    · simp [h]
    · simp [h]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hB, hEX⟩
    have hu : u ∈ M := hB.1
    obtain ⟨P, hP, -⟩ := hfacts u hu
    obtain ⟨hz, ⟨φ', a, b, s, t⟩, hy⟩ := (hsplit P hu hP).1 hEX
    have hq : (u, φ') ∈ Q := hy.1
    have h := (key u hu P hP φ' a b).2 ⟨hB.2, hz, s, t, hy⟩
    exact ⟨P, hP, φ', (hQ u hu P hP φ').1 hq, a, b, h.2⟩
  · rintro ⟨P, hP, φ', hrel, a, b, hin⟩
    have hu : u ∈ M := hmem hconf ⟨P, hP⟩
    have h := (key u hu P hP φ' a b).1 ⟨(hQ u hu P hP φ').2 hrel, hin⟩
    obtain ⟨hb, hz, s, t, hy⟩ := h
    exact ⟨⟨hu, hb⟩, (hsplit P hu hP).2 ⟨hz, (φ', a, b, s, t), hy⟩⟩

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullEx

namespace IGBlueprint.QLines

open IGBlueprint.Lib.N20_0 (PlaneRecord)

section StubChart

open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- **piece (c)** -/
theorem stub_goodNull (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) :
    StubGoodNull p ℓ (TopologicalSpace.denseSeq ℂ) Φ := by
  have hfin := IGBlueprint.QLines.GoodNull.finite_stubLaw p hp
  exact IGBlueprint.QLines.GoodNull.goodNull_of_parts p ℓ _ Φ hΦ.1
    (IGBlueprint.QLines.GoodNull.tipPart p hp L hL) (IGBlueprint.QLines.GoodNull.confPart p Φ hp L hL hΦ)
    (IGBlueprint.QLines.GoodNull.formPart p ℓ _ Φ) (IGBlueprint.QLines.GoodNull.okPart p Φ hp L hL hΦ)
    (IGBlueprint.QLines.GoodNull.relPart p hp L hL ℓ hℓ.1 Φ hΦ)
    (IGBlueprint.QLines.GoodNull.exPart p hp L hL hpg ℓ hℓ.1 _ Φ hΦ)


end StubChart

end IGBlueprint.QLines
