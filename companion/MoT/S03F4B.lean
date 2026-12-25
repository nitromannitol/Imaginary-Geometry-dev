import MoT.S03F4A
import MoT.S03F1F

/-!
# F4, part B: the pairing `(h, u)_∇` in the Gaussian space of a field

`CG S P h`: the pairings of `h` with the tests of `S` are centered Gaussian. `X = (h, u)_∇` is unique,
centered Gaussian, linear in `u`; limits of such `X` are such `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {S : Submodule ℝ (Test U)}
  {h : Ω → Fld U}

/-- The pairings of `h` with the tests of `S` are centered Gaussian. -/
structure CG (S : Submodule ℝ (Test U)) (P : Measure Ω) (h : Ω → Fld U) : Prop where
  prob : IsProbabilityMeasure P
  meas : AEMeasurable h P
  gauss : ∀ φ ∈ S, ∃ v : ℝ≥0, P.map (fun ω => h ω φ) = gaussianReal 0 v

theorem int_mul {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY

namespace CG

theorem aem (H : CG S P h) (φ : Test U) : AEMeasurable (fun ω => h ω φ) P :=
  (measurable_eval φ).comp_aemeasurable H.meas

theorem memLp (H : CG S P h) {φ : Test U} (hφ : φ ∈ S) : MemLp (fun ω => h ω φ) 2 P := by
  obtain ⟨v, hv⟩ := H.gauss φ hφ
  have h1 : MemLp (id : ℝ → ℝ) 2 (P.map fun ω => h ω φ) := by rw [hv]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (H.aem φ)).1 h1

theorem mean (H : CG S P h) {φ : Test U} (hφ : φ ∈ S) : ∫ ω, h ω φ ∂P = 0 := by
  obtain ⟨v, hv⟩ := H.gauss φ hφ
  have := integral_map (f := fun x : ℝ => x) (H.aem φ) aestronglyMeasurable_id
  rw [hv, integral_id_gaussianReal] at this
  exact this.symm

theorem process (H : CG S P h) : IsGaussianProcess (fun (φ : S) (ω : Ω) => h ω φ.1) P := by
  have := H.prob
  have key : ∀ I : Finset S, AEMeasurable (fun ω => I.restrict fun φ : S => h ω φ.1) P :=
    fun I => aemeasurable_pi_iff.2 fun i => H.aem i.1.1
  refine ⟨fun I => ⟨key I, ?_⟩⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  let χ : S := ∑ i : I, L (Pi.single i 1) • i.1
  obtain ⟨v, hv⟩ := H.gauss χ.1 χ.2
  refine ⟨0, v, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable (key I), ← hv]
  congr 1
  funext ω
  show L (I.restrict fun φ : S => h ω φ.1) = h ω χ.1
  have hχ : χ.1 = ∑ i : I, L (Pi.single i 1) • i.1.1 := by
    simp only [χ, Submodule.coe_sum, Submodule.coe_smul]
  rw [hχ, map_sum]
  have e := pi_eq_sum_univ' (I.restrict fun φ : S => h ω φ.1)
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

end CG

/-! ## `(h, u)_∇` -/

theorem IsDir.memLp (H : CG S P h) {u : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X) : MemLp X 2 P := by
  obtain ⟨φ, hφ, hl⟩ := hX.lim
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h1 : MemLp (fun ω => h ω (φ n) - X ω) 2 P :=
    ⟨((H.aem _).sub hX.meas).aestronglyMeasurable, hn⟩
  have h2 := (H.memLp (hφ n)).sub h1
  refine h2.ae_eq (Eventually.of_forall fun ω => ?_)
  simp

theorem lp_tendsto (H : CG S P h) {φ : ℕ → Test U} (hφ : ∀ n, φ n ∈ S) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hl : Tendsto (fun n => eLpNorm (fun ω => h ω (φ n) - X ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => (H.memLp (hφ n)).toLp _) atTop (𝓝 (hX.toLp X)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hl.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(H.memLp (hφ n)).coeFn_toLp, hX.coeFn_toLp] with ω a b
  rw [Pi.sub_apply, a, b]

theorem IsDir.mem_space (H : CG S P h) {u : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X) :
    (hX.memLp H).toLp X ∈
      LQGMetric.MarkovGauss.gaussSpace (fun (φ : S) ω => h ω φ.1) (fun φ => H.memLp φ.2) := by
  obtain ⟨φ, hφ, hl⟩ := hX.lim
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (lp_tendsto H hφ (hX.memLp H) hl)
    (Eventually.of_forall fun n =>
      LQGMetric.MarkovGauss.toLp_mem_gaussSpace (X := fun (φ : S) ω => h ω φ.1)
        (fun φ => H.memLp φ.2) ⟨φ n, hφ n⟩)

/-- `E X Y` is the limit of `E (h, φ n) Y`. -/
theorem lim_mul (H : CG S P h) {φ : ℕ → Test U} (hφ : ∀ n, φ n ∈ S) {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P)
    (hl : Tendsto (fun n => eLpNorm (fun ω => h ω (φ n) - X ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, h ω (φ n) * Y ω ∂P) atTop (𝓝 (∫ ω, X ω * Y ω ∂P)) := by
  have h1 := (lp_tendsto H hφ hX hl).inner (𝕜 := ℝ) (tendsto_const_nhds (x := hY.toLp Y))
  have e : ∀ {Z : Ω → ℝ} (hZ : MemLp Z 2 P), inner ℝ (hZ.toLp Z) (hY.toLp Y) = ∫ ω, Z ω * Y ω ∂P := by
    intro Z hZ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hZ.coeFn_toLp, hY.coeFn_toLp] with ω a b
    rw [a, b]; simp [mul_comm]
  simpa only [e] using h1

/-- `(h, u)_∇` is unique. -/
theorem IsDir.unique (H : CG S P h) {u : ℂ → ℝ} {X Y : Ω → ℝ} (hX : IsDir S P h u X)
    (hY : IsDir S P h u Y) : X =ᵐ[P] Y := by
  have mX := hX.memLp H
  have mY := hY.memLp H
  have mD := mX.sub mY
  have key : ∀ {Z : Ω → ℝ} {w : ℂ → ℝ}, IsDir S P h w Z → ∫ ω, Z ω * (X - Y) ω ∂P = 0 := by
    intro Z w hZ
    obtain ⟨φ, hφ, hl⟩ := hZ.lim
    refine tendsto_nhds_unique (lim_mul H hφ (hZ.memLp H) mD hl) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    have i1 := int_mul mX (H.memLp (hφ n))
    have i2 := int_mul mY (H.memLp (hφ n))
    have e : (fun ω => h ω (φ n) * (X - Y) ω) = fun ω => X ω * h ω (φ n) - Y ω * h ω (φ n) := by
      funext ω; simp only [Pi.sub_apply]; ring
    rw [e, integral_sub i1 i2, hX.cov _ (hφ n), hY.cov _ (hφ n), sub_self]
  have h0 : ∫ ω, ((X - Y) ω) ^ 2 ∂P = 0 := by
    have e : (fun ω => ((X - Y) ω) ^ 2) = fun ω => X ω * (X - Y) ω - Y ω * (X - Y) ω := by
      funext ω; simp only [Pi.sub_apply]; ring
    rw [e, integral_sub (int_mul mX mD) (int_mul mY mD), key hX, key hY, sub_self]
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) mD.integrable_sq).1 h0
  filter_upwards [h1] with ω hω
  have h2 : ((X - Y) ω) ^ 2 = 0 := hω
  have := pow_eq_zero_iff two_ne_zero |>.1 h2
  simpa [sub_eq_zero] using this

/-- `(h, u - v)_∇ = (h, u)_∇ - (h, v)_∇`. -/
theorem IsDir.sub (H : CG S P h) {u v : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U))
    (hv : LocallyIntegrableOn v (points U)) {X Y : Ω → ℝ} (hX : IsDir S P h u X)
    (hY : IsDir S P h v Y) : IsDir S P h (fun z => u z - v z) fun ω => X ω - Y ω := by
  refine ⟨hX.meas.sub hY.meas, ?_, fun φ hφ => ?_⟩
  · obtain ⟨φ, hφ, h1⟩ := hX.lim
    obtain ⟨ψ, hψ, h2⟩ := hY.lim
    refine ⟨fun n => φ n - ψ n, fun n => S.sub_mem (hφ n) (hψ n), ?_⟩
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      fun n => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_le ((H.aem (φ n)).sub hX.meas).aestronglyMeasurable
      ((H.aem (ψ n)).sub hY.meas).aestronglyMeasurable one_le_two)
    congr 1
    funext ω
    simp only [map_sub, Pi.sub_apply]
    ring
  · have e : (fun ω => (X ω - Y ω) * h ω φ) = fun ω => X ω * h ω φ - Y ω * h ω φ := by
      funext ω; ring
    have e' : (fun z => (u z - v z) * φ z) = fun z => u z * φ z - v z * φ z := by funext z; ring
    rw [e, e', integral_sub (int_mul (hX.memLp H) (H.memLp hφ))
      (int_mul (hY.memLp H) (H.memLp hφ)), hX.cov φ hφ, hY.cov φ hφ,
      integral_sub (integrable_mul_test hu φ) (integrable_mul_test hv φ)]

/-- `(h, u)_∇` is centered Gaussian. -/
theorem IsDir.gauss (H : CG S P h) {u : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X) :
    P.map X = gaussianReal 0 (∫ ω, X ω ^ 2 ∂P).toNNReal := by
  have := H.prob
  have h1 := LQGMetric.MarkovGauss.isCGauss_of_mem_gaussSpace H.process (fun φ => H.mean φ.2)
    (fun φ => H.memLp φ.2) (hX.mem_space H)
  obtain ⟨v, hv⟩ := h1.map_eq
  rw [Measure.map_congr (hX.memLp H).coeFn_toLp] at hv
  have h2 := (moments_of_law hX.meas v.2 (by rw [hv]; simp)).2.2
  rw [h2, hv]; simp

/-! ## Limits -/

/-- A Cauchy sequence of pairings has a limit. -/
theorem exists_lim (H : CG S P h) {φ : ℕ → Test U} (hφ : ∀ n, φ n ∈ S)
    (hC : Tendsto (fun p : ℕ × ℕ => ∫ ω, (h ω (φ p.1) - h ω (φ p.2)) ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ X : Ω → ℝ, AEMeasurable X P ∧
      Tendsto (fun n => eLpNorm (fun ω => h ω (φ n) - X ω) 2 P) atTop (𝓝 0) := by
  have hm := fun n => H.memLp (hφ n)
  have hC : CauchySeq fun n => (hm n).toLp _ := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have e : ∀ p : ℕ × ℕ, eLpNorm (⇑((hm p.1).toLp _) - ⇑((hm p.2).toLp _)) 2 P =
        ENNReal.ofReal (√(∫ ω, (h ω (φ p.1) - h ω (φ p.2)) ^ 2 ∂P)) := by
      intro p
      refine Eq.trans ?_ (eLpNorm_two ((hm p.1).sub (hm p.2)))
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hm p.1).coeFn_toLp, (hm p.2).coeFn_toLp] with ω a b
      rw [Pi.sub_apply, a, b]
    simp only [e]
    simpa using ENNReal.tendsto_ofReal hC.sqrt
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hC
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hY
  refine ⟨Y, (Lp.aestronglyMeasurable Y).aemeasurable, ?_⟩
  refine hY.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hm n).coeFn_toLp] with ω a
  rw [Pi.sub_apply, a]

/-- **First limit.** A Cauchy sequence of pairings whose covariances tend to `(u, φ)`. -/
theorem dir_of_tests (H : CG S P h) {φ : ℕ → Test U} (hφ : ∀ n, φ n ∈ S) {u : ℂ → ℝ} {E : ℝ}
    (hC : Tendsto (fun p : ℕ × ℕ => ∫ ω, (h ω (φ p.1) - h ω (φ p.2)) ^ 2 ∂P) atTop (𝓝 0))
    (hc : ∀ ψ ∈ S, Tendsto (fun n => ∫ ω, h ω (φ n) * h ω ψ ∂P) atTop (𝓝 (∫ z, u z * ψ z)))
    (hE : Tendsto (fun n => ∫ ω, h ω (φ n) ^ 2 ∂P) atTop (𝓝 E)) :
    ∃ X, IsDir S P h u X ∧ ∫ ω, X ω ^ 2 ∂P = E := by
  obtain ⟨X, hXm, hl⟩ := exists_lim H hφ hC
  have hX : MemLp X 2 P := by
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h1 : MemLp (fun ω => h ω (φ n) - X ω) 2 P := ⟨((H.aem _).sub hXm).aestronglyMeasurable, hn⟩
    exact ((H.memLp (hφ n)).sub h1).ae_eq (Eventually.of_forall fun ω => by simp)
  refine ⟨X, ⟨hXm, ⟨φ, hφ, hl⟩, fun ψ hψ =>
    tendsto_nhds_unique (lim_mul H hφ hX (H.memLp hψ) hl) (hc ψ hψ)⟩, ?_⟩
  have h2 := (lp_tendsto H hφ hX hl).norm.pow 2
  have e : ∀ {Z : Ω → ℝ} (hZ : MemLp Z 2 P), ‖hZ.toLp Z‖ ^ 2 = ∫ ω, Z ω ^ 2 ∂P := by
    intro Z hZ
    rw [Lp.norm_toLp, eLpNorm_two hZ, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp only [e] at h2
  exact tendsto_nhds_unique h2 hE

/-- A class of regular functions: closed under differences, with square integrable gradients. -/
structure Nice (V : Set (ℂ → ℝ)) (U : Window) : Prop where
  sub : ∀ v ∈ V, ∀ w ∈ V, (fun z => v z - w z) ∈ V
  cont : ∀ v ∈ V, ContinuousOn v (points U)
  grad : ∀ v ∈ V, MemLp (gradient v) 2 (volume.restrict (points U))
  gsub : ∀ v ∈ V, ∀ w ∈ V, ∀ᵐ z ∂(volume.restrict (points U)),
    gradient (fun z => v z - w z) z = gradient v z - gradient w z

theorem Nice.loc {V : Set (ℂ → ℝ)} (hV : Nice V U) {v : ℂ → ℝ} (hv : v ∈ V) :
    LocallyIntegrableOn v (points U) :=
  (hV.cont v hv).locallyIntegrableOn (measurableSet_points U)

/-- **Second limit.** If `(h, v)_∇` exists for all `v` of the class `V`, with the energy of `v` as second
moment, then also for all limits of such `v`. -/
theorem dir_of_finE (H : CG S P h) {V : Set (ℂ → ℝ)} (hV : Nice V U)
    (hd : ∀ v ∈ V, ∃ X, IsDir S P h v X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U (gradient v))
    {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE V U u G) :
    ∃ X, IsDir S P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G := by
  obtain ⟨v, hv, hl, hc⟩ := hu.lim
  choose X hX hE using fun n => hd (v n) (hv n)
  have mX := fun n => (hX n).memLp H
  have hG := fun n => hV.grad _ (hv n)
  -- the second moments of differences
  have hdiff : ∀ n m, ∫ ω, (X n ω - X m ω) ^ 2 ∂P =
      gradE U fun z => gradient (v n) z - gradient (v m) z := by
    intro n m
    obtain ⟨Y, hY, hYE⟩ := hd _ (hV.sub _ (hv n) _ (hv m))
    have h1 := ((hX n).sub H (hV.loc (hv n)) (hV.loc (hv m)) (hX m)).unique H hY
    rw [integral_congr_ae (h1.mono fun ω hω => by
      show (X n ω - X m ω) ^ 2 = Y ω ^ 2
      rw [← hω]), hYE]
    unfold gradE
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hV.gsub _ (hv n) _ (hv m)] with z hz
    rw [hz]
  have hdl : Tendsto (fun p : ℕ × ℕ => gradE U fun z => gradient (v p.1) z - gradient (v p.2) z)
      atTop (𝓝 0) := by
    have h0 : gradE U (fun _ => (0 : ℂ)) = 0 := by simp [gradE]
    rw [← h0]
    refine tendsto_gradE (fun p => (hG p.1).sub (hG p.2)) MemLp.zero' ?_
    have h1 := (hl.comp tendsto_fst).add (hl.comp tendsto_snd)
    rw [add_zero, prod_atTop_atTop_eq] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun p => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_le ((hG p.1).sub hu.grad).aestronglyMeasurable
      ((hG p.2).sub hu.grad).aestronglyMeasurable one_le_two)
    congr 1
    funext z
    simp
  -- approximation by pairings
  have hex : ∀ n, ∃ φ ∈ S, eLpNorm (fun ω => h ω φ - X n ω) 2 P < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨φ, hφ, hφl⟩ := (hX n).lim
    obtain ⟨m, hm⟩ := (hφl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))).exists
    exact ⟨φ m, hφ m, hm⟩
  choose φ hφ hφl using hex
  have hs : Tendsto (fun n => eLpNorm (fun ω => h ω (φ n) - X n ω) 2 P) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => (hφl n).le
  have hsX : ∀ n m, eLpNorm (fun ω => X n ω - X m ω) 2 P =
      ENNReal.ofReal (√(gradE U fun z => gradient (v n) z - gradient (v m) z)) := by
    intro n m
    rw [← hdiff]
    exact eLpNorm_two ((mX n).sub (mX m))
  have hC : Tendsto (fun p : ℕ × ℕ => ∫ ω, (h ω (φ p.1) - h ω (φ p.2)) ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ × ℕ => eLpNorm (fun ω => h ω (φ p.1) - X p.1 ω) 2 P +
        eLpNorm (fun ω => X p.1 ω - X p.2 ω) 2 P + eLpNorm (fun ω => h ω (φ p.2) - X p.2 ω) 2 P)
        atTop (𝓝 0) := by
      have h2 := (hs.comp tendsto_fst).prodMk (hs.comp tendsto_snd)
      have h3 : Tendsto (fun p : ℕ × ℕ => eLpNorm (fun ω => X p.1 ω - X p.2 ω) 2 P) atTop (𝓝 0) := by
        simp only [hsX]
        simpa using ENNReal.tendsto_ofReal hdl.sqrt
      have h4 := ((hs.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))))
      have h5 := ((hs.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop))))
      rw [prod_atTop_atTop_eq] at h4 h5
      simpa using (h4.add h3).add h5
    have h6 : Tendsto (fun p : ℕ × ℕ => eLpNorm (fun ω => h ω (φ p.1) - h ω (φ p.2)) 2 P)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
        fun p => ?_
      have a1 := ((H.aem (φ p.1)).sub (hX p.1).meas).aestronglyMeasurable
      have a2 := ((hX p.1).meas.sub (hX p.2).meas).aestronglyMeasurable
      have a3 := ((H.aem (φ p.2)).sub (hX p.2).meas).aestronglyMeasurable
      refine le_trans (le_of_eq ?_) ((eLpNorm_sub_le (a1.add a2) a3 one_le_two).trans
        (add_le_add_left (eLpNorm_add_le a1 a2 one_le_two) _))
      congr 1
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    have h7 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6).pow 2
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h7
    refine h7.congr fun p => ?_
    have := eLpNorm_two ((H.memLp (hφ p.1)).sub (H.memLp (hφ p.2)))
    show (eLpNorm ((fun ω => h ω (φ p.1)) - fun ω => h ω (φ p.2)) 2 P).toReal ^ 2 = _
    rw [this, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rfl
  obtain ⟨Y, hYm, hYl⟩ := exists_lim H hφ hC
  have hXY : Tendsto (fun n => eLpNorm (fun ω => X n ω - Y ω) 2 P) atTop (𝓝 0) := by
    have h1 := hYl.add hs
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_le ((H.aem (φ n)).sub hYm).aestronglyMeasurable
      ((H.aem (φ n)).sub (hX n).meas).aestronglyMeasurable one_le_two)
    congr 1
    funext ω
    simp
  have mY : MemLp Y 2 P := by
    obtain ⟨n, hn⟩ := (hXY.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h1 : MemLp (fun ω => X n ω - Y ω) 2 P := ⟨((hX n).meas.sub hYm).aestronglyMeasurable, hn⟩
    exact ((mX n).sub h1).ae_eq (Eventually.of_forall fun ω => by simp)
  have hLp : Tendsto (fun n => (mX n).toLp _) atTop (𝓝 (mY.toLp Y)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hXY.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(mX n).coeFn_toLp, mY.coeFn_toLp] with ω a b
    rw [Pi.sub_apply, a, b]
  have ein : ∀ {Z W : Ω → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P),
      inner ℝ (hZ.toLp Z) (hW.toLp W) = ∫ ω, Z ω * W ω ∂P := by
    intro Z W hZ hW
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hZ.coeFn_toLp, hW.coeFn_toLp] with ω a b
    rw [a, b]; simp [mul_comm]
  refine ⟨Y, ⟨hYm, ⟨φ, hφ, hYl⟩, fun ψ hψ => ?_⟩, ?_⟩
  · have h1 := hLp.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (H.memLp hψ).toLp _))
    simp only [ein] at h1
    refine tendsto_nhds_unique h1 ((hc ψ).congr fun n => ((hX n).cov ψ hψ).symm)
  · have h1 := hLp.inner (𝕜 := ℝ) hLp
    simp only [ein, ← sq] at h1
    refine tendsto_nhds_unique h1 ?_
    simp only [hE]
    exact tendsto_gradE hG hu.grad hl

end MoT.S03F4
