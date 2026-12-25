import IGBlueprint.Lib.PrintedP4CondShift
import IGBlueprint.Lib.N26_1FinIndex

/-!
# The conditional law of the field given its restriction near the domain: the density of the shift
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace
open InnerProductSpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint

namespace IGBlueprint.PrintedIV.General

/-- The part of the half-plane outside the closure of `V`. -/
def outer (V : Set ℂ) : Window := ⟨(closure V)ᶜ, isClosed_closure.isOpen_compl⟩ ⊓ hWin

/-- The difference of the two boundary data, extended harmonically near the closure of `V`. -/
lemma shift_data {g : ℝ → ℝ} {S : Set ℝ} {u : ℂ → ℝ} {b : Steps} {V : Set ℂ}
    (hd : NearData g S u b V) :
    ∃ (f : ℂ → ℝ) (V' : Set ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ x : ℝ, f x = 0) ∧ IsOpen V' ∧ closure V ⊆ V' ∧
      EqOn f (fun z => u z - b.mean z) (V' ∩ H) := by
  have hu := hd.mean
  have hb := Lib.N42_1WordField.steps_mean_spec hd.valid
  obtain ⟨C₁, h1⟩ := hu.2.1
  obtain ⟨C₂, h2⟩ := hb.2.1
  obtain ⟨N, hN, hVN, hNg⟩ := hd.near
  have hdh : HarmonicOnNhd (fun z => u z - b.mean z) H := fun z hz => (hu.1 z hz).sub (hb.1 z hz)
  have hdC : ∀ z ∈ H, |u z - b.mean z| ≤ C₁ + C₂ := fun z hz =>
    (abs_sub _ _).trans (add_le_add (h1 z hz) (h2 z hz))
  have hE : (S ∪ (b.changes : Set ℝ)).Countable := hd.countable.union b.changes.countable_toSet
  have he : ∀ x ∉ S ∪ (b.changes : Set ℝ), Tendsto (fun z => u z - b.mean z) (𝓝[H] (x : ℂ))
      (𝓝 (g x - b.value x)) := fun x hx => by
    rw [mem_union, not_or] at hx
    exact (hu.2.2 x hx.1).sub (hb.2.2 x hx.2)
  have hAc : IsClosed (Complex.ofReal '' Nᶜ) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hN.isClosed_compl
  have hcpt : IsCompact (closure V) := hd.isBounded.isCompact_closure
  obtain ⟨δ, hδ, hsub⟩ := hcpt.exists_cthickening_subset_open hAc.isOpen_compl (fun z hz hzA => by
    obtain ⟨x, hx, rfl⟩ := hzA
    exact hx (hVN x hz))
  set V' : Set ℂ := thickening δ V with hV'
  have hcl : closure V ⊆ V' := by
    rw [hV', ← thickening_closure]
    exact self_subset_thickening hδ _
  have hV'N : ∀ x : ℝ, (x : ℂ) ∈ closure V' → x ∈ N := by
    intro x hx
    have h : (x : ℂ) ∈ cthickening δ (closure V) := by
      rw [cthickening_closure]
      exact closure_thickening_subset_cthickening _ _ hx
    by_contra hxN
    exact hsub h ⟨x, hxN, rfl⟩
  obtain ⟨f, hf, hfc, hf0, hfV⟩ := exists_shift hdh hdC hE (e := fun x => g x - b.value x) he hN
    (fun x hx => sub_eq_zero.2 (hNg x hx)) (V := V') hd.isBounded.thickening hV'N
  exact ⟨f, V', hf, hfc, hf0, isOpen_thickening, hcl, hfV⟩

/-- The source term of the shift vanishes near the closure of `V`. -/
lemma negLap_shift_zero {g : ℝ → ℝ} {S : Set ℝ} {u : ℂ → ℝ} {b : Steps} {V V' : Set ℂ}
    (hd : NearData g S u b V) (hV' : IsOpen V') {f : ℂ → ℝ}
    (hfV : EqOn f (fun z => u z - b.mean z) (V' ∩ H)) {z : ℂ} (hz : z ∈ V' ∩ H) :
    negLap f z = 0 := by
  have hu := hd.mean
  have hb := Lib.N42_1WordField.steps_mean_spec hd.valid
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hdh : HarmonicAt (fun w => u w - b.mean w) z := (hu.1 z hz.2).sub (hb.1 z hz.2)
  have he : f =ᶠ[𝓝 z] fun w => u w - b.mean w :=
    Filter.eventuallyEq_of_mem ((hV'.inter hHo).mem_nhds hz) hfV
  exact Lib.N26_1Fin.negLap_harmonic ((harmonicAt_congr_nhds he).2 hdh)

/-- Two laws of fields agree if the laws of all their pairings agree. -/
lemma eq_of_eval {μ ν : Measure HField}
    (h : μ.map (fun ω (j : HTest) => ω j) = ν.map (fun ω (j : HTest) => ω j)) : μ = ν := by
  have hΦ : Measurable fun (ω : HField) (j : HTest) => ω j :=
    measurable_pi_iff.2 fun j => measurable_distOn_apply j
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet[MeasurableSpace.comap (fun (T : HField) (j : ℕ × ℕ) => T (distGen hWin j))
      MeasurableSpace.pi] s := by
    rw [← distOn_measurableSpace_eq_comap]; exact hs
  obtain ⟨B, hB, rfl⟩ := hs'
  have hπ : Measurable fun (x : HTest → ℝ) (j : ℕ × ℕ) => x (distGen hWin j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have e := congrArg (fun m : Measure (HTest → ℝ) =>
    m ((fun (x : HTest → ℝ) (j : ℕ × ℕ) => x (distGen hWin j)) ⁻¹' B)) h
  simp only [Measure.map_apply hΦ (hπ hB)] at e
  exact e

/-- The field shifted by `f` has a density which is a function of the field outside the closure of `V`. -/
lemma shift_density {m f : ℂ → ℝ} (hm : LocallyIntegrableOn m H)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (h0 : ∀ x : ℝ, f x = 0)
    {W : Window} (hW : W ≤ hWin) (hsupp : ∀ ψ : HTest,
      (∀ z, negLap f z = 0 → ψ z = 0) → tsupport ψ ⊆ points W) :
    ∃ (ψ : ℕ → HTest) (χ : ℕ → Test W) (ℓ : Fld W → ℝ) (c : ℝ),
      (∀ n z, ψ n z = negLap f z * Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)) ∧
      (∀ n z, χ n z = ψ n z) ∧ Measurable ℓ ∧
      (∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ y ∂gffLaw hWin m,
        Tendsto (fun k => y (ψ (n k)) - ∫ z, m z * ψ (n k) z) atTop (𝓝 (ℓ (restrictField W y)))) ∧
      (gffLaw hWin m).withDensity (fun y => ENNReal.ofReal (Real.exp (ℓ (restrictField W y) - c / 2)))
        = gffLaw hWin (fun z => m z + f z) := by
  obtain ⟨ψ, c, hψ, hc, hj⟩ := exists_shift_tests hf hfc h0
  set P := gffLaw hWin m with hPdef
  have hfl : LocallyIntegrableOn f H := hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hG := Lib.N25_2.gff_gffLaw hWin_adm' (m := m) hm
  have hP : IsProbabilityMeasure P := hG.1
  set X : HTest → HField → ℝ := fun φ ω => ω φ - ∫ z, m z * φ z with hXdef
  have hX : IsZBGFFProcess hWin X P := hG.2.2
  set σ : ℕ → HTest →₀ ℝ := fun n => Finsupp.single (ψ n) 1 with hσ
  have hcomb : ∀ n, QuantumZipper.CameronMartin.comb X (σ n) = X (ψ n) := fun n => by
    funext ω
    simp [QuantumZipper.CameronMartin.comb, hσ, Finsupp.support_single_ne_zero _ one_ne_zero]
  have hc' : Tendsto (fun p : ℕ × ℕ => cov[QuantumZipper.CameronMartin.comb X (σ p.1),
      QuantumZipper.CameronMartin.comb X (σ p.2); P]) atTop (𝓝 c) := by
    simp only [hcomb]
    rw [← prod_atTop_atTop_eq]
    exact hc.congr fun q => (hX.covariance_eq (ψ q.1) (ψ q.2)).symm
  have hm' : ∀ j : HTest, Tendsto (fun n => QuantumZipper.CameronMartin.covShift X P (σ n) j) atTop
      (𝓝 (∫ z, f z * j z)) := by
    intro j
    have e : ∀ n, QuantumZipper.CameronMartin.covShift X P (σ n) j = greenCov H j (ψ n) := fun n => by
      have h1 : QuantumZipper.CameronMartin.covShift X P (σ n) j = cov[X j, X (ψ n); P] := by
        simp [QuantumZipper.CameronMartin.covShift, QuantumZipper.CameronMartin.covK, hσ,
          Finsupp.support_single_ne_zero _ one_ne_zero]
      rw [h1]
      exact hX.covariance_eq j (ψ n)
    simp only [e]
    exact hj j
  obtain ⟨Y, hYm, hY2, hYlim, hlaw⟩ := Lib.GaussCM.exists_coordinate hX.gaussian hX.measurable
    hX.centered σ c (fun j : HTest => ∫ z, f z * j z) hc' hm'
  simp only [hcomb] at hYlim
  have hXa : ∀ n, AEStronglyMeasurable (X (ψ n)) P := fun n =>
    (hX.measurable (ψ n)).aestronglyMeasurable
  have hmeas : TendstoInMeasure P (fun n => X (ψ n)) atTop Y :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hXa hYm.aestronglyMeasurable hYlim
  obtain ⟨n, hn, hae⟩ := hmeas.exists_seq_tendsto_ae
  -- the test functions live in `W`
  have hsub : ∀ k, tsupport (ψ k) ⊆ points W := fun k =>
    hsupp (ψ k) fun z hz => by rw [hψ, hz, zero_mul]
  set χ : ℕ → Test W := fun k =>
    ⟨fun z => ψ k z, (ψ k).contDiff, (ψ k).hasCompactSupport, hsub k⟩ with hχ
  have hr : ∀ (y : HField) k, restrictField W y (χ k) = y (ψ k) := fun y k => by
    rw [Lib.N2_3R.restrictField_apply hW]
    refine congrArg y (DFunLike.ext _ _ fun z => ?_)
    have h := Lib.N2_3.coe_asTest (U := hWin) (χ k) ((χ k).tsupport_subset.trans hW)
    exact congrFun h z
  set ℓ : Fld W → ℝ := fun w => limUnder atTop fun k => w (χ (n k)) - ∫ z, m z * ψ (n k) z with hℓ
  have hℓm : Measurable ℓ :=
    (StronglyMeasurable.limUnder fun k =>
      ((measurable_distOn_apply (χ (n k))).sub_const _).stronglyMeasurable).measurable
  have hℓY : ∀ᵐ y ∂P, ℓ (restrictField W y) = Y y := by
    filter_upwards [hae] with y hy
    refine Tendsto.limUnder_eq (hy.congr fun k => ?_)
    rw [hr]
  have hlim : ∀ᵐ y ∂P, Tendsto (fun k => y (ψ (n k)) - ∫ z, m z * ψ (n k) z) atTop
      (𝓝 (ℓ (restrictField W y))) := by
    filter_upwards [hae, hℓY] with y hy e
    rw [e]
    exact hy
  refine ⟨ψ, χ, ℓ, c, hψ, fun _ _ => rfl, hℓm, ⟨n, hn, hlim⟩, ?_⟩
  have eD : P.withDensity (fun y => ENNReal.ofReal (Real.exp (ℓ (restrictField W y) - c / 2)))
      = P.withDensity fun y => ENNReal.ofReal (Real.exp (Y y - c / 2)) :=
    withDensity_congr_ae (by filter_upwards [hℓY] with y hy; rw [hy])
  rw [eD]
  set Q := P.withDensity fun y => ENNReal.ofReal (Real.exp (Y y - c / 2)) with hQ
  set a : HTest → ℝ := fun j => ∫ z, m z * j z with ha
  have hT : Measurable fun x : HTest → ℝ => x + a := measurable_id.add_const a
  have hΦ : Measurable fun (ω : HField) (j : HTest) => ω j :=
    measurable_pi_iff.2 fun j => measurable_distOn_apply j
  have hXm : Measurable fun ω (j : HTest) => X j ω := measurable_pi_iff.2 hX.measurable
  have hXm' : Measurable fun ω (j : HTest) => X j ω + ∫ z, f z * j z :=
    measurable_pi_iff.2 fun j => (hX.measurable j).add_const _
  have e0 : Q.map (fun ω (j : HTest) => ω j)
      = (Q.map fun ω (j : HTest) => X j ω).map (fun x => x + a) := by
    rw [Measure.map_map hT hXm]
    congr 1
    funext ω j
    simp [hXdef, ha]
  have e1 : (gffLaw hWin fun z => m z + f z).map (fun ω (j : HTest) => ω j)
      = (P.map fun ω (j : HTest) => X j ω + ∫ z, f z * j z).map (fun x => x + a) := by
    rw [← gffLaw_add hm hfl, Measure.map_map hΦ (Lib.N25_2.measurable_add_fld _),
      Measure.map_map hT hXm']
    congr 1
    funext ω j
    have h1 : (ω + regular hWin f) j = ω j + regular hWin f j := rfl
    simp only [Function.comp_apply, Pi.add_apply, hXdef, ha, h1,
      Lib.N25_2.regular_apply (W := hWin) hfl]
    ring
  refine eq_of_eval ?_
  rw [e0, e1, hlaw]

/-- Disintegration after a change of density and a map which does not change the conditioning variable. -/
lemma tilt_disintegration {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {A : α → β} (hA : Measurable A)
    (κ : Kernel β α) [IsMarkovKernel κ]
    (hκ : ν₀.map (fun y => (A y, y)) = (ν₀.map A) ⊗ₘ κ)
    {D : α → ℝ≥0∞} (hD : Measurable D) (hD0 : ∀ y, D y ≠ 0) (hDt : ∀ y, D y ≠ ∞)
    {T : α → α} (hT : Measurable T) (hAT : ∀ y, A (T y) = A y)
    [IsProbabilityMeasure (ν₀.withDensity D)] {ν : Measure α} (hν : ν = (ν₀.withDensity D).map T) :
    ∃ κ' : Kernel β α, IsMarkovKernel κ' ∧
      ν.map (fun y => (A y, y)) = (ν.map A) ⊗ₘ κ' ∧ ν.map A ≪ ν₀.map A ∧
      ∀ᵐ r ∂(ν.map A), (∫⁻ y, D y ∂κ r) ≠ 0 ∧ (∫⁻ y, D y ∂κ r) ≠ ∞ ∧
        κ' r = ((∫⁻ y, D y ∂κ r)⁻¹ • (κ r).withDensity D).map T := by
  classical
  set ρ := ν₀.map A with hρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  set Z : β → ℝ≥0∞ := fun r => ∫⁻ y, D y ∂κ r with hZ
  have hZm : Measurable Z := hD.lintegral_kernel
  set F : β → α → ℝ≥0∞ := fun _ y => D y with hF
  have hFm : Measurable (Function.uncurry F) := hD.comp measurable_snd
  have : IsSFiniteKernel (κ.withDensity F) :=
    Kernel.IsSFiniteKernel.withDensity κ fun _ y => hDt y
  set G : β → α → ℝ≥0∞ := fun r y => (Z r)⁻¹ * D y with hG
  have hGm : Measurable (Function.uncurry G) :=
    ((hZm.comp measurable_fst).inv).mul (hD.comp measurable_snd)
  set s : Set β := {r | Z r ≠ 0 ∧ Z r ≠ ∞} with hs
  have hsm : MeasurableSet s :=
    (hZm (measurableSet_singleton 0).compl).inter (hZm (measurableSet_singleton ∞).compl)
  set κ1 : Kernel β α := Kernel.piecewise hsm (κ.withDensity G) (Kernel.const β ν₀) with hκ1
  have hval : ∀ r ∈ s, κ1 r = (Z r)⁻¹ • (κ r).withDensity D := by
    intro r hr
    rw [hκ1, Kernel.piecewise_apply, if_pos hr, Kernel.withDensity_apply _ hGm]
    exact withDensity_smul _ hD
  have h1m : IsMarkovKernel κ1 := by
    refine ⟨fun r => ⟨?_⟩⟩
    by_cases hr : r ∈ s
    · rw [hval r hr, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hr.1 hr.2
    · rw [hκ1, Kernel.piecewise_apply, if_neg hr, Kernel.const_apply, measure_univ]
  -- the joint law before the map `T`
  have hpair : Measurable fun y => (A y, y) := hA.prodMk measurable_id
  have e1 : (ν₀.withDensity D).map (fun y => (A y, y)) = ρ ⊗ₘ (κ.withDensity F) := by
    rw [Measure.compProd_withDensity hFm, ← hκ]
    refine Measure.ext fun t ht => ?_
    rw [Measure.map_apply hpair ht, withDensity_apply _ (hpair ht), withDensity_apply _ ht]
    exact (setLIntegral_map ht (hD.comp measurable_snd) hpair).symm
  have hZint : ∫⁻ r, Z r ∂ρ = 1 := by
    have h := congrArg (fun m : Measure (β × α) => m univ) e1
    simp only [Measure.map_apply hpair MeasurableSet.univ, preimage_univ, measure_univ] at h
    rw [Measure.compProd_apply MeasurableSet.univ] at h
    refine (lintegral_congr fun r => ?_).trans h.symm
    rw [preimage_univ, Kernel.withDensity_apply _ hFm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have hZfin : ∀ᵐ r ∂ρ, Z r < ∞ := ae_lt_top hZm (by rw [hZint]; exact ENNReal.one_ne_top)
  have e2 : (ρ.withDensity Z) ⊗ₘ κ1 = ρ ⊗ₘ (κ.withDensity F) := by
    refine Measure.ext fun t ht => ?_
    rw [Measure.compProd_apply ht, Measure.compProd_apply ht,
      lintegral_withDensity_eq_lintegral_mul _ hZm (Kernel.measurable_kernel_prodMk_left ht)]
    refine lintegral_congr_ae ?_
    filter_upwards [hZfin] with r hr
    have h0 : (κ.withDensity F) r = (κ r).withDensity D := Kernel.withDensity_apply _ hFm _
    rw [Pi.mul_apply, h0]
    by_cases hz : Z r = 0
    · have h : (κ r).withDensity D = 0 := by
        rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
        exact hz
      rw [hz, zero_mul, h, Measure.coe_zero, Pi.zero_apply]
    · rw [hval r ⟨hz, hr.ne⟩, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hz hr.ne, one_mul]
  have hprod : Measurable (Prod.map (id : β → β) T) := measurable_id.prodMap hT
  have e3 : ν.map (fun y => (A y, y)) = (ρ.withDensity Z) ⊗ₘ (κ1.map T) := by
    rw [Measure.compProd_map hT, e2, ← e1, hν, Measure.map_map hpair hT,
      Measure.map_map hprod hpair]
    congr 1
    funext y
    simp [hAT]
  have hmk : IsMarkovKernel (κ1.map T) := Kernel.IsMarkovKernel.map _ hT
  have emarg : ν.map A = ρ.withDensity Z := by
    have h := congrArg (fun m : Measure (β × α) => m.map Prod.fst) e3
    have e4 : (ν.map fun y => (A y, y)).map Prod.fst = ν.map A := by
      rw [Measure.map_map measurable_fst hpair]
      rfl
    have : SFinite (ρ.withDensity Z) := by
      have : IsFiniteMeasure (ρ.withDensity Z) :=
        isFiniteMeasure_withDensity (by rw [hZint]; exact ENNReal.one_ne_top)
      infer_instance
    rw [e4] at h
    exact h.trans (Measure.fst_compProd (ρ.withDensity Z) (κ1.map T))
  refine ⟨κ1.map T, hmk, ?_, ?_, ?_⟩
  · rw [emarg]
    exact e3
  · rw [emarg]
    exact withDensity_absolutelyContinuous _ _
  · rw [emarg, ae_withDensity_iff hZm]
    filter_upwards [hZfin] with r hr hz
    refine ⟨hz, hr.ne, ?_⟩
    rw [Kernel.map_apply _ hT, hval r ⟨hz, hr.ne⟩]

end IGBlueprint.PrintedIV.General
