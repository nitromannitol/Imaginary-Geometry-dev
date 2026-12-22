import IGBlueprint.Lib.N29_8FinSv
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N28_4FinPolar

/-!
# Node 29.8: the integer of the mean is known

`near_zero`: a free field with zero boundary values off a connected set through the origin vanishes at the origin.
`Smp.one_known`: the mean of the one ray residual is known from the codes. `Smp.safe`: the residual of the survey is
free given the codes and its own mean.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N21_3Fin (dco uco exists_center centerValue_eq)
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode
  rayDecode_rayCode good_absolute hist StopData Pit nearTest mass_nearTest CG Fst nIdx nIdx_eq)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

omit mΩ in
theorem meas_limR {Ω : Type} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ} (h : ∀ n, Measurable (f n)) :
    Measurable fun ω => limUnder atTop fun n => f n ω :=
  (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

omit mΩ in
/-- **A field with zero boundary values vanishes at the origin.** -/
theorem near_zero {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {D : Ω → PlaneField} (hD : AEMeasurable D P) {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, Pit (A x))
    (hg : GreenGiven P G D (fun _ => 0) A) : ∀ᵐ x ∂P, Tendsto (fun n => D x (nearTest n)) atTop (𝓝 0) := by
  have hv : ∀ φ : LQGMetric.TestC, AEStronglyMeasurable[G] (fun x => greenCov (A x) φ φ) P := fun φ => by
    have h1 : StronglyMeasurable[G] (condExp G P fun x => cis (D x φ)) := stronglyMeasurable_condExp
    refine ⟨fun x => -2 * Real.log ‖condExp G P (fun x => cis (D x φ)) x‖,
      ((Real.measurable_log.comp h1.norm.measurable).const_mul _).stronglyMeasurable, ?_⟩
    filter_upwards [hg.2.2 φ] with x hx
    rw [hx, N22_1Fin.norm_charGaussian, Real.log_exp]; ring
  refine CG.tendsto_zero (G := G) hG (v := fun n x => greenCov (A x) (nearTest n) (nearTest n)) (fun n => ?_) ?_
  · refine ⟨(LQGMetric.measurable_distOn_apply _).comp_aemeasurable hD, hv _, ?_, fun s S hS => ?_⟩
    · filter_upwards [hA] with x hx using N22_1Fin.gc_nonneg (A := hx.op) hx.anch hx.ne _
    · have h1 := hg.2.2 (s • nearTest n : LQGMetric.TestC)
      have hi : Integrable (fun x => cis (D x (s • nearTest n : LQGMetric.TestC))) P := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => (N22_1Fin.norm_cis1 _).le)
        exact (N22_1Fin.continuous_cis'.measurable.comp_aemeasurable
          ((LQGMetric.measurable_distOn_apply _).comp_aemeasurable hD)).aestronglyMeasurable
      have h2 := setIntegral_condExp hG hi hS
      have e1 : ∀ x, cis (s * D x (nearTest n)) = cis (D x (s • nearTest n : LQGMetric.TestC)) := fun x => by
        rw [map_smul, smul_eq_mul]
      simp_rw [e1]
      rw [← h2]
      refine setIntegral_congr_ae (hG _ hS) ?_
      filter_upwards [h1, hA] with x h3 h4 _
      rw [h3, N22_1Fin.gc_smul' h4]
      show charGaussian 0 _ = _
      unfold charGaussian
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
  · filter_upwards [hA] with x hx
    have := hx.summ 1
    simpa using this

/-- The complement of a nice ray and of the past of a fine one. -/
theorem pit_off {a b : PlaneRay} (ha : Nice a) (hf : Fine a) (hg : b.generated) (t : ℝ) (hne : (off a b t).Nonempty) :
    Pit (off a b t) := by
  have hT := N24_3Fin.hull_trace (hg t) (le_refl t)
  have e1 : (off a b t)ᶜ = insert 0 (range a.η) ∪ b.trace t := by
    unfold off slit
    rw [sdiff_eq, compl_inter, compl_compl, compl_compl]
  have hc1 := slit_compl_connected ha hf
  refine ⟨?_, ?_, ?_, ⟨a.η 0, ?_, hf.ne 0⟩, hne⟩ <;> rw [e1]
  · exact (slit_compl_closed ha hf).union hT.comp.isClosed
  · exact hc1.union ⟨0, mem_insert _ _, mem_insert _ _⟩ hT.conn
  · exact Or.inl (mem_insert _ _)
  · exact Or.inl (Or.inr (mem_range_self 0))

theorem Smp.pit (S : Smp P p θ h γ e j) (t : ℝ) : ∀ᵐ x ∂P, Pit (off (e x 0) (nu e j x) t) := by
  have hd := N28_4Fin.ae_dimH_range S.good S.lt
  have hq : 1 + p.q / 8 < 2 := by linarith [S.lt]
  have h0 : ∀ k, ∀ᵐ x ∂P, volume (range (e x k).η) = 0 := fun k => by
    have h1 := hd
    rw [← S.map_e k] at h1
    exact (ae_of_ae_map (S.meas_e k) h1).mono fun x hx => volume_zero_of_dimH hq hx
  filter_upwards [S.nice, h0 0, h0 1] with x h1 h2 h3
  refine pit_off (h1 0).1 (h1 0).2 (((h1 1).2.addIndex _).gen) t ?_
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h4 : (univ : Set ℂ) ⊆ insert 0 (range (e x 0).η) ∪ insert 0 (range (e x 1).η) := fun z _ => by
    by_contra h5
    have h6 : z ∈ off (e x 0) (nu e j x) t := by
      refine ⟨fun h => h5 (Or.inl h), fun h => h5 (Or.inr ?_)⟩
      exact insert_subset_insert (image_subset_range _ _) h
    exact (hne ▸ h6 : z ∈ (∅ : Set ℂ))
  have h5 := measure_mono (μ := volume) h4
  have h6 : volume (insert 0 (range (e x 0).η) ∪ insert 0 (range (e x 1).η)) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [insert_eq]; exact measure_union_null (measure_singleton 0) h2
    · rw [insert_eq]; exact measure_union_null (measure_singleton 0) h3
  rw [h6] at h5
  simp at h5

/-! ### What is known from the codes -/

theorem Smp.pull (S : Smp P p θ h γ e j) (t : ℝ) {f : PlanePair p → ℝ}
    (hf : AEStronglyMeasurable[Fst (entrance p) fun _ => t] f (entrance p)) :
    AEStronglyMeasurable[readSigma P (rdc e j t)] (fun x => f (frm p θ h e 1 x)) P := by
  have := S.prob
  have hE : IsProbabilityMeasure (entrance p) := N24_5.Closed.isProb_entrance S.good
  have h1 := N27_3K1.measurable_pull (F := hist (p := p) fun _ => t) (S.law 1).1 (S.law 1).2
  have h2 : AEStronglyMeasurable[readSigma P fun x => hist (p := p) (fun _ => t) (frm p θ h e 1 x)]
      (fun x => f (frm p θ h e 1 x)) P := by
    refine ⟨fun x => hf.mk f ((S.law 1).1.mk _ x), hf.stronglyMeasurable_mk.comp_measurable h1, ?_⟩
    have h3 : ∀ᵐ y ∂P.map (frm p θ h e 1), f y = hf.mk f y := (S.law 1).2.symm ▸ hf.ae_eq_mk
    filter_upwards [ae_of_ae_map (S.law 1).1 h3, (S.law 1).1.ae_eq_mk] with x h4 h5
    rw [h4, ← h5]
  exact h2.mono (S.less t)

theorem dco_turn (p : Seed) : dco p * fullTurn = p.r := by
  show (p.ρ + 2) / (2 * Real.sqrt p.q) * (2 * π) = (p.ρ + 2) * (π / Real.sqrt p.q)
  by_cases h : Real.sqrt p.q = 0
  · simp [h]
  · field_simp

/-- **The mean of the one ray residual is known from the codes.** -/
theorem Smp.one_known (S : Smp P p θ h γ e j) (t : ℝ) {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}
    (hS : StopData (entrance p) (fun _ => t) M n) (φ : LQGMetric.TestC) :
    AEStronglyMeasurable[readSigma P (rdc e j t)] (fun x => shift (M (frm p θ h e 1 x))
      ((j x 1 - j x 0 - n (frm p θ h e 1 x)) * p.r - θ 1 * p.σ) φ) P := by
  have := S.prob
  have hJ := (N24_5.Closed.isEntrance S.good).2.1
  have hE : IsProbabilityMeasure (entrance p) := hJ.1
  obtain ⟨ψ, hψ⟩ := exists_center p t
  have h1 := S.pull t (N22_1Fin.mean_aesm hS.green φ)
  have h2 := S.pull t (N22_1Fin.mean_aesm hS.green ψ)
  have h3 : AEStronglyMeasurable[readSigma P (rdc e j t)] (fun x => (nu e j x).U t) P := by
    refine (aesm_read (S.aem_rdc t) (f := fun c : RayPath × RayPath => (rayDecode c.2).U t)
      ((N22_1Fin.measurable_rayU t).comp (measurable_rayDecode.comp measurable_snd))).congr ?_
    filter_upwards [S.nu_good] with x hx
    show (rayDecode (rayCode _)).U t = _
    rw [rayDecode_rayCode (good_absolute hx t)]
    exact congrArg (nu e j x).U (min_self t)
  have h4 : AEStronglyMeasurable[readSigma P (rdc e j t)] (fun x => (nu e j x).X t) P := by
    refine (aesm_read (S.aem_rdc t) (f := fun c : RayPath × RayPath => (rayDecode c.2).X t)
      ((N22_1Fin.measurable_rayX t).comp (measurable_rayDecode.comp measurable_snd))).congr ?_
    filter_upwards [S.nu_good] with x hx
    show (rayDecode (rayCode _)).X t = _
    rw [rayDecode_rayCode (good_absolute hx t)]
    exact congrArg (nu e j x).X (min_self t)
  have h5 := h1.add ((((((h3.const_mul (dco p)).add (h4.const_mul (uco p))).add
    (aestronglyMeasurable_const (b := p.C + p.b * t - π * p.σ - θ 1 * p.σ))).sub h2)).mul_const (mass φ))
  refine h5.congr ?_
  have h6 := hS.rep
  have h7 := hJ.2.2.1
  rw [← (S.law 1).2] at h6 h7
  filter_upwards [ae_of_ae_map (S.law 1).1 h6, ae_of_ae_map (S.law 1).1 h7] with x h8 h9
  have h10 := hψ.mean _ h9 t le_rfl _ _ h8.2
  rw [centerValue_eq] at h10
  have h11 : (nu e j x).U t = (e x 1).U t + (j x 1 - j x 0 : ℤ) * fullTurn := rfl
  have h12 : (nu e j x).X t = (e x 1).X t := rfl
  change M (frm p θ h e 1 x) ψ = p.C + dco p * (e x 1).U t + uco p * (e x 1).X t + p.b * t - π * p.σ + _ at h10
  rw [N25_2Pin.shift_apply]
  show M (frm p θ h e 1 x) φ + (dco p * (nu e j x).U t + uco p * (nu e j x).X t +
    (p.C + p.b * t - π * p.σ - θ 1 * p.σ) - M (frm p θ h e 1 x) ψ) * mass φ = _
  rw [h10, h11, h12, ← dco_turn p]
  push_cast; ring

omit mΩ in
/-- Two records, one of which is almost surely known from the other. -/
theorem read_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → X} {V F' : Ω → Y} (hV : Measurable[readSigma P F] V) (h : ∀ᵐ x ∂P, F' x = V x) :
    readSigma P F' ≤ readSigma P F := by
  intro A hA
  obtain ⟨h1, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 hA
  obtain ⟨-, C', hC', h3⟩ := N22_1Fin.mem_readSigma.1 (hV hC)
  refine N22_1Fin.mem_readSigma.2 ⟨h1, C', hC', ?_⟩
  filter_upwards [h, h2, h3] with x h4 h5 h6
  rw [h5, h4]; exact h6

/-- **The residual is free given the codes and its own mean.** -/
theorem Smp.safe (S : Smp P p θ h γ e j) (t : ℝ) : ∃ D : Ω → PlaneField, AEMeasurable D P ∧
    GreenGiven P (readSigma P fun x => (rdc e j t x, gr p h j x - D x)) D (fun _ => 0)
      (fun x => off (e x 0) (nu e j x) t) ∧
    ∀ᵐ x ∂P, HarmonicDist (gr p h j x - D x) (off (e x 0) (nu e j x) t) := by
  have := S.prob
  have hr := N21_3Fin.r_pos S.good
  have hJ := (N24_5.Closed.isEntrance S.good).2.1
  have hE : IsProbabilityMeasure (entrance p) := hJ.1
  obtain ⟨D, pn, k, hDm, hpm, hk, hg, hh⟩ := S.survey t
  obtain ⟨R, M, n, hRm, hS, hkn, hRg, -⟩ := S.one t
  refine ⟨D, hDm, ?_, hh⟩
  set F : Ω → (RayPath × RayPath) × PlaneField := fun x => (rdc e j t x, pn x) with hF
  have hFm : AEMeasurable F P := (S.aem_rdc t).prodMk hpm
  have hle1 : readSigma P (rdc e j t) ≤ readSigma P F :=
    N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)
  have hle2 : readSigma P F ≤ mΩ := N42_1Fin.readSigma_le (P := P) _
  have a1 := near_zero hle2 hDm (S.pit t) hg
  have a2 := near_zero (N42_1Fin.readSigma_le (P := P) _) hRm (A := fun x => (nu e j x).outside t) (by
    have h1 : ∀ᵐ y ∂P.map (frm p θ h e 1), Pit (y.1.outside t) := (S.law 1).2.symm ▸ N22_1Fin.ae_pit S.good hJ fun _ => t
    exact ae_of_ae_map (S.law 1).1 h1) hRg
  -- the integer
  set K : ℕ → Ω → ℝ := fun i x => shift (M (frm p θ h e 1 x))
    ((j x 1 - j x 0 - n (frm p θ h e 1 x)) * p.r - θ 1 * p.σ) (nearTest i) - pn x (nearTest i) with hK
  have hKm : ∀ i, AEStronglyMeasurable[readSigma P F] (K i) P := fun i =>
    ((S.one_known t hS _).mono hle1).sub (aesm_read (f := fun y : (RayPath × RayPath) × PlaneField => y.2 (nearTest i)) hFm
      ((LQGMetric.measurable_distOn_apply _).comp measurable_snd))
  have hlim : ∀ᵐ x ∂P, Tendsto (fun i => K i x) atTop (𝓝 (p.r * k x)) := by
    filter_upwards [a1, a2, hkn] with x h1 h2 h3
    have h4 := (h1.sub h2).add_const (p.r * k x)
    rw [sub_zero, zero_add] at h4
    refine h4.congr fun i => ?_
    have h5 := DFunLike.congr_fun h3 (nearTest i)
    have h6 := DFunLike.congr_fun (hk x) (nearTest i)
    rw [N25_2Pin.shift_apply, mass_nearTest] at h6
    change gr p h j x (nearTest i) - R x (nearTest i) = _ at h5
    change gr p h j x (nearTest i) - D x (nearTest i) = _ at h6
    simp only [hK]
    rw [← h5]
    linear_combination -h6
  have hkm : AEStronglyMeasurable[readSigma P F] (fun x => p.r * k x) P := by
    let N := fun i => (hKm i).mk (K i)
    refine ⟨fun x => limUnder atTop fun i => N i x,
      (@meas_limR Ω (readSigma P F) _ fun i => (hKm i).stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
    filter_upwards [hlim, ae_all_iff.2 fun i => (hKm i).ae_eq_mk] with x h1 h2
    exact (Tendsto.limUnder_eq (h1.congr h2)).symm
  have hFk : Measurable[readSigma P F] (hFm.mk F) := by
    intro B hB
    refine N22_1Fin.mem_readSigma.2 ⟨hFm.measurable_mk hB, B, hB, ?_⟩
    filter_upwards [hFm.ae_eq_mk] with x hx
    rw [hx]; rfl
  have hsafe : readSigma P (fun x => (rdc e j t x, gr p h j x - D x)) ≤ readSigma P F := by
    have hV : Measurable fun y : ((RayPath × RayPath) × PlaneField) × ℝ => (y.1.1, shift y.1.2 y.2) := by
      refine (measurable_fst.comp measurable_fst).prodMk (N25_2.measurable_fld_iff.2 fun φ => ?_)
      simp only [N25_2Pin.shift_apply]
      exact ((LQGMetric.measurable_distOn_apply φ).comp (measurable_snd.comp measurable_fst)).add
        (measurable_snd.mul_const _)
    refine read_le (V := fun x => ((hFm.mk F x).1, shift (hFm.mk F x).2 (hkm.mk _ x)))
      (@Measurable.comp _ _ _ (_) _ _ _ _ hV (@Measurable.prodMk _ _ _ _ _ (_) _ _ hFk
        hkm.stronglyMeasurable_mk.measurable)) ?_
    filter_upwards [hFm.ae_eq_mk, hkm.ae_eq_mk] with x h1 h2
    rw [← h1, ← h2, hk x, mul_comm]
  refine green_down hsafe hle2 hg fun φ => (S.gc_known t φ).mono ?_
  exact N26_1Fin.readSigma_mono (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl)

end IGBlueprint.Lib.N29_8Fin
