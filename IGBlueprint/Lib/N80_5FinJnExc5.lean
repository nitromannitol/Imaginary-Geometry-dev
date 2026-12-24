import IGBlueprint.Lib.N80_5FinJnExc4

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (5 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

open IGBlueprint.Lib.N79_2

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal Real Classical

noncomputable section

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

theorem xc_exists_fibres {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (R : Measure Ω) {c0 : Ω → ℝ} (hc : Measurable c0) [SigmaFinite (R.map c0)] :
    ∃ K : Kernel ℝ Ω, IsMarkovKernel K ∧ R = (R.map c0).bind K ∧
      ∀ᵐ c ∂ R.map c0, ∀ᵐ x ∂K c, c0 x = c := by
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (R.map c0) one_ne_zero
  have hwm' : Measurable (fun c => (w c : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hpair : Measurable (fun x => (c0 x, x)) := hc.prodMk measurable_id
  set ρ : Measure (ℝ × Ω) := (R.withDensity fun x => (w (c0 x) : ℝ≥0∞)).map (fun x => (c0 x, x))
    with hρ
  have hfin : IsFiniteMeasure (R.withDensity fun x => (w (c0 x) : ℝ≥0∞)) := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_map hwm' hc] at hwi
    exact (hwi.trans ENNReal.one_lt_top).ne
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hfst : ρ.fst = (R.map c0).withDensity (fun c => (w c : ℝ≥0∞)) := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.fst_apply hS, hρ, Measure.map_apply hpair (measurable_fst hS),
      withDensity_apply _ hS]
    rw [withDensity_apply _ (show MeasurableSet ((fun x => (c0 x, x)) ⁻¹' (Prod.fst ⁻¹' S)) from
      hpair (measurable_fst hS)), setLIntegral_map hS hwm' hc]
    rfl
  set K := ρ.condKernel with hK
  have key : ∀ H : ℝ × Ω → ℝ≥0∞, Measurable H →
      ∫⁻ x, H (c0 x, x) ∂ R = ∫⁻ c, ∫⁻ x, H (c, x) ∂K c ∂ R.map c0 := by
    intro H hH
    set G : ℝ × Ω → ℝ≥0∞ := fun z => (w z.1 : ℝ≥0∞)⁻¹ * H z with hG
    have hGm : Measurable G := (hwm'.comp measurable_fst).inv.mul hH
    have hcancel : ∀ c : ℝ, (w c : ℝ≥0∞) * (w c : ℝ≥0∞)⁻¹ = 1 := fun c =>
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (hw0 c).ne') ENNReal.coe_ne_top
    have l : ∫⁻ z, G z ∂ρ = ∫⁻ x, H (c0 x, x) ∂ R := by
      rw [hρ, lintegral_map hGm hpair, lintegral_withDensity_eq_lintegral_mul R
        (f := fun x => (w (c0 x) : ℝ≥0∞)) (g := fun x => G (c0 x, x)) (hwm'.comp hc)
        (hGm.comp hpair)]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, hG, ← mul_assoc, hcancel, one_mul]
    have r : ∫⁻ z, G z ∂ρ = ∫⁻ c, ∫⁻ x, H (c, x) ∂K c ∂ R.map c0 := by
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      rw [Measure.lintegral_compProd hGm, hfst,
        lintegral_withDensity_eq_lintegral_mul (R.map c0) (f := fun c => (w c : ℝ≥0∞))
          (g := fun c => ∫⁻ x, G (c, x) ∂ρ.condKernel c) hwm' hGm.lintegral_kernel_prod_right']
      refine lintegral_congr fun c => ?_
      have e : ∫⁻ x, G (c, x) ∂ρ.condKernel c = (w c : ℝ≥0∞)⁻¹ * ∫⁻ x, H (c, x) ∂K c :=
        by
          simp only [hG]
          exact lintegral_const_mul _ (hH.comp measurable_prodMk_left)
      simp only [Pi.mul_apply, e, ← mul_assoc, hcancel, one_mul]
    rw [← l, r]
  refine ⟨K, inferInstance, ?_, ?_⟩
  · refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS K.measurable.aemeasurable]
    have h := key (fun z => S.indicator 1 z.2) ((measurable_one.indicator hS).comp measurable_snd)
    simpa only [lintegral_indicator_one hS] using h
  · have hD : MeasurableSet {z : ℝ × Ω | c0 z.2 = z.1} :=
      measurableSet_eq_fun (hc.comp measurable_snd) measurable_fst
    set H : ℝ × Ω → ℝ≥0∞ := {z : ℝ × Ω | c0 z.2 = z.1}ᶜ.indicator 1 with hH
    have hHm : Measurable H := measurable_one.indicator hD.compl
    have h := key H hHm
    have h0 : ∫⁻ x, H (c0 x, x) ∂ R = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      simp [hH]
    rw [h0, eq_comm, lintegral_eq_zero_iff hHm.lintegral_kernel_prod_right'] at h
    filter_upwards [h] with c hc'
    have h2 : ∫⁻ x, H (c, x) ∂K c = 0 := hc'
    rw [lintegral_eq_zero_iff (show Measurable (fun x => H (c, x)) from
      hHm.comp measurable_prodMk_left)] at h2
    filter_upwards [h2] with x hx
    by_contra hne
    simp [hH, hne] at hx

/-! ### The histories -/

theorem xc_limit_measurable {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ m, Measurable (f m)) : Measurable (fun x => limUnder atTop (fun m => f m x)) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := f) fun m => (hf m).stronglyMeasurable).measurable

theorem xc_entrance_facts (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (g : ℕ → AnnularCut → ℝ) (hgm : ∀ m, Measurable (g m))
    (hg : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.slope p = g m I)
    (R : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : SlopeLimit p ζ (R.map Prod.fst)) :
    (∀ᵐ x ∂ R, (∀ m, (x.1 m).slope p = g m (x.1 m)) ∧
      Tendsto (fun m => g m (x.1 m)) atTop (𝓝 (limUnder atTop (fun m => g m (x.1 m))))) ∧
    R.map (fun x => limUnder atTop (fun m => g m (x.1 m))) = ζ := by
  have hx : ∀ m, Measurable (fun x : markedHistory M => x.1 m) := fun m =>
    (measurable_pi_apply m).comp measurable_fst
  have hsl : ∀ᵐ x ∂ R, ∀ m, (x.1 m).slope p = g m (x.1 m) := by
    refine ae_all_iff.2 fun m => ae_of_ae_map (f := fun x : markedHistory M => x.1 m)
      (p := fun I => I.slope p = g m I) (hx m).aemeasurable ?_
    rw [(hR.1 m).1]; exact hg m
  have hten : ∀ᵐ x ∂ R, Tendsto (fun m => g m (x.1 m)) atTop
      (𝓝 (limUnder atTop (fun m => g m (x.1 m)))) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hζ.1, hsl] with x h1 h2
    have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h2
    rw [e] at h1
    exact h1
  refine ⟨hsl.and hten, ?_⟩
  have hcbar : Measurable (fun I : ℕ → AnnularCut => limUnder atTop (fun m => g m (I m))) :=
    xc_limit_measurable fun m => (hgm m).comp (measurable_pi_apply m)
  have hQg : ∀ᵐ I ∂ R.map Prod.fst, limUnder atTop (fun m => (I m).slope p)
      = limUnder atTop (fun m => g m (I m)) := by
    have h : ∀ᵐ I ∂ R.map Prod.fst, ∀ m, (I m).slope p = g m (I m) := by
      refine ae_all_iff.2 fun m =>
        ae_of_ae_map (f := fun I : ℕ → AnnularCut => I m) (p := fun I => I.slope p = g m I)
          (measurable_pi_apply m).aemeasurable ?_
      rw [Measure.map_map (measurable_pi_apply m) measurable_fst]
      have e : ((fun I : ℕ → AnnularCut => I m) ∘ (Prod.fst : markedHistory M → _))
          = fun x => x.1 m := rfl
      rw [e, (hR.1 m).1]; exact hg m
    filter_upwards [h] with I hI
    exact congrArg _ (funext hI)
  have h := hζ.2
  rw [Measure.map_congr hQg, Measure.map_map hcbar measurable_fst] at h
  exact h

theorem xc_pair_laws (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hν : ∀ m, SigmaFinite (removeSelection p (μ m)))
    (R R' : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R)
    (hR' : unselectedEntrance p M s μ R') (n m : ℕ) (hnm : n < m) :
    R.map (fun x => (x.1 m, x.1 n)) = R'.map (fun x => (x.1 m, x.1 n)) := by
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hpair : Measurable (fun x : markedHistory M => (x.1 m, x.1 n)) := (hx m).prodMk (hx n)
  have : SigmaFinite (removeSelection p (μ m)) := hν m
  set ν := removeSelection p (μ m) with hνm
  have rect : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      ∀ A B : Set AnnularCut, MeasurableSet A → MeasurableSet B →
      R.map (fun x => (x.1 m, x.1 n)) (A ×ˢ B) = ∫⁻ a in A, (a.growthLaw p (s n)) B ∂ν := by
    intro R hR A B hA hB
    rw [Measure.map_apply hpair (hA.prod hB)]
    have h := xc_given_rect (hR.2.1 n m hnm) (hx m) hA hB
    rw [(hR.1 m).1] at h
    exact h
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := image2 (· ×ˢ ·) {A : Set AnnularCut | MeasurableSet A} {B : Set AnnularCut | MeasurableSet B})
    (B := fun k => spanningSets ν k ×ˢ univ) generateFrom_prod.symm isPiSystem_prod
    (by rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ])
    (fun k => ⟨_, measurableSet_spanningSets ν k, univ,
      (by simp), rfl⟩) (fun k => ?_) ?_
  · rw [Measure.map_apply hpair ((measurableSet_spanningSets ν k).prod MeasurableSet.univ),
      mk_preimage_prod, preimage_univ, inter_univ,
      ← Measure.map_apply (hx m) (measurableSet_spanningSets ν k), (hR.1 m).1]
    exact (measure_spanningSets_lt_top ν k).ne
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [rect R hR A B hA hB, rect R' hR' A B hA hB]

theorem xc_joint (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hν : ∀ m, SigmaFinite (removeSelection p (μ m)))
    (g : ℕ → AnnularCut → ℝ) (hgm : ∀ m, Measurable (g m))
    (R R' : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R)
    (hR' : unselectedEntrance p M s μ R')
    (hl : ∀ᵐ x ∂ R, Tendsto (fun m => g m (x.1 m)) atTop
      (𝓝 (limUnder atTop (fun m => g m (x.1 m)))))
    (hl' : ∀ᵐ x ∂ R', Tendsto (fun m => g m (x.1 m)) atTop
      (𝓝 (limUnder atTop (fun m => g m (x.1 m))))) (n : ℕ) :
    R.map (fun x => (x.1 n, limUnder atTop (fun m => g m (x.1 m))))
      = R'.map (fun x => (x.1 n, limUnder atTop (fun m => g m (x.1 m)))) := by
  set c0 : markedHistory M → ℝ := fun x => limUnder atTop (fun m => g m (x.1 m)) with hc0def
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hc0 : Measurable c0 := xc_limit_measurable fun m => (hgm m).comp (hx m)
  have : SigmaFinite (removeSelection p (μ n)) := hν n
  set ν := removeSelection p (μ n) with hνn
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν one_ne_zero
  have hwm' : Measurable (fun a => (w a : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hΦ : Measurable (fun x : markedHistory M => (x.1 n, c0 x)) := (hx n).prodMk hc0
  set W : markedHistory M → ℝ≥0∞ := fun x => (w (x.1 n) : ℝ≥0∞) with hW
  have hWm : Measurable W := hwm'.comp (hx n)
  have hfin : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      IsFiniteMeasure (R.withDensity W) := by
    intro R hR
    refine isFiniteMeasure_withDensity ?_
    have e : ∫⁻ x, W x ∂ R = ∫⁻ a, (w a : ℝ≥0∞) ∂ν := by
      have e1 : R.map (fun x => x.1 n) = removeSelection p (μ n) := (hR.1 n).1
      rw [hνn, ← e1, lintegral_map hwm' (hx n)]
    rw [e]
    exact (hwi.trans ENNReal.one_lt_top).ne
  have : IsFiniteMeasure (R.withDensity W) := hfin R hR
  have : IsFiniteMeasure (R'.withDensity W) := hfin R' hR'
  have hρ : (R.withDensity W).map (fun x => (x.1 n, c0 x))
      = (R'.withDensity W).map (fun x => (x.1 n, c0 x)) := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    set S : Set (markedHistory M) := (fun x => x.1 n) ⁻¹' A with hS
    have hSm : MeasurableSet S := hx n hA
    have side : ∀ (R : Measure (markedHistory M)),
        (R.withDensity W).map (fun x => (x.1 n, c0 x)) (A ×ˢ B)
          = ((R.withDensity W).restrict S).map c0 B := by
      intro R
      rw [Measure.map_apply hΦ (hA.prod hB), Measure.map_apply hc0 hB,
        Measure.restrict_apply (hc0 hB), inter_comm]
      rfl
    rw [side R, side R']
    congr 1
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have hfm : Measurable (fun t : ℝ => (f t : ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hfm hc0, lintegral_map hfm hc0]
    have conv : ∀ (R : Measure (markedHistory M)), IsFiniteMeasure (R.withDensity W) →
        (∀ᵐ x ∂ R, Tendsto (fun m => g m (x.1 m)) atTop (𝓝 (c0 x))) →
        Tendsto (fun m => ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂ R.withDensity W) atTop
          (𝓝 (∫⁻ x in S, (f (c0 x) : ℝ≥0∞) ∂ R.withDensity W)) := by
      intro R hfinR hlR
      refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
        (fun m => hfm.comp ((hgm m).comp (hx m))) (fun m => ae_of_all _ fun x => ?_) ?_ ?_
      · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
      · refine ae_restrict_of_ae ((withDensity_absolutelyContinuous R W).ae_le ?_)
        filter_upwards [hlR] with x h
        exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp h
    have step : ∀ m, n < m →
        ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂ R.withDensity W
          = ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂ R'.withDensity W := by
      intro m hm
      set H : AnnularCut × AnnularCut → ℝ≥0∞ := fun z =>
        (w z.2 : ℝ≥0∞) * A.indicator (fun _ => (f (g m z.1) : ℝ≥0∞)) z.2 with hH
      have hHm : Measurable H := by
        refine (hwm'.comp measurable_snd).mul ?_
        have e : (fun z : AnnularCut × AnnularCut => A.indicator (fun _ => (f (g m z.1) : ℝ≥0∞)) z.2)
            = (Prod.snd ⁻¹' A).indicator (fun z => (f (g m z.1) : ℝ≥0∞)) := rfl
        rw [e]
        exact (hfm.comp ((hgm m).comp measurable_fst)).indicator (measurable_snd hA)
      have side : ∀ (R : Measure (markedHistory M)),
          ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂ R.withDensity W
            = ∫⁻ z, H z ∂ R.map (fun x => (x.1 m, x.1 n)) := by
        intro R
        have hf1 : Measurable (fun x : markedHistory M => (f (g m (x.1 m)) : ℝ≥0∞)) :=
          hfm.comp ((hgm m).comp (hx m))
        rw [← lintegral_indicator hSm,
          lintegral_withDensity_eq_lintegral_mul R hWm (hf1.indicator hSm),
          lintegral_map hHm ((hx m).prodMk (hx n))]
        rfl
      rw [side R, side R', xc_pair_laws p M s μ hν R R' hR hR' n m hm]
    refine tendsto_nhds_unique (conv R (hfin R hR) hl) ((conv R' (hfin R' hR') hl').congr' ?_)
    filter_upwards [eventually_gt_atTop n] with m hm
    exact (step m hm).symm
  refine Measure.ext fun T hT => ?_
  have back : ∀ (R : Measure (markedHistory M)),
      R.map (fun x => (x.1 n, c0 x)) T
        = ∫⁻ z, T.indicator (fun z => (w z.1 : ℝ≥0∞)⁻¹) z
            ∂(R.withDensity W).map (fun x => (x.1 n, c0 x)) := by
    intro R
    have hFm : Measurable (T.indicator (fun z : AnnularCut × ℝ => (w z.1 : ℝ≥0∞)⁻¹)) :=
      (hwm'.comp measurable_fst).inv.indicator hT
    rw [lintegral_map hFm hΦ, lintegral_withDensity_eq_lintegral_mul R (f := W)
      (g := fun x => T.indicator (fun z => (w z.1 : ℝ≥0∞)⁻¹) (x.1 n, c0 x)) hWm (hFm.comp hΦ),
      Measure.map_apply hΦ hT, ← lintegral_indicator_one (hΦ hT)]
    refine lintegral_congr fun x => ?_
    have hcancel : W x * (w (x.1 n) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (hw0 _).ne') ENNReal.coe_ne_top
    by_cases h : (x.1 n, c0 x) ∈ T
    · simp only [Pi.mul_apply, indicator_of_mem h]
      rw [indicator_of_mem (show x ∈ (fun x => (x.1 n, c0 x)) ⁻¹' T from h)]
      exact hcancel.symm
    · simp only [Pi.mul_apply, indicator_of_notMem h, mul_zero]
      exact indicator_of_notMem (show x ∉ (fun x => (x.1 n, c0 x)) ⁻¹' T from h) _
  rw [back R, back R', hρ]

theorem xc_fibre_law {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] (ζ : Measure ℝ) [SigmaFinite ζ]
    (L L' : Kernel ℝ Ω) [IsMarkovKernel L] [IsMarkovKernel L'] {c0 : Ω → ℝ} (hc0 : Measurable c0)
    (hc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) (hc' : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L' c, c0 x = c)
    {F : Ω → α} (hF : Measurable F)
    (h : (ζ.bind L).map (fun x => (F x, c0 x)) = (ζ.bind L').map (fun x => (F x, c0 x))) :
    ∀ᵐ c ∂ζ, (L c).map F = (L' c).map F := by
  obtain ⟨C, hCc, hCp, hCg, hCu, hCm⟩ := xc_countable_pi α
  have : IsMarkovKernel (L.map F) := Kernel.IsMarkovKernel.map L hF
  have : IsMarkovKernel (L'.map F) := Kernel.IsMarkovKernel.map L' hF
  have key : ∀ᵐ c ∂ζ, L.map F c = L'.map F c := by
    refine xc_ae_kernel_eq ζ (L.map F) (L'.map F) C hCc hCp hCg hCu hCm fun A hA D hD => ?_
    have hA' := hCm A hA
    have side : ∀ (L : Kernel ℝ Ω), (∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) →
        ∫⁻ c in D, L.map F c A ∂ζ = (ζ.bind L).map (fun x => (F x, c0 x)) (A ×ˢ D) := by
      intro L hc
      rw [Measure.map_apply (hF.prodMk hc0) (hA'.prod hD), mk_preimage_prod, inter_comm,
        xc_bind_fibre_set ζ L hc hc0 (hF hA') hD]
      exact lintegral_congr fun c => Kernel.map_apply' _ hF _ hA'
    rw [side L hc, side L' hc', h]
  filter_upwards [key] with c hcc
  rwa [Kernel.map_apply _ hF, Kernel.map_apply _ hF] at hcc

/-! ### Geometry of the cuts -/

theorem xc_cut_geom (M : OuterObservation) {I : AnnularCut} (hI : I.marked) (hM : I.outer = M) :
    I.region ⊆ M.region \ {pt 0} ∧ IsOpen (pt ⁻¹' I.region) := by
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, -, -, -, hreg, hO, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have h0 : pt 0 ∉ I.region := by
    have h := IGBlueprint.Lib.N79_2.pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact fun h' => h'.2 h
  refine ⟨fun z hz => ⟨?_, fun h => h0 (mem_singleton_iff.1 h ▸ hz)⟩, ?_⟩
  · rw [← hM]; exact hz.1
  · have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
    rw [hreg]
    exact (hO.inter hdom).preimage IGBlueprint.Lib.N4_1.continuous_pt

theorem xc_cut_window (M : OuterObservation) {I : AnnularCut} (hI : I.marked) (hM : I.outer = M) :
    points I.window = pt ⁻¹' I.region ∧ I.window ≤ win (pt ⁻¹' (M.region \ {pt 0})) := by
  obtain ⟨h1, h2⟩ := xc_cut_geom M hI hM
  refine ⟨h2.interior_eq, ?_⟩
  exact interior_mono (preimage_mono h1)

/-! ### The field off the centre has the same law in the two fibres -/

theorem xc_field_law (p : PairParameters) (M : OuterObservation)
    (m1 m2 : Measure (markedHistory M)) [IsProbabilityMeasure m1] [IsProbabilityMeasure m2]
    (hlam : ∀ n, m1.map (fun x => x.1 n) = m2.map (fun x => x.1 n))
    (hcut : ∀ n, ∀ᵐ a ∂m1.map (fun x => x.1 n), a.marked ∧ a.outer = M)
    (h1 : ∀ n, Conditional m1 (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (h2 : ∀ n, Conditional m2 (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (hr1 : ∀ᵐ x ∂m1, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0})
    (hr2 : ∀ᵐ x ∂m2, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0}) :
    m1.map (fun x => x.2) = m2.map (fun x => x.2) := by
  set W := win (pt ⁻¹' (M.region \ {pt 0})) with hW
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hev : ∀ (U : Window) (φ : Test U), Measurable (fun h : Fld U => h φ) := fun U φ =>
    (measurable_pi_apply φ).comp (comap_measurable (fun h : Fld U => fun φ => h φ))
  set ev : Fld W → (Test W → ℝ) := fun h φ => h φ with hevdef
  have hevm : Measurable ev := comap_measurable _
  have fin : ∀ t : Finset (Test W),
      m1.map (fun x => fun i : t => x.2 (i : Test W))
        = m2.map (fun x => fun i : t => x.2 (i : Test W)) := by
    intro t
    have hΨ : Measurable (fun x : markedHistory M => fun i : t => x.2 (i : Test W)) :=
      Measurable.of_eval fun i => (hev W (i : Test W)).comp measurable_snd
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hΨ hB, Measure.map_apply hΨ hB]
    set S : Set (markedHistory M) := (fun x => fun i : t => x.2 (i : Test W)) ⁻¹' B with hS
    have hSm : MeasurableSet S := hΨ hB
    set K : Set ℂ := ⋃ φ ∈ t, tsupport (φ : ℂ → ℝ) with hK
    have hKc : IsCompact K := t.isCompact_biUnion fun φ _ => φ.hasCompactSupport
    have hKW : K ⊆ pt ⁻¹' (M.region \ {pt 0}) :=
      iUnion₂_subset fun φ _ => φ.tsupport_subset.trans interior_subset
    have key : ∀ n, ∃ An : Set AnnularCut, MeasurableSet An ∧
        m1 ((fun x => x.1 n) ⁻¹' An ∩ S) = m2 ((fun x => x.1 n) ⁻¹' An ∩ S) ∧
        ∀ᵐ a ∂m1.map (fun x => x.1 n),
          (K ⊆ pt ⁻¹' a.region ∧ a.marked ∧ a.outer = M) → a ∈ An := by
      intro n
      obtain ⟨K1, hK1, hQ1⟩ := h1 n
      obtain ⟨K2, hK2, hQ2⟩ := h2 n
      set lamn := m1.map (fun x => x.1 n) with hlamn
      have hlam2 : m2.map (fun x => x.1 n) = lamn := (hlam n).symm
      have hK2a : AEMeasurable K2 lamn := hlam2 ▸ hK2.2.2.1
      set G1 := hK1.2.2.1.mk K1 with hG1
      set G2 := hK2a.mk K2 with hG2
      have hG1m : Measurable G1 := hK1.2.2.1.measurable_mk
      have hG2m : Measurable G2 := hK2a.measurable_mk
      set An : Set AnnularCut := {a | G1 a S = G2 a S} with hAn
      have hAm : MeasurableSet An := measurableSet_eq_fun
        ((Measure.measurable_coe hSm).comp hG1m) ((Measure.measurable_coe hSm).comp hG2m)
      refine ⟨An, hAm, ?_, ?_⟩
      · have e1 : ∀ᵐ a ∂lamn, G1 a = K1 a := hK1.2.2.1.ae_eq_mk.mono fun a h => h.symm
        have e2 : ∀ᵐ a ∂lamn, G2 a = K2 a := hK2a.ae_eq_mk.mono fun a h => h.symm
        have r1 := xc_given_rect hK1 (hx n) hAm hSm
        have r2 := xc_given_rect hK2 (hx n) hAm hSm
        rw [hlam2] at r2
        refine Eq.trans r1 (Eq.trans ?_ r2.symm)
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae e1, ae_restrict_of_ae e2,
          ae_restrict_mem hAm] with a ha1 ha2 ha
        rw [← ha1, ← ha2]
        exact ha
      · have hQ2' : ∀ᵐ a ∂lamn, HasLawOn (K2 a) (fun x => restrictField a.window x.2)
            (a.gaussian p) := hlam2 ▸ hQ2
        filter_upwards [hK1.2.2.1.ae_eq_mk, hK2a.ae_eq_mk, hQ1, hQ2'] with a ha1 ha2 hq1 hq2
        rintro ⟨hKa, ham, haM⟩
        obtain ⟨hpts, haW⟩ := xc_cut_window M ham haM
        have hsub : ∀ φ : t, tsupport ((φ : Test W) : ℂ → ℝ) ⊆ points a.window := fun φ => by
          rw [hpts]
          refine Subset.trans ?_ hKa
          exact subset_biUnion_of_mem (u := fun φ : Test W => tsupport (φ : ℂ → ℝ)) φ.2
        let χ : t → Test a.window := fun φ =>
          ⟨((φ : Test W) : ℂ → ℝ), (φ : Test W).contDiff, (φ : Test W).hasCompactSupport, hsub φ⟩
        set T : Set (Fld a.window) := (fun h => fun i : t => h (χ i)) ⁻¹' B with hT
        have hTm : MeasurableSet T :=
          (Measurable.of_eval fun i => hev a.window (χ i)) hB
        have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
          (IGBlueprint.Lib.N2_3R.measurable_restrictField haW).comp measurable_snd
        have hST : S = (fun y : markedHistory M => restrictField a.window y.2) ⁻¹' T := by
          ext y
          have e : (fun i : t => y.2 (i : Test W))
              = fun i : t => restrictField a.window y.2 (χ i) := by
            funext i
            rw [IGBlueprint.Lib.N2_3R.restrictField_apply haW]
            congr 1
            refine DFunLike.ext _ _ fun z => ?_
            exact (IGBlueprint.Lib.N4_7.asTest_apply haW (χ i) z).symm
          simp only [hS, hT, mem_preimage, e]
        have val : ∀ (κ : Measure (markedHistory M)),
            HasLawOn κ (fun x => restrictField a.window x.2) (a.gaussian p) →
            κ S = a.gaussian p T := by
          intro κ hκ
          rw [hST, ← Measure.map_apply hf hTm, hκ.2]
        show G1 a S = G2 a S
        rw [hG1, hG2, ← ha1, ← ha2, val _ hq1, val _ hq2]
    choose An hAm heq hmem using key
    have conv : ∀ (m : Measure (markedHistory M)) [IsProbabilityMeasure m],
        (∀ n, m.map (fun x => x.1 n) = m1.map (fun x => x.1 n)) →
        (∀ᵐ x ∂m, Monotone (fun n => (x.1 n).region) ∧
          (⋃ n, (x.1 n).region) = M.region \ {pt 0}) →
        Tendsto (fun n => m ((fun x => x.1 n) ⁻¹' An n ∩ S)) atTop (𝓝 (m S)) := by
      intro m _ hm hr
      refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hSm
        (fun n => (hx n (hAm n)).inter hSm) ?_
      have hA : ∀ᵐ x ∂m, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M ∧
          (K ⊆ pt ⁻¹' (x.1 n).region → x.1 n ∈ An n) := by
        refine ae_all_iff.2 fun n => ?_
        have h0 : ∀ᵐ a ∂m.map (fun x => x.1 n), (a.marked ∧ a.outer = M) ∧
            ((K ⊆ pt ⁻¹' a.region ∧ a.marked ∧ a.outer = M) → a ∈ An n) := by
          rw [hm n]; exact (hcut n).and (hmem n)
        filter_upwards [ae_of_ae_map (hx n).aemeasurable h0] with x h
        exact ⟨h.1.1, h.1.2, fun hk => h.2 ⟨hk, h.1⟩⟩
      filter_upwards [hA, hr] with x hxA hxr
      have hopen : ∀ n, IsOpen (pt ⁻¹' (x.1 n).region) := fun n =>
        (xc_cut_geom M (hxA n).1 (hxA n).2.1).2
      have hcov : K ⊆ ⋃ n, pt ⁻¹' (x.1 n).region := by
        rw [← preimage_iUnion, hxr.2]; exact hKW
      have hdir : Directed (· ⊆ ·) (fun n => pt ⁻¹' (x.1 n).region) :=
        Monotone.directed_le fun i j hij => preimage_mono (hxr.1 hij)
      obtain ⟨N, hN⟩ := hKc.elim_directed_cover _ hopen hcov hdir
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : x.1 n ∈ An n :=
        (hxA n).2.2 (hN.trans (preimage_mono (hxr.1 hn)))
      exact ⟨fun h => h.2, fun h => ⟨hn', h⟩⟩
    refine tendsto_nhds_unique (conv m1 (fun _ => rfl) hr1)
      ((conv m2 (fun n => (hlam n).symm) hr2).congr fun n => (heq n).symm)
  set μ1 : Measure (Test W → ℝ) := (m1.map (fun x => x.2)).map ev with hμ1
  set μ2 : Measure (Test W → ℝ) := (m2.map (fun x => x.2)).map ev with hμ2
  have hμ : μ1 = μ2 := by
    have : ∀ t : Finset (Test W), IsFiniteMeasure (μ1.map t.restrict) := fun t => by
      rw [hμ1]; infer_instance
    refine IsProjectiveLimit.unique (P := fun t => μ1.map t.restrict) (fun _ => rfl) fun t => ?_
    have e : ∀ (m : Measure (markedHistory M)),
        ((m.map (fun x => x.2)).map ev).map t.restrict
          = m.map (fun x => fun i : t => x.2 (i : Test W)) := by
      intro m
      rw [Measure.map_map (Finset.measurable_restrict t) hevm,
        Measure.map_map ((Finset.measurable_restrict t).comp hevm) measurable_snd]
      rfl
    show μ2.map t.restrict = μ1.map t.restrict
    rw [hμ1, hμ2, e, e, fin]
  refine Measure.ext fun T hT => ?_
  obtain ⟨T', hT', rfl⟩ := hT
  change (m1.map fun x => x.2) (ev ⁻¹' T') = (m2.map fun x => x.2) (ev ⁻¹' T')
  rw [← Measure.map_apply hevm hT', ← Measure.map_apply hevm hT']
  exact congrArg (fun ν : Measure (Test W → ℝ) => ν T') hμ

/-! ### A choice that depends only on one coordinate -/

theorem xc_section {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → X} (hf : Measurable f) {v : Ω → Y}
    (hv : AEMeasurable v P) {Good : X → Y → Prop} (h : ∀ᵐ ω ∂P, Good (f ω) (v ω)) :
    ∃ g : X → Y, Measurable g ∧ ∀ᵐ x ∂P.map f, Good x (g x) := by
  set v' := hv.mk v with hv'
  have hv'm : Measurable v' := hv.measurable_mk
  have h' : ∀ᵐ ω ∂P, Good (f ω) (v' ω) := by
    filter_upwards [h, hv.ae_eq_mk] with ω h1 h2
    have e : v' ω = v ω := h2.symm
    rw [e]; exact h1
  set σ : Measure (X × Y) := P.map (fun ω => (f ω, v' ω)) with hσ
  have h2 : ∀ᵐ z ∂σ, Good z.1 z.2 :=
    IGBlueprint.Lib.N4_6.ae_map_of_injOn (P := P) (f := fun ω => (f ω, v' ω)) (hf.prodMk hv'm)
      (e := id) measurable_id (C := univ) MeasurableSet.univ (injOn_id _)
      (ae_of_all _ fun _ => trivial) (Q := fun z => Good z.1 z.2) h'
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hfst : σ.fst = P.map f := by
    rw [hσ]; exact Measure.fst_map_prodMk hf hv'm
  have h3 : ∀ᵐ x ∂σ.fst, ∀ᵐ y ∂σ.condKernel x, (x, y) ∈ Nᶜ := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z => z ∈ Nᶜ) ?_
    rw [σ.disintegrate σ.condKernel]
    exact measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨g2, hg2, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval σ.condKernel
  have h4 : ∀ᵐ x ∂σ.fst, ∀ᵐ u ∂(volume : Measure unitInterval), (x, g2 x u) ∈ Nᶜ := by
    filter_upwards [h3] with x hx
    rw [← hmap x] at hx
    exact ae_of_ae_map (hg2.comp measurable_prodMk_left).aemeasurable hx
  have hS : MeasurableSet {z : X × unitInterval | (z.1, g2 z.1 z.2) ∈ Nᶜ} :=
    (measurable_fst.prodMk hg2) hNm.compl
  have h5 := (Measure.ae_ae_comm (μ := σ.fst) (ν := (volume : Measure unitInterval))
    (p := fun x u => (x, g2 x u) ∈ Nᶜ) hS).1 h4
  obtain ⟨u, hu⟩ := h5.exists
  refine ⟨fun x => g2 x u, hg2.comp measurable_prodMk_right, ?_⟩
  rw [← hfst]
  filter_upwards [hu] with x hx
  by_contra hc
  exact hx (hN hc)

theorem xc_stopped_η {r1 r2 : PlaneRay} {V : Window} {γ : ℝ → ℂ} (h1 : r1.stoppedAt V)
    (h2 : r2.stoppedAt V) (e1 : ∀ s ≤ r1.exitTime V, r1.η s = γ s)
    (e2 : ∀ s ≤ r2.exitTime V, r2.η s = γ s) : r1.η = r2.η := by
  have nlt : ∀ (a b : PlaneRay), a.stoppedAt V → b.stoppedAt V →
      (∀ s ≤ a.exitTime V, a.η s = γ s) → (∀ s ≤ b.exitTime V, b.η s = γ s) →
      ¬ a.exitTime V < b.exitTime V := by
    intro a b ha hb ea eb hlt
    refine ha.1 ?_
    rw [ea _ le_rfl, ← eb _ hlt.le]
    exact hb.2.1 _ hlt
  have ht : r1.exitTime V = r2.exitTime V :=
    le_antisymm (not_lt.1 (nlt r2 r1 h2 h1 e2 e1)) (not_lt.1 (nlt r1 r2 h1 h2 e1 e2))
  have st : ∀ (r : PlaneRay), r.stoppedAt V → ∀ s, r.η s = r.η (min (r.exitTime V) s) := by
    intro r hr s
    exact (congrFun (congrArg PlaneRay.η hr.2.2) s).symm
  funext s
  rw [st r1 h1 s, st r2 h2 s, e1 _ (min_le_left _ _), e2 _ (min_le_left _ _), ht]

/-! ### The assembly -/

theorem exteriorExit_of_coupled (p : PairParameters) (hEdge : EdgeAngleBorel)
    (hC : ChainCoupling p) (hE : ExteriorMarkovWith p (TailCoupled p)) : ExteriorExit p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  obtain ⟨R', hR', ⟨ζ', hζ'⟩, hTfield, hTgrow, hTC⟩ := hC M hM hm s μ hs R hR ζ hζ
  have hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hs.2.2.1 n).1
  have : Nonempty AnnularCut := by
    have := hμ 0
    exact nonempty_of_isProbabilityMeasure (μ 0)
  have : Nonempty (markedHistory M) := ⟨(fun _ => Classical.arbitrary _, 0)⟩
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  -- the laws of the cuts are sigma-finite, and the slope is measurable for them
  have hν : ∀ m, SigmaFinite (removeSelection p (μ m)) := by
    intro m
    refine Measure.sigmaFinite_of_countable
      (S := range fun k : ℕ => {J : AnnularCut | |J.slope p| ≤ (k : ℝ)}) (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact (hR.1 m).2.1 k
    · rw [sUnion_range]
      refine iUnion_eq_univ_iff.2 fun J => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (|J.slope p|)
      exact ⟨k, hk⟩
  have hcutμ : ∀ m, ∀ᵐ I ∂μ m, I.marked ∧ I.outer = M := fun m =>
    (hs.2.2.1 m).2.mono fun I h => ⟨h.1, h.2.2.1⟩
  have hac : ∀ m, removeSelection p (μ m) ≪ μ m := fun m => withDensity_absolutelyContinuous _ _
  have hcut : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.marked ∧ I.outer = M := fun m =>
    (hac m).ae_le (hcutμ m)
  have hsm : ∀ m, AEMeasurable (fun I : AnnularCut => I.slope p) (removeSelection p (μ m)) := by
    intro m
    have := hμ m
    exact (xc_slope_aemeasurable hEdge p M (μ m) (hcutμ m)).mono_ac (hac m)
  set g : ℕ → AnnularCut → ℝ := fun m => (hsm m).mk _ with hgdef
  have hgm : ∀ m, Measurable (g m) := fun m => (hsm m).measurable_mk
  have hg : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.slope p = g m I := fun m => (hsm m).ae_eq_mk
  set c0 : markedHistory M → ℝ := fun x => limUnder atTop (fun m => g m (x.1 m)) with hc0def
  have hc0 : Measurable c0 := xc_limit_measurable fun m => (hgm m).comp (hx m)
  obtain ⟨hRa, hRz⟩ := xc_entrance_facts p M s μ g hgm hg R hR ζ ⟨hζ.1, hζ.2.1⟩
  obtain ⟨hRa', hRz'⟩ := xc_entrance_facts p M s μ g hgm hg R' hR' ζ' hζ'
  have hjoint : ∀ n, R.map (fun x => (x.1 n, c0 x)) = R'.map (fun x => (x.1 n, c0 x)) := fun n =>
    xc_joint p M s μ hν g hgm R R' hR hR' (hRa.mono fun x h => h.2) (hRa'.mono fun x h => h.2) n
  have hzz : ζ' = ζ := by
    have h := congrArg (fun m => m.map Prod.snd) (hjoint 0)
    rw [Measure.map_map measurable_snd ((hx 0).prodMk hc0),
      Measure.map_map measurable_snd ((hx 0).prodMk hc0)] at h
    exact (hRz'.symm.trans h.symm).trans hRz
  subst hzz
  -- the law of the slope is sigma-finite
  have hLp : ∀ c, IsProbabilityMeasure (L c) := fun c => hL.isProbabilityMeasure c
  have hζσ : SigmaFinite ζ' := by
    set S : ℕ → Set (markedHistory M) := fun k => {x | |g 0 (x.1 0)| ≤ (k : ℝ)} with hS
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      measurableSet_le ((hgm 0).comp (hx 0)).abs measurable_const
    have hSf : ∀ k, R (S k) ≠ ⊤ := by
      intro k
      have h1 : R (S k) = removeSelection p (μ 0) {J | |g 0 J| ≤ (k : ℝ)} := by
        have e1 : R.map (fun x => x.1 0) = removeSelection p (μ 0) := (hR.1 0).1
        rw [← e1, Measure.map_apply (hx 0)
          (measurableSet_le (hgm 0).abs measurable_const)]
        rfl
      have h2 : removeSelection p (μ 0) {J | |g 0 J| ≤ (k : ℝ)}
          = removeSelection p (μ 0) {J | |J.slope p| ≤ (k : ℝ)} := by
        refine measure_congr ?_
        filter_upwards [hg 0] with J hJ
        show (|g 0 J| ≤ (k : ℝ)) = (|J.slope p| ≤ (k : ℝ))
        rw [hJ]
      rw [h1, h2]
      exact ((hR.1 0).2.1 k).ne
    refine Measure.sigmaFinite_of_countable
      (S := range fun k => {c | (2⁻¹ : ℝ≥0∞) ≤ L c (S k)}) (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      have h := mul_meas_ge_le_lintegral (μ := ζ') (L.measurable_coe (hSm k)) (2⁻¹ : ℝ≥0∞)
      rw [← Measure.bind_apply (hSm k) L.measurable.aemeasurable, ← hRL] at h
      refine lt_top_iff_ne_top.2 fun htop => ?_
      rw [htop, ENNReal.mul_top (by simp)] at h
      exact hSf k (top_le_iff.1 h)
    · rw [sUnion_range]
      refine iUnion_eq_univ_iff.2 fun c => ?_
      have hmono : Monotone S := fun i j hij x (h : |g 0 (x.1 0)| ≤ (i : ℝ)) =>
        show |g 0 (x.1 0)| ≤ (j : ℝ) from le_trans h (Nat.cast_le.2 hij)
      have hU : (⋃ k, S k) = univ := iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨k, hk⟩ := exists_nat_ge (|g 0 (x.1 0)|)
        exact ⟨k, hk⟩
      have ht := tendsto_measure_iUnion_atTop (μ := L c) hmono
      have := hLp c
      rw [hU, measure_univ] at ht
      obtain ⟨k, hk⟩ := (ht.eventually_const_lt
        (show (2⁻¹ : ℝ≥0∞) < 1 from ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))).exists
      exact ⟨k, hk.le⟩
  -- the fibres of the given law sit on their slope
  have hfibL : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L c, c0 x = c := by
    have h0 : ∀ᵐ x ∂ R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (c0 x)) := by
      filter_upwards [hRa] with x h
      have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h.1
      rw [e]; exact h.2
    rw [hRL] at h0
    filter_upwards [ae_bind_fibre ζ' L h0, hfib] with c h1 h2
    filter_upwards [h1, h2.2.1] with x a b
    exact tendsto_nhds_unique a b
  -- the fibres of the coupled law
  have : SigmaFinite (R'.map c0) := by rw [hRz']; exact hζσ
  obtain ⟨L', hL', hRL', hfibL'⟩ := xc_exists_fibres R' hc0
  rw [hRz'] at hRL' hfibL'
  have hLp' : ∀ c, IsProbabilityMeasure (L' c) := fun c => hL'.isProbabilityMeasure c
  have hlam : ∀ᵐ c ∂ζ', ∀ n, (L c).map (fun x => x.1 n) = (L' c).map (fun x => x.1 n) := by
    refine ae_all_iff.2 fun n => ?_
    refine xc_fibre_law ζ' L L' hc0 hfibL hfibL' (hx n) ?_
    rw [← hRL, ← hRL']; exact hjoint n
  have hcutL' : ∀ᵐ c ∂ζ', ∀ n, ∀ᵐ a ∂(L' c).map (fun x => x.1 n), a.marked ∧ a.outer = M := by
    refine ae_all_iff.2 fun n => ?_
    refine xc_ae_map_fibre ζ' L' (hx n) ?_
    rw [← hRL', (hR'.1 n).1]; exact hcut n
  -- the tail of the cuts from `n` on
  set T : ℕ → markedHistory M → (ℕ → AnnularCut) := fun n x k => x.1 (n + k) with hTdef
  have hTm : ∀ n, Measurable (T n) := fun n => Measurable.of_eval fun k => hx (n + k)
  set φ : ℕ → (ℕ → AnnularCut) → ℝ := fun n t => limUnder atTop (fun k => g (n + k) (t k)) with hφdef
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    xc_limit_measurable fun k => (hgm (n + k)).comp (measurable_pi_apply k)
  have hφR : ∀ᵐ x ∂ R', ∀ n, φ n (T n x) = c0 x := by
    filter_upwards [hRa'] with x h
    intro n
    have h1 : Tendsto (fun k => g (n + k) (x.1 (n + k))) atTop (𝓝 (c0 x)) := by
      have h2 := h.2.comp (tendsto_add_atTop_nat n)
      refine h2.congr fun k => ?_
      show g (k + n) (x.1 (k + n)) = g (n + k) (x.1 (n + k))
      rw [Nat.add_comm]
    exact h1.limUnder_eq
  have hφL : ∀ᵐ c ∂ζ', ∀ n, ∀ᵐ x ∂L' c, φ n (T n x) = c := by
    refine ae_all_iff.2 fun n => ?_
    have h0 : ∀ᵐ x ∂ζ'.bind L', φ n (T n x) = c0 x := by
      rw [← hRL']; exact hφR.mono fun x h => h n
    filter_upwards [ae_bind_fibre ζ' L' h0, hfibL'] with c h1 h2
    filter_upwards [h1, h2] with x a b
    exact a.trans b
  have hfield : ∀ n, ∀ᵐ c ∂ζ', Conditional (L' c) (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)) := by
    intro n
    obtain ⟨K, hK, hQ⟩ := hTfield n
    have hK' : Given (ζ'.bind L') (T n) id K := hRL' ▸ hK
    obtain ⟨K1, hK1m, hae, hgiv⟩ := xc_given_fibre ζ' L' (hTm n) measurable_id (hφm n)
      (hφL.mono fun c h => h n) hK'
    have hP : ∀ᵐ t ∂(ζ'.bind L').map (T n), HasLawOn (K1 t)
        (fun x => restrictField (t 0).window x.2) ((t 0).gaussian p) := by
      rw [← hRL'] at hae ⊢
      filter_upwards [hQ, hae] with t h1 h2
      rw [h2]; exact h1
    filter_upwards [hgiv, xc_ae_map_fibre ζ' L' (hTm n) hP, hcutL'] with c h1 h2 h3
    have := hLp' c
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower (L' c) (hTm n) measurable_id
      (e := fun t => t 0) (measurable_pi_apply 0) K1 h1 h2
    refine ⟨K2, hK2, ?_⟩
    have h3' : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0), a.marked ∧ a.outer = M := h3 n
    have goal : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0),
        HasLawOn (K2 a) (fun x => restrictField a.window x.2) (a.gaussian p) := by
      filter_upwards [hK2a, h3'] with a ha haM
      obtain ⟨σ, hσ, e, hσa⟩ := ha
      have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
        (IGBlueprint.Lib.N2_3R.measurable_restrictField
          (xc_cut_window M haM.1 haM.2).2).comp measurable_snd
      refine ⟨hf.aemeasurable, ?_⟩
      rw [e]
      refine xc_bind_map_const σ K1 hf ?_
      filter_upwards [hσa] with t ht
      rw [← ht.1]; exact ht.2.2
    exact goal
  have hgrow : ∀ i n, i < n → ∀ᵐ c ∂ζ', Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
      (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have hK' : Given (ζ'.bind L') (T n) (fun x => x.1 i) (fun t => (t 0).growthLaw p (s i)) :=
      hRL' ▸ hTgrow i n hin
    obtain ⟨K1, hK1m, hae, hgiv⟩ := xc_given_fibre ζ' L' (hTm n) (hx i) (hφm n)
      (hφL.mono fun c h => h n) hK'
    filter_upwards [hgiv, xc_ae_map_fibre ζ' L' (hTm n) hae] with c h1 h2
    have := hLp' c
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower (L' c) (hTm n) (hx i)
      (e := fun t => t 0) (measurable_pi_apply 0) K1 h1 h2
    have goal : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0), a.growthLaw p (s i) = K2 a := by
      filter_upwards [hK2a] with a ha
      obtain ⟨σ, hσ, e, hσa⟩ := ha
      have h := xc_bind_map_const σ K1 measurable_id (m := a.growthLaw p (s i))
        (by
          filter_upwards [hσa] with t ht
          rw [Measure.map_id, ht.2, ht.1])
      rw [Measure.map_id] at h
      rw [e, h]
    exact xc_given_congr hK2 goal
  have htail : ∀ n, ∀ᵐ c ∂ζ', Conditional (L' c) (fun x => fun k => x.1 (n + 1 + k))
      (fun x => (x.1 n, x.2))
      (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
        (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
    intro n
    exact xc_cond_fibre ζ' L' (hTm (n + 1)) ((hx n).prodMk measurable_snd) (hφm (n + 1))
      (hφL.mono fun c h => h (n + 1)) (hRL' ▸ hTC n)
  have hfib' : ∀ᵐ c ∂ζ', IsProbabilityMeasure (L' c) ∧
      (∀ᵐ x ∂L' c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L' c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i))) ∧
      TailCoupled p M s (L' c) := by
    have h0 : ∀ᵐ x ∂ζ'.bind L', Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (c0 x)) := by
      rw [← hRL']
      filter_upwards [hRa'] with x h
      have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h.1
      rw [e]; exact h.2
    have hgrow' : ∀ᵐ c ∂ζ', ∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i)) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases h : i < n
      · exact (hgrow i n h).mono fun c hc _ => hc
      · exact ae_of_all _ fun c hc => absurd hc h
    filter_upwards [ae_bind_fibre ζ' L' h0, hfibL', ae_all_iff.2 hfield, hgrow',
      ae_all_iff.2 htail] with c h1 h2 h3 h4 h5
    refine ⟨hLp' c, ?_, h3, h4, h5⟩
    filter_upwards [h1, h2] with x a b
    rw [← b]; exact a
  have hfib'' := hfib'.mono fun c h => (⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ :
    IsProbabilityMeasure (L' c) ∧
      (∀ᵐ x ∂L' c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L' c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i))))
  have h1 := fieldExtend_of p M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
  have h2 := hE M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
    (hfib'.mono fun c h => h.2.2.2.2)
  have h3 := pathDescent_of p M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
  -- the regions increase and fill the punctured region
  have hreg : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      ∀ᵐ x ∂ R, Monotone (fun n => (x.1 n).region) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    intro R hR
    have ho : ∀ᵐ x ∂ R, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M := by
      refine ae_all_iff.2 fun n => ae_of_ae_map (f := fun x : markedHistory M => x.1 n)
        (p := fun I => I.marked ∧ I.outer = M) (hx n).aemeasurable ?_
      rw [(hR.1 n).1]; exact hcut n
    filter_upwards [ho, hR.2.2.1] with x h1 h2
    refine ⟨monotone_nat_of_le_succ fun n => ?_, h2.2.1⟩
    have hsub : (x.1 (n + 1)).stub.trace ⊆ (x.1 n).stub.trace := by
      exact IGBlueprint.Lib.N36_3.trace_prefix_subset (h2.2.2 n (n + 1) (Nat.lt_succ_self n)).1
    intro z hz
    refine ⟨?_, fun hf => hz.2 fun hc => hf ?_⟩
    · have h := hz.1
      rw [(h1 n).2] at h
      rw [(h1 (n + 1)).2]; exact h
    · exact connectedComponentIn_mono pole (compl_subset_compl.2 hsub) hc
  have hregL : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L c, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    refine ae_bind_fibre ζ' L ?_
    rw [← hRL]; exact hreg R hR
  have hregL' : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L' c, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    refine ae_bind_fibre ζ' L' ?_
    rw [← hRL']; exact hreg R' hR'
  filter_upwards [hfib, hfib', hlam, hregL, hregL', h1, h2, h3, hcutL'] with c hc hc' hl hr hr'
    hc1 hc2 hc3 hcc
  intro hlaw V a hV ha haP
  have := hLp c
  have := hLp' c
  -- the field off the centre
  have hfl : (L c).map (fun x => x.2) = (L' c).map (fun x => x.2) := by
    refine xc_field_law p M (L c) (L' c) hl (fun n => ?_) hc.2.2.1 hc'.2.2.1 hr hr'
    rw [hl n]; exact hcc n
  have hlaw' : HasLawOn (L' c) (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0})))) := by
    obtain ⟨G, hG, hGa⟩ := xc_section (L c) (f := fun x : markedHistory M => x.2) measurable_snd
      (v := fun x => M.diskFieldAtZero p x.2) hlaw.1
      (Good := fun h w => w = M.diskFieldAtZero p h) (ae_of_all _ fun _ => rfl)
    have e : ∀ (m : Measure (markedHistory M)), m.map (fun x => x.2) = (L c).map (fun x => x.2) →
        (fun x => M.diskFieldAtZero p x.2) =ᵐ[m] fun x => G x.2 := by
      intro m hm
      rw [← hm] at hGa
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hGa] with x h
      exact h.symm
    refine ⟨(hG.comp measurable_snd).aemeasurable.congr (e (L' c) hfl.symm).symm, ?_⟩
    rw [Measure.map_congr (e (L' c) hfl.symm), ← hlaw.2, Measure.map_congr (e (L c) rfl)]
    have m1 : (L' c).map (fun x => G x.2) = ((L' c).map (fun x => x.2)).map G :=
      (Measure.map_map hG measurable_snd).symm
    have m2 : (L c).map (fun x => G x.2) = ((L c).map (fun x => x.2)).map G :=
      (Measure.map_map hG measurable_snd).symm
    rw [m1, m2, hfl]
  -- the path, chosen again from the first cut alone
  set Good : AnnularCut → IGBlueprint.Lib.N21_2.PlaneCode → Prop := fun I code =>
    (IGBlueprint.Lib.N21_2.decodePlane code).stoppedAt V ∧
    (IGBlueprint.Lib.N21_2.decodePlane code).canonicalTo
      ((IGBlueprint.Lib.N21_2.decodePlane code).exitTime V) ∧
    (∀ s ≤ (IGBlueprint.Lib.N21_2.decodePlane code).exitTime V,
      (IGBlueprint.Lib.N21_2.decodePlane code).η s = I.geometricRay.η s) ∧
    ∃ s ≤ I.time, I.geometricRay.η s ∉ points V with hGood
  have hdec : ∀ᵐ x ∂L c, IGBlueprint.Lib.N21_2.decodePlane
      (IGBlueprint.Lib.N21_2.encodePlane (a x)) = a x := by
    filter_upwards [haP] with x h
    exact IGBlueprint.Lib.N21_2.decodePlane_encode
      (stopped_mem_planeCont h.1 ⟨h.2.1.1, h.2.1.2.1⟩)
  have hv : AEMeasurable (fun x => IGBlueprint.Lib.N21_2.encodePlane (a x)) (L c) :=
    IGBlueprint.Lib.N21_2.measurable_encodePlane.comp_aemeasurable ha
  have : Nonempty IGBlueprint.Lib.N21_2.PlaneCode :=
    ⟨IGBlueprint.Lib.N21_2.encodePlane default⟩
  have hGoodL : ∀ᵐ x ∂L c, Good (x.1 0) (IGBlueprint.Lib.N21_2.encodePlane (a x)) := by
    filter_upwards [haP, hdec] with x h e
    simp only [hGood, e]
    exact h
  obtain ⟨G, hG, hGa⟩ := xc_section (L c) (hx 0) hv (Good := Good) hGoodL
  set a' : markedHistory M → PlaneRay := fun x => IGBlueprint.Lib.N21_2.decodePlane (G (x.1 0))
    with ha'def
  have ha'm : Measurable a' := IGBlueprint.Lib.N21_2.measurable_decodePlane.comp (hG.comp (hx 0))
  have haP' : ∀ᵐ x ∂L' c, (a' x).stoppedAt V ∧ (a' x).canonicalTo ((a' x).exitTime V) ∧
      (∀ s ≤ (a' x).exitTime V, (a' x).η s = ((x.1 0).geometricRay).η s) ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V := by
    rw [hl 0] at hGa
    exact ae_of_ae_map (hx 0).aemeasurable hGa
  have hrayQ : Measurable rayQ :=
    Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  have hpath : (L c).map (fun x => rayQ (a x)) = (L' c).map (fun x => rayQ (a' x)) := by
    set F : AnnularCut → ℚ → ℂ := fun I => rayQ (IGBlueprint.Lib.N21_2.decodePlane (G I)) with hF
    have hFm : Measurable F := hrayQ.comp (IGBlueprint.Lib.N21_2.measurable_decodePlane.comp hG)
    have h1 : (fun x => rayQ (a x)) =ᵐ[L c] fun x => F (x.1 0) := by
      filter_upwards [haP, ae_of_ae_map (hx 0).aemeasurable hGa] with x h h'
      have e := xc_stopped_η h.1 h'.1 h.2.2.1 h'.2.2.1
      show rayQ (a x) = rayQ _
      funext r
      exact congrFun e r
    have m1 : (L c).map (fun x => F (x.1 0)) = ((L c).map (fun x => x.1 0)).map F :=
      (Measure.map_map hFm (hx 0)).symm
    have m2 : (L' c).map (fun x => F (x.1 0)) = ((L' c).map (fun x => x.1 0)).map F :=
      (Measure.map_map hFm (hx 0)).symm
    have h2 : (fun x => rayQ (a' x)) = fun x => F (x.1 0) := rfl
    rw [Measure.map_congr h1, h2, m1, m2, hl 0]
  obtain ⟨m, H, hU, hH, hG', hres⟩ := hc1 hlaw'
  have haa : AEMeasurable a' (L' c) := ha'm.aemeasurable
  have hpair : AEMeasurable (fun x => (a' x, H x)) (L' c) := haa.prodMk hH.aemeasurable
  set J := (L' c).map (fun x => (a' x, H x)) with hJdef
  have hsnd : J.map Prod.snd = (L' c).map H := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl
  have hfst : J.map Prod.fst = (L' c).map a' := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    rfl
  have hm' : LocallyIntegrableOn m (points (win (pt ⁻¹' M.region))) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hU.2.2.2.2 z hz).1.continuousAt.continuousWithinAt)
      (win (pt ⁻¹' M.region)).isOpen.measurableSet
  have hGJ : GFF J Prod.snd m :=
    N22_1Fin.gff_map hm' hG' ((Measure.isProbabilityMeasure_map_iff hpair).2 (hLp' c))
      measurable_snd hsnd
  refine ⟨m, J, hU, ⟨hGJ, ?_, fun τ hτ => hc2 hlaw' V a' hV haa haP' m H hU hH hG' hres τ hτ⟩, ?_⟩
  · have h4 := hc3 hlaw' V a' hV haa haP'
    rw [← hfst] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  · show J.map (rayQ ∘ Prod.fst) = _
    rw [hpath, hJdef,
      AEMeasurable.map_map_of_aemeasurable (hrayQ.comp measurable_fst).aemeasurable hpair]
    rfl

/-- `ExitField` of node 80.5 from the coupled entrance law, the Markov property of the exterior given
that coupling, and the uniqueness of the exterior ray. -/
theorem exitField_of_coupled (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (hC : ChainCoupling p) (hE : ExteriorMarkovWith p (TailCoupled p)) (hUniq : ExteriorRayUnique) :
    ExitField p :=
  exitField_of_parts p hp (exteriorExit_of_coupled p hEdge hC hE) hUniq (cutField_of p)

/-- The same with the Markov property cut into its three pieces; the coupling enters `LevelReading`
only. -/
theorem exitField_of_levels (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (hC : ChainCoupling p) (hM0 : CutMeasurable p) (hG : LevelGrowth p)
    (hR : LevelReading p (TailCoupled p)) (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_coupled p hp hEdge hC (exteriorMarkovWith_of p (TailCoupled p) hM0 hG hR) hUniq

end IGBlueprint.Root80_5

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

namespace Free

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple

theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)

theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))

theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-! ## The strict prefix relation is Borel (proof of `Lib.N42_2.measurable_prefix`, whose module cannot be
imported here) -/

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_strictPrefix : MeasurableSet {q : Curve × Curve | q.1.StrictPrefix q.2} := by
  have key : ∀ D q : Curve, D.Prefix q ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (q.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D q
    have hg : Continuous fun t : unitInterval => q.part 0 (t : ℝ) :=
      (N5_4.continuous_prefix q).comp continuous_subtype_val
    have h1 : D.Prefix q ↔ D ∈ range fun t : unitInterval => q.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : unitInterval => q.part 0 (t : ℝ)) =
        closure (range ((fun t : unitInterval => q.part 0 (t : ℝ)) ∘
          TopologicalSpace.denseSeq unitInterval)) := by
      refine Subset.antisymm ?_
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
      exact hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq unitInterval) |>.trans
        (closure_mono (by rw [range_comp]))
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, h3⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {q : Curve × Curve | q.1.Prefix q.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {q : Curve × Curve | dist q.1
        (q.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact key q.1 q.2
  have hpre : MeasurableSet {q : Curve × Curve | q.1.Prefix q.2} := by
    rw [e]
    have hp : ∀ t : ℝ, Measurable fun c : Curve => c.part 0 t := fun t =>
      CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((0, t) : ℝ × ℝ))))
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
    exact measurableSet_lt (measurable_fst.dist ((hp _).comp measurable_snd)) measurable_const
  exact hpre.inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

section Chain

variable {X : Type} [MeasurableSpace X]

end Chain

end Free

end IGBlueprint.Root80_5

end

end

end

end

end

end

end
