import IGBlueprint.Lib.N80_4FinCde

/-!
# Node 80.4, `FieldExtension`: one step of the growth

Taken over from the other group (`proposals/open-pieces/80.4/P37_fieldExtension.lean`); text and names unchanged.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross


/-! ### The growth step -/

/-- The trace of a prefix lies in the trace of the curve. -/
theorem trace_prefix {a b : Curve} (h : a.Prefix b) : a.trace ⊆ b.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨t * u, unitInterval.mul_mem ht hu, (IGBlueprint.Lib.N1_1.part_run b ht hu).symm⟩

/-- A cut with the same outer observation and a longer stub has a smaller window. -/
theorem window_mono {J J' : AnnularCut} (ho : J.outer = J'.outer) (hp : J'.stub.Prefix J.stub) :
    J.window ≤ J'.window := by
  have e : ∀ K : AnnularCut, K.region = K.outer.region ∩ connectedComponentIn K.stub.traceᶜ pole := fun K => by
    simp only [AnnularCut.region, AnnularCut.fill, Set.sdiff_compl]
  have h : J.region ⊆ J'.region := by
    rw [e J, e J', ho]
    exact inter_subset_inter_right _ (connectedComponentIn_mono _ (compl_subset_compl.2 (trace_prefix hp)))
  exact window_le h

/-- A conditional law in the sense of `Given`, along an almost everywhere measurable map, gives a Markov kernel
that disintegrates the measure along a measurable version of the map. -/
theorem lintegral_of_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {F F' : Ω → X} {K : X → Measure Ω} (hG : Given P F id K) (hF' : Measurable F')
    (hFF : F =ᵐ[P] F') :
    ∃ κ : Kernel X Ω, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F', κ x = K x) ∧
      ∀ Ψ : X × Ω → ℝ≥0∞, Measurable Ψ → ∫⁻ ω, Ψ (F' ω, ω) ∂P = ∫⁻ x, ∫⁻ ω, Ψ (x, ω) ∂κ x ∂P.map F' := by
  have hmap : P.map F = P.map F' := Measure.map_congr hFF
  obtain ⟨-, -, hKm, hKp, hrect⟩ := hG
  rw [hmap] at hKm hKp
  obtain ⟨κ, hκM, hκ⟩ := exists_version (P.map F') K hKm hKp
  have hpair : Measurable fun ω => (F' ω, ω) := hF'.prodMk measurable_id
  have hκP : ∀ᵐ ω ∂P, κ (F' ω) = K (F' ω) := ae_of_ae_map hF'.aemeasurable hκ
  have hrect' : ∀ A B, MeasurableSet A → MeasurableSet B →
      P.map (fun ω => (F' ω, ω)) (A ×ˢ B) = (P.map F' ⊗ₘ κ) (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.map_apply hpair (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (κ.measurable_coe hB) hF']
    have e1 : P ((fun ω => (F' ω, ω)) ⁻¹' (A ×ˢ B)) = P {ω | F ω ∈ A ∧ id ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hFF] with ω h
      show (F' ω ∈ A ∧ ω ∈ B) = (F ω ∈ A ∧ ω ∈ B)
      rw [h]
    have hs : F ⁻¹' A =ᵐ[P] F' ⁻¹' A := hFF.mono fun ω h => by
      show (F ω ∈ A) = (F' ω ∈ A)
      rw [h]
    rw [e1, hrect A B hA hB, setLIntegral_congr hs]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hFF, hκP] with ω h1 h2
    show K (F ω) B = κ (F' ω) B
    rw [h1, h2]
  have heq : P.map (fun ω => (F' ω, ω)) = P.map F' ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect' A B hA hB
    · rw [← Set.univ_prod_univ]
      exact hrect' _ _ MeasurableSet.univ MeasurableSet.univ
  refine ⟨κ, hκM, hκ, fun Ψ hΨ => ?_⟩
  calc ∫⁻ ω, Ψ (F' ω, ω) ∂P = ∫⁻ z, Ψ z ∂P.map (fun ω => (F' ω, ω)) := (lintegral_map hΨ hpair).symm
    _ = ∫⁻ z, Ψ z ∂(P.map F' ⊗ₘ κ) := by rw [heq]
    _ = _ := Measure.lintegral_compProd hΨ

/-- The field code and the grown cut depend almost everywhere measurably on the field. -/
theorem aemeasurable_pair (p : PairParameters) (hp : p.good) (hN : N79_1) {J' : AnnularCut}
    (hJ' : GoodCut p J') {s' : ℝ} (hs' : s' ∈ Ioo 0 J'.modulus) :
    AEMeasurable (fun h => (code J'.window h, J'.unselectedGrowth p s' h)) (J'.gaussian p) :=
  (measurable_code _).aemeasurable.prodMk ((hN p J' hp hJ'.1 hJ'.2.1 hJ'.2.2).2.2.2.2.2.2.2 s' hs').1.1

/-- The second marginal of the joint law of the code and the grown cut is the growth law. -/
theorem lintegral_growth (p : PairParameters) (hp : p.good) (hN : N79_1) {J' : AnnularCut}
    (hJ' : GoodCut p J') {s' : ℝ} (hs' : s' ∈ Ioo 0 J'.modulus) (g : AnnularCut → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z.2 ∂(J'.gaussian p).map (fun h => (code J'.window h, J'.unselectedGrowth p s' h)) =
      ∫⁻ J, g J ∂J'.growthLaw p s' :=
  (lintegral_map' (f := fun z : Code × AnnularCut => g z.2) (hg.comp measurable_snd).aemeasurable
    (aemeasurable_pair p hp hN hJ' hs')).trans
    (lintegral_map' hg.aemeasurable ((hN p J' hp hJ'.1 hJ'.2.1 hJ'.2.2).2.2.2.2.2.2.2 s' hs').1.1).symm

/-- The step of the chain of codes: drawing a code for the grown cut from the code law of the grown cut, given
the grown cut, is the same as masking the code of the field of the larger cut. -/
theorem growth_step (p : PairParameters) (hp : p.good) (hN : N79_1) (M : OuterObservation) {J' : AnnularCut}
    (hJ' : GoodCut p J') (hJ'M : J'.outer = M) {s' : ℝ} (hs' : s' ∈ Ioo 0 J'.modulus)
    (hpr : IsProbabilityMeasure (J'.gaussian p)) (κ : Kernel AnnularCut Code) (hκ : IsMarkovKernel κ)
    {N : Set AnnularCut} (hκN : ∀ J ∉ N, κ J = (J.gaussian p).map (code J.window))
    (hGN : ∀ᵐ h ∂J'.gaussian p, J'.unselectedGrowth p s' h ∉ N)
    (ψ : AnnularCut × Code → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ h, ∫⁻ c, ψ (J'.unselectedGrowth p s' h, c) ∂κ (J'.unselectedGrowth p s' h) ∂J'.gaussian p =
      ∫⁻ h, ψ (J'.unselectedGrowth p s' h,
        maskF M (J'.unselectedGrowth p s' h) (code J'.window h)) ∂J'.gaussian p := by
  have := hpr
  have := hκ
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hstF : StandardBorelSpace (Fld J'.window) := LQGMetric.standardBorelSpace_distOn _
  have hneF : Nonempty (Fld J'.window) := ⟨0⟩
  have hgr : J'.grows p s' (J'.unselectedGrowth p s') :=
    ((hN p J' hp hJ'.1 hJ'.2.1 hJ'.2.2).2.2.2.2.2.2.2 s' hs').1
  obtain ⟨hGm, hgrown, K, hK, hR⟩ := hgr
  set G := J'.unselectedGrowth p s' with hGd
  set G' := hGm.mk G with hG'd
  have hG'm : Measurable G' := hGm.measurable_mk
  have hGG' : G =ᵐ[J'.gaussian p] G' := hGm.ae_eq_mk
  obtain ⟨κK, hκKM, hκK, hdis⟩ := lintegral_of_given (J'.gaussian p) hK hG'm hGG'
  have hgood : ∀ᵐ x ∂(J'.gaussian p).map G', x ∉ N ∧ x.outer = M ∧ x.window ≤ J'.window := by
    refine ae_map_of_ae _ hG'm ?_
    filter_upwards [hGN, hgrown, hGG'] with h h1 h2 h3
    rw [← h3]
    obtain ⟨A, -, hc⟩ := h2
    exact ⟨h1, hc.1.trans hJ'M, window_mono hc.1 hc.2.2.2.2.1.1⟩
  rw [Measure.map_congr hGG'] at hR
  have hk : Measurable fun x => ∫⁻ c, ψ (x, c) ∂κ x := Measurable.lintegral_kernel_prod_right' (κ := κ) hψ
  have hc2 : Measurable fun z : AnnularCut × Fld J'.window => code J'.window z.2 :=
    Measurable.comp (g := code J'.window) (f := fun z : AnnularCut × Fld J'.window => z.2)
      (measurable_code J'.window) measurable_snd
  have hm2 : Measurable fun z : AnnularCut × Fld J'.window => maskF M z.1 (code J'.window z.2) :=
    Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
      (f := fun z : AnnularCut × Fld J'.window => (z.1, code J'.window z.2)) (measurable_maskF M)
      (measurable_fst.prodMk hc2)
  have hΨ : Measurable fun z : AnnularCut × Fld J'.window => ψ (z.1, maskF M z.1 (code J'.window z.2)) :=
    Measurable.comp (g := ψ) (f := fun z : AnnularCut × Fld J'.window => (z.1, maskF M z.1 (code J'.window z.2)))
      hψ (measurable_fst.prodMk hm2)
  have hL : ∫⁻ h, ∫⁻ c, ψ (G h, c) ∂κ (G h) ∂J'.gaussian p =
      ∫⁻ x, ∫⁻ c, ψ (x, c) ∂κ x ∂(J'.gaussian p).map G' :=
    (lintegral_congr_ae (hGG'.mono fun h e => congrArg (fun y => ∫⁻ c, ψ (y, c) ∂κ y) e)).trans
      (lintegral_map hk hG'm).symm
  have hR' : ∫⁻ h, ψ (G h, maskF M (G h) (code J'.window h)) ∂J'.gaussian p =
      ∫⁻ x, ∫⁻ ω, ψ (x, maskF M x (code J'.window ω)) ∂κK x ∂(J'.gaussian p).map G' :=
    (lintegral_congr_ae (hGG'.mono fun h e => congrArg (fun y => ψ (y, maskF M y (code J'.window h))) e)).trans
      (hdis _ hΨ)
  refine hL.trans ((lintegral_congr_ae ?_).trans hR'.symm)
  filter_upwards [hR, hκK, hgood] with x hx hxK hxg
  obtain ⟨⟨hlaw1, hlaw2⟩, -⟩ := hx
  obtain ⟨hxN, hxM, hxW⟩ := hxg
  rw [hxK, hκN x hxN]
  have e1 : ∀ ω, maskF M x (code J'.window ω) = code x.window (restrictField x.window ω) := fun ω =>
    (congrFun (maskF_eq hxM) _).trans (code_restrict hxW ω).symm
  have hψx : Measurable fun c => ψ (x, c) := hψ.comp measurable_prodMk_left
  calc ∫⁻ c, ψ (x, c) ∂(x.gaussian p).map (code x.window)
      = ∫⁻ f, ψ (x, code x.window f) ∂x.gaussian p := lintegral_map hψx (measurable_code _)
    _ = ∫⁻ f, ψ (x, code x.window f) ∂(K x).map (restrictField x.window) := by rw [hlaw2]
    _ = ∫⁻ ω, ψ (x, code x.window (restrictField x.window ω)) ∂K x :=
        lintegral_map' (hψx.comp (measurable_code _)).aemeasurable hlaw1
    _ = ∫⁻ ω, ψ (x, maskF M x (code J'.window ω)) ∂K x :=
        lintegral_congr fun ω => congrArg (fun c => ψ (x, c)) (e1 ω).symm

/-- Cuts that are almost surely good have almost surely a probability as field law. -/
theorem prob_of_good (p : PairParameters) (hLaw : LawCode p) (ν : Measure AnnularCut) [SigmaFinite ν]
    (hgood : ∀ᵐ J ∂ν, GoodCut p J) : ∀ᵐ J ∂ν, IsProbabilityMeasure (J.gaussian p) := by
  have h := (hLaw ν.toFinite inferInstance (by rw [ae_toFinite]; exact hgood)).1
  rwa [ae_toFinite] at h

theorem measurable_mask (V : Window) : Measurable (mask V) :=
  measurable_pi_iff.2 fun j => by
    by_cases hj : (block j.1 : Set ℂ) ⊆ V
    · have e : (fun c : Code => mask V c j) = fun c => c j := funext fun c => by
        simp only [mask, hj, ↓reduceIte]
      rw [e]; exact measurable_pi_apply j
    · have e : (fun c : Code => mask V c j) = fun _ => 0 := funext fun c => by
        simp only [mask, hj, ↓reduceIte]
      rw [e]; exact measurable_const

/-- Being a good code for a cut is a measurable condition. -/
theorem measurableSet_goodF (M : OuterObservation) :
    MeasurableSet {z : AnnularCut × Code | GoodF M z.1 z.2} := by
  show MeasurableSet {z : AnnularCut × Code | (∀ j : Index, z.1 ∉ Fit M j.1 → z.2 j = 0) ∧
    ∀ l, z.1 ∈ Fit M l → mask (bwin l) z.2 ∈ range (code (bwin l))}
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun j => Measurable.imp ?_ ?_)
    (Measurable.forall fun l => Measurable.imp ?_ ?_))
  · exact (measurable_mem.2 (measurable_fst (measurableSet_fit M j.1))).not
  · exact measurableSet_setOfPred.1
      (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const)
  · exact measurable_mem.2 (measurable_fst (measurableSet_fit M l))
  · exact measurable_mem.2 (((measurable_mask (bwin l)).comp measurable_snd)
      (embedding_code (bwin l)).measurableSet_range)

/-- The code of a field on the window of a cut is good for the cut. -/
theorem goodF_code {M : OuterObservation} {J : AnnularCut} (hJ : J.outer = M) (h : Fld J.window) :
    GoodF M J (code J.window h) := by
  refine ⟨fun j hj => ?_, fun l hl => ?_⟩
  · have hj' : ¬ (block j.1 : Set ℂ) ⊆ J.window := fun h' => hj ((fit_iff hJ j.1).2 h')
    simp only [code, dif_neg hj']
  · have hle : bwin l ≤ J.window := fun z hz =>
      (fit_iff hJ l).1 hl (interior_subset (s := (block l : Set ℂ)) hz)
    exact ⟨restrictField (bwin l) h, code_restrict hle h⟩


end Piece

end IGBlueprint.Root80_4
