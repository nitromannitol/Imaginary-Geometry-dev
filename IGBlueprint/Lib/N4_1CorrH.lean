import IGBlueprint.Lib.N4_1CorrCut
import IGBlueprint.Lib.N25_2Cut
import InteractingSLE.GFF.LocalSets.BoundaryVanishing
import InteractingSLE.Foundations.Topology.PathComplement

/-! # Node 4.1: the corridor comparison on the half-plane side (IG.tex 1449-1479)

* `equivalent_map_indep`: the mixture lemma for a measurable reading of an independent pair.
* `restrictField_add`, `restrictField_regular`, `restrictField_of_rep`, `regular_congr`: the
  restriction identities.
* **`equivalent_restrict_half`** (item 1 of report 2320): the half-plane field with a locally
  integrable mean `M`, observed in a corridor window `Ob`, is equivalent to the zero-boundary
  field of the corridor `O` observed in `Ob` plus `M`. The proof is the Markov decomposition of the
  half-plane field along `O`, the boundary vanishing of the harmonic part at the contact segments
  (IG I Prop 3.3, Leo's `ae_tendsto_markov_sub_frontier`), the cut `exists_halfCut` and
  Cameron-Martin `equivalent_shift_half` fiber by fiber.
* **`equivalent_ref_shift`** (item 3): two means whose difference is harmonic on `O` and vanishes
  at the contact segments give equivalent references.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2

/-- **The mixture lemma.** If `X` and `T` are independent and, for almost every value of `T`, the
reading `Φ (·, T ω)` of the law of `X` is equivalent to its reading `Ψ`, then the law of
`Φ (X, T)` is equivalent to the law of `Ψ X`. -/
theorem equivalent_map_indep {Ω A B Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → A} {T : Ω → B} (hX : Measurable X) (hT : Measurable T) (hind : IndepFun X T P)
    {Φ : A × B → Y} (hΦ : Measurable Φ) {Ψ : A → Y} (hΨ : Measurable Ψ)
    (hfib : ∀ᵐ ω ∂P, Equivalent ((P.map X).map fun x => Φ (x, T ω)) ((P.map X).map Ψ)) :
    Equivalent (P.map fun ω => Φ (X ω, T ω)) ((P.map X).map Ψ) := by
  set ν := P.map X with hν
  have hprod : P.map (fun ω => (X ω, T ω)) = ν.prod (P.map T) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hT.aemeasurable).1 hind
  have hF : ∀ b : B, Measurable fun x : A => Φ (x, b) := fun b =>
    hΦ.comp (measurable_id.prodMk measurable_const)
  have key : ∀ S : Set Y, MeasurableSet S →
      (P.map fun ω => Φ (X ω, T ω)) S = ∫⁻ ω, ν ((fun x => Φ (x, T ω)) ⁻¹' S) ∂P := by
    intro S hS
    have hS' : MeasurableSet (Φ ⁻¹' S) := hΦ hS
    have e1 : P.map (fun ω => Φ (X ω, T ω)) = (P.map fun ω => (X ω, T ω)).map Φ :=
      (Measure.map_map hΦ (hX.prodMk hT)).symm
    rw [e1, Measure.map_apply hΦ hS, hprod, Measure.prod_apply_symm hS']
    have hg : Measurable fun t : B => ν ((fun x => (x, t)) ⁻¹' (Φ ⁻¹' S)) :=
      measurable_measure_prodMk_right hS'
    rw [lintegral_map hg hT]
    rfl
  have hmeas : ∀ S : Set Y, MeasurableSet S →
      Measurable fun ω => ν ((fun x => Φ (x, T ω)) ⁻¹' S) := fun S hS =>
    (measurable_measure_prodMk_right (hΦ hS)).comp hT
  have hfibS : ∀ S : Set Y, MeasurableSet S → ∀ᵐ ω ∂P,
      (ν ((fun x => Φ (x, T ω)) ⁻¹' S) = 0 ↔ ν (Ψ ⁻¹' S) = 0) := by
    intro S hS
    filter_upwards [hfib] with ω hω
    rw [← Measure.map_apply (hF (T ω)) hS, ← Measure.map_apply hΨ hS]
    exact ⟨fun h => hω.2 h, fun h => hω.1 h⟩
  refine ⟨Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_,
    Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  · rw [Measure.map_apply hΨ hS] at h0
    rw [key S hS]
    refine (lintegral_eq_zero_iff (hmeas S hS)).2 ?_
    filter_upwards [hfibS S hS] with ω hω
    exact hω.2 h0
  · rw [key S hS, lintegral_eq_zero_iff (hmeas S hS)] at h0
    obtain ⟨ω, hω1, hω2⟩ := (h0.and (hfibS S hS)).exists
    rw [Measure.map_apply hΨ hS]
    exact hω2.1 hω1

/-! ### Restriction identities -/

section Restrict

variable {U V : Window}

theorem restrictField_add (hVU : V ≤ U) (S T : Fld U) :
    restrictField V (S + T) = restrictField V S + restrictField V T := by
  rw [restrictField_eq hVU, restrictField_eq hVU, restrictField_eq hVU, N25_2.restrictDist_add]

theorem restrictField_sub (hVU : V ≤ U) (S T : Fld U) :
    restrictField V (S - T) = restrictField V S - restrictField V T := by
  rw [restrictField_eq hVU, restrictField_eq hVU, restrictField_eq hVU]
  exact fld_ext fun _ => rfl

theorem regular_congr {g g' : ℂ → ℝ} (hg : LocallyIntegrableOn g (points V))
    (hg' : LocallyIntegrableOn g' (points V)) (h : ∀ z ∈ points V, g z = g' z) :
    regular V g = regular V g' := by
  refine fld_ext fun φ => ?_
  rw [regular_apply hg, regular_apply hg']
  congr 1
  funext z
  by_cases hz : z ∈ points V
  · rw [h z hz]
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
    rw [this, mul_zero, mul_zero]

theorem restrictField_of_rep (hVU : V ≤ U) {T : Fld U} {g : ℂ → ℝ}
    (hg : LocallyIntegrableOn g (points V)) (hT : ∀ φ : Test U, T φ = ∫ z, g z * φ z) :
    restrictField V T = regular V g := by
  rw [restrictField_eq hVU]
  refine fld_ext fun φ => ?_
  rw [restrictDist_apply, hT, regular_apply hg]
  congr 1
  funext z
  rw [coe_testIncl hVU]

theorem restrictField_regular (hVU : V ≤ U) {g : ℂ → ℝ} (hgU : LocallyIntegrableOn g (points U)) :
    restrictField V (regular U g) = regular V g :=
  restrictField_of_rep hVU (hgU.mono_set hVU) fun φ => regular_apply hgU φ

end Restrict

/-! ### The half-plane side -/

theorem points_hWin : points hWin = H := rfl

theorem mem_frontier_H (t : ℝ) : (t : ℂ) ∈ frontier (QuantumZipper.H) := by
  rw [QuantumZipper.isOpen_H.frontier_eq,
    show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
  refine ⟨?_, ?_⟩
  · show (0 : ℝ) ≤ (t : ℂ).im
    simp
  · show ¬ (0 : ℝ) < (t : ℂ).im
    simp

theorem isConnected_H : IsConnected (QuantumZipper.H) :=
  (convex_halfSpace_gt (f := fun w : ℂ => w.im) Complex.imLm.isLinear 0).isConnected
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩

/-- At a real point whose half-disk lies in `O`, the limit along `O` is the limit along `H`. -/
theorem tendsto_nhdsWithin_H {O : Window} {g : ℂ → ℝ} {t : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hsub : ball (t : ℂ) ε ∩ H ⊆ points O) (h : Tendsto g (𝓝[points O] (t : ℂ)) (𝓝 0)) :
    Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  refine h.mono_left (nhdsWithin_le_of_mem ?_)
  rw [mem_nhdsWithin]
  refine ⟨ball (t : ℂ) ε, isOpen_ball, mem_ball_self hε, fun z hz => hsub ?_⟩
  exact ⟨hz.1, hz.2⟩

theorem notMem_closure_H_diff {O : Window} {t : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hsub : ball (t : ℂ) ε ∩ H ⊆ points O) :
    (t : ℂ) ∉ closure (QuantumZipper.H \ (points O)) := by
  rw [Metric.mem_closure_iff]
  push Not
  refine ⟨ε, hε, fun b hb => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hb.2 (hsub ⟨mem_ball_comm.1 hlt, hb.1⟩)

/-- **The half-plane side of the corridor comparison** (item 1). -/
theorem equivalent_restrict_half {O Ob : Window} {M : ℂ → ℝ}
    (hM : LocallyIntegrableOn M (points hWin))
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O) :
    Equivalent ((gffLaw hWin M).map (restrictField Ob))
      ((gffLaw O fun _ => 0).map fun T => restrictField Ob T + regular Ob M) := by
  have hWZ : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hOZ : ZBAdmissible O := zbAdmissible_of_subset_H hOH
  have hOle : O ≤ hWin := fun z hz => hOH hz
  have hObW : Ob ≤ O := fun z hz => hObO hz
  have hObH : Ob ≤ hWin := hObW.trans hOle
  have := isProbabilityMeasure_gffLaw hWZ hM
  set μ := gffLaw hWin M with hμ
  set A : Fld hWin → Fld hWin := fun T => T - regular hWin M with hAdef
  have hA : IsZeroBoundaryGFF hWin A μ := isZeroBoundaryGFF_gffLaw hWZ hM
  have hAm : Measurable A := hA.measurable
  obtain ⟨G, hGm, hG⟩ := exists_markovMap hOle hWZ
  have hd := hG hA
  set Z : Fld hWin → Fld O := fun T => restrictDist O (G (A T)) with hZdef
  set K : Fld hWin → Fld O := fun T => restrictDist O (A T - G (A T)) with hKdef
  have hZm : Measurable Z := (measurable_restrictDist O).comp (hGm.comp hAm)
  have hsub : Measurable fun T : Fld hWin => A T - G (A T) :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hAm).sub ((measurable_distOn_apply φ).comp (hGm.comp hAm))
  have hKm : Measurable K := (measurable_restrictDist O).comp hsub
  have hZ : IsZeroBoundaryGFF O Z μ := hd.isZeroBoundaryGFF
  have hind : IndepFun Z K μ := hd.indepFun.comp (measurable_restrictDist O) (measurable_restrictDist O)
  have hrO : Measurable (restrictField (U := O) Ob) := measurable_restrictField hObW
  have : MeasurableAdd₂ (Fld Ob) := measurableAdd₂_fld
  have hΦ : Measurable fun p : Fld O × Fld O => restrictField Ob p.1 + restrictField Ob p.2 :=
    (hrO.comp measurable_fst).add (hrO.comp measurable_snd)
  -- boundary vanishing of the harmonic part at the contact segments
  have hbv := ae_tendsto_markov_sub_frontier hOle isConnected_H
    InteractingSLE.isSimplyConnected_H (fun h => by
      have : (-Complex.I) ∈ QuantumZipper.H := by
        have h' : (-Complex.I) ∈ (Set.univ : Set ℂ) := trivial
        rw [← h] at h'
        exact h'
      have h2 : (0 : ℝ) < (-Complex.I).im := this
      rw [Complex.neg_im, Complex.I_im] at h2
      norm_num at h2) hA hd
  have hfib : ∀ᵐ T ∂μ, Equivalent ((μ.map Z).map fun z => restrictField Ob (z, K T).1 +
      restrictField Ob (z, K T).2) ((μ.map Z).map (restrictField Ob)) := by
    filter_upwards [hd.ae_harmonic, hbv] with T ⟨g, hg, hgT⟩ hT
    have hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
        ball (x : ℂ) r ∩ H ⊆ points O ∧
        ∀ t ∈ Ioo (x - r) (x + r), Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
      intro x hx
      obtain ⟨r, hr, hrsub⟩ := hcon x hx
      refine ⟨r, hr, hrsub, fun t ht => ?_⟩
      set ε := min (t - (x - r)) (x + r - t) with hεdef
      have hε : 0 < ε := lt_min (by linarith [ht.1]) (by linarith [ht.2])
      have hball : ball (t : ℂ) ε ⊆ ball (x : ℂ) r := by
        intro z hz
        rw [mem_ball] at hz ⊢
        have h1 : dist (t : ℂ) (x : ℂ) = |t - x| := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h2 : |t - x| + ε ≤ r := by
          rcases abs_cases (t - x) with ⟨h, -⟩ | ⟨h, -⟩
          · rw [h]; linarith [min_le_right (t - (x - r)) (x + r - t)]
          · rw [h]; linarith [min_le_left (t - (x - r)) (x + r - t)]
        linarith [dist_triangle z (t : ℂ) (x : ℂ)]
      have hsubt : ball (t : ℂ) ε ∩ H ⊆ points O := fun z hz => hrsub ⟨hball hz.1, hz.2⟩
      exact tendsto_nhdsWithin_H hε hsubt
        (hT g hg hgT (t : ℂ) ⟨mem_frontier_H t, notMem_closure_H_diff hε hsubt⟩)
    obtain ⟨G', hG'c, hG'eq⟩ := exists_halfCut hOH hObO hObc hclO hg hloc
    have hgc : ContinuousOn g (points O) := continuousOn_of_harmonic hg
    have hG'cont : ContinuousOn G' (points O) :=
      hG'c.smooth.continuousOn.mono hOH
    have hgl : LocallyIntegrableOn g (points Ob) :=
      (hgc.mono hObO).locallyIntegrableOn Ob.isOpen.measurableSet
    have hG'l : LocallyIntegrableOn G' (points O) :=
      hG'cont.locallyIntegrableOn O.isOpen.measurableSet
    have hKT : restrictField Ob (K T) = restrictField Ob (regular O G') := by
      rw [restrictField_of_rep hObW hgl hgT, restrictField_regular hObW hG'l]
      exact regular_congr hgl (hG'l.mono_set hObO) fun z hz => (hG'eq z hz).symm
    have e : (fun z : Fld O => restrictField Ob (z, K T).1 + restrictField Ob (z, K T).2) =
        restrictField Ob ∘ fun z => z + regular O G' := by
      funext z
      simp only [Function.comp, restrictField_add hObW, hKT]
    rw [e, ← Measure.map_map hrO (measurable_add_fld _)]
    exact N25_2.equivalent_map hrO
      (equivalent_shift_half hOH (hne.mono hObO) hZ hG'c)
  have hmix := equivalent_map_indep hZm hKm hind hΦ hrO hfib
  have hc := N25_2.equivalent_map (measurable_add_fld (regular Ob M)) hmix
  have hsplit : ∀ T, restrictField Ob T =
      restrictField Ob (Z T) + restrictField Ob (K T) + regular Ob M := fun T => by
    rw [← restrictField_add hObW, restrictField_eq hObW, restrictField_eq hObH]
    have hZK : Z T + K T = restrictDist O (A T) := by
      simp only [hZdef, hKdef]
      rw [← N25_2.restrictDist_add, add_sub_cancel]
    rw [hZK, N25_2.restrictDist_restrictDist hObW hOle, ← restrictField_regular hObH hM,
      restrictField_eq hObH, ← N25_2.restrictDist_add]
    simp only [hAdef, sub_add_cancel]
  have hS : Measurable fun T => restrictField Ob (Z T) + restrictField Ob (K T) :=
    (hrO.comp hZm).add (hrO.comp hKm)
  have eL : (μ.map fun T => restrictField Ob (Z T) + restrictField Ob (K T)).map
      (· + regular Ob M) = μ.map (restrictField Ob) := by
    rw [Measure.map_map (measurable_add_fld _) hS]
    exact congrArg (fun f => μ.map f) (funext fun T => (hsplit T).symm)
  have eR : ((μ.map Z).map (restrictField Ob)).map (· + regular Ob M) =
      (gffLaw O fun _ => 0).map fun T => restrictField Ob T + regular Ob M := by
    rw [map_eq_gffLaw_zero hOZ hZ, Measure.map_map (measurable_add_fld _) hrO]
    rfl
  rw [eL, eR] at hc
  exact hc

/-! ### The reference laws and the mean shift (item 3) -/

/-- The reference law: the zero-boundary field of `O` observed in `Ob`, plus the mean `s`. -/
def ref (O Ob : Window) (s : ℂ → ℝ) : Measure (Fld Ob) :=
  (gffLaw O fun _ => 0).map fun T => restrictField Ob T + regular Ob s

theorem regular_add_sub {V : Window} {s₁ s₂ : ℂ → ℝ} (h₁ : ContinuousOn s₁ (points V))
    (h₂ : ContinuousOn s₂ (points V)) :
    regular V (fun z => s₁ z - s₂ z) + regular V s₂ = regular V s₁ := by
  have hl : ∀ {g : ℂ → ℝ}, ContinuousOn g (points V) → LocallyIntegrableOn g (points V) :=
    fun hg => hg.locallyIntegrableOn V.isOpen.measurableSet
  refine fld_ext fun φ => ?_
  show regular V (fun z => s₁ z - s₂ z) φ + regular V s₂ φ = regular V s₁ φ
  have hd : ContinuousOn (fun z => s₁ z - s₂ z) (points V) := h₁.sub h₂
  rw [regular_apply (hl hd), regular_apply (hl h₂), regular_apply (hl h₁),
    ← integral_add (integrable_mul_test hd φ) (integrable_mul_test h₂ φ)]
  congr 1
  funext z
  ring

/-- **The mean shift** (item 3): two means continuous on `Ob`, whose difference is harmonic on `O`
and vanishes at the contact segments, give equivalent reference laws. -/
theorem equivalent_ref_shift {O Ob : Window} {s₁ s₂ : ℂ → ℝ}
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points O).Nonempty) (hs₁ : ContinuousOn s₁ (points Ob))
    (hs₂ : ContinuousOn s₂ (points Ob))
    (hd : InnerProductSpace.HarmonicOnNhd (fun z => s₁ z - s₂ z) (points O))
    (hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => s₁ z - s₂ z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent (ref O Ob s₁) (ref O Ob s₂) := by
  have hOZ : ZBAdmissible O := zbAdmissible_of_subset_H hOH
  have hObW : Ob ≤ O := fun z hz => hObO hz
  obtain ⟨G', hG'c, hG'eq⟩ := exists_halfCut hOH hObO hObc hclO hd hloc
  have := isProbabilityMeasure_gffLaw hOZ (m := fun _ => 0) locallyIntegrableOn_zero
  have hZ := isZeroBoundaryGFF_gffLaw_zero hOZ
  have hrO : Measurable (restrictField (U := O) Ob) := measurable_restrictField hObW
  have hΦ : Measurable fun T : Fld O => restrictField Ob T + regular Ob s₂ :=
    (measurable_add_fld _).comp hrO
  have hG'l : LocallyIntegrableOn G' (points O) :=
    (hG'c.smooth.continuousOn.mono hOH).locallyIntegrableOn O.isOpen.measurableSet
  have hdl : LocallyIntegrableOn (fun z => s₁ z - s₂ z) (points Ob) :=
    (hs₁.sub hs₂).locallyIntegrableOn Ob.isOpen.measurableSet
  have key : (fun T : Fld O => restrictField Ob T + regular Ob s₁) =
      (fun T : Fld O => restrictField Ob T + regular Ob s₂) ∘ fun T => T + regular O G' := by
    funext T
    simp only [Function.comp]
    rw [restrictField_add hObW, restrictField_regular hObW hG'l,
      regular_congr (hG'l.mono_set hObO) hdl hG'eq, add_assoc, regular_add_sub hs₁ hs₂]
  have h := N25_2.equivalent_map hΦ (equivalent_shift_half hOH hne hZ hG'c)
  rw [Measure.map_id, Measure.map_map hΦ (measurable_add_fld _), ← key] at h
  exact h

end IGBlueprint.Lib.N4_1
