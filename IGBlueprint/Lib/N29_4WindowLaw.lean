import IGBlueprint.Lib.N29_4ReferenceLaw
import IGBlueprint.Lib.N29_4PositiveCap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Each bounded physical window with its two actual bracket martingales
extends to a full reference drive, with the same law for every window. -/
theorem ordinary_window_law {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (usualAugmentation F P) σ)
    {T : ℝ≥0} (hT : 0 < T) (hσT : ∀ x, σ x ≤ T) {R : ℝ} (hR : 0 < R)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ (X x).driven (V x) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ x → (X x).track t ⊆ closedBall 0 R ∧
        fillH ((X x).track t) ⊆ closedBall 0 R ∧
        V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    (hσ0 : ∀ᵐ x ∂P, 0 < σ x)
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    {U Z : ℝ≥0 → Ω → ℝ} (hU : Martingale U (usualAugmentation F P) P)
    (hZ : Martingale Z (usualAugmentation F P) P)
    (hUZ : ∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt σ t x) (V x (cutAt σ t x)) 0) ∧
      Z t x = U t x^2-4*((X x).cap (cutAt σ t x) : ℝ))
    {ν : Measure Drive}
    (hνc : ∀ᵐ a ∂ν, Continuous a.W ∧ ∀ s i, Continuous (a.V s i))
    (hν : ∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 mΩ')
      (X' : Ω' → Drive) B', Evolves q w P' F' X' B' → P'.map (fun x => (X' x).killed w) = ν) :
    ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀) (Y : Ω × (ℕ → ℝ) → Drive),
      HasLawOn (P.prod P₀) Y ν ∧
      ∀ᵐ p ∂(P.prod P₀), ∀ t ≤ cutAt σ T p.1,
        (Y p).W ((X p.1).cap t) = V p.1 t := by
  obtain ⟨G,W,C,hWc,hW0,hWs,hWa,hC,hM,hM2,_,hEq⟩ :=
    actual_force_window hq hw b 0 hσ hσT hR hgeom hVa hU hZ hUZ
  have hC0 : ∀ᵐ x ∂P, 0 < C x := by
    filter_upwards [hEq,hgeom,hσ0] with x he hg hs
    rw [he.1]
    apply cap_pos_of_time_pos hg.1
    apply WithTop.coe_lt_coe.1
    rw [coe_cutAt,WithTop.coe_zero]
    exact lt_min (by exact_mod_cast hT) hs
  have hg : ∀ᵐ x ∂P, (X x).valid ∧ (X x).driven (V x) ∧
      ∀ t ≤ cutAt σ T x, V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := by
    filter_upwards [hgeom] with x hx
    refine ⟨hx.1,hx.2.2.1,fun t ht => (hx.2.2.2 t ?_).2.2⟩
    exact (WithTop.coe_le_coe.2 ht).trans (by rw [coe_cutAt]; exact min_le_right _ _)
  obtain ⟨P₀,hP₀,𝓦,B,hEv,hBc,hth⟩ := sampled_ordinary_evolution hq hw hg hWc hW0 hWs hWa hC hM hM2 hEq
  letI : IsProbabilityMeasure P₀ := hP₀
  obtain ⟨F',Y,hE,hYe⟩ := ordinary_continue hq hw hWc hWa hC hC0 hEv hBc hth
  refine ⟨P₀,hP₀,fun p => (Y p).killed w,⟨N2_1.aemeasurable_killed hq hE,hν _ _ _ _ _ _ hE⟩,?_⟩
  have hEq' : ∀ᵐ p ∂(P.prod P₀), C p.1 = (X p.1).cap (cutAt σ T p.1) ∧
      ∀ t ≤ cutAt σ T p.1, W ((X p.1).cap t) p.1 = V p.1 t := Measure.quasiMeasurePreserving_fst.ae hEq
  have hYc : ∀ᵐ p ∂(P.prod P₀), Continuous ((Y p).killed w).W ∧
      ∀ s i, Continuous (((Y p).killed w).V s i) := by
    rw [←hν _ _ _ _ _ _ hE] at hνc
    exact (ae_map_iff (N2_1.aemeasurable_killed hq hE) measurableSet_driveContinuous).1 hνc
  have hC0' : ∀ᵐ p ∂(P.prod P₀), 0 < C p.1 := Measure.quasiMeasurePreserving_fst.ae hC0
  filter_upwards [hYe,hEq',hYc,hC0',Measure.quasiMeasurePreserving_fst.ae hg] with p hy he hY hp hgp t ht
  have heq : EqOn ((Y p).killed w).W (W · p.1) (Iio (C p.1)) := by
    intro u hu
    have hh : (u : ℝ≥0∞) < (Y p).life := (ENNReal.coe_lt_coe.2 hu).trans_le hy.1
    simp only [Drive.killed,if_pos hh,hy.2 _ hu]
  have heq' := (isClosed_eq hY.1 (hWc p.1)).closure_subset_iff.2 heq
  rw [_root_.closure_Iio' (show (Iio (C p.1)).Nonempty from ⟨0,hp⟩)] at heq'
  exact (heq' (show (X p.1).cap t ≤ C p.1 by rw [he.1]; exact (n29_3 _ hgp.1).2.2.2.1 ht)).trans (he.2 t ht)

end IGBlueprint.Lib.N29_4
