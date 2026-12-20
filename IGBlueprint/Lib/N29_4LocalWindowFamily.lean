import IGBlueprint.Lib.N29_4WindowLaw
import IGBlueprint.Lib.N29_4OrdinaryDriverAdapted

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The stopped first sine coefficient read in either converse branch has
an observed adapted driving version. -/
theorem exterior_driver_adapted_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {m₀ : ℂ → ℝ} (hh : GFF P h m₀) {M : ChordMeans Ω}
    (hm : IsMeanProcess P F X h M) (hc : ExteriorCovariance P F X h M)
    {V : Ω → ℝ≥0 → ℝ} (hV : ∀ᵐ x ∂P, (X x).capContinuous (V x))
    (hf : ∀ᵐ x ∂P, ∀ t, (X x).formula q w b t (V x t) 0 (M x t)) (t : ℝ≥0) :
    ∃ Y : Ω → ℝ, Measurable[usualAugmentation F P t] Y ∧ (fun x => V x t) =ᵐ[P] Y := by
  have hex (j : ℕ) := exterior_stopped_first_moment hX hA hw b hh hm hc hV hf (R := (j:ℝ)+1) (by positivity) t
  choose τ hτ hτT hτe U Z hU hZ hUZ using hex
  let A := fun x => limUnder atTop fun j : ℕ => U j t x
  have hAm : Measurable[usualAugmentation F P t] A :=
    (@StronglyMeasurable.limUnder ℕ Ω ℝ (usualAugmentation F P t) _ _ atTop _ _ _ _ (fun j => (hU j).1 t)).measurable
  let Y := fun x => -Real.sqrt q/2*A x-(observedMoment (X x) w .left t+observedMoment (X x) w .right t)/2
  have hLm := (@measurable_observedMoment Ω mΩ F X hA t w .left).mono (le_usualAugmentation F P t) le_rfl
  have hRm := (@measurable_observedMoment Ω mΩ F X hA t w .right).mono (le_usualAugmentation F P t) le_rfl
  refine ⟨Y,(measurable_const.mul hAm).sub ((hLm.add hRm).div_const _),?_⟩
  filter_upwards [hX,ae_all_iff.2 hτe,ae_all_iff.2 hUZ] with x hx hE hE'
  obtain ⟨R,hR⟩ := (N29_3.isCompact_image hx.1 t).isBounded.subset_closedBall (0 : ℂ)
  have hev : (fun j : ℕ => U j t x) =ᶠ[atTop] (fun _ => -(Real.sqrt q)⁻¹*(2*readA (X x) w t (V x t) 0)) := by
    filter_upwards [eventually_gt_atTop (⌈R⌉₊ : ℕ)] with j hj
    have hh : R ≤ (⌈R⌉₊:ℝ) := Nat.le_ceil R
    have hh' : (⌈R⌉₊:ℝ) < (j:ℝ) := by exact_mod_cast hj
    have htrack : (X x).track t ⊆ ball 0 ((j:ℝ)+1) := hR.trans (closedBall_subset_ball (by linarith))
    have hExit : (t : ℝ≥0∞) ≤ exitTime (ball 0 ((j:ℝ)+1)) (X x).η := by
      apply le_iInf₂
      intro v hv
      by_contra! hlt
      exact hv (htrack ⟨v,⟨zero_le,by exact_mod_cast hlt.le⟩,rfl⟩)
    have hτ' : (τ j x : WithTop ℝ≥0) = t := (hE j).trans (min_eq_right (by exact_mod_cast hExit))
    have hcut : cutAt (τ j) t x = t := by
      apply WithTop.coe_injective
      rw [coe_cutAt,hτ',min_self]
    rw [(hE' j t).1,hcut]
  have hlim := (tendsto_const_nhds (x := -(Real.sqrt q)⁻¹*(2*readA (X x) w t (V x t) 0))).congr' hev.symm
  change V x t = Y x
  dsimp [Y,A]
  rw [hlim.limUnder_eq,observedMoment_eq hx hw .left,observedMoment_eq hx hw .right]
  unfold readA
  field_simp [Real.sqrt_pos.2 hq |>.ne']
  ring

/-- Bounded prefixes of either ordinary branch are coupled to the same
reference law. On paths staying in the radius bound, this coupling
covers the full deterministic physical time horizon. -/
theorem ordinary_local_window_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ}
    (hd : ∀ᵐ x ∂P, (X x).driven (V x) ∧ ∀ t, V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    (hfirst : ∀ (R : ℝ), 0 < R → ∀ T : ℝ≥0,
      ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∃ U Z : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F P) P ∧ Martingale Z (usualAugmentation F P) P ∧
        ∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) 0) ∧
          Z t x = U t x^2-4*((X x).cap (cutAt τ t x) : ℝ)) :
    ∃ ν : Measure Drive, IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν, a.life = ⊤ ∧ Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧
      (∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 mΩ')
        (X' : Ω' → Drive) B', Evolves q w P' F' X' B' → P'.map (fun x => (X' x).killed w) = ν) ∧
      ∀ (R : ℝ), 0 < R → ∀ (T : ℝ≥0), 0 < T →
        ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀) (Y : Ω × (ℕ → ℝ) → Drive),
          HasLawOn (P.prod P₀) Y ν ∧
          ∀ᵐ p ∂(P.prod P₀), (X p.1).track T ⊆ ball 0 R →
            ∀ t ≤ T, (Y p).W ((X p.1).cap t) = V p.1 t := by
  obtain ⟨ν,hν,hνc,hνlaw⟩ := reference_driving_law hq hw
  refine ⟨ν,hν,hνc,hνlaw,fun R hR T hT => ?_⟩
  obtain ⟨τ,hτ,hτT,hτe,U,Z,hU,hZ,hUZ⟩ := hfirst R hR T
  have hg : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ (X x).driven (V x) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → (X x).track t ⊆ closedBall 0 R ∧
        fillH ((X x).track t) ⊆ closedBall 0 R ∧ V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := by
    filter_upwards [hX,hd,hτe] with x hx hv he
    refine ⟨hx,capContinuous_continuous hx hv.1.2.1,hv.1,fun t ht => ?_⟩
    have ht' : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [he] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨track_bounded_of_before_exit hx hR ht',hull_bounded_of_before_exit hx hR ht',hv.2 t⟩
  have hτ0 : ∀ᵐ x ∂P, 0 < τ x := by
    filter_upwards [hX,hτe] with x hx he
    rw [he]
    apply lt_min
    · exact exitTime_pos isOpen_ball hx.1 (by rw [hx.2.1]; exact mem_ball_self hR)
    · exact WithTop.coe_lt_coe.2 hT
  obtain ⟨P₀,hP₀,Y,hY,hy⟩ := ordinary_window_law hq hw b hτ hT hτT hR hg hτ0 hVa hU hZ hUZ
    (hνc.mono fun a ha => ha.2) hνlaw
  letI : IsProbabilityMeasure P₀ := hP₀
  have he' : ∀ᵐ p ∂(P.prod P₀), τ p.1 = min ((exitTime (ball 0 R) (X p.1).η : ℝ≥0∞) : WithTop ℝ≥0) T :=
    Measure.quasiMeasurePreserving_fst.ae hτe
  refine ⟨P₀,hP₀,Y,hY,?_⟩
  filter_upwards [hy,he'] with p hp he htrack t ht
  have hExit : (T : ℝ≥0∞) ≤ exitTime (ball 0 R) (X p.1).η := by
    apply le_iInf₂
    intro v hv
    by_contra! hlt
    exact hv (htrack ⟨v,⟨zero_le,by exact_mod_cast hlt.le⟩,rfl⟩)
  have hc : cutAt τ T p.1 = T := by
    apply WithTop.coe_injective
    rw [coe_cutAt,he,min_eq_right (by exact_mod_cast hExit)]
    exact min_self (↑T : WithTop ℝ≥0)
  exact hp t (by rwa [hc])

end IGBlueprint.Lib.N29_4
