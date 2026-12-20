import IGBlueprint.Lib.N29_4HighLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Original-clock time at a finite stopped cut. -/
def cutAt {Ω : Type} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (x : Ω) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) (τ x)).untopA

theorem coe_cutAt {Ω : Type} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (x : Ω) :
    (cutAt τ t x : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ x) := by
  have h : min (t : WithTop ℝ≥0) (τ x) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have he {v : WithTop ℝ≥0} (hv : v ≠ ⊤) : ((v.untopA : ℝ≥0) : WithTop ℝ≥0) = v := by
    obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.1 hv
    rfl
  exact he h

/-- At a common physical/time stop, the actual exterior-covariance
assumption yields the first sine coefficient martingale and its quadratic
capacity compensator. -/
theorem exterior_stopped_first_moment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {m₀ : ℂ → ℝ} (hh : GFF P h m₀) {M : ChordMeans Ω}
    (hm : IsMeanProcess P F X h M) (hc : ExteriorCovariance P F X h M)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ᵐ x ∂P, (X x).capContinuous (W x))
    (hf : ∀ᵐ x ∂P, ∀ t, (X x).formula q w b t (W x t) 0 (M x t))
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∃ U V : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F P) P ∧
        Martingale V (usualAugmentation F P) P ∧
        ∀ᵐ x ∂P, ∀ t,
          U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (W x (cutAt τ t x)) 0) ∧
          V t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ) := by
  letI : IsProbabilityMeasure P := hh.1
  obtain ⟨τ,hτ,hτT,hτe,hfirst,hsecond⟩ := exterior_high_stopped_moments hX hA hw b hh hm hc hW hf hR T
  refine ⟨τ,hτ,hτT,hτe,?_⟩
  let u := cutAt τ
  have hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t,
      (X x).track (u t x) ⊆ closedBall 0 (R+1) ∧
      fillH ((X x).track (u t x)) ⊆ closedBall 0 (R+1) ∧
      W x (u t x) ∈ Icc ((X x).edge .left (u t x)) ((X x).edge .right (u t x)) ∧ |(0 : ℝ)| ≤ 0 := by
    filter_upwards [hX,hτe,hf] with x hx he hfx
    refine ⟨hx,fun t => ?_⟩
    have ht : (u t x : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
    have ht' : (u t x : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [he] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨(track_bounded_of_before_exit hx hR ht').trans (closedBall_subset_closedBall (by linarith)),
      (hull_bounded_of_before_exit hx hR ht').trans (closedBall_subset_closedBall (by linarith)),(hfx _).1,by simp⟩
  have hR' : 0 < R+1 := by linarith
  apply high_martingale_limit hw b hR' (le_refl (0:ℝ)) hgeom
  intro r hr
  have hB0 := wordRadius_ge w (R+1)
  have hr' : 8*(R+1)+2 < r := by linarith
  let φ := highBump r (by linarith)
  let m := GFF.bumpMass
  have hm0 : m ≠ 0 := GFF.bumpMass_pos.ne'
  obtain ⟨Y,hY,hYc,hYe⟩ := hfirst r hr'
  obtain ⟨Z,hZ,hZc,hZe⟩ := hsecond r r hr' hr'
  let U := fun t x => m⁻¹*Y t x
  let V := fun t x => (m^2)⁻¹*(Z t x-greenCov H φ φ)
  refine ⟨U,V,hY.smul _,(hZ.sub (martingale_const _ _ _)).smul _,
    fun x => continuous_const.mul (hYc x),
    fun x => continuous_const.mul ((hZc x).sub continuous_const),?_⟩
  filter_upwards [hYe,hZe,hf,hgeom] with x hy hz hfx hg t
  have hsurv := highBump_survives hg.1 hR' (hg.2 t).2.1 hr' le_rfl
  have hM := formula_bump_read hg.1 (hfx (u t x)) zero_lt_one hsurv
  change M x (u t x) φ = _ at hM
  simp only [one_pow,one_mul] at hM
  have hQ := actualGreen_bumps hg.1 (u t x) zero_lt_one zero_lt_one hsurv hsurv
  change greenCov H φ φ-greenCov ((X x).exterior (u t x)) φ φ = _ at hQ
  simp only [one_pow,one_mul] at hQ
  have hYread : Y t x = M x (u t x) φ := hy t
  have hZread : Z t x = M x (u t x) φ*M x (u t x) φ+greenCov ((X x).exterior (u t x)) φ φ := hz t
  have hUread : U t x = (X x).forceMean q w b (u t x) (W x (u t x)) 0 (r*I) := by
    dsimp [U]
    rw [hYread,hM]
    change m⁻¹*(_*m) = _
    field_simp
  refine ⟨hUread,?_⟩
  dsimp [V]
  rw [hZread,hUread,hM]
  have he : greenCov ((X x).exterior (u t x)) φ φ = greenCov H φ φ-m*m*actualGreenDiff (X x) (u t x) (r*I) (r*I) := by
    change _-_ = m*m*actualGreenDiff (X x) (u t x) (r*I) (r*I) at hQ
    linarith
  rw [he]
  change (m^2)⁻¹*(_*m*(_*m)+(greenCov H φ φ-m*m*actualGreenDiff (X x) (u t x) (r*I) (r*I))-greenCov H φ φ) = _
  field_simp
  ring

end IGBlueprint.Lib.N29_4
