import IGBlueprint.Lib.N29_4ExteriorLimit
import IGBlueprint.Lib.N29_4StopMart
import InteractingSLE.Spec.Ito.Filtration

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Bounded continuous martingales stay martingales after adjoining
the right limits of the null-augmented filtration. -/
theorem bounded_martingale_usual {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y (nullAugmented F P) P) (hc : ∀ x, Continuous (Y · x))
    {C : ℝ} (hb : ∀ᵐ x ∂P, ∀ t, |Y t x| ≤ C) :
    Martingale Y (usualAugmentation F P) P := by
  have had : StronglyAdapted (usualAugmentation F P) Y := fun t =>
    (hY.1 t).mono (nullAugmented_le_usualAugmentation F P t)
  refine ⟨had,fun s t hst => ?_⟩
  rcases hst.lt_or_eq with hlt | rfl
  · refine (ae_eq_condExp_of_forall_setIntegral_eq ((usualAugmentation F P).le s) (hY.integrable t)
      (fun A _ _ => (hY.integrable s).integrableOn) (fun A hA _ => ?_) (had s).aestronglyMeasurable).symm
    let v := fun n : ℕ => min (Sec7.Lemma71D.dyR n s) t
    have hv1 (n : ℕ) : s < v n := lt_min (Sec7.Lemma71D.lt_dyR n s) hlt
    have hv2 (n : ℕ) : v n ≤ t := min_le_right _ _
    have hlim : Tendsto v atTop (𝓝 s) := by
      simpa [v,min_eq_left hst] using (Sec7.Lemma71D.tendsto_dyR s).min (tendsto_const_nhds (x := t))
    have hconv : Tendsto (fun n => ∫ x in A, Y (v n) x ∂P) atTop (𝓝 (∫ x in A, Y s x ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (((hY.1 (v n)).mono ((nullAugmented F P).le _)).aestronglyMeasurable.restrict))
        (integrable_const _) (fun n => ae_restrict_of_ae (hb.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx _))
        (ae_of_all _ fun x => (hc x).continuousAt.tendsto.comp hlim)
    have he (n : ℕ) : (∫ x in A, Y (v n) x ∂P) = ∫ x in A, Y t x ∂P :=
      (hY.setIntegral_eq (hv2 n) (Sec7.Lemma71D.usualAugmentation_le_nullAugmented (P := P) (𝓐 := F) (hv1 n) _ hA))
    exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr (fun n => he n |>.symm))
  · exact condExp_of_stronglyMeasurable ((usualAugmentation F P).le s) (had s) (hY.integrable s) |>.eventuallyEq

/-- For a safe bounded hull stop, an actual high-test read on the stopped
window converts the frozen Green local martingales into the normalized
continuous mean and diagonal bracket martingales. -/
theorem green_stopped_normalized {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (nullAugmented F P) τ) {T : ℝ≥0} (hτT : ∀ x, τ x ≤ T)
    {R E r : ℝ} (hR : 0 < R) (hE : 0 ≤ E) (hr : 8*R+4*wordRadius w R+2 < r)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
      V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e x| ≤ E)
    (hread : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBump r (by have := wordRadius_ge w R; linarith)) =
        (X x).forceMean q w b t (V x t) (e x) (r*I)*GFF.bumpMass) :
    ∃ Y Z : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧
      Martingale Z (usualAugmentation F P) P ∧ (∀ x, Continuous (Y · x)) ∧
      (∀ x, Continuous (Z · x)) ∧ ∀ᵐ x ∂P, ∀ t,
        Y t x = (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) (r*I) ∧
        Z t x = (Y t x)^2-actualGreenDiff (X x) (cutAt τ t x) (r*I) (r*I) := by
  let B := wordRadius w R
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  have hr' : 8*R+2 < r := by linarith
  have hr0 : 0 < r := by linarith
  let φ := highBump r (by linarith)
  let m := GFF.bumpMass
  have hm0 : m ≠ 0 := GFF.bumpMass_pos.ne'
  let c := greenCov H φ φ
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*B)+
    |chi q| *(32*R^2)
  let base := b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)
  let C := (K/r+|base|)*|m|
  let ζ := fun x => (X x).lifetime φ φ
  have hsafe : ∀ᵐ x ∂P, τ x < ζ x := by
    filter_upwards [hgeom] with x hx
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT x))
    have h := hx.2 t ht.le
    have hs := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
      (highBump_survives hx.1 hR h.2.1 hr' (t := t) le_rfl)
    rw [←ht]
    exact (survives_iff_lifetime hx.1 φ φ t).1 ⟨hs,hs⟩
  have hmeanBound : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → |M x t φ| ≤ C := by
    filter_upwards [hgeom,hread] with x hx hy t ht
    obtain ⟨htrack,hK,hV,he⟩ := hx.2 t ht
    have hL := (edge_bound hx.1 t hR hK htrack .left).trans (wordRadius_ge w R)
    have hR' := (edge_bound hx.1 t hR hK htrack .right).trans (wordRadius_ge w R)
    have h := uniform_force_mean hx.1 t q w b (V x t) (e x) hR hK
      (wordRadius_driver hx.1 t w hR hK htrack hV) hL hR'
      (fun s i => wordRadius_mark hx.1 t hw hR hK htrack s i) he hr
    change |r*((X x).forceMean q w b t (V x t) (e x) (r*I)-base)| ≤ K at h
    rw [abs_mul,abs_of_pos hr0] at h
    have h1 : |(X x).forceMean q w b t (V x t) (e x) (r*I)-base| ≤ K/r :=
      (le_div_iff₀ hr0).2 (by rw [mul_comm]; exact h)
    have h2 : |(X x).forceMean q w b t (V x t) (e x) (r*I)| ≤ K/r+|base| :=
      calc
        |(X x).forceMean q w b t (V x t) (e x) (r*I)| ≤
            |(X x).forceMean q w b t (V x t) (e x) (r*I)-base|+|base| := by
          simpa only [sub_zero] using abs_sub_le ((X x).forceMean q w b t (V x t) (e x) (r*I)) base 0
        _ ≤ _ := add_le_add h1 le_rfl
    rw [hy t ht,abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hsecondBound : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      |M x t φ*M x t φ+greenCov ((X x).exterior t) φ φ| ≤ C^2+|c| +m^2*(40*R^2/r^2) := by
    filter_upwards [hgeom,hmeanBound] with x hx hy t ht
    have hK := (hx.2 t ht).2.1
    have hB := highBump_survives hx.1 hR hK hr' le_rfl
    have hQ := actualGreen_bumps hx.1 t zero_lt_one zero_lt_one hB hB
    change c-greenCov ((X x).exterior t) φ φ = _ at hQ
    simp only [one_pow,one_mul] at hQ
    have hQ' : greenCov ((X x).exterior t) φ φ = c-m*m*actualGreenDiff (X x) t (r*I) (r*I) := by
      change c-_ = m*m*actualGreenDiff (X x) t (r*I) (r*I) at hQ
      linarith
    have h := uniform_green_diagonal hx.1 t hR hK hr'
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)] at h
    have hD : |actualGreenDiff (X x) t (r*I) (r*I)| ≤ 40*R^2/r^2 :=
      (le_div_iff₀ (sq_pos_of_pos hr0)).2 (by rw [mul_comm]; exact h)
    rw [hQ',show M x t φ*M x t φ+(c-m*m*actualGreenDiff (X x) t (r*I) (r*I)) =
      (M x t φ)^2+c+(-(m^2*actualGreenDiff (X x) t (r*I) (r*I))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg m)]
    refine add_le_add ((abs_add_le _ _).trans ?_) (mul_le_mul_of_nonneg_left hD (sq_nonneg m))
    rw [abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (by nlinarith [abs_le.1 (hy t ht)]) le_rfl
  obtain ⟨Y,hY,hYc,hYe⟩ := stopped_martingale_of_green_local (hc.1 φ) hτ hτT hsafe hmeanBound
  obtain ⟨Z,hZ,hZc,hZe⟩ := stopped_martingale_of_green_local (hc.2 φ φ) hτ hτT hsafe hsecondBound
  have hYb : ∀ᵐ x ∂P, ∀ t, |Y t x| ≤ C := by
    filter_upwards [hYe,hmeanBound] with x hx hy t
    rw [hx t]
    exact hy (cutAt τ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
  have hZb : ∀ᵐ x ∂P, ∀ t, |Z t x| ≤ C^2+|c|+m^2*(40*R^2/r^2) := by
    filter_upwards [hZe,hsecondBound] with x hx hy t
    rw [hx t]
    exact hy (cutAt τ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
  let U := fun t x => m⁻¹*Y t x
  let N := fun t x => (m^2)⁻¹*(Z t x-c)
  refine ⟨U,N,(bounded_martingale_usual hY hYc hYb).smul _,
    ((bounded_martingale_usual hZ hZc hZb).sub (martingale_const _ _ _)).smul _,
    fun x => continuous_const.mul (hYc x),fun x => continuous_const.mul ((hZc x).sub continuous_const),?_⟩
  filter_upwards [hYe,hZe,hgeom,hread] with x hy hz hg hread' t
  let u := cutAt τ t x
  have ht : (u : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
  have hM := hread' u ht
  have hB := highBump_survives hg.1 hR (hg.2 u ht).2.1 hr' le_rfl
  have hQ := actualGreen_bumps hg.1 u zero_lt_one zero_lt_one hB hB
  change c-greenCov ((X x).exterior u) φ φ = _ at hQ
  simp only [one_pow,one_mul] at hQ
  have hQ' : greenCov ((X x).exterior u) φ φ = c-m*m*actualGreenDiff (X x) u (r*I) (r*I) := by
    change c-_ = m*m*actualGreenDiff (X x) u (r*I) (r*I) at hQ
    linarith
  have hU : U t x = (X x).forceMean q w b u (V x u) (e x) (r*I) := by
    dsimp [U]
    have he : Y t x = M x u φ := hy t
    rw [he,hM]
    change m⁻¹*(_*m) = _
    field_simp
  refine ⟨hU,?_⟩
  have he : Z t x = M x u φ*M x u φ+greenCov ((X x).exterior u) φ φ := hz t
  dsimp [N]
  rw [he,hU,hM,hQ']
  change (m^2)⁻¹*(_*m*(_*m)+(c-m*m*actualGreenDiff (X x) u (r*I) (r*I))-c) = _
  field_simp
  ring

end IGBlueprint.Lib.N29_4
