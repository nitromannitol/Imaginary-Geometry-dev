import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N74_1Jordan

/-!
# Node 74.1, (Dv) first step completed: the four accesses of `slitCrossRatio`

(IG.tex, proof of the derivative at the seed: "the arc ends have single accesses and every other
point has two"; the four accesses are cyclically ordered because accesses of distinct points of
an arc do not interlace.)

* `firstRadius_mem`, `lastRadius_mem`: the first and last radius times of a proper curve are
  attained inside `(0, 1)`;
* `mem_of_mem_closure_both`: two preconnected sides of a Jordan curve covering the complement of a
  set with empty interior have their common adherent points on the curve;
* `joined_meets`, `not_joined`: a connected part of the boundary cannot be reached from both arcs
  cut by two accesses of one point;
* `not_interlaced`: the accesses of two distinct points of a simple arc through the pole do not
  interlace (the loop through the radii to the two accesses of the first point separates);
* `exists_slitCrossRatio`: the cross ratio of `slitCrossRatio` is defined.
-/

noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N74_1Access

open IGBlueprint IGBlueprint.Lib.N74_1Full

/-! ### Radius times -/

section Radius

variable {A : Curve}

theorem run_ne_pole (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    A.run t ≠ pole := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    show A.start ≠ pole
    rw [hA.1]
    exact OnePoint.coe_ne_infty 0
  · intro hp
    exact Set.disjoint_left.1 hA.2.2 ⟨t, ⟨h, ht.2⟩, rfl⟩ (by rw [hp]; exact Or.inr rfl)

theorem run_ne_pt_zero (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    A.run t ≠ pt 0 := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
    show A.finish ≠ pt 0
    rw [hA.2.1]
    exact (OnePoint.coe_ne_infty 0).symm
  · intro hp
    exact Set.disjoint_left.1 hA.2.2 ⟨t, ⟨ht.1, h⟩, rfl⟩ (by rw [hp]; exact Or.inl rfl)

theorem pole_mem_trace (hA : A ∈ properCurves) : pole ∈ A.trace :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, hA.2.1⟩

theorem isClosed_radiusSet (r : ℝ) : IsClosed (radiusSet r) := by
  have : radiusSet r = pt '' sphere (0 : ℂ) r := by
    show pt '' {z : ℂ | ‖z‖ = r} = _
    congr 1
    ext z
    simp
  rw [this]
  exact ((isCompact_sphere 0 r).image OnePoint.continuous_coe).isClosed

theorem norm_of_mem_radiusSet {r : ℝ} {x : Sph} (hx : x ∈ radiusSet r) : ‖value x‖ = r := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact hz

/-- The run gets arbitrarily far before the end. -/
theorem exists_far (hA : A ∈ properCurves) (M : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, M < ‖value (A.run t)‖ := by
  have hO : IsOpen (pt '' closedBall (0 : ℂ) M)ᶜ :=
    ((isCompact_closedBall 0 M).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have h1 : A.run 1 ∈ (pt '' closedBall (0 : ℂ) M)ᶜ := by
    show A.finish ∈ _
    rw [hA.2.1]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨δ, hδ, hδc⟩ := Metric.isOpen_iff.1 (hO.preimage continuous_run) 1 h1
  set t : ℝ := 1 - min δ 1 / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith [min_le_right δ 1]
  have ht1 : t < 1 := by rw [ht]; linarith [lt_min hδ one_pos]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  have hmem : A.run t ∈ (pt '' closedBall (0 : ℂ) M)ᶜ := hδc (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left δ 1, lt_min hδ one_pos])
  by_contra hle
  push Not at hle
  apply hmem
  refine ⟨value (A.run t), mem_closedBall_zero_iff.2 hle, ?_⟩
  exact pt_value (run_ne_pole hA ⟨ht0.le, ht1⟩)

/-- The radius set `r > 0` is met inside `(0, 1)`. -/
theorem exists_mem_radius (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ radiusSet r := by
  obtain ⟨t₁, ht₁, hfar⟩ := exists_far hA r
  have hc : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 t₁) := by
    intro t ht
    have hne := run_ne_pole hA ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
    have h1 : ContinuousAt value (A.run t) := by
      rw [← pt_value hne]; exact continuousAt_value' _
    exact (continuous_norm.continuousAt.comp
      (h1.comp (continuous_run (A := A)).continuousAt)).continuousWithinAt
  have h0 : ‖value (A.run 0)‖ = 0 := by
    show ‖value A.start‖ = 0
    rw [hA.1]
    simp [value, pt]
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc ht₁.1.le hc ⟨by rw [h0]; exact hr.le, hfar.le⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    beta_reduce at htr
    rw [h0] at htr
    exact hr.ne' htr.symm
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 ht₁.2⟩, ?_⟩
  refine ⟨value (A.run t), htr, ?_⟩
  exact pt_value (run_ne_pole hA ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩)

/-- The times of a radius set lie in `(0, 1)`. -/
theorem times_subset (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    {t ∈ unitInterval | A.run t ∈ radiusSet r} ⊆ Ioo 0 1 := by
  rintro t ⟨ht, htr⟩
  have hn := norm_of_mem_radiusSet htr
  refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
  · rw [← h] at hn
    have : A.run 0 = pt 0 := hA.1
    rw [this] at hn
    simp [value, pt] at hn
    exact hr.ne' hn.symm
  · rw [h] at htr
    have : A.run 1 = pole := hA.2.1
    rw [this] at htr
    obtain ⟨z, -, hz⟩ := htr
    exact OnePoint.coe_ne_infty z hz

theorem isClosed_times {r : ℝ} : IsClosed {t ∈ unitInterval | A.run t ∈ radiusSet r} :=
  isClosed_Icc.inter ((isClosed_radiusSet r).preimage continuous_run)

/-- **The first radius time is attained inside `(0, 1)`.** -/
theorem firstRadius_mem (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧ A.run (A.firstRadius r) ∈ radiusSet r := by
  obtain ⟨t₀, ht₀, ht₀r⟩ := exists_mem_radius hA hr
  set S := {t ∈ unitInterval | A.run t ∈ radiusSet r}
  have hne : S.Nonempty := ⟨t₀, Ioo_subset_Icc_self ht₀, ht₀r⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf S ∈ S := isClosed_times.csInf_mem hne hbdd
  have heq : A.firstRadius r = sInf S := by
    show sInf (insert 1 S) = sInf S
    rw [csInf_insert hbdd hne]
    exact min_eq_right ((csInf_le hbdd ⟨Ioo_subset_Icc_self ht₀, ht₀r⟩).trans ht₀.2.le)
  rw [heq]
  exact ⟨times_subset hA hr hmem, hmem.2⟩

/-- **The last radius time is attained inside `(0, 1)`.** -/
theorem lastRadius_mem (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.lastRadius r ∈ Ioo (0 : ℝ) 1 ∧ A.run (A.lastRadius r) ∈ radiusSet r := by
  obtain ⟨t₀, ht₀, ht₀r⟩ := exists_mem_radius hA hr
  set S := {t ∈ unitInterval | A.run t ∈ radiusSet r}
  have hne : S.Nonempty := ⟨t₀, Ioo_subset_Icc_self ht₀, ht₀r⟩
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hmem : sSup S ∈ S := isClosed_times.csSup_mem hne hbdd
  show sSup S ∈ Ioo (0 : ℝ) 1 ∧ A.run (sSup S) ∈ radiusSet r
  exact ⟨times_subset hA hr hmem, hmem.2⟩

end Radius

/-! ### Separation by a Jordan curve -/

/-- Two preconnected sides of a Jordan curve which, with the curve, cover the complement of a set
with empty interior, have their common adherent points on the curve. -/
theorem mem_of_mem_closure_both {K Γ U V : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ)
    (hK : interior K = ∅) (hcover : Kᶜ ⊆ U ∪ V ∪ Γ) (hU : IsPreconnected U)
    (hV : IsPreconnected V) (hUΓ : Disjoint U Γ) (hVΓ : Disjoint V Γ) {b : ℂ}
    (hbU : b ∈ closure U) (hbV : b ∈ closure V) : b ∈ Γ := by
  by_contra hb
  obtain ⟨x₁, hx₁, x₀, hx₀, -, -, hdisj, hcov, -, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hΓ
  set W₁ := connectedComponentIn Γᶜ x₁
  set W₀ := connectedComponentIn Γᶜ x₀
  have hΓc : IsClosed Γ := by
    obtain ⟨γ, hγc, -, rfl⟩ := hΓ
    exact ((isCompact_sphere 0 1).image_of_continuousOn hγc).isClosed
  have hW₁o : IsOpen W₁ := hΓc.isOpen_compl.connectedComponentIn
  have hW₀o : IsOpen W₀ := hΓc.isOpen_compl.connectedComponentIn
  have hsplit : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → S ⊆ W₁ ∨ S ⊆ W₀ :=
    fun S hS hSΓ => hS.subset_or_subset hW₁o hW₀o hdisj
      (fun y hy => by
        have : y ∈ Γᶜ := fun h => disjoint_left.1 hSΓ hy h
        rw [hcov] at this
        exact this)
  have hfill : ∀ {W W' : Set ℂ}, IsOpen W → W ⊆ Γᶜ → Disjoint W W' → U ⊆ W' → V ⊆ W' →
      ¬ W.Nonempty := by
    intro W W' hWo hWΓ hWW' hUW hVW ⟨y₀, hy₀⟩
    have hWK : W ⊆ K := fun y hy => by
      by_contra hyK
      rcases hcover hyK with (hyU | hyV) | hyΓ
      · exact disjoint_left.1 hWW' hy (hUW hyU)
      · exact disjoint_left.1 hWW' hy (hVW hyV)
      · exact hWΓ hy hyΓ
    have : y₀ ∈ interior K := interior_mono hWK (by rw [hWo.interior_eq]; exact hy₀)
    rw [hK] at this
    exact this
  have hW₁Γ : W₁ ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hW₀Γ : W₀ ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hbW : b ∈ W₁ ∪ W₀ := by rw [← hcov]; exact hb
  rcases hsplit U hU hUΓ with hU1 | hU0 <;> rcases hsplit V hV hVΓ with hV1 | hV0
  · exact hfill hW₀o hW₀Γ hdisj.symm hU1 hV1 ⟨x₀, mem_connectedComponentIn hx₀⟩
  · rcases hbW with h1 | h0
    · obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hbV W₁ hW₁o h1
      exact disjoint_left.1 hdisj hyW (hV0 hyV)
    · obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hbU W₀ hW₀o h0
      exact disjoint_left.1 hdisj (hU1 hyU) hyW
  · rcases hbW with h1 | h0
    · obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hbU W₁ hW₁o h1
      exact disjoint_left.1 hdisj hyW (hU0 hyU)
    · obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hbV W₀ hW₀o h0
      exact disjoint_left.1 hdisj (hV1 hyV) hyW
  · exact hfill hW₁o hW₁Γ hdisj hU0 hV0 ⟨x₁, mem_connectedComponentIn hx₁⟩

/-- A preconnected set off a Jordan curve cannot meet the closures of both sides. -/
theorem joined_meets {K Γ U V C : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ)
    (hK : interior K = ∅) (hcover : Kᶜ ⊆ U ∪ V ∪ Γ) (hU : IsPreconnected U)
    (hV : IsPreconnected V) (hUΓ : Disjoint U Γ) (hVΓ : Disjoint V Γ) (hC : IsPreconnected C)
    {b b' : ℂ} (hb : b ∈ C) (hb' : b' ∈ C) (hbU : b ∈ closure U) (hbV : b' ∈ closure V) :
    ¬ Disjoint C Γ := by
  intro hCΓ
  obtain ⟨x₁, hx₁, x₀, hx₀, -, -, hdisj, hcov, -, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hΓ
  set W₁ := connectedComponentIn Γᶜ x₁
  set W₀ := connectedComponentIn Γᶜ x₀
  have hΓc : IsClosed Γ := by
    obtain ⟨γ, hγc, -, rfl⟩ := hΓ
    exact ((isCompact_sphere 0 1).image_of_continuousOn hγc).isClosed
  have hW₁o : IsOpen W₁ := hΓc.isOpen_compl.connectedComponentIn
  have hW₀o : IsOpen W₀ := hΓc.isOpen_compl.connectedComponentIn
  have hsplit : ∀ S : Set ℂ, IsPreconnected S → Disjoint S Γ → S ⊆ W₁ ∨ S ⊆ W₀ :=
    fun S hS hSΓ => hS.subset_or_subset hW₁o hW₀o hdisj
      (fun y hy => by
        have : y ∈ Γᶜ := fun h => disjoint_left.1 hSΓ hy h
        rw [hcov] at this
        exact this)
  have hfill : ∀ {W W' : Set ℂ}, IsOpen W → W ⊆ Γᶜ → Disjoint W W' → U ⊆ W' → V ⊆ W' →
      ¬ W.Nonempty := by
    intro W W' hWo hWΓ hWW' hUW hVW ⟨y₀, hy₀⟩
    have hWK : W ⊆ K := fun y hy => by
      by_contra hyK
      rcases hcover hyK with (hyU | hyV) | hyΓ
      · exact disjoint_left.1 hWW' hy (hUW hyU)
      · exact disjoint_left.1 hWW' hy (hVW hyV)
      · exact hWΓ hy hyΓ
    have : y₀ ∈ interior K := interior_mono hWK (by rw [hWo.interior_eq]; exact hy₀)
    rw [hK] at this
    exact this
  have hW₁Γ : W₁ ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hW₀Γ : W₀ ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hmeet : ∀ {W W' S : Set ℂ} {y : ℂ}, IsOpen W → y ∈ closure S → S ⊆ W' →
      Disjoint W W' → y ∉ W := fun {W W' S y} hWo hyS hSW hWW' hyW => by
    obtain ⟨z, hzW, hzS⟩ := mem_closure_iff.1 hyS W hWo hyW
    exact disjoint_left.1 hWW' hzW (hSW hzS)
  rcases hsplit U hU hUΓ with hU1 | hU0 <;> rcases hsplit V hV hVΓ with hV1 | hV0
  · exact hfill hW₀o hW₀Γ hdisj.symm hU1 hV1 ⟨x₀, mem_connectedComponentIn hx₀⟩
  · rcases hsplit C hC hCΓ with hC1 | hC0
    · exact hmeet hW₁o hbV hV0 hdisj (hC1 hb')
    · exact hmeet hW₀o hbU hU1 hdisj.symm (hC0 hb)
  · rcases hsplit C hC hCΓ with hC1 | hC0
    · exact hmeet hW₁o hbU hU0 hdisj (hC1 hb)
    · exact hmeet hW₀o hbV hV1 hdisj.symm (hC0 hb')
  · exact hfill hW₁o hW₁Γ hdisj hU0 hV0 ⟨x₁, mem_connectedComponentIn hx₁⟩

/-! ### Angles -/

theorem cis_add_int_mul (x : ℝ) (k : ℤ) : cis (x + k • (2 * π)) = cis x := by
  rw [cis, cis, zsmul_eq_mul]
  push_cast
  rw [add_mul, Complex.exp_add,
    show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every circle point other than `cis α` is `cis s` for one `s` in the next open turn. -/
theorem exists_cis_Ioo' (α : ℝ) {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ cis α) :
    ∃ s ∈ Ioo α (α + 2 * π), cis s = w := by
  set s := toIcoMod Real.two_pi_pos α (Complex.arg w)
  have hs := toIcoMod_mem_Ico Real.two_pi_pos α (Complex.arg w)
  have hsw : cis s = w := by
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos α (Complex.arg w)
    rw [← cis_add_int_mul s (toIcoDiv Real.two_pi_pos α (Complex.arg w)), h, cis_arg hw]
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hne ?_, hs.2⟩, hsw⟩
  rw [← hsw, h]

theorem cis_ne_of_mem {θ α : ℝ} (h1 : α - 2 * π < θ) (h2 : θ < α) : cis θ ≠ cis α := by
  have h := eq_of_cis_eq (s := θ) (θ := α - 2 * π) ⟨h1, by linarith⟩
  have h3 := cis_add_two_pi (α - 2 * π)
  rw [sub_add_cancel] at h3
  rwa [← h3] at h

/-! ### Accesses of distinct points do not interlace -/

section Interlace

variable {A : Curve} {f : SphereMap}

/-- **Non-joining.** Let `T` (with empty interior, through the pole) be the boundary of the disc
image. If `cis α₁, cis α₂` reach `p`, then the two open arcs between them cannot reach two points
`b, b'` of one preconnected part `C` of `T` avoiding `p` and the pole. -/
theorem not_joined {T : Set Sph} (hTint : interior T = ∅) (hpole : pole ∈ T)
    (hbij' : BijOn f disc Tᶜ) (hfc : ContinuousOn f (closure disc)) {p : Sph} (hpT : p ∈ T) (hp0 : p ≠ pole) {C : Set Sph}
    (hC : IsPreconnected C) (hCT : C ⊆ T) (hCp : p ∉ C) (hC0 : pole ∉ C) {b b' : Sph}
    (hb : b ∈ C) (hb' : b' ∈ C) {α₁ α₂ β₁ β₂ : ℝ} (h12 : α₁ < α₂) (h21 : α₂ < α₁ + 2 * π)
    (hfp₁ : f (pt (cis α₁)) = p) (hfp₂ : f (pt (cis α₂)) = p)
    (hfb₁ : f (pt (cis β₁)) = b) (hfb₂ : f (pt (cis β₂)) = b') :
    ¬ (β₁ ∈ Ioo α₁ α₂ ∧ β₂ ∈ Ioo α₂ (α₁ + 2 * π)) := by
  rintro ⟨hβ₁, hβ₂⟩
  have hbij := hbij'
  set Φ : ℂ → ℂ := fun w => value (f (pt w)) with hΦ
  have hD : ∀ {w : ℂ}, w ∈ D ↔ ‖w‖ < 1 := fun {w} => mem_ball_zero_iff
  have hin : ∀ {w : ℂ}, w ∈ D → f (pt w) ∉ T := fun hw => hbij.mapsTo (mem_disc hw)
  have hnp : ∀ {w : ℂ}, w ∈ D → f (pt w) ≠ pole := fun hw h => hin hw (h ▸ hpole)
  have hΦpt : ∀ {w : ℂ}, f (pt w) ≠ pole → pt (Φ w) = f (pt w) := fun h => pt_value h
  have hcl : ∀ {w : ℂ}, ‖w‖ ≤ 1 → pt w ∈ closure disc := fun {w} hw =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨w, by rw [closure_D]; exact mem_closedBall_zero_iff.2 hw, rfl⟩
  have hcont : ∀ {w : ℂ}, ‖w‖ ≤ 1 → f (pt w) ≠ pole →
      ContinuousWithinAt Φ (closedBall 0 1) w := by
    intro w hw hne
    have h1 : ContinuousWithinAt (fun w => f (pt w)) (closedBall 0 1) w :=
      (hfc (pt w) (hcl hw)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun w' hw' => hcl (mem_closedBall_zero_iff.1 hw'))
    have h0 : ContinuousAt value (f (pt w)) := by
      rw [← pt_value hne]; exact continuousAt_value' _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => f (pt w)) h0 h1
  have hcontD : ContinuousOn Φ D := fun w hw =>
    (hcont (hD.1 hw).le (hnp hw)).mono ball_subset_closedBall
  have hΦinj : ∀ {w w' : ℂ}, w ∈ D → w' ∈ D → Φ w = Φ w' → w = w' := by
    intro w w' hw hw' h
    have h1 : f (pt w) = f (pt w') := by rw [← hΦpt (hnp hw), ← hΦpt (hnp hw'), h]
    exact OnePoint.coe_injective (hbij.injOn (mem_disc hw) (mem_disc hw') h1)
  have hΦp : ∀ {w : ℂ}, f (pt w) = p → Φ w = value p := fun h => by simp only [Φ, h]
  have hΦne : ∀ {w : ℂ} {x : Sph}, w ∈ D → x ∈ T → x ≠ pole → Φ w ≠ value x := by
    intro w x hw hx hx0 h
    apply hin hw
    rw [← hΦpt (hnp hw), h, pt_value hx0]
    exact hx
  -- the loop through the two radii
  set ζ₁ := cis α₁ with hζ₁d
  set ζ₂ := cis α₂ with hζ₂d
  have hζ : ζ₁ ≠ ζ₂ := fun h => eq_of_cis_eq (s := α₂) (θ := α₁) ⟨h12, h21⟩ h.symm
  set γ : ℝ → ℂ := fun u =>
    if u ≤ 1 / 2 then ((1 - 2 * u : ℝ) : ℂ) * ζ₁ else ((2 * u - 1 : ℝ) : ℂ) * ζ₂ with hγ
  have hγc : Continuous γ := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact (Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_const.mul continuous_id))).mul continuous_const
    · exact (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).mul continuous_const
    · intro u hu
      have hu' : u = 1 / 2 := hu
      subst hu'
      norm_num
  have hγ1 : ∀ {u : ℝ}, u ≤ 1 / 2 → γ u = ((1 - 2 * u : ℝ) : ℂ) * ζ₁ := fun h => by
    simp only [γ, h, ite_true]
  have hγ2 : ∀ {u : ℝ}, 1 / 2 < u → γ u = ((2 * u - 1 : ℝ) : ℂ) * ζ₂ := fun h => by
    simp only [γ, not_le.2 h, ite_false]
  have hγn : ∀ u, ‖γ u‖ = |1 - 2 * u| := by
    intro u
    rcases le_or_gt u (1 / 2) with h | h
    · rw [hγ1 h, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cis', mul_one]
    · rw [hγ2 h, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cis', mul_one,
        abs_sub_comm]
  have hγD : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ D := by
    intro u hu
    rw [hD, hγn, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hγcl : ∀ u ∈ Icc (0 : ℝ) 1, ‖γ u‖ ≤ 1 := by
    intro u hu
    rw [hγn, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have hγ0 : γ 0 = ζ₁ := by rw [hγ1 (by norm_num)]; norm_num
  have hγ1' : γ 1 = ζ₂ := by rw [hγ2 (by norm_num)]; norm_num
  have hγnp : ∀ u ∈ Icc (0 : ℝ) 1, f (pt (γ u)) ≠ pole := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0, hγ0, hfp₁]; exact hp0
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · rw [h1, hγ1', hfp₂]; exact hp0
    · exact hnp (hγD u ⟨h0, h1⟩)
  set L : ℝ → ℂ := fun u => Φ (γ u) with hL
  have hLc : ContinuousOn L (Icc 0 1) := fun u hu =>
    (hcont (hγcl u hu) (hγnp u hu)).comp hγc.continuousWithinAt
      (fun v hv => mem_closedBall_zero_iff.2 (hγcl v hv))
  have hL0 : L 0 = value p := by simp only [L, hγ0]; exact hΦp hfp₁
  have hL1 : L 1 = value p := by simp only [L, hγ1']; exact hΦp hfp₂
  have hγinj : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, γ u = γ v → u = v := by
    have mixed : ∀ u v : ℝ, u ≤ 1 / 2 → 1 / 2 < v → γ u ≠ γ v := by
      intro u v hu hv h
      have hn := congrArg norm h
      rw [hγn, hγn, abs_of_nonneg (by linarith), abs_of_neg (by linarith)] at hn
      rw [hγ1 hu, hγ2 hv, show (2 * v - 1 : ℝ) = 1 - 2 * u by linarith] at h
      have hne : ((1 - 2 * u : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (1 - 2 * u : ℝ) ≠ 0 by linarith)
      exact hζ (mul_left_cancel₀ hne h)
    intro u hu v hv h
    have hn := congrArg norm h
    rw [hγn, hγn] at hn
    rcases le_or_gt u (1 / 2) with hu2 | hu2 <;> rcases le_or_gt v (1 / 2) with hv2 | hv2
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hn; linarith
    · exact (mixed u v hu2 hv2 h).elim
    · exact (mixed v u hv2 hu2 h.symm).elim
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hn; linarith
  have hLinj : InjOn L (Ico 0 1) := by
    intro u hu v hv h
    rcases eq_or_lt_of_le hu.1 with hu0 | hu0 <;> rcases eq_or_lt_of_le hv.1 with hv0 | hv0
    · rw [← hu0, ← hv0]
    · exfalso
      rw [← hu0] at h
      exact hΦne (hγD v ⟨hv0, hv.2⟩) hpT hp0 (h.symm.trans hL0)
    · exfalso
      rw [← hv0] at h
      exact hΦne (hγD u ⟨hu0, hu.2⟩) hpT hp0 (h.trans hL0)
    · exact hγinj u ⟨hu0, hu.2⟩ v ⟨hv0, hv.2⟩
        (hΦinj (hγD u ⟨hu0, hu.2⟩) (hγD v ⟨hv0, hv.2⟩) h)
  have hJ := N74_1Jordan.jordan_of_loop hLc hLinj (hL0.trans hL1.symm)
  set Γ := L '' Icc 0 1 with hΓd
  have hΓ : ∀ q ∈ Γ, q = value p ∨ ∃ u ∈ Ioo (0 : ℝ) 1, q = Φ (γ u) := by
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · left; rw [← h0]; exact hL0
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · left; rw [h1]; exact hL1
    · exact Or.inr ⟨u, ⟨h0, h1⟩, rfl⟩
  -- the two sectors
  set P : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * cis q.2 with hP
  have hPc : Continuous P :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hPn : ∀ {ρ θ : ℝ}, 0 < ρ → ‖(ρ : ℂ) * cis θ‖ = ρ := fun {ρ θ} hρ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_cis', mul_one]
  have hPD : ∀ {ρ θ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 → (ρ : ℂ) * cis θ ∈ D := fun {ρ θ} hρ => by
    rw [hD, hPn hρ.1]; exact hρ.2
  set S₁ := P '' (Ioo 0 1 ×ˢ Ioo α₁ α₂) with hS₁
  set S₂ := P '' (Ioo 0 1 ×ˢ Ioo α₂ (α₁ + 2 * π)) with hS₂
  have hS₁D : S₁ ⊆ D := by rintro _ ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩; exact hPD hρ
  have hS₂D : S₂ ⊆ D := by rintro _ ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩; exact hPD hρ
  have hU : IsPreconnected (Φ '' S₁) :=
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hPc.continuousOn).image _
      (hcontD.mono hS₁D)
  have hV : IsPreconnected (Φ '' S₂) :=
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hPc.continuousOn).image _
      (hcontD.mono hS₂D)
  have hoff : ∀ {ρ θ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 → cis θ ≠ ζ₁ → cis θ ≠ ζ₂ →
      Φ ((ρ : ℂ) * cis θ) ∉ Γ := by
    intro ρ θ hρ h1 h2 hq
    rcases hΓ _ hq with h | ⟨u, hu, h⟩
    · exact hΦne (hPD hρ) hpT hp0 h
    · have heq := hΦinj (hPD hρ) (hγD u hu) h
      have hn := congrArg norm heq
      rw [hγn, hPn hρ.1] at hn
      have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · rw [abs_of_nonneg (by linarith)] at hn
        rw [hγ1 hu2, ← hn] at heq
        exact h1 (mul_left_cancel₀ hρ0 heq)
      · rw [abs_of_neg (by linarith), neg_sub] at hn
        rw [hγ2 hu2, ← hn] at heq
        exact h2 (mul_left_cancel₀ hρ0 heq)
  have hUΓ : Disjoint (Φ '' S₁) Γ := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩, rfl⟩
    exact hoff hρ (eq_of_cis_eq ⟨hθ.1, by linarith [hθ.2]⟩) (cis_ne_of_mem (by linarith [hθ.1]) hθ.2)
  have hVΓ : Disjoint (Φ '' S₂) Γ := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩, rfl⟩
    exact hoff hρ (eq_of_cis_eq ⟨by linarith [hθ.1], hθ.2⟩)
      (eq_of_cis_eq ⟨hθ.1, by linarith [hθ.2]⟩)
  -- the set with empty interior
  have hK : interior (pt ⁻¹' T) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    have hO : IsOpen (pt '' interior (pt ⁻¹' T)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
    have hsub : pt '' interior (pt ⁻¹' T) ⊆ T := by
      rintro _ ⟨y, hy, rfl⟩
      exact interior_subset (s := pt ⁻¹' T) hy
    have : pt z ∈ interior T := interior_maximal hsub hO ⟨z, hz, rfl⟩
    rw [hTint] at this
    exact this
  have hcover : (pt ⁻¹' T)ᶜ ⊆ Φ '' S₁ ∪ Φ '' S₂ ∪ Γ := by
    intro q hq
    obtain ⟨_, ⟨w, hw, rfl⟩, hwq⟩ := hbij.surjOn (show pt q ∈ Tᶜ from hq)
    have hΦw : Φ w = q := by simp only [Φ]; rw [hwq]; rfl
    by_cases hw0 : w = 0
    · right
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      show Φ (γ (1 / 2)) = q
      rw [hγ1 le_rfl, show (1 - 2 * (1 / 2) : ℝ) = 0 by norm_num, Complex.ofReal_zero, zero_mul,
        ← hw0, hΦw]
    set ρ := ‖w‖ with hρd
    have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, hD.1 hw⟩
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    set v := w / (ρ : ℂ) with hvd
    have hv : ‖v‖ = 1 := by
      rw [hvd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1, hρd,
        div_self (norm_ne_zero_iff.2 hw0)]
    have hwv : w = (ρ : ℂ) * v := by rw [hvd]; field_simp
    by_cases hv1 : v = ζ₁
    · right
      refine ⟨(1 - ρ) / 2, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, ?_⟩
      show Φ (γ ((1 - ρ) / 2)) = q
      rw [hγ1 (by linarith [hρ.1]), show (1 - 2 * ((1 - ρ) / 2) : ℝ) = ρ by ring, ← hv1, ← hwv,
        hΦw]
    obtain ⟨s, hs, hsv⟩ := exists_cis_Ioo' α₁ hv hv1
    rcases lt_trichotomy s α₂ with h | h | h
    · exact Or.inl (Or.inl ⟨w, ⟨(ρ, s), ⟨hρ, ⟨hs.1, h⟩⟩, by simp only [P, hsv, ← hwv]⟩, hΦw⟩)
    · right
      refine ⟨(1 + ρ) / 2, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, ?_⟩
      show Φ (γ ((1 + ρ) / 2)) = q
      rw [hγ2 (by linarith [hρ.1]), show (2 * ((1 + ρ) / 2) - 1 : ℝ) = ρ by ring, hζ₂d, ← h, hsv,
        ← hwv, hΦw]
    · exact Or.inl (Or.inr ⟨w, ⟨(ρ, s), ⟨hρ, ⟨h, hs.2⟩⟩, by simp only [P, hsv, ← hwv]⟩, hΦw⟩)
  -- the two points are adherent to the two sides, joined off the loop
  have hb0 : b ≠ pole := fun h => hC0 (h ▸ hb)
  have hb'0 : b' ≠ pole := fun h => hC0 (h ▸ hb')
  have hclos : ∀ {β : ℝ} {S : Set ℂ} {x : Sph}, x ≠ pole →
      (∀ ρ ∈ Ioo (0 : ℝ) 1, (ρ : ℂ) * cis β ∈ S) → S ⊆ D →
      f (pt (cis β)) = x → value x ∈ closure (Φ '' S) := by
    intro β S x hx0 hS hSD hfb
    have hmem : cis β ∈ closure S := by
      have ht : Tendsto (fun ρ : ℝ => (ρ : ℂ) * cis β) (𝓝[<] 1) (𝓝 (cis β)) := by
        have : Tendsto (fun ρ : ℝ => (ρ : ℂ) * cis β) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * cis β)) :=
          ((Complex.continuous_ofReal.mul continuous_const).tendsto 1)
        rw [Complex.ofReal_one, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto ht
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) fun ρ hρ => hS ρ hρ)
    have hc := (hcont (le_of_eq (norm_cis' β)) (by rw [hfb]; exact hx0)).mono
      (hSD.trans ball_subset_closedBall)
    have := hc.mem_closure_image hmem
    rwa [show Φ (cis β) = value x by simp only [Φ, hfb]] at this
  have hbU := hclos (S := S₁) hb0 (fun ρ hρ => ⟨(ρ, β₁), ⟨hρ, hβ₁⟩, rfl⟩) hS₁D hfb₁
  have hbV := hclos (S := S₂) hb'0 (fun ρ hρ => ⟨(ρ, β₂), ⟨hρ, hβ₂⟩, rfl⟩) hS₂D hfb₂
  have hC' : IsPreconnected (value '' C) :=
    hC.image _ fun x hx => by
      have h := continuousAt_value' (value x)
      rw [pt_value (fun h => hC0 (h ▸ hx))] at h
      exact h.continuousWithinAt
  refine joined_meets hJ hK hcover hU hV hUΓ hVΓ hC' (mem_image_of_mem _ hb)
    (mem_image_of_mem _ hb') hbU hbV ?_
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hxΓ
  have hx0 : x ≠ pole := fun h => hC0 (h ▸ hx)
  rcases hΓ _ hxΓ with h | ⟨u, hu, h⟩
  · exact hCp (by rw [← pt_value hp0, ← h, pt_value hx0]; exact hx)
  · exact hΦne (hγD u hu) (hCT hx) hx0 h.symm

/-- **Non-interlacing.** If `cis α₁, cis α₂` reach `p` and `cis β₁, cis β₂` reach `b ≠ p`, the
angles `β₁, β₂` are not separated by `α₁, α₂`. -/
theorem not_interlaced (hs : A.Simple) (hpole : pole ∈ A.trace) (hf : Extended f disc A.traceᶜ)
    {p b : Sph} (hpb : p ≠ b) (hpT : p ∈ A.trace) (hbT : b ∈ A.trace) (hp0 : p ≠ pole)
    (hb0 : b ≠ pole) {α₁ α₂ β₁ β₂ : ℝ} (h12 : α₁ < α₂) (h21 : α₂ < α₁ + 2 * π)
    (hfp₁ : f (pt (cis α₁)) = p) (hfp₂ : f (pt (cis α₂)) = p)
    (hfb₁ : f (pt (cis β₁)) = b) (hfb₂ : f (pt (cis β₂)) = b) :
    ¬ (β₁ ∈ Ioo α₁ α₂ ∧ β₂ ∈ Ioo α₂ (α₁ + 2 * π)) :=
  not_joined (interior_trace hs) hpole hf.1.2.2.1 hf.2 hpT hp0 isPreconnected_singleton
    (singleton_subset_iff.2 hbT) (fun h => hpb (mem_singleton_iff.1 h)) (fun h => hb0
    (mem_singleton_iff.1 h).symm) (mem_singleton b) (mem_singleton b) h12 h21 hfp₁ hfp₂ hfb₁ hfb₂

end Interlace

/-! ### The four accesses in cyclic order -/

section Four

variable {A : Curve} {f : SphereMap}

/-- **Four accesses in cyclic order** for two distinct interior points of a proper simple arc. -/
theorem exists_four (hs : A.Simple) (hA : A ∈ properCurves) (hf : Extended f disc A.traceᶜ)
    {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hne : A.run τ ≠ A.run σ) :
    ∃ p₁ p₂ b₁ b₂ : ℂ, (‖p₁‖ = 1 ∧ ‖p₂‖ = 1 ∧ ‖b₁‖ = 1 ∧ ‖b₂‖ = 1) ∧
      (∃ θ₁ θ₂ θ₃ θ₄ : ℝ, p₁ = cis θ₁ ∧ p₂ = cis θ₂ ∧ b₁ = cis θ₃ ∧ b₂ = cis θ₄ ∧
        θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π) ∧
      f (pt p₁) = A.run τ ∧ f (pt p₂) = A.run τ ∧ p₁ ≠ p₂ ∧
      f (pt b₁) = A.run σ ∧ f (pt b₂) = A.run σ ∧ b₁ ≠ b₂ := by
  have hpole := pole_mem_trace hA
  set p := A.run τ
  set b := A.run σ
  have hpT : p ∈ A.trace := run_mem_trace (Ioo_subset_Icc_self hτ)
  have hbT : b ∈ A.trace := run_mem_trace (Ioo_subset_Icc_self hσ)
  have hp0 : p ≠ pole := run_ne_pole hA ⟨hτ.1.le, hτ.2⟩
  have hb0 : b ≠ pole := run_ne_pole hA ⟨hσ.1.le, hσ.2⟩
  obtain ⟨ζ₁, ζ₂, hζ₁, hζ₂, hζne, hfζ₁, hfζ₂⟩ := two_accesses hs hpole hf hτ
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hξne, hfξ₁, hfξ₂⟩ := two_accesses hs hpole hf hσ
  set α₁ := Complex.arg ζ₁
  have hcα₁ : cis α₁ = ζ₁ := cis_arg hζ₁
  obtain ⟨α₂, hα₂, hcα₂⟩ := exists_cis_Ioo hζ₁ hζ₂ hζne.symm
  have hξζ : ∀ {ξ : ℂ}, f (pt ξ) = b → ∀ {ζ : ℂ}, f (pt ζ) = p → ξ ≠ ζ := fun hξ ζ hζ h =>
    hne (by rw [← hζ, ← hξ, h])
  have key : ∀ (x₁ x₂ : ℂ) (β₁ β₂ : ℝ), f (pt x₁) = b → f (pt x₂) = b → x₁ ≠ x₂ →
      β₁ ∈ Ioo α₁ (α₁ + 2 * π) → β₂ ∈ Ioo α₁ (α₁ + 2 * π) → cis β₁ = x₁ → cis β₂ = x₂ →
      β₁ < β₂ →
      ∃ p₁ p₂ b₁ b₂ : ℂ, (‖p₁‖ = 1 ∧ ‖p₂‖ = 1 ∧ ‖b₁‖ = 1 ∧ ‖b₂‖ = 1) ∧
        (∃ θ₁ θ₂ θ₃ θ₄ : ℝ, p₁ = cis θ₁ ∧ p₂ = cis θ₂ ∧ b₁ = cis θ₃ ∧ b₂ = cis θ₄ ∧
          θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π) ∧
        f (pt p₁) = p ∧ f (pt p₂) = p ∧ p₁ ≠ p₂ ∧
        f (pt b₁) = b ∧ f (pt b₂) = b ∧ b₁ ≠ b₂ := by
    intro x₁ x₂ β₁ β₂ hfx₁ hfx₂ hx β₁m β₂m hc₁ hc₂ hlt
    have hβα : ∀ {β : ℝ} {x : ℂ}, cis β = x → f (pt x) = b → β ≠ α₂ := fun hc hfx h =>
      hξζ hfx hfζ₂ (by rw [← hc, h, hcα₂])
    rcases lt_or_gt_of_ne (hβα hc₁ hfx₁) with h1 | h1
    · rcases lt_or_gt_of_ne (hβα hc₂ hfx₂) with h2 | h2
      · -- both before `α₂`
        refine ⟨ζ₂, ζ₁, x₁, x₂, ⟨hζ₂, hζ₁, ?_, ?_⟩,
          ⟨α₂, α₁ + 2 * π, β₁ + 2 * π, β₂ + 2 * π, hcα₂.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          hfζ₂, hfζ₁, hζne.symm, hfx₁, hfx₂, hx⟩
        · rw [← hc₁]; exact norm_cis' _
        · rw [← hc₂]; exact norm_cis' _
        · rw [cis_add_two_pi, hcα₁]
        · rw [cis_add_two_pi, hc₁]
        · rw [cis_add_two_pi, hc₂]
        · linarith [hα₂.2]
        · linarith [β₁m.1]
        · linarith
        · linarith
      · -- interlaced: impossible
        exact absurd ⟨⟨β₁m.1, h1⟩, ⟨h2, β₂m.2⟩⟩ (not_interlaced hs hpole hf hne hpT hbT hp0 hb0
          hα₂.1 hα₂.2 (by rw [hcα₁]; exact hfζ₁) (by rw [hcα₂]; exact hfζ₂)
          (by rw [hc₁]; exact hfx₁) (by rw [hc₂]; exact hfx₂))
    · -- both after `α₂`
      refine ⟨ζ₁, ζ₂, x₁, x₂, ⟨hζ₁, hζ₂, ?_, ?_⟩,
        ⟨α₁, α₂, β₁, β₂, hcα₁.symm, hcα₂.symm, hc₁.symm, hc₂.symm, hα₂.1, h1, hlt, β₂m.2⟩,
        hfζ₁, hfζ₂, hζne, hfx₁, hfx₂, hx⟩
      · rw [← hc₁]; exact norm_cis' _
      · rw [← hc₂]; exact norm_cis' _
  obtain ⟨β₁, β₁m, hc₁⟩ := exists_cis_Ioo hζ₁ hξ₁ (hξζ hfξ₁ hfζ₁)
  obtain ⟨β₂, β₂m, hc₂⟩ := exists_cis_Ioo hζ₁ hξ₂ (hξζ hfξ₂ hfζ₁)
  have hβne : β₁ ≠ β₂ := fun h => hξne (by rw [← hc₁, ← hc₂, h])
  rcases lt_or_gt_of_ne hβne with h | h
  · exact key ξ₁ ξ₂ β₁ β₂ hfξ₁ hfξ₂ hξne β₁m β₂m hc₁ hc₂ h
  · exact key ξ₂ ξ₁ β₂ β₁ hfξ₂ hfξ₁ hξne.symm β₂m β₁m hc₂ hc₁ h

end Four

/-! ### The cross ratio is defined -/

/-- **`slitCrossRatio` holds for some `R`** for a proper simple path. -/
theorem exists_slitCrossRatio (e : PlaneRay) (n : ℕ) (hA : e.path ∈ properCurves)
    (hs : e.path.Simple) : ∃ R, N74_1.slitCrossRatio e n R := by
  obtain ⟨f, hf⟩ := exists_chart hs
  have hr1 : 0 < Real.exp (-(n : ℝ)) / 8 := by positivity
  have hr2 : 0 < 8 * Real.exp n := by positivity
  obtain ⟨hτ, hτr⟩ := firstRadius_mem hA hr1
  obtain ⟨hσ, hσr⟩ := lastRadius_mem hA hr2
  have hne : e.path.run (e.path.firstRadius (Real.exp (-(n : ℝ)) / 8)) ≠
      e.path.run (e.path.lastRadius (8 * Real.exp n)) := by
    intro h
    have h1 := norm_of_mem_radiusSet hτr
    rw [h, norm_of_mem_radiusSet hσr] at h1
    have h2 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h3 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (by positivity)
    linarith
  obtain ⟨p₁, p₂, b₁, b₂, ⟨hn₁, hn₂, hn₃, hn₄⟩, hθ, hf₁, hf₂, hp, hf₃, hf₄, hb⟩ :=
    exists_four hs hA hf hτ hσ hne
  refine ⟨‖p₁ - p₂‖ * ‖b₁ - b₂‖ / (‖p₁ - b₁‖ * ‖p₂ - b₂‖), ?_⟩
  simp only [N74_1.slitCrossRatio]
  refine ⟨f, p₁, p₂, b₁, b₂, hf, ?_, hθ, hf₁, hf₂, hp, hf₃, hf₄, hb, rfl⟩
  intro z hz
  rcases hz with h | h | h | h
  · rw [h]; exact N74_1.mem_frontier_D hn₁
  · rw [h]; exact N74_1.mem_frontier_D hn₂
  · rw [h]; exact N74_1.mem_frontier_D hn₃
  · rw [mem_singleton_iff.1 h]; exact N74_1.mem_frontier_D hn₄

end IGBlueprint.Lib.N74_1Access
