import IGBlueprint.Lib.N72_8FinTteStr
import IGBlueprint.Lib.N72_8FinTteDom

/-!
# Node 72.8, `TubeExists`: the arcs, the size, and the path

`exists_int`: finitely many intervals. `near_b`, `exists_eps`: the starlike domain has all points of a compact set inside the disc. `exists_path`: from one boundary point `w` of the
starlike domain inside the disc a path goes to infinity in the half-plane, off the image of the starlike domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint

/-- **Finitely many intervals.** -/
theorem exists_int {T W : Set ℝ} (hT : IsCompact T) (hW : IsOpen W) (h : T ⊆ W) : ∃ I : Set ℝ, IsCompact I ∧ T ⊆ interior I ∧ I ⊆ W ∧ (I \ interior I).Finite := by
  have h1 : ∀ x ∈ T, ∃ r > 0, closedBall x r ⊆ W := fun x hx => Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (h hx))
  choose! r hr h2 using h1
  obtain ⟨t, ht, hc⟩ := hT.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  have hin : ∀ x ∈ t, ball x (r x) ⊆ interior (⋃ x ∈ t, closedBall x (r x)) := fun x hx =>
    interior_maximal (ball_subset_closedBall.trans (subset_biUnion_of_mem (u := fun x => closedBall x (r x)) hx)) isOpen_ball
  refine ⟨⋃ x ∈ t, closedBall x (r x), t.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall _ _, fun y hy => ?_, iUnion₂_subset fun x hx => h2 x (ht x hx), ?_⟩
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hc hy)
    exact hin x hx hxy
  · refine (t.finite_toSet.biUnion fun x _ => Set.toFinite {x - r x, x + r x}).subset ?_
    rintro y ⟨hy, hn⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
    have h3 : dist y x = r x := le_antisymm hxy (not_lt.1 fun h => hn (hin x hx h))
    refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
    rw [Real.dist_eq] at h3
    rcases abs_cases (y - x) with h4 | h4
    · right; show y = x + r x; linarith [h4.1]
    · left; show y = x - r x; linarith [h4.1]

namespace Rmp
variable {U : Set ℂ} {K G : ℂ → ℂ} {b : ℝ → ℂ} (R : Rmp U K G b)
include R

theorem img : K '' Clo U = ball 0 1 ∪ b '' Flt U := by
  rw [Clo, image_union, R.bij.image_eq, image_image]
  congr 1
  exact image_congr R.real

theorem injG : InjOn G (K '' Clo U) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  rw [R.left z hz, R.left w hw] at e; rw [e]

theorem G_mem {v : ℂ} (hv : v ∈ K '' Clo U) : G v ∈ Clo U ∧ K (G v) = v := by
  obtain ⟨z, hz, rfl⟩ := hv
  rw [R.left z hz]; exact ⟨hz, rfl⟩

theorem G_ball {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) : G v ∈ U := by
  obtain ⟨z, hz, rfl⟩ := R.bij.surjOn hv
  rw [R.left z (Or.inl hz)]; exact hz

theorem flt_clo {x : ℝ} (hx : x ∈ Flt U) : (x : ℂ) ∈ Clo U := Or.inr ⟨x, hx, rfl⟩

theorem G_b {x : ℝ} (hx : x ∈ Flt U) : G (b x) = x := by rw [← R.real x hx]; exact R.left _ (R.flt_clo hx)

theorem contb : ContinuousOn b (Flt U) := by
  refine (R.contK.comp Complex.continuous_ofReal.continuousOn fun x hx => R.flt_clo hx).congr fun x hx => (R.real x hx).symm

variable {I : Set ℝ} {ε : ℝ} (hI : IsCompact I) (hIF : I ⊆ Flt U)
include hI hIF

theorem arc_compact : IsCompact (b '' I) := hI.image_of_continuousOn (R.contb.mono hIF)

omit hI in
theorem arc_sphere : b '' I ⊆ sphere 0 1 := by rintro _ ⟨x, hx, rfl⟩; exact mem_sphere_zero_iff_norm.2 (R.norm x (hIF hx))

/-- The closed starlike domain is in the disc with the arcs. -/
theorem sg_mem (hne : I.Nonempty) (hε : 0 < ε) {v : ℂ} (hv : sg (b '' I) ε v ≤ 1) : v ∈ ball (0 : ℂ) 1 ∨ v ∈ b '' I := by
  have h1 := (norm_le_sg (A := b '' I) hε v).trans hv
  rcases eq_or_lt_of_le h1 with h | h
  · right
    have h2 : infDist v (b '' I) = 0 := by
      refine le_antisymm ?_ infDist_nonneg
      have : ε * infDist v (b '' I) ≤ 0 := by unfold sg at hv; linarith
      by_contra hcon
      exact absurd this (not_le.2 (mul_pos hε (not_le.1 hcon)))
    exact ((R.arc_compact hI hIF).isClosed.mem_iff_infDist_zero (hne.image b)).2 h2
  · exact Or.inl (mem_ball_zero_iff.2 h)

theorem sg_clo (hne : I.Nonempty) (hε : 0 < ε) {v : ℂ} (hv : sg (b '' I) ε v ≤ 1) : v ∈ K '' Clo U := by
  rw [R.img]
  rcases R.sg_mem hI hIF hne hε hv with h | h
  · exact Or.inl h
  · exact Or.inr (image_mono hIF h)

omit hI in
/-- **Near an inner point of an arc** the starlike domain is the disc. -/
theorem near_b {x : ℝ} (hx : x ∈ interior I) : ∀ᶠ v in 𝓝 (b x), ∀ ε : ℝ, 0 < ε → ε < 1 →
    (‖v‖ < 1 → sg (b '' I) ε v < 1) ∧ (sg (b '' I) ε v = 1 → v ∈ b '' interior I) := by
  have hxF := hIF (interior_subset hx)
  have hn := R.norm x hxF
  have hb0 : b x ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have h1 : Tendsto (fun v : ℂ => ((‖v‖⁻¹ : ℝ) : ℂ) * v) (𝓝 (b x)) (𝓝[sphere 0 1] (b x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun v : ℂ => ((‖v‖⁻¹ : ℝ) : ℂ) * v) (b x) :=
        (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hb0))).mul continuousAt_id
      have h2 := this.tendsto
      rwa [hn, inv_one, Complex.ofReal_one, one_mul] at h2
    · filter_upwards [isOpen_ne.mem_nhds hb0] with v hv
      have hv : v ≠ 0 := hv
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  filter_upwards [h1 (R.opn x hxF _ (isOpen_interior.mem_nhds hx)), isOpen_ne.mem_nhds hb0] with v hv hv0 ε hε hε1
  have hv0 : v ≠ 0 := hv0
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hv : ((‖v‖⁻¹ : ℝ) : ℂ) * v ∈ b '' interior I := hv
  have key : ‖v‖ < 1 → sg (b '' I) ε v < 1 := fun hlt => by
    have h3 := infDist_le_dist_of_mem (x := v) (image_mono interior_subset hv : _ ∈ b '' I)
    have h4 : dist v (((‖v‖⁻¹ : ℝ) : ℂ) * v) = 1 - ‖v‖ := by
      rw [dist_comm, dist_eq_norm]
      have h5 : ((‖v‖⁻¹ : ℝ) : ℂ) * v - v = ((‖v‖⁻¹ - 1 : ℝ) : ℂ) * v := by push_cast; ring
      have h6 : 0 ≤ ‖v‖⁻¹ - 1 := by linarith [(one_le_inv₀ hp).2 hlt.le]
      rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg h6, sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
    rw [h4] at h3
    unfold sg
    nlinarith
  refine ⟨key, fun h => ?_⟩
  have h7 : ‖v‖ = 1 := le_antisymm (h ▸ norm_le_sg hε v) (not_lt.1 fun h8 => (key h8).ne h)
  rw [h7, inv_one, Complex.ofReal_one, one_mul] at hv
  exact hv

omit hI in
/-- **The size of the starlike domain.** -/
theorem exists_eps {Z : Set ℂ} (hZ : IsCompact Z) (h : Z ⊆ ball 0 1 ∪ b '' interior I) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ v ∈ Z, ‖v‖ < 1 → sg (b '' I) ε v < 1 := by
  have key : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ ε, 0 < ε → ε ≤ e → ∀ v ∈ Z, ‖v‖ < 1 → sg (b '' I) ε v < 1 := by
    refine hZ.induction_on (p := fun T => ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ ε, 0 < ε → ε ≤ e → ∀ v ∈ T, ‖v‖ < 1 → sg (b '' I) ε v < 1) ?_ ?_ ?_ ?_
    · exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ v hv => absurd hv (notMem_empty v)⟩
    · rintro s t hst ⟨e, h1, h2, h3⟩
      exact ⟨e, h1, h2, fun ε h4 h5 v hv => h3 ε h4 h5 v (hst hv)⟩
    · rintro s t ⟨e, h1, h2, h3⟩ ⟨e', h1', h2', h3'⟩
      refine ⟨min e e', lt_min h1 h1', (min_le_left _ _).trans_lt h2, fun ε h4 h5 v hv => ?_⟩
      rcases hv with hv | hv
      · exact h3 ε h4 (h5.trans (min_le_left _ _)) v hv
      · exact h3' ε h4 (h5.trans (min_le_right _ _)) v hv
    · intro z hz
      rcases h hz with h1 | ⟨x, hx, rfl⟩
      · have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 h1
        refine ⟨{v | ‖v‖ < (1 + ‖z‖) / 2}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < (1 + ‖z‖) / 2 by linarith)),
          (1 - ‖z‖) / 5, by linarith, by linarith [norm_nonneg z], fun ε h4 h5 v hv hv1 => ?_⟩
        have hv : ‖v‖ < (1 + ‖z‖) / 2 := hv
        have h6 : infDist v (b '' I) ≤ 2 := by
          rcases (b '' I).eq_empty_or_nonempty with h7 | ⟨a, ha⟩
          · rw [h7, infDist_empty]; norm_num
          · refine (infDist_le_dist_of_mem ha).trans ?_
            have h8 := mem_sphere_zero_iff_norm.1 (R.arc_sphere hIF ha)
            rw [dist_eq_norm]
            linarith [norm_sub_le v a]
        have h7 := infDist_nonneg (x := v) (s := b '' I)
        unfold sg
        nlinarith
      · exact ⟨_, mem_nhdsWithin_of_mem_nhds (R.near_b hIF hx), 1 / 2, by norm_num, by norm_num, fun ε h4 h5 v hv => (hv ε h4 (by linarith)).1⟩
  obtain ⟨e, h1, h2, h3⟩ := key
  exact ⟨e, h1, h2, h3 e h1 le_rfl⟩

/-- **The path to infinity.** -/
theorem exists_path {S N : Set ℂ} {δ : ℝ} {s : ℂ} (D : Dm S N U δ s) (hs0 : 0 ≤ s.im) (hne : I.Nonempty) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (w : ℂ) (Γ : ℝ → ℂ), sg (b '' I) ε w = 1 ∧ ‖w‖ < 1 ∧ ContinuousOn Γ (Ici 0) ∧ Γ 0 = G w ∧ (∀ t, 0 ≤ t → Γ t ∈ H) ∧
      (∀ t, 0 ≤ t → ∀ v, sg (b '' I) ε v ≤ 1 → v ≠ w → G v ≠ Γ t) ∧ Tendsto (fun t => ‖Γ t‖) atTop atTop := by
  let σ : ℝ → ℂ := fun t => s + (t : ℂ) * Complex.I
  have hσ : Continuous σ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hσi : ∀ t, (σ t).im = s.im + t := fun t => by
    show (s + (t : ℂ) * Complex.I).im = _
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hσU : ∀ t ∈ Ioo 0 δ, σ t ∈ U := D.seg
  have hσC : ∀ t, δ ≤ t → σ t ∉ Clo U := fun t ht h => by
    rcases h with h | ⟨x, -, h⟩
    · exact D.out t ht h
    · have h1 := congrArg Complex.im h
      rw [hσi, Complex.ofReal_im] at h1
      linarith [D.pos]
  have hclo : ∀ v, sg (b '' I) ε v ≤ 1 → v ∈ K '' Clo U := fun v hv => R.sg_clo hI hIF hne hε hv
  -- the segment leaves the closed starlike domain
  have hev : ∀ᶠ t in 𝓝[<] δ, 1 < sg (b '' I) ε (K (σ t)) := by
    by_contra hcon
    have hfr : ∃ᶠ t in 𝓝[<] δ, K (σ t) ∈ {v | sg (b '' I) ε v ≤ 1} := (not_eventually.1 hcon).mono fun t ht => not_lt.1 ht
    have hZ : IsCompact {v | sg (b '' I) ε v ≤ 1} := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_le (sg_cont _ _) continuous_const)
      fun v hv => mem_closedBall_zero_iff.2 ((norm_le_sg hε v).trans hv)
    obtain ⟨v, hv, hcl⟩ := hZ.exists_mapClusterPt_of_frequently hfr
    have hin : ∀ᶠ t in 𝓝[<] δ, σ t ∈ U := by
      filter_upwards [Ioo_mem_nhdsLT D.pos] with t ht using hσU t ht
    have h1 : MapClusterPt (G v) (𝓝[<] δ) (G ∘ fun t => K (σ t)) := by
      refine hcl.tendsto_comp' ((R.contG v (hclo v hv)).tendsto.mono_left ?_)
      refine inf_le_inf_left _ (le_principal_iff.2 ?_)
      refine mem_map.2 ?_
      filter_upwards [hin] with t ht using ⟨σ t, Or.inl ht, rfl⟩
    have h2 : Tendsto (G ∘ fun t => K (σ t)) (𝓝[<] δ) (𝓝 (σ δ)) := by
      refine ((hσ.tendsto δ).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hin] with t ht using (R.left _ (Or.inl ht)).symm
    have h3 : G v = σ δ := by
      have : (𝓝 (G v) ⊓ 𝓝 (σ δ)).NeBot := NeBot.mono h1 (inf_le_inf_left _ h2)
      exact eq_of_nhds_neBot this
    exact hσC δ le_rfl (h3 ▸ (R.G_mem (hclo v hv)).1)
  obtain ⟨a, haδ, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  have haδ : a < δ := haδ
  obtain ⟨t₁, ht₁, ht₁δ⟩ := exists_between (max_lt haδ D.pos)
  have ht0 : 0 < t₁ := (le_max_right _ _).trans_lt ht₁
  have hbig : ∀ t, t₁ ≤ t → t < δ → 1 < sg (b '' I) ε (K (σ t)) := fun t h1 h2 => ha ⟨((le_max_left _ _).trans_lt ht₁).trans_le h1, h2⟩
  have hU1 := hσU t₁ ⟨ht0, ht₁δ⟩
  let w₁ := K (σ t₁)
  have hw1 : ‖w₁‖ < 1 := mem_ball_zero_iff.1 (R.bij.mapsTo hU1)
  have hw1s : 1 < sg (b '' I) ε w₁ := hbig t₁ le_rfl ht₁δ
  have hGw : G w₁ = σ t₁ := R.left _ (Or.inl hU1)
  have hAs := R.arc_sphere hIF
  obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := exists_ray (hne.image b) hAs hε1 hw1s.le
  have hc1 : c < 1 := lt_of_le_of_ne hc1 fun h => by rw [h, Complex.ofReal_one, one_mul] at hc; exact hw1s.ne' hc
  have hw10 : w₁ ≠ 0 := fun h => by rw [h, sg_zero (hne.image b) hAs] at hw1s; linarith
  let θ : ℝ → ℝ := fun t => c + min t 1 * (1 - c)
  have hθ : ∀ t, 0 ≤ t → c ≤ θ t ∧ θ t ≤ 1 := fun t ht => by
    have h1 : 0 ≤ min t 1 := le_min ht zero_le_one
    have h2 : min t 1 ≤ 1 := min_le_right _ _
    constructor
    · show c ≤ c + min t 1 * (1 - c); nlinarith
    · show c + min t 1 * (1 - c) ≤ 1; nlinarith
  have hθb : ∀ t, 0 ≤ t → (θ t : ℂ) * w₁ ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0.le.trans (hθ t ht).1)]
    nlinarith [(hθ t ht).2, norm_nonneg w₁, (hθ t ht).1]
  let Γ : ℝ → ℂ := fun t => G ((θ t : ℂ) * w₁) + (σ (t₁ + max t 1 - 1) - σ t₁)
  have hΓ1 : ∀ t, t ≤ 1 → Γ t = G ((θ t : ℂ) * w₁) := fun t ht => by
    show G _ + (σ (t₁ + max t 1 - 1) - σ t₁) = _
    rw [max_eq_right ht, add_sub_cancel_right, sub_self, add_zero]
  have hΓ2 : ∀ t, 1 ≤ t → Γ t = σ (t₁ + t - 1) := fun t ht => by
    show G (((c + min t 1 * (1 - c) : ℝ) : ℂ) * w₁) + (σ (t₁ + max t 1 - 1) - σ t₁) = _
    rw [max_eq_left ht, min_eq_right ht, one_mul, add_sub_cancel, Complex.ofReal_one, one_mul, hGw]; ring
  refine ⟨(c : ℂ) * w₁, Γ, hc, ?_, ?_, ?_, fun t ht => ?_, fun t ht v hv hvw e => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]; nlinarith [norm_nonneg w₁]
  · refine ContinuousOn.add (R.diff.continuousOn.comp (Continuous.continuousOn ?_) fun t ht => hθb t ht) (Continuous.continuousOn ?_)
    · exact (Complex.continuous_ofReal.comp (continuous_const.add ((continuous_id.min continuous_const).mul continuous_const))).mul continuous_const
    · exact (hσ.comp ((continuous_const.add (continuous_id.max continuous_const)).sub continuous_const)).sub continuous_const
  · rw [hΓ1 0 zero_le_one]
    show G (((c + min 0 1 * (1 - c) : ℝ) : ℂ) * w₁) = _
    rw [min_eq_left zero_le_one, zero_mul, add_zero]
  · rcases le_total t 1 with h | h
    · rw [hΓ1 t h]; exact D.up (R.G_ball (hθb t ht))
    · rw [hΓ2 t h]; show 0 < (σ (t₁ + t - 1)).im; rw [hσi]; linarith
  · rcases le_total t 1 with h | h
    · rw [hΓ1 t h] at e
      have h1 := R.injG (hclo v hv) (by rw [R.img]; exact Or.inl (hθb t ht)) e
      rcases eq_or_lt_of_le (hθ t ht).1 with h2 | h2
      · exact hvw (by rw [h1, h2])
      · have h3 := sg_ray (A := b '' I) hε hε1 hw10 hc0.le h2
        rw [hc, ← h1] at h3
        exact absurd hv (not_le.2 h3)
    · rw [hΓ2 t h] at e
      rcases lt_or_ge (t₁ + t - 1) δ with h1 | h1
      · have h2 := hσU (t₁ + t - 1) ⟨by linarith, h1⟩
        have h3 := (R.G_mem (hclo v hv)).2
        rw [e] at h3
        rw [← h3] at hv
        exact absurd hv (not_le.2 (hbig _ (by linarith) h1))
      · exact hσC _ h1 (e ▸ (R.G_mem (hclo v hv)).1)
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (t₁ - 1) tendsto_id)
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    rw [hΓ2 t ht]
    refine le_trans ?_ (Complex.im_le_norm _)
    rw [hσi]; show t + (t₁ - 1) ≤ _; linarith

end Rmp
end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
