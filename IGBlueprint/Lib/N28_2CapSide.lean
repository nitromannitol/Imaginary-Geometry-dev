import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.DiskWindow

/-! Node 28.2: a half disk whose real segment lies on a Jordan curve covers a full one-sided
neighbourhood of its boundary points. A curve on that side leaves the cap through the circle. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N28_2

open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace CapSide

/-- The half disk with its open real segment. -/
def cap (R : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < R}

theorem cap_eq (R : ℝ) : closure H ∩ ball 0 R = cap R := by
  have h : closure H = {z : ℂ | 0 ≤ z.im} := closure_setOfPred_lt_im 0
  ext z
  rw [h, mem_inter_iff, mem_ball_zero_iff]
  rfl

theorem cap_subset (R : ℝ) : cap R ⊆ closure (halfDisk R) := by
  rw [← cap_eq, inter_comm]
  refine isOpen_ball.inter_closure.trans (closure_mono ?_)
  rw [inter_comm]
  exact subset_rfl

theorem conj_inv_of_norm_one {v : ℂ} (h : ‖v‖ = 1) : (conj v)⁻¹ = v := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [mul_conj, normSq_eq_norm_sq, h]
  norm_num

/-- The inner side of the unit circle, by reflection over the real line and the circle. -/
theorem disk_core {f : ℂ → ℂ} {R : ℝ} (hc : ContinuousOn f (cap R)) (hi : InjOn f (cap R))
    (hr : ∀ z : ℂ, z.im = 0 → ‖z‖ < R → ‖f z‖ = 1)
    (hs : ∀ z : ℂ, 0 < z.im → ‖z‖ < R → ‖f z‖ < 1) {z₀ : ℂ} (hz : z₀ ∈ cap R) :
    ∀ᶠ y in 𝓝 (f z₀), ‖y‖ ≤ 1 → y ∈ f '' cap R := by
  have hball : ∀ᶠ z in 𝓝 z₀, ‖z‖ < R :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz.2
  rcases hz.1.eq_or_lt with h0 | h0
  · -- a real point
    have him : z₀.im = 0 := h0.symm
    have hf0 : f z₀ ≠ 0 := by
      intro h
      have := hr z₀ him hz.2
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hne : ∀ᶠ z in 𝓝 z₀, z ∈ cap R → f z ≠ 0 :=
      eventually_nhdsWithin_iff.1 ((hc z₀ hz).eventually_ne hf0)
    obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.eventually_iff.1 (hball.and hne)
    let g : ℂ → ℂ := fun w => z₀ + ε * w
    have hgc : Continuous g := by fun_prop
    have hgim : ∀ w, (g w).im = ε * w.im := fun w => by simp [g, him]
    have hgb : ∀ w ∈ closedBall (0 : ℂ) 1, g w ∈ closedBall z₀ ε := fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_closedBall, dist_eq_norm]
      have : g w - z₀ = ε * w := by simp [g]
      rw [this, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
      nlinarith
    have hgi : Function.Injective g := fun a b h => by
      have h1 : (ε : ℂ) * a = ε * b := add_left_cancel h
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hε.ne') h1
    have hconj : ∀ w ∈ closedBall (0 : ℂ) 1, conj w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rwa [norm_conj]
    have hup : ∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ w.im → g w ∈ cap R := fun w hw h =>
      ⟨by rw [hgim]; positivity, (hb (hgb w hw)).1⟩
    have hdn : ∀ w ∈ closedBall (0 : ℂ) 1, w.im ≤ 0 → g (conj w) ∈ cap R := fun w hw h =>
      hup _ (hconj w hw) (by rw [conj_im]; linarith)
    have hdn0 : ∀ w ∈ closedBall (0 : ℂ) 1, w.im ≤ 0 → f (g (conj w)) ≠ 0 := fun w hw h =>
      (hb (hgb _ (hconj w hw))).2 (hdn w hw h)
    let Φ : ℂ → ℂ := fun w => if 0 ≤ w.im then f (g w) else (conj (f (g (conj w))))⁻¹
    have hΦu : ∀ w, 0 ≤ w.im → Φ w = f (g w) := fun w h => by simp only [Φ, h, ↓reduceIte]
    have hΦd : ∀ w ∈ closedBall (0 : ℂ) 1, w.im ≤ 0 → Φ w = (conj (f (g (conj w))))⁻¹ := by
      intro w hw h
      rcases h.eq_or_lt with h' | h'
      · have h1 : conj w = w := conj_eq_iff_im.2 h'
        rw [hΦu w h'.ge, h1, conj_inv_of_norm_one]
        exact hr _ (by rw [hgim, h', mul_zero]) (hup w hw h'.ge).2
      · simp only [Φ, not_le.2 h', ↓reduceIte]
    have hnu : ∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ w.im → ‖Φ w‖ ≤ 1 := by
      intro w hw h
      rw [hΦu w h]
      rcases h.eq_or_lt with h' | h'
      · exact (hr _ (by rw [hgim, ← h', mul_zero]) (hup w hw h).2).le
      · exact (hs _ (by rw [hgim]; positivity) (hup w hw h).2).le
    have hnd : ∀ w ∈ closedBall (0 : ℂ) 1, w.im < 0 → 1 < ‖Φ w‖ := by
      intro w hw h
      rw [hΦd w hw h.le, norm_inv, norm_conj]
      refine (one_lt_inv₀ (norm_pos_iff.2 (hdn0 w hw h.le))).2
        (hs _ ?_ (hdn w hw h.le).2)
      rw [hgim, conj_im]
      exact mul_pos hε (neg_pos.2 h)
    have hΦc : ContinuousOn Φ (closedBall 0 1) := by
      have hA : IsClosed (closedBall (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) :=
        isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
      have hB : IsClosed (closedBall (0 : ℂ) 1 ∩ {w | w.im ≤ 0}) :=
        isClosed_closedBall.inter (isClosed_le continuous_im continuous_const)
      have h1 : ContinuousOn Φ (closedBall (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) :=
        (hc.comp hgc.continuousOn fun w hw => hup w hw.1 hw.2).congr fun w hw => hΦu w hw.2
      have h2 : ContinuousOn Φ (closedBall (0 : ℂ) 1 ∩ {w | w.im ≤ 0}) := by
        have h3 : ContinuousOn (fun w => f (g (conj w)))
            (closedBall (0 : ℂ) 1 ∩ {w | w.im ≤ 0}) :=
          hc.comp (hgc.comp continuous_conj).continuousOn fun w hw => hdn w hw.1 hw.2
        refine ((continuous_conj.comp_continuousOn h3).inv₀ fun w hw => ?_).congr
          fun w hw => hΦd w hw.1 hw.2
        exact (map_ne_zero _).2 (hdn0 w hw.1 hw.2)
      refine (h1.union_of_isClosed h2 hA hB).mono fun w hw => ?_
      rcases le_total 0 w.im with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    have hΦi : InjOn Φ (closedBall 0 1) := by
      intro v hv w hw h
      rcases le_or_gt 0 v.im with h1 | h1 <;> rcases le_or_gt 0 w.im with h2 | h2
      · rw [hΦu v h1, hΦu w h2] at h
        exact hgi (hi (hup v hv h1) (hup w hw h2) h)
      · have := hnu v hv h1
        rw [h] at this
        exact absurd (hnd w hw h2) (not_lt.2 this)
      · have := hnu w hw h2
        rw [← h] at this
        exact absurd (hnd v hv h1) (not_lt.2 this)
      · rw [hΦd v hv h1.le, hΦd w hw h2.le] at h
        have h3 := (starRingEnd ℂ).injective (inv_injective h)
        exact (starRingEnd ℂ).injective (hgi (hi (hdn v hv h1.le) (hdn w hw h2.le) h3))
    have hmem := mem_interior_iff_mem_nhds.1 (N27_5.mem_interior_image_ball hΦc hΦi)
    have h00 : Φ 0 = f z₀ := by rw [hΦu 0 (by simp)]; simp [g]
    rw [h00] at hmem
    filter_upwards [hmem] with y hy hy1
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' := ball_subset_closedBall hw
    rcases le_or_gt 0 w.im with h | h
    · exact ⟨g w, hup w hw' h, (hΦu w h).symm⟩
    · exact absurd (hnd w hw' h) (not_lt.2 hy1)
  · -- a point of the open half disk
    have hpos : ∀ᶠ z in 𝓝 z₀, 0 < z.im := (isOpen_lt continuous_const continuous_im).mem_nhds h0
    obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.eventually_iff.1 (hball.and hpos)
    let g : ℂ → ℂ := fun w => z₀ + ε * w
    have hgc : Continuous g := by fun_prop
    have hg : MapsTo g (closedBall 0 1) (cap R) := fun w hw => by
      have h1 : g w ∈ closedBall z₀ ε := by
        rw [mem_closedBall_zero_iff] at hw
        rw [mem_closedBall, dist_eq_norm]
        have : g w - z₀ = ε * w := by simp [g]
        rw [this, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
        nlinarith
      exact ⟨(hb h1).2.le, (hb h1).1⟩
    have hgi : Function.Injective g := fun a b h =>
      mul_left_cancel₀ (ofReal_ne_zero.2 hε.ne') (add_left_cancel h)
    have hmem := mem_interior_iff_mem_nhds.1 (N27_5.mem_interior_image_ball
      (hc.comp hgc.continuousOn hg) (hi.comp hgi.injOn hg))
    have h00 : (f ∘ g) 0 = f z₀ := by simp [g]
    rw [h00] at hmem
    filter_upwards [hmem] with y hy _
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨g w, hg (ball_subset_closedBall hw), rfl⟩

/-- A Jordan curve is the unit circle in a chart of the plane. -/
theorem exists_disk_chart {J : Set ℂ} (hJ : IsJordanCurve J) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ y, y ∈ J ↔ ‖G y‖ = 1) ∧ (∀ y, y ∈ jordanIn J ↔ ‖G y‖ < 1) ∧
      ∀ y, y ∈ jordanOut J ↔ 1 < ‖G y‖ := by
  obtain ⟨γ, hγc, hγi, rfl⟩ := hJ
  obtain ⟨G, hG, hGb⟩ := N30_1Arc.exists_homeo_param hγc hγi
  have h1 : ∀ y, y ∈ γ '' sphere 0 1 ↔ ‖G.symm y‖ = 1 := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hG z hz, G.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.1 hz
    · intro h
      exact ⟨G.symm y, mem_sphere_zero_iff_norm.2 h, by
        rw [← hG _ (mem_sphere_zero_iff_norm.2 h), G.apply_symm_apply]⟩
  have h2 : ∀ y, y ∈ jordanIn (γ '' sphere 0 1) ↔ ‖G.symm y‖ < 1 := by
    intro y
    rw [← hGb]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [G.symm_apply_apply]
      exact mem_ball_zero_iff.1 hz
    · intro h
      exact ⟨G.symm y, mem_ball_zero_iff.2 h, G.apply_symm_apply y⟩
  refine ⟨G.symm, h1, h2, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' => h.1 ((h1 y).2 h'.symm)
    exact h.2 ((h2 y).2 h').2
  · have hn : y ∉ γ '' sphere 0 1 := fun h' => h.ne' ((h1 y).1 h')
    exact ⟨hn, fun hb => lt_asymm h ((h2 y).1 ⟨hn, hb⟩)⟩

end CapSide

open CapSide

section

variable {J : Set ℂ} (hJ : IsJordanCurve J) {R : ℝ} {F : ℂ → ℂ}
  (hc : ContinuousOn F (closure (halfDisk R))) (hi : InjOn F (closure (halfDisk R)))
  (hr : ∀ x : ℝ, |x| < R → F x ∈ J)

include hJ hc

/-- The open half disk lies on one side as soon as it misses the curve. -/
theorem cap_side (hd : ∀ z ∈ halfDisk R, F z ∉ J) :
    MapsTo F (halfDisk R) (jordanIn J) ∨ MapsTo F (halfDisk R) (jordanOut J) := by
  have hp : IsPreconnected (halfDisk R) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball 0 R)).isPreconnected
  have h := (hp.image F (hc.mono subset_closure)).subset_or_subset
    (InteractingSLE.WangWu.isOpen_jordanIn hJ) (InteractingSLE.WangWu.isOpen_jordanOut hJ)
    (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) (by
      rw [← InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]
      rintro _ ⟨z, hz, rfl⟩
      exact hd z hz)
  exact h.imp mapsTo_iff_image_subset.2 mapsTo_iff_image_subset.2

include hi hr

/-- The cap is a relative neighbourhood in the closed inside. -/
theorem one_sided_cap_in (hs : MapsTo F (halfDisk R) (jordanIn J)) {z : ℂ}
    (hz : z ∈ closure H ∩ ball 0 R) :
    F '' (closure H ∩ ball 0 R) ∈ 𝓝[closure (jordanIn J)] (F z) := by
  obtain ⟨G, h1, h2, -⟩ := exists_disk_chart hJ
  rw [cap_eq] at hz ⊢
  have hf := disk_core (f := G ∘ F) (R := R)
    (G.continuous.comp_continuousOn (hc.mono (cap_subset R)))
    (G.injective.comp_injOn (hi.mono (cap_subset R)))
    (fun w hw hwR => (h1 _).1 (by
      have hx : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw])
      have h := hr w.re (lt_of_le_of_lt (abs_re_le_norm w) hwR)
      rwa [hx] at h))
    (fun w hw hwR => (h2 _).1 (hs ⟨hw, mem_ball_zero_iff.2 hwR⟩)) hz
  have hcl : closure (jordanIn J) ⊆ {y | ‖G y‖ ≤ 1} :=
    closure_minimal (fun y hy => ((h2 y).1 hy).le)
      (isClosed_le (continuous_norm.comp G.continuous) continuous_const)
  refine mem_nhdsWithin_iff_eventually.2 ?_
  filter_upwards [G.continuous.continuousAt.eventually hf] with y hy hyc
  obtain ⟨w, hw, hwy⟩ := hy (hcl hyc)
  exact ⟨w, hw, G.injective hwy⟩

/-- The cap is a relative neighbourhood in the closed outside. -/
theorem one_sided_cap_out (hs : MapsTo F (halfDisk R) (jordanOut J)) {z : ℂ}
    (hz : z ∈ closure H ∩ ball 0 R) :
    F '' (closure H ∩ ball 0 R) ∈ 𝓝[closure (jordanOut J)] (F z) := by
  obtain ⟨G, h1, -, h3⟩ := exists_disk_chart hJ
  rw [cap_eq] at hz ⊢
  have hreal : ∀ w : ℂ, w.im = 0 → ‖w‖ < R → ‖G (F w)‖ = 1 := fun w hw hwR => (h1 _).1 (by
    have hx : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw])
    have h := hr w.re (lt_of_le_of_lt (abs_re_le_norm w) hwR)
    rwa [hx] at h)
  have hup : ∀ w : ℂ, 0 < w.im → ‖w‖ < R → 1 < ‖G (F w)‖ := fun w hw hwR =>
    (h3 _).1 (hs ⟨hw, mem_ball_zero_iff.2 hwR⟩)
  have hne : ∀ w ∈ cap R, G (F w) ≠ 0 := fun w hw => by
    refine norm_pos_iff.1 (lt_of_lt_of_le one_pos ?_)
    rcases hw.1.eq_or_lt with h | h
    · exact (hreal w h.symm hw.2).ge
    · exact (hup w h hw.2).le
  have hf := disk_core (f := fun w => (G (F w))⁻¹) (R := R)
    ((G.continuous.comp_continuousOn (hc.mono (cap_subset R))).inv₀ hne)
    (inv_injective.comp_injOn (G.injective.comp_injOn (hi.mono (cap_subset R))))
    (fun w hw hwR => by rw [norm_inv, hreal w hw hwR, inv_one])
    (fun w hw hwR => by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hup w hw hwR)) hz
  have hcl : closure (jordanOut J) ⊆ {y | 1 ≤ ‖G y‖} :=
    closure_minimal (fun y hy => ((h3 y).1 hy).le)
      (isClosed_le continuous_const (continuous_norm.comp G.continuous))
  refine mem_nhdsWithin_iff_eventually.2 ?_
  have ht : Tendsto (fun y => (G y)⁻¹) (𝓝 (F z)) (𝓝 (G (F z))⁻¹) :=
    G.continuous.continuousAt.inv₀ (hne z hz)
  filter_upwards [ht.eventually hf] with y hy hyc
  obtain ⟨w, hw, hwy⟩ := hy (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hcl hyc))
  exact ⟨w, hw, G.injective (inv_injective hwy)⟩

/-- Inner points which cluster at a boundary point of the cap and miss the open half disk force
the half disk to the outside. -/
theorem cap_out_of_cluster (hd : ∀ z ∈ halfDisk R, F z ∉ J) {z : ℂ}
    (hz : z ∈ closure H ∩ ball 0 R)
    (hcl : ∃ᶠ y in 𝓝 (F z), y ∈ jordanIn J ∧ y ∉ F '' halfDisk R) :
    MapsTo F (halfDisk R) (jordanOut J) := by
  refine (cap_side hJ hc hd).resolve_left fun hs => hcl ?_
  have h := mem_nhdsWithin_iff_eventually.1 (one_sided_cap_in hJ hc hi hr hs hz)
  filter_upwards [h] with y hy hy'
  obtain ⟨w, hw, rfl⟩ := hy (subset_closure hy'.1)
  rw [cap_eq] at hw
  rcases hw.1.eq_or_lt with h0 | h0
  · refine hy'.1.1 ?_
    have hx : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [← h0])
    have h := hr w.re (lt_of_le_of_lt (abs_re_le_norm w) hw.2)
    rwa [hx] at h
  · exact hy'.2 ⟨w, ⟨h0, mem_ball_zero_iff.2 hw.2⟩, rfl⟩

/-- A curve in the closed outside which starts in the unit cap and ends off the closed unit cap
has a first exit, and this exit is on the image of the circle. -/
theorem cap_exit (hR : 1 < R) (hs : MapsTo F (halfDisk R) (jordanOut J)) {β : ℝ → ℂ} {j S : ℝ}
    (hjS : j ≤ S) (hβ : ContinuousOn β (Icc j S))
    (hβJ : MapsTo β (Icc j S) (closure (jordanOut J)))
    (h0 : β j ∈ F '' (closure H ∩ ball 0 1)) (h1 : β S ∉ F '' (closure H ∩ closedBall 0 1)) :
    ∃ T ∈ Ioo j S, (∀ v ∈ Ico j T, β v ∈ F '' (closure H ∩ ball 0 1)) ∧
      β T ∈ F '' (closure H ∩ circle) := by
  have hsub1 : closure H ∩ closedBall (0 : ℂ) 1 ⊆ closure (halfDisk R) := fun z hz =>
    cap_subset R (by rw [← cap_eq]; exact ⟨hz.1, closedBall_subset_ball hR hz.2⟩)
  have hcl1 : closure (halfDisk 1) ⊆ closure (halfDisk R) :=
    closure_mono (inter_subset_inter_right _ (ball_subset_ball hR.le))
  have hK : IsCompact (F '' (closure H ∩ closedBall 0 1)) :=
    ((isCompact_closedBall 0 1).inter_left isClosed_closure).image_of_continuousOn
      (hc.mono hsub1)
  set E : Set ℂ := F '' (closure H ∩ ball 0 1) with hE
  have hEK : E ⊆ F '' (closure H ∩ closedBall 0 1) :=
    image_mono (inter_subset_inter_right _ ball_subset_closedBall)
  let B : Set ℝ := {v | v ∈ Icc j S ∧ β v ∉ E}
  have hSB : S ∈ B := ⟨right_mem_Icc.2 hjS, fun h => h1 (hEK h)⟩
  have hbdd : BddBelow B := ⟨j, fun v hv => hv.1.1⟩
  have hopen : ∀ v ∈ Icc j S, β v ∈ E → ∀ᶠ v' in 𝓝[Icc j S] v, β v' ∈ E := by
    rintro v hv ⟨z, hz, hzv⟩
    have h := one_sided_cap_out hJ (hc.mono hcl1) (hi.mono hcl1)
      (fun x hx => hr x (hx.trans hR))
      (fun w hw => hs ⟨hw.1, ball_subset_ball hR.le hw.2⟩) hz
    rw [hzv] at h
    exact (tendsto_nhdsWithin_iff.2 ⟨hβ v hv, eventually_mem_nhdsWithin.mono
      fun v' hv' => hβJ hv'⟩).eventually h
  let T := sInf B
  have hTI : T ∈ Icc j S := ⟨le_csInf ⟨S, hSB⟩ fun v hv => hv.1.1, csInf_le hbdd hSB⟩
  have hbefore : ∀ v ∈ Ico j T, β v ∈ E := fun v hv => by
    by_contra h
    exact absurd (csInf_le hbdd ⟨⟨hv.1, hv.2.le.trans hTI.2⟩, h⟩) (not_le.2 hv.2)
  have hTE : β T ∉ E := by
    intro h
    have h2 := eventually_nhdsWithin_iff.1 (hopen T hTI h)
    obtain ⟨v, hv, hvB⟩ := (mem_closure_iff_frequently.1
      (csInf_mem_closure ⟨S, hSB⟩ hbdd)).and_eventually h2 |>.exists
    exact hv.2 (hvB hv.1)
  have hjT : j < T := lt_of_le_of_ne hTI.1 fun h => hTE (h ▸ h0)
  have hTK : β T ∈ F '' (closure H ∩ closedBall 0 1) := by
    have h2 : Tendsto β (𝓝[Ico j T] T) (𝓝 (β T)) :=
      (hβ T hTI).mono_left (nhdsWithin_mono _ fun v hv => ⟨hv.1, hv.2.le.trans hTI.2⟩)
    have : (𝓝[Ico j T] T).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hjT.ne]
      exact right_mem_Icc.2 hjT.le
    exact hK.isClosed.mem_of_tendsto h2
      (eventually_mem_nhdsWithin.mono fun v hv => hEK (hbefore v hv))
  refine ⟨T, ⟨hjT, lt_of_le_of_ne hTI.2 fun h => h1 (h ▸ hTK)⟩, hbefore, ?_⟩
  obtain ⟨z, hz, hzT⟩ := hTK
  refine ⟨z, ⟨hz.1, ?_⟩, hzT⟩
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.2
  refine mem_sphere_zero_iff_norm.2 (hz1.eq_or_lt.resolve_right fun h => hTE ?_)
  exact ⟨z, ⟨hz.1, mem_ball_zero_iff.2 h⟩, hzT⟩

end

end IGBlueprint.Lib.N28_2
