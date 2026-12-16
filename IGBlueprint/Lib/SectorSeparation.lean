import IGBlueprint.Lib.ArcNonconstancy
import InteractingSLE.WangWu.ChamberJordan

/-!
# Sector separation for a disc uniformization (node 1.4)

* `sph_jordan`: Jordan separation on the sphere (from the plane Jordan curve theorem
  `InteractingSLE.WangWu.JordanSides` after a Möbius map sending a point off the curve to `pole`).
* `not_mem_of_separated`: for `f` with `Extended f disc U` and angles `a < b < c < d < a + 2π`
  with `f (cpt a) = f (cpt c) = p`, the images of the two radii to `cpt a`, `cpt c` form a Jordan
  curve; the two sectors lie on different sides, and by approximation from inside so do
  `f (cpt b)` and `f (cpt d)` (when different from `p`). Hence no preconnected set off `U ∪ {p}`
  contains both.
* `accesses_le`, `not_interlaced`: clauses 1 and 3 of node 1.4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric
open scoped Real

namespace IGBlueprint.Lib.SectorSeparation

open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.ArcNonconstancy
open InteractingSLE.WangWu

/-! ## Jordan separation on the sphere -/

lemma exists_homeo_pole (z : Sph) : ∃ h : Sph ≃ₜ Sph, h z = pole := by
  induction z using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe w => exact ⟨toPole w, toPole_self w⟩

lemma pt_value_of_ne {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe w => rfl

/-- **Jordan separation on the sphere.** The complement of the image of the unit circle under a
continuous injective map into `Sph`, missing some point, is the union of two disjoint open sets,
each adherent to every point of the curve. -/
theorem sph_jordan {γ : ℂ → Sph} (hc : ContinuousOn γ (sphere 0 1)) (hi : InjOn γ (sphere 0 1))
    {z : Sph} (hz : z ∉ γ '' sphere 0 1) :
    ∃ A B : Set Sph, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (γ '' sphere 0 1)ᶜ = A ∪ B ∧
      γ '' sphere 0 1 ⊆ closure A ∧ γ '' sphere 0 1 ⊆ closure B := by
  obtain ⟨h, hh⟩ := exists_homeo_pole z
  set J := γ '' sphere (0 : ℂ) 1 with hJ
  have hne : ∀ w ∈ sphere (0 : ℂ) 1, h (γ w) ≠ pole := by
    intro w hw he
    rw [← hh] at he
    exact hz (h.injective he ▸ mem_image_of_mem γ hw)
  set γ' : ℂ → ℂ := value ∘ h ∘ γ with hγ'
  have hpt : ∀ w ∈ sphere (0 : ℂ) 1, pt (γ' w) = h (γ w) := fun w hw => pt_value_of_ne (hne w hw)
  set Γ := γ' '' sphere (0 : ℂ) 1 with hΓ
  have hΓJ : pt '' Γ = h '' J := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨γ w, mem_image_of_mem γ hw, (hpt w hw).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨γ' w, mem_image_of_mem γ' hw, hpt w hw⟩
  have hmem : ∀ x ∈ J, ∃ w ∈ Γ, pt w = h x := by
    intro x hx
    have : h x ∈ pt '' Γ := by rw [hΓJ]; exact mem_image_of_mem h hx
    obtain ⟨w, hw, hwx⟩ := this
    exact ⟨w, hw, hwx⟩
  have hjc : LQGMetric.JordanMap.IsJordanCurve Γ := by
    refine ⟨γ', ?_, ?_, rfl⟩
    · intro w hw
      have h1 : ContinuousWithinAt (h ∘ γ) (sphere 0 1) w :=
        h.continuous.continuousAt.comp_continuousWithinAt (hc w hw)
      have h2 : ContinuousAt value ((⇑h ∘ γ) w) := by
        show ContinuousAt value (h (γ w))
        rw [← hpt w hw]; exact continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (f := ⇑h ∘ γ) h2 h1
    · intro w1 hw1 w2 hw2 he
      have : h (γ w1) = h (γ w2) := by rw [← hpt w1 hw1, ← hpt w2 hw2, he]
      exact hi hw1 hw2 (h.injective this)
  obtain ⟨hIo, -, hIb, -, -, -, -, -, -⟩ := JordanSides hjc
  set K := pt '' (jordanIn Γ ∪ Γ) with hK
  have hKc : IsClosed K := by
    have : jordanIn Γ ∪ Γ = closure (jordanIn Γ) := (closure_jordanIn hjc).symm
    rw [hK, this]
    exact (hIb.isCompact_closure.image OnePoint.continuous_coe).isClosed
  refine ⟨h ⁻¹' (pt '' jordanIn Γ), h ⁻¹' Kᶜ, (OnePoint.isOpenMap_coe _ hIo).preimage h.continuous,
    hKc.isOpen_compl.preimage h.continuous, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro x h1 h2
    exact h2 (image_mono subset_union_left h1)
  · ext x
    simp only [mem_compl_iff, mem_union, mem_preimage]
    constructor
    · intro hxJ
      by_cases hxi : h x ∈ pt '' jordanIn Γ
      · exact Or.inl hxi
      · right
        rintro ⟨w, hw, hwx⟩
        rcases hw with hw | hw
        · exact hxi ⟨w, hw, hwx⟩
        · have : h x ∈ h '' J := hΓJ ▸ ⟨w, hw, hwx⟩
          exact hxJ (h.injective.mem_set_image.mp this)
    · rintro (⟨w, hw, hwx⟩ | hx) hxJ
      · obtain ⟨w', hw', hw'x⟩ := hmem x hxJ
        rw [← hwx] at hw'x
        exact hw.1 (pt_injective hw'x ▸ hw')
      · obtain ⟨w', hw', hw'x⟩ := hmem x hxJ
        exact hx ⟨w', Or.inr hw', hw'x⟩
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := hmem x hx
    rw [← h.preimage_closure, mem_preimage, ← hwx]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
      (mem_image_of_mem pt (mem_closure_jordanIn hjc hw))
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := hmem x hx
    rw [← h.preimage_closure, mem_preimage, ← hwx]
    have hsub : pt '' jordanOut Γ ⊆ Kᶜ := by
      rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', hv'v⟩
      rw [pt_injective hv'v] at hv'
      rcases hv' with h1 | h1
      · exact disjoint_left.mp (disjoint_jordanIn_jordanOut Γ) h1 hv
      · exact hv.1 h1
    exact closure_mono hsub (image_closure_subset_closure_image OnePoint.continuous_coe
      (mem_image_of_mem pt (mem_closure_jordanOut hjc hw)))

/-! ## Polar coordinates -/

/-- The point of radius `r` and angle `t`. -/
def polar (r t : ℝ) : ℂ := (r : ℂ) * cis t

lemma norm_polar {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polar r t‖ = r := by
  rw [polar, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

lemma polar_mem_ball {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℝ) : polar r t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_polar h0]; exact h1

lemma polar_mem_closedBall {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (t : ℝ) :
    polar r t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_polar h0]; exact h1

lemma polar_zero (t : ℝ) : polar 0 t = 0 := by simp [polar]

lemma pt_polar_one (t : ℝ) : pt (polar 1 t) = cpt t := by simp [polar, cpt]

lemma continuous_polar : Continuous (fun x : ℝ × ℝ => polar x.1 x.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp

lemma continuous_polar_left (t : ℝ) : Continuous (fun r : ℝ => polar r t) :=
  continuous_polar.comp (continuous_id.prodMk continuous_const)

/-- Equal points of the circle at angles closer than `2π` have equal angles. -/
lemma eq_of_cis_eq {s t : ℝ} (h : cis s = cis t) (h1 : s - t < 2 * π) (h2 : t - s < 2 * π) :
    s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h3 : s = t + n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hπ := Real.pi_pos
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have hn2 : (-1 : ℝ) < n := by nlinarith
  have hn0 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast hn1
    have a2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [h3, hn0]
  simp

lemma polar_inj {r s t u : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (h : polar r t = polar s u)
    (h1 : t - u < 2 * π) (h2 : u - t < 2 * π) : r = s ∧ t = u := by
  have hrs : r = s := by
    have := congrArg norm h
    rwa [norm_polar hr.le, norm_polar hs] at this
  refine ⟨hrs, eq_of_cis_eq ?_ h1 h2⟩
  rw [polar, polar, ← hrs] at h
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne') h

/-- Every nonzero point of the disc has polar coordinates with angle in `[a, a + 2π)`. -/
lemma exists_polar {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) (a : ℝ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ico a (a + 2 * π), w = polar r t := by
  refine ⟨‖w‖, ⟨norm_pos_iff.mpr hw0, mem_ball_zero_iff.mp hw⟩,
    toIcoMod Real.two_pi_pos a (Complex.arg w), toIcoMod_mem_Ico _ _ _, ?_⟩
  have hcis : cis (toIcoMod Real.two_pi_pos a (Complex.arg w)) = cis (Complex.arg w) := by
    rw [← self_sub_toIcoDiv_zsmul]
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-toIcoDiv Real.two_pi_pos a (Complex.arg w), ?_⟩
    push_cast
    ring
  rw [polar, hcis]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- The open sector of angles in `(α, β)`. -/
def sector (α β : ℝ) : Set ℂ := (fun x : ℝ × ℝ => polar x.1 x.2) '' (Ioo 0 1 ×ˢ Ioo α β)

lemma isPreconnected_sector (α β : ℝ) : IsPreconnected (sector α β) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_polar.continuousOn

lemma sector_subset_ball (α β : ℝ) : sector α β ⊆ ball (0 : ℂ) 1 := by
  rintro _ ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
  exact polar_mem_ball hr.1.le hr.2 t

lemma polar_mem_sector {r t α β : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo α β) :
    polar r t ∈ sector α β :=
  ⟨(r, t), ⟨hr, ht⟩, rfl⟩

/-! ## Boundary facts -/

lemma cis_mem_circle (t : ℝ) : cis t ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (norm_cis t)

lemma cpt_mem_unitCircle (t : ℝ) : cpt t ∈ unitCircle := ⟨cis t, cis_mem_circle t, rfl⟩

lemma bdry_notMem {f : SphereMap} {U : Region} (hf : Extended f disc U) (t : ℝ) :
    f (cpt t) ∉ U := by
  have h := mapsTo_frontier hf (cpt_mem_unitCircle t)
  rw [hf.1.2.1.1.frontier_eq] at h
  exact h.2

lemma mem_U {f : SphereMap} {U : Region} (hf : Extended f disc U) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : f (pt w) ∈ U :=
  hf.1.2.2.1.mapsTo (pt_mem_disc hw)

/-- Approximation from inside a sector. -/
lemma mem_closure_sector {f : SphereMap} {U : Region} (hf : Extended f disc U) {t α β : ℝ}
    (ht : t ∈ Ioo α β) : f (cpt t) ∈ closure (f '' (pt '' sector α β)) := by
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hT : Tendsto (fun r : ℝ => f (pt (polar r t))) (𝓝[<] 1) (𝓝 (f (cpt t))) := by
    have h1 : ContinuousWithinAt f (closure disc) (cpt t) :=
      hf.2 _ (unitCircle_subset (cpt_mem_unitCircle t))
    have h2 : Tendsto (fun r : ℝ => pt (polar r t)) (𝓝[<] 1) (𝓝[closure disc] (cpt t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← pt_polar_one]
        exact ((OnePoint.continuous_coe.comp (continuous_polar_left t)).tendsto 1).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [hev] with r hr
        exact subset_closure (pt_mem_disc (polar_mem_ball hr.1.le hr.2 t))
    exact h1.tendsto.comp h2
  refine mem_closure_of_tendsto hT ?_
  filter_upwards [hev] with r hr
  exact mem_image_of_mem f (mem_image_of_mem pt (polar_mem_sector hr ht))

/-! ## The loop through two radii -/

/-- The closed curve `cpt a → 0 → cpt c` through the two radii, pushed forward by `f` and
parametrized by the unit circle (upper half: radius `a`, lower half: radius `c`). -/
def loop (f : SphereMap) (a c : ℝ) (w : ℂ) : Sph :=
  f (pt (polar ((1 - w.re) / 2) (if 0 ≤ w.im then a else c)))

lemma re_sq_add_im_sq {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp hw
  have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← this, h]
  norm_num

lemma radius_mem {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    0 ≤ (1 - w.re) / 2 ∧ (1 - w.re) / 2 ≤ 1 := by
  have h := re_sq_add_im_sq hw
  have h1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]
  have h2 : -1 ≤ w.re := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re + 1)]
  constructor <;> linarith

lemma re_eq_of_im_eq_zero {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (h0 : w.im = 0) :
    w.re = 1 ∨ w.re = -1 := by
  have h := re_sq_add_im_sq hw
  rw [h0] at h
  have : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma f_polar_eq {f : SphereMap} {a c r : ℝ} (hac : f (cpt a) = f (cpt c)) (hr : r = 0 ∨ r = 1) :
    f (pt (polar r a)) = f (pt (polar r c)) := by
  rcases hr with rfl | rfl
  · rw [polar_zero, polar_zero]
  · rw [pt_polar_one, pt_polar_one, hac]

lemma continuousOn_loop {f : SphereMap} {U : Region} (hf : Extended f disc U) {a c : ℝ}
    (hac : f (cpt a) = f (cpt c)) : ContinuousOn (loop f a c) (sphere 0 1) := by
  have hg : ∀ θ : ℝ, ContinuousOn (fun w : ℂ => f (pt (polar ((1 - w.re) / 2) θ))) (sphere 0 1) := by
    intro θ
    refine hf.2.comp (OnePoint.continuous_coe.comp ((continuous_polar_left θ).comp
      ((continuous_const.sub Complex.continuous_re).div_const 2))).continuousOn ?_
    intro w hw
    obtain ⟨h0, h1⟩ := radius_mem hw
    exact image_closedBall_subset (mem_image_of_mem pt (polar_mem_closedBall h0 h1 θ))
  have hcl1 : IsClosed (sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) :=
    isClosed_sphere.inter (isClosed_le continuous_const Complex.continuous_im)
  have hcl2 : IsClosed (sphere (0 : ℂ) 1 ∩ {w | w.im ≤ 0}) :=
    isClosed_sphere.inter (isClosed_le Complex.continuous_im continuous_const)
  have hsph : sphere (0 : ℂ) 1 = (sphere 0 1 ∩ {w | 0 ≤ w.im}) ∪ (sphere 0 1 ∩ {w | w.im ≤ 0}) := by
    ext w
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hw
      rcases le_total 0 w.im with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, -⟩ | ⟨hw, -⟩) <;> exact hw
  rw [hsph]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · refine ((hg a).mono inter_subset_left).congr ?_
    intro w hw
    simp only [loop, show 0 ≤ w.im from hw.2, ↓reduceIte]
  · refine ((hg c).mono inter_subset_left).congr ?_
    intro w hw
    by_cases h0 : 0 ≤ w.im
    · have him : w.im = 0 := le_antisymm hw.2 h0
      simp only [loop, h0, ↓reduceIte]
      refine f_polar_eq hac ?_
      rcases re_eq_of_im_eq_zero hw.1 him with h | h
      · left; rw [h]; ring
      · right; rw [h]; ring
    · simp only [loop, h0, ↓reduceIte]

lemma loop_eq_of_lt {f : SphereMap} {U : Region} (hf : Extended f disc U) {a c : ℝ} {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) (h1 : (1 - w.re) / 2 < 1) : loop f a c w ∈ U :=
  mem_U hf (polar_mem_ball (radius_mem hw).1 h1 _)

lemma eq_neg_one_of_not_lt {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (h1 : ¬ (1 - w.re) / 2 < 1) :
    w = -1 := by
  have hre : w.re = -1 := by have := (radius_mem hw).2; linarith [not_lt.mp h1]
  have him : w.im = 0 := by
    have h := re_sq_add_im_sq hw
    rw [hre] at h
    nlinarith [sq_nonneg w.im]
  exact Complex.ext (by simp [hre]) (by simp [him])

lemma loop_neg_one (f : SphereMap) (a c : ℝ) : loop f a c (-1) = f (cpt a) := by
  simp only [loop, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
    le_refl, ↓reduceIte]
  rw [show (1 - -1 : ℝ) / 2 = 1 by norm_num, pt_polar_one]

lemma loop_one (f : SphereMap) (a c : ℝ) : loop f a c 1 = f (pt 0) := by
  simp only [loop, Complex.one_re, Complex.one_im, le_refl, ↓reduceIte, sub_self, zero_div,
    polar_zero]

lemma injOn_loop {f : SphereMap} {U : Region} (hf : Extended f disc U) {a c : ℝ} (hac' : a < c)
    (hca : c < a + 2 * π) : InjOn (loop f a c) (sphere 0 1) := by
  have hpU := bdry_notMem hf a
  intro w1 hw1 w2 hw2 he
  by_cases h1 : (1 - w1.re) / 2 < 1
  · by_cases h2 : (1 - w2.re) / 2 < 1
    · have hp := pt_injective (hf.1.2.2.1.injOn
        (pt_mem_disc (polar_mem_ball (radius_mem hw1).1 h1 _))
        (pt_mem_disc (polar_mem_ball (radius_mem hw2).1 h2 _)) he)
      have hsq1 := re_sq_add_im_sq hw1
      have hsq2 := re_sq_add_im_sq hw2
      rcases eq_or_lt_of_le (radius_mem hw1).1 with h0 | h0
      · have hn := congrArg norm hp
        rw [norm_polar (radius_mem hw1).1, norm_polar (radius_mem hw2).1, ← h0] at hn
        have hre1 : w1.re = 1 := by linarith
        have hre2 : w2.re = 1 := by linarith
        have him1 : w1.im = 0 := by rw [hre1] at hsq1; nlinarith [sq_nonneg w1.im]
        have him2 : w2.im = 0 := by rw [hre2] at hsq2; nlinarith [sq_nonneg w2.im]
        exact Complex.ext (by rw [hre1, hre2]) (by rw [him1, him2])
      · have hbd : ∀ x y : ℝ, (x = a ∨ x = c) → (y = a ∨ y = c) → x - y < 2 * π := by
          rintro x y (rfl | rfl) (rfl | rfl) <;> linarith [Real.pi_pos]
        have hθ := fun x : ℝ => (show (if 0 ≤ x then a else c) = a ∨ (if 0 ≤ x then a else c) = c by
          split_ifs <;> simp)
        obtain ⟨hr, ht⟩ := polar_inj h0 (radius_mem hw2).1 hp (hbd _ _ (hθ _) (hθ _))
          (hbd _ _ (hθ _) (hθ _))
        have hre : w1.re = w2.re := by linarith
        have hsgn : (0 ≤ w1.im ↔ 0 ≤ w2.im) := by
          constructor
          · intro h
            by_contra h'
            simp only [h, h', ↓reduceIte] at ht
            linarith
          · intro h
            by_contra h'
            simp only [h, h', ↓reduceIte] at ht
            linarith
        have hsq : w1.im ^ 2 = w2.im ^ 2 := by rw [hre] at hsq1; linarith
        have him : w1.im = w2.im := by
          rcases le_total 0 w1.im with h | h
          · have h' := hsgn.mp h
            nlinarith [sq_nonneg (w1.im - w2.im), sq_nonneg (w1.im + w2.im)]
          · have h' : w2.im ≤ 0 := by
              by_contra hc
              push Not at hc
              have := hsgn.mpr hc.le
              have : w1.im = 0 := le_antisymm h this
              rw [this] at hsq
              nlinarith
            nlinarith [sq_nonneg (w1.im - w2.im), sq_nonneg (w1.im + w2.im)]
        exact Complex.ext hre him
    · exfalso
      rw [eq_neg_one_of_not_lt hw2 h2, loop_neg_one] at he
      exact hpU (he ▸ loop_eq_of_lt hf hw1 h1)
  · by_cases h2 : (1 - w2.re) / 2 < 1
    · exfalso
      rw [eq_neg_one_of_not_lt hw1 h1, loop_neg_one] at he
      exact hpU (he.symm ▸ loop_eq_of_lt hf hw2 h2)
    · rw [eq_neg_one_of_not_lt hw1 h1, eq_neg_one_of_not_lt hw2 h2]

/-- Values of the loop: `f (cpt a)` or `f` at a point of one of the two radii inside the disc. -/
lemma loop_cases {f : SphereMap} {a c : ℝ} {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    loop f a c w = f (cpt a) ∨ ∃ r, 0 ≤ r ∧ r < 1 ∧
      (loop f a c w = f (pt (polar r a)) ∨ loop f a c w = f (pt (polar r c))) := by
  by_cases h1 : (1 - w.re) / 2 < 1
  · right
    refine ⟨_, (radius_mem hw).1, h1, ?_⟩
    by_cases h0 : 0 ≤ w.im
    · left; simp only [loop, h0, ↓reduceIte]
    · right; simp only [loop, h0, ↓reduceIte]
  · left
    rw [eq_neg_one_of_not_lt hw h1, loop_neg_one]

/-- Every point of the two closed radii is on the loop. -/
lemma mem_loop {f : SphereMap} {a c : ℝ} (hac : f (cpt a) = f (cpt c)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    f (pt (polar r a)) ∈ loop f a c '' sphere 0 1 ∧ f (pt (polar r c)) ∈ loop f a c '' sphere 0 1 := by
  set x := 1 - 2 * r with hx
  have hx1 : -1 ≤ x := by rw [hx]; linarith
  have hx2 : x ≤ 1 := by rw [hx]; linarith
  set s := Real.arccos x with hs
  have hr : (1 - x) / 2 = r := by rw [hx]; ring
  have hre1 : (cis s).re = x := by
    rw [cis, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hx1 hx2]
  have him1 : (cis s).im = √(1 - x ^ 2) := by
    rw [cis, Complex.exp_ofReal_mul_I_im, Real.sin_arccos]
  have hre2 : (cis (-s)).re = x := by
    rw [cis, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos hx1 hx2]
  have him2 : (cis (-s)).im = -√(1 - x ^ 2) := by
    rw [cis, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos]
  have hl1 : loop f a c (cis s) = f (pt (polar r a)) := by
    simp only [loop, hre1, him1, Real.sqrt_nonneg, ↓reduceIte, hr]
  refine ⟨⟨cis s, cis_mem_circle s, hl1⟩, ?_⟩
  by_cases hq : 0 < √(1 - x ^ 2)
  · refine ⟨cis (-s), cis_mem_circle (-s), ?_⟩
    have : ¬ (0 ≤ -√(1 - x ^ 2)) := by linarith
    simp only [loop, hre2, him2, this, ↓reduceIte, hr]
  · refine ⟨cis s, cis_mem_circle s, ?_⟩
    rw [hl1]
    refine f_polar_eq hac ?_
    have hq0 : √(1 - x ^ 2) = 0 := le_antisymm (not_lt.mp hq) (Real.sqrt_nonneg _)
    have h2 : 1 - x ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hq0
    have h3 : (1 - x) * (1 + x) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h | h
    · left; rw [hx] at h; linarith
    · right; rw [hx] at h; linarith

/-! ## Separation by two radii -/

/-- A point of an open sector is not on the loop. -/
lemma not_mem_loop {f : SphereMap} {U : Region} (hf : Extended f disc U) {a c : ℝ} (hac' : a < c)
    (hca : c < a + 2 * π) {w : ℂ} (hw : w ∈ sector a c ∪ sector c (a + 2 * π)) :
    f (pt w) ∉ loop f a c '' sphere 0 1 := by
  rintro ⟨v, hv, hvw⟩
  have hwb : w ∈ ball (0 : ℂ) 1 := by
    rcases hw with h | h <;> exact sector_subset_ball _ _ h
  have hfw := mem_U hf hwb
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ : ∃ x ∈ Ioo (0 : ℝ) 1 ×ˢ (Ioo a c ∪ Ioo c (a + 2 * π)),
      polar x.1 x.2 = w := by
    rcases hw with ⟨x, ⟨h1, h2⟩, h⟩ | ⟨x, ⟨h1, h2⟩, h⟩
    · exact ⟨x, ⟨h1, Or.inl h2⟩, h⟩
    · exact ⟨x, ⟨h1, Or.inr h2⟩, h⟩
  have hta : a < t ∧ t < a + 2 * π ∧ t ≠ c := by
    rcases ht with ht | ht
    · exact ⟨ht.1, by linarith [ht.2], ht.2.ne⟩
    · exact ⟨by linarith [ht.1], ht.2, ht.1.ne'⟩
  rcases loop_cases (f := f) (a := a) (c := c) hv with h | ⟨r, hr0, hr1, h | h⟩
  · rw [hvw] at h
    exact bdry_notMem hf a (h ▸ hfw)
  · rw [hvw] at h
    have hp := pt_injective (hf.1.2.2.1.injOn (pt_mem_disc hwb)
      (pt_mem_disc (polar_mem_ball hr0 hr1 a)) h)
    have := (polar_inj hs.1 hr0 hp (by linarith) (by linarith)).2
    linarith [hta.1]
  · rw [hvw] at h
    have hp := pt_injective (hf.1.2.2.1.injOn (pt_mem_disc hwb)
      (pt_mem_disc (polar_mem_ball hr0 hr1 c)) h)
    exact hta.2.2 (polar_inj hs.1 hr0 hp (by linarith) (by linarith)).2

/-- **Separation by two radii.** Let `f` uniformize the disc onto `U` with continuous boundary
values, and `a < b < c < d < a + 2π` with `f (cpt a) = f (cpt c)` and
`f (cpt b), f (cpt d) ≠ f (cpt a)`. Then no preconnected set disjoint from `U` and avoiding
`f (cpt a)` contains both `f (cpt b)` and `f (cpt d)`. -/
theorem not_mem_of_separated {f : SphereMap} {U : Region} (hf : Extended f disc U) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π)
    (hac : f (cpt a) = f (cpt c)) (hb : f (cpt b) ≠ f (cpt a)) (hd : f (cpt d) ≠ f (cpt a))
    {C : Set Sph} (hC : IsPreconnected C) (hCU : Disjoint C U) (hpC : f (cpt a) ∉ C)
    (hbC : f (cpt b) ∈ C) : f (cpt d) ∉ C := by
  intro hdC
  have hac' : a < c := by linarith
  have hca : c < a + 2 * π := by linarith
  set J := loop f a c '' sphere (0 : ℂ) 1 with hJdef
  have hJ : ∀ y ∈ J, y = f (cpt a) ∨ y ∈ U := by
    rintro _ ⟨v, hv, rfl⟩
    rcases loop_cases (f := f) (a := a) (c := c) hv with h | ⟨r, hr0, hr1, h | h⟩
    · exact Or.inl h
    · exact Or.inr (h ▸ mem_U hf (polar_mem_ball hr0 hr1 a))
    · exact Or.inr (h ▸ mem_U hf (polar_mem_ball hr0 hr1 c))
  set V1 := f '' (pt '' sector a c) with hV1def
  set V2 := f '' (pt '' sector c (a + 2 * π)) with hV2def
  have hV1J : ∀ y ∈ V1, y ∉ J := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact not_mem_loop hf hac' hca (Or.inl hw)
  have hV2J : ∀ y ∈ V2, y ∉ J := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact not_mem_loop hf hac' hca (Or.inr hw)
  have hpre : ∀ α β : ℝ, IsPreconnected (f '' (pt '' sector α β)) := fun α β =>
    ((isPreconnected_sector α β).image pt OnePoint.continuous_coe.continuousOn).image f
      (hf.1.2.2.2.1.mono (by
        rintro _ ⟨w, hw, rfl⟩
        exact pt_mem_disc (sector_subset_ball _ _ hw)))
  have hz : f (pt (polar (1 / 2) b)) ∉ J :=
    hV1J _ ⟨_, ⟨_, polar_mem_sector ⟨by norm_num, by norm_num⟩ ⟨hab, hbc⟩, rfl⟩, rfl⟩
  obtain ⟨A, B, hA, hB, hAB, hcov, hclA, hclB⟩ :=
    sph_jordan (continuousOn_loop hf hac) (injOn_loop hf hac' hca) hz
  have hsplit : ∀ V : Set Sph, IsPreconnected V → (∀ y ∈ V, y ∉ J) → V ⊆ A ∨ V ⊆ B :=
    fun V hV hVJ => hV.subset_or_subset hA hB hAB (fun y hy => by
      have : y ∈ Jᶜ := hVJ y hy
      rwa [hcov] at this)
  have hdecomp : ∀ y ∈ U, y ∈ V1 ∨ y ∈ V2 ∨ y ∈ J := by
    intro y hy
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.2.2.1.surjOn hy
    by_cases hw0 : w = 0
    · right; right
      rw [hw0, ← loop_one f a c]
      exact mem_image_of_mem _ (by simp)
    obtain ⟨r, hr, t, ht, rfl⟩ := exists_polar hw hw0 a
    rcases lt_trichotomy t c with htc | rfl | htc
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · right; right; exact (mem_loop hac hr.1.le hr.2.le).1
      · left; exact ⟨_, ⟨_, polar_mem_sector hr ⟨hat, htc⟩, rfl⟩, rfl⟩
    · right; right; exact (mem_loop hac hr.1.le hr.2.le).2
    · right; left; exact ⟨_, ⟨_, polar_mem_sector hr ⟨htc, ht.2⟩, rfl⟩, rfl⟩
  have hf0J : f (pt 0) ∈ J := by
    rw [← loop_one f a c]; exact mem_image_of_mem _ (by simp)
  have hf0U : f (pt 0) ∈ U := mem_U hf (mem_ball_self one_pos)
  have hnot : ∀ A' B' : Set Sph, Disjoint A' B' → V1 ⊆ A' → V2 ⊆ A' → J ⊆ closure B' →
      (∀ y ∈ B', y ∉ J) → f (cpt d) ∉ C := by
    intro A' B' hd h1 h2 hcl hBJ _
    obtain ⟨y, hyU, hyB⟩ := mem_closure_iff_nhds.mp (hcl hf0J) U (hf.1.2.1.1.mem_nhds hf0U)
    rcases hdecomp y hyU with h | h | h
    · exact disjoint_left.mp hd (h1 h) hyB
    · exact disjoint_left.mp hd (h2 h) hyB
    · exact hBJ y hyB h
  have hAJ : ∀ y ∈ A, y ∉ J := fun y hy hyJ => by
    have : y ∈ A ∪ B := Or.inl hy
    rw [← hcov] at this; exact this hyJ
  have hBJ : ∀ y ∈ B, y ∉ J := fun y hy hyJ => by
    have : y ∈ A ∪ B := Or.inr hy
    rw [← hcov] at this; exact this hyJ
  have hqb : f (cpt b) ∈ closure V1 := mem_closure_sector hf ⟨hab, hbc⟩
  have hqd : f (cpt d) ∈ closure V2 := mem_closure_sector hf ⟨hcd, hda⟩
  have hqJ : ∀ t, f (cpt t) ≠ f (cpt a) → f (cpt t) ∉ J := fun t ht hJ' =>
    (hJ _ hJ').elim ht (bdry_notMem hf t)
  have hCJ : ∀ y ∈ C, y ∉ J := fun y hy hyJ =>
    (hJ y hyJ).elim (fun h => hpC (h ▸ hy)) (fun h => disjoint_left.mp hCU hy h)
  have final : ∀ A' B' : Set Sph, IsOpen A' → IsOpen B' → Disjoint A' B' →
      (∀ y, y ∉ J → y ∈ A' ∪ B') → V1 ⊆ A' → V2 ⊆ B' → f (cpt d) ∉ C := by
    intro A' B' hA' hB' hdj hcov' h1 h2 _
    have hb' : f (cpt b) ∈ A' := by
      rcases hcov' _ (hqJ b hb) with h | h
      · exact h
      · exact absurd (closure_mono h1 hqb) (disjoint_left.mp (hdj.symm.closure_right hB') h)
    have hd' : f (cpt d) ∈ B' := by
      rcases hcov' _ (hqJ d hd) with h | h
      · exact absurd (closure_mono h2 hqd) (disjoint_left.mp (hdj.closure_right hA') h)
      · exact h
    rcases hC.subset_or_subset hA' hB' hdj (fun y hy => hcov' y (hCJ y hy)) with h | h
    · exact disjoint_left.mp hdj (h hdC) hd'
    · exact disjoint_left.mp hdj hb' (h hbC)
  have hcovAB : ∀ y, y ∉ J → y ∈ A ∪ B := fun y hy => by
    have : y ∈ Jᶜ := hy
    rwa [hcov] at this
  have hcovBA : ∀ y, y ∉ J → y ∈ B ∪ A := fun y hy => by
    rw [union_comm]; exact hcovAB y hy
  rcases hsplit V1 (hpre a c) hV1J with h1 | h1 <;>
    rcases hsplit V2 (hpre c (a + 2 * π)) hV2J with h2 | h2
  · exact hnot A B hAB h1 h2 hclB hBJ hdC
  · exact final A B hA hB hAB hcovAB h1 h2 hdC
  · exact final B A hB hA hAB.symm hcovBA h1 h2 hdC
  · exact hnot B A hAB.symm h1 h2 hclA hAJ hdC

/-! ## Clauses 1 and 3 of node 1.4 -/

/-- **Clause 3**: fibers over distinct points are not interlaced. -/
theorem not_interlaced {f : SphereMap} {U : Region} (hf : Extended f disc U) (p q : Sph)
    (hpq : p ≠ q) : ¬ Interlaced (accesses f p) (accesses f q) := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hda, ha, hc, hb, hd⟩
  have ha' : f (cpt a) = p := ha.2
  have hc' : f (cpt c) = p := hc.2
  have hb' : f (cpt b) = q := hb.2
  have hd' : f (cpt d) = q := hd.2
  have hqp : q ≠ p := hpq.symm
  refine not_mem_of_separated hf hab hbc hcd hda (ha'.trans hc'.symm) (by rw [hb', ha']; exact hqp)
    (by rw [hd', ha']; exact hqp) (C := {q}) isPreconnected_singleton ?_ ?_ ?_ ?_
  · rw [disjoint_singleton_left, ← hb']; exact bdry_notMem hf b
  · rw [ha', mem_singleton_iff]; exact hpq
  · rw [hb']; exact mem_singleton q
  · rw [hd']; exact mem_singleton q

lemma eq_cpt_arg {u : Sph} (hu : u ∈ unitCircle) : cpt (Complex.arg (value u)) = u := by
  obtain ⟨z, hz, rfl⟩ := hu
  exact IGBlueprint.Lib.N1_4.cpt_arg (mem_sphere_zero_iff_norm.mp hz)

/-- **Clause 1**: the number of accesses to `p` is at most the number of components of
`F \ {p}`, when the latter is finite. -/
theorem accesses_le {f : SphereMap} {F U : Region} (hF : IsClosed F) (hU : IsComp Fᶜ U)
    (hf : Extended f disc U) (p : Sph) (hfin : (componentsOf (F \ {p})).Finite) :
    (accesses f p).encard ≤ (componentsOf (F \ {p})).encard := by
  set N := (componentsOf (F \ {p})).ncard with hN
  have hNe : (componentsOf (F \ {p})).encard = N := hfin.cast_ncard_eq.symm
  rw [hNe]
  by_contra hlt
  push Not at hlt
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (accesses f p).encard := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hlt
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_encard_eq hle
  set φ : Sph → ℝ := fun u => Complex.arg (value u) with hφ
  have hTcirc : ∀ u ∈ T, u ∈ unitCircle := fun u hu => (hTsub hu).1
  have hinj : InjOn φ T := by
    intro u hu v hv h
    rw [← eq_cpt_arg (hTcirc u hu), ← eq_cpt_arg (hTcirc v hv)]
    exact congrArg cpt h
  have hΘcard : (φ '' T).encard = ((N + 1 : ℕ) : ℕ∞) := by rw [hinj.encard_image, hTcard]
  have hΘfin : (φ '' T).Finite := finite_of_encard_eq_coe hΘcard
  have hcard : hΘfin.toFinset.card = N + 1 := by
    have := hΘfin.encard_eq_coe_toFinset_card
    rw [hΘcard] at this
    exact_mod_cast this.symm
  set θ := hΘfin.toFinset.orderEmbOfFin hcard with hθdef
  have hθmem : ∀ i, θ i ∈ φ '' T := fun i => by
    have := hΘfin.toFinset.orderEmbOfFin_mem hcard i
    rwa [Finite.mem_toFinset] at this
  have hθp : ∀ i, f (cpt (θ i)) = p := by
    intro i
    obtain ⟨u, hu, hue⟩ := hθmem i
    rw [← hue, eq_cpt_arg (hTcirc u hu)]
    exact (hTsub hu).2
  have hθb : ∀ i, -π < θ i ∧ θ i ≤ π := by
    intro i
    obtain ⟨u, -, hue⟩ := hθmem i
    rw [← hue]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hθmono : StrictMono θ := θ.strictMono
  set next : Fin (N + 1) → ℝ := fun j =>
    if h : (j : ℕ) + 1 < N + 1 then θ ⟨j + 1, h⟩ else θ 0 + 2 * π with hnext
  have hnext_gt : ∀ j, θ j < next j := by
    intro j
    simp only [hnext]
    split_ifs with h
    · exact hθmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    · linarith [(hθb j).2, (hθb 0).1, Real.pi_pos]
  have hnext_p : ∀ j, f (cpt (next j)) = p := by
    intro j
    simp only [hnext]
    split_ifs with h
    · exact hθp _
    · rw [IGBlueprint.Lib.N1_4.cpt_add_two_pi]; exact hθp 0
  have hnext_le : ∀ j, next j ≤ θ 0 + 2 * π := by
    intro j
    simp only [hnext]
    split_ifs with h
    · linarith [(hθb ⟨(j : ℕ) + 1, h⟩).2, (hθb 0).1, Real.pi_pos]
    · exact le_rfl
  have hnext_mono : ∀ j l : Fin (N + 1), j < l → next j ≤ θ l := by
    intro j l hjl
    have h : (j : ℕ) + 1 < N + 1 := by have := l.2; omega
    simp only [hnext, h, ↓reduceDIte]
    exact hθmono.monotone (Fin.mk_le_mk.mpr (by omega))
  have hex : ∀ j, ∃ t ∈ Ioo (θ j) (next j), f (cpt t) ≠ p := by
    intro j
    have := not_const_on_arc hf (hnext_gt j) p
    push Not at this
    exact this
  choose t ht htp using hex
  have hqF : ∀ j, f (cpt (t j)) ∈ F \ {p} := fun j =>
    ⟨mapsTo_of_isComp hF hU hf (cpt_mem_unitCircle _), htp j⟩
  set Φ : Fin (N + 1) → Set Sph := fun j => connectedComponentIn (F \ {p}) (f (cpt (t j)))
  have hFU : Disjoint F U := by
    rw [disjoint_right]
    intro x hx
    exact isComp_subset hU hx
  have hsep : ∀ j l : Fin (N + 1), j < l → Φ j ≠ Φ l := by
    intro j l hjl he
    have hlC : f (cpt (t l)) ∈ Φ j := by
      rw [he]; exact mem_connectedComponentIn (hqF l)
    refine not_mem_of_separated hf (ht j).1 (ht j).2 (lt_of_le_of_lt (hnext_mono j l hjl) (ht l).1)
      ?_ ((hθp j).trans (hnext_p j).symm) (by rw [hθp j]; exact htp j)
      (by rw [hθp j]; exact htp l) (C := Φ j) isPreconnected_connectedComponentIn ?_ ?_
      (mem_connectedComponentIn (hqF j)) hlC
    · have h1 := (ht l).2
      have h2 := hnext_le l
      have h3 : θ 0 ≤ θ j := hθmono.monotone (Fin.zero_le _)
      linarith
    · exact hFU.mono_left ((connectedComponentIn_subset _ _).trans sdiff_subset)
    · rw [hθp j]
      intro hp
      exact (connectedComponentIn_subset _ _ hp).2 rfl
  have hΦinj : Injective Φ := by
    intro j l he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hsep j l h he
    · exact hsep l j h he.symm
  have hrange : range Φ ⊆ componentsOf (F \ {p}) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, hqF j, rfl⟩
  have h1 := encard_le_encard hrange
  rw [hΦinj.encard_range, hNe] at h1
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  norm_cast at h1
  omega

end IGBlueprint.Lib.SectorSeparation
