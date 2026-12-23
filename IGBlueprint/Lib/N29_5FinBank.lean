import IGBlueprint.Lib.N29_5FinOrient

/-!
# Node 29.5: the two banks of a cell

`Cell.exists_banks`: in the half plane coordinate of a cell with `0` at the opening and `∞` at the
closing the positive real axis goes to the lower wall and the negative real axis to the upper wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)
open QuantumZipper.CA (cayley cayleyInv)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ} {φ : ℂ → ℂ}

namespace Cell

variable (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g)

include h hf hg in
/-- The two walls meet only at the two ends. -/
theorem walls_inter {w : ℂ} (h1 : w ∈ lineArc f '' Icc s₀ s₁) (h2 : w ∈ lineArc g '' Icc t₀ t₁) :
    w = lineArc f s₀ ∨ w = lineArc f s₁ := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, he⟩ := h2
  rcases hs.1.eq_or_lt with h1 | h1
  · exact Or.inl (by rw [h1])
  rcases hs.2.eq_or_lt with h2 | h2
  · exact Or.inr (by rw [h2])
  · exact absurd he.symm (h.free s ⟨h1, h2⟩ t (h.tIcc ht))

include h hf in
theorem ends_ne : lineArc f s₀ ≠ lineArc f s₁ := fun he => h.slt.ne (lineArc_injOn hf h.s0I h.s1I he)

include h hf in
theorem lower_open {s : ℝ} (hs : s ∈ Ioo s₀ s₁) : lineArc f s ≠ lineArc f s₀ ∧ lineArc f s ≠ lineArc f s₁ :=
  ⟨fun he => hs.1.ne' (lineArc_injOn hf (h.sIcc (Ioo_subset_Icc_self hs)) h.s0I he),
    fun he => hs.2.ne (lineArc_injOn hf (h.sIcc (Ioo_subset_Icc_self hs)) h.s1I he)⟩

include h hg in
theorem upper_open {t : ℝ} (ht : t ∈ Ioo t₀ t₁) : lineArc g t ≠ lineArc f s₀ ∧ lineArc g t ≠ lineArc f s₁ :=
  ⟨fun he => ht.1.ne' (lineArc_injOn hg (h.tIcc (Ioo_subset_Icc_self ht)) h.t0I (he.trans h.opening)),
    fun he => ht.2.ne (lineArc_injOn hg (h.tIcc (Ioo_subset_Icc_self ht)) h.t1I (he.trans h.closing))⟩

theorem mem_open {u : ℝ → ℂ} {a b : ℝ} {w : ℂ} (hw : w ∈ u '' Icc a b) (h0 : w ≠ u a) (h1 : w ≠ u b) :
    w ∈ u '' Ioo a b := by
  obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => h0 (by rw [e]), lt_of_le_of_ne hs.2 fun e => h1 (by rw [e])⟩, rfl⟩

include h hf hg in
/-- **The banks of a cell.** -/
theorem exists_banks (hφ : DiskMap (jordanIn (loop f g s₀ s₁ t₀ t₁)) (loop f g s₀ s₁ t₀ t₁) φ) {z : ℂ}
    (hz : z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁))
    (ht : 2 * Real.pi ≤ (turn (lineArc f) s₀ s₁ z - turn (lineArc g) t₀ t₁ z).im) :
    ∃ (v : ℂ) (a : ℝ), ‖v‖ = 1 ∧ φ (v * cayley a) = lineArc f s₀ ∧ φ v = lineArc f s₁ ∧
      (fun x : ℝ => φ (v * cayley ((x : ℂ) + a))) '' Ioi 0 = lineArc f '' Ioo s₀ s₁ ∧
      (fun x : ℝ => φ (v * cayley ((x : ℂ) + a))) '' Iio 0 = lineArc g '' Ioo t₀ t₁ := by
  have hJ := h.jordan hf hg
  have hpi := Real.pi_pos
  have hD : jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ Diam := h.inside_Diam
  have hinJ : ∀ w ∈ loop f g s₀ s₁ t₀ t₁, w ∉ jordanIn (loop f g s₀ s₁ t₀ t₁) := fun w hw h' => h'.1 hw
  set J := loop f g s₀ s₁ t₀ t₁ with hJd
  set F := lineArc f '' Icc s₀ s₁ with hF
  set G := lineArc g '' Icc t₀ t₁ with hG
  have hJFG : J = F ∪ G := rfl
  have huc := (lineArc_continuousOn hf).mono h.sIcc
  have hvc := (lineArc_continuousOn hg).mono h.tIcc
  have hui := (lineArc_injOn hf).mono h.sIcc
  have hvi := (lineArc_injOn hg).mono h.tIcc
  -- the two marked points of the circle
  obtain ⟨v, hv, hvy⟩ : lineArc f s₁ ∈ φ '' sphere 0 1 := hφ.sphere_eq ▸ h.close_mem
  obtain ⟨s, hs, hsx⟩ : lineArc f s₀ ∈ φ '' sphere 0 1 := hφ.sphere_eq ▸ h.open_mem
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
  have hxy := h.ends_ne hf
  obtain ⟨a, ha⟩ := exists_shift hv1 hs1 (by rintro rfl; exact hxy (hsx.symm.trans hvy))
  have hang : ∀ x : ℝ, φ (v * cayley x) = circ φ v (ang x) := fun x => by rw [cayley_ang]; rfl
  have hP0 : circ φ v 0 = lineArc f s₁ := by rw [← hvy, circ]; simp
  have hPα : circ φ v (ang a) = lineArc f s₀ := by rw [← hang, ha, hsx]
  have hexp : Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    have : (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hP2 : circ φ v (-(2 * Real.pi)) = lineArc f s₁ := by rw [← hvy, circ, hexp, mul_one]
  have hPc := hφ.circ_cont hv1
  have hPJ : ∀ x, circ φ v x ∈ J := fun x => hφ.sphere_eq ▸ ⟨_, circ_mem hv1 x, rfl⟩
  have hPi : InjOn (circ φ v) (Ioc (-(2 * Real.pi)) 0) := by
    intro x hx y hy he
    have h1 := hφ.inj (sphere_subset_closedBall (circ_mem hv1 x))
      (sphere_subset_closedBall (circ_mem hv1 y)) he
    have h2 := mul_left_cancel₀ hv0 h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : x = y + n * (2 * Real.pi) := by
      have h4 : ((x : ℂ)) = ((y + n * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hn]; push_cast; ring
      exact_mod_cast h4
    have h5 : n = 0 := by
      have h6 : (n : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      have h7 : (-1 : ℝ) < n := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      have h8 : n < 1 := by exact_mod_cast h6
      have h9 : -1 < n := by exact_mod_cast h7
      omega
    rw [h3, h5]; simp
  have hα := ang_mem a
  set α := ang a with hαd
  have hPs : ∀ w ∈ J, w ∈ circ φ v '' Ioc (-(2 * Real.pi)) 0 := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ : w ∈ φ '' sphere 0 1 := hφ.sphere_eq ▸ hw
    have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
    by_cases hbv : b = v
    · exact ⟨0, ⟨by linarith, le_rfl⟩, by rw [circ, hbv]; simp⟩
    · obtain ⟨x, hx⟩ := exists_shift hv1 hb1 hbv
      exact ⟨ang x, Ioo_subset_Ioc_self (ang_mem x), by rw [← hang, hx]⟩
  -- the two open arcs of the circle
  have harc : ∀ {p q : ℝ}, (∀ x ∈ Ioo p q, circ φ v x ≠ lineArc f s₀ ∧ circ φ v x ≠ lineArc f s₁) →
      circ φ v '' Ioo p q ⊆ F ∨ circ φ v '' Ioo p q ⊆ G := by
    intro p q hne
    refine isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image _ hPc.continuousOn) F G
      (isCompact_Icc.image_of_continuousOn huc).isClosed
      (isCompact_Icc.image_of_continuousOn hvc).isClosed ?_ ?_
    · rintro _ ⟨x, -, rfl⟩; exact hPJ x
    · rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨x, hx, rfl⟩, h1, h2⟩
      rcases h.walls_inter hf hg h1 h2 with h3 | h3
      · exact (hne x hx).1 h3
      · exact (hne x hx).2 h3
  have hR0 : ∀ x ∈ Ioo α 0, circ φ v x ≠ lineArc f s₀ ∧ circ φ v x ≠ lineArc f s₁ := by
    intro x hx
    have hxI : x ∈ Ioc (-(2 * Real.pi)) 0 := ⟨hα.1.trans hx.1, hx.2.le⟩
    refine ⟨fun he => hx.1.ne' (hPi hxI (Ioo_subset_Ioc_self hα) (he.trans hPα.symm)), fun he => ?_⟩
    exact hx.2.ne (hPi hxI ⟨by linarith, le_rfl⟩ (he.trans hP0.symm))
  have hL0 : ∀ x ∈ Ioo (-(2 * Real.pi)) α, circ φ v x ≠ lineArc f s₀ ∧ circ φ v x ≠ lineArc f s₁ := by
    intro x hx
    have hxI : x ∈ Ioc (-(2 * Real.pi)) 0 := ⟨hx.1, (hx.2.trans hα.2).le⟩
    refine ⟨fun he => hx.2.ne (hPi hxI (Ioo_subset_Ioc_self hα) (he.trans hPα.symm)), fun he => ?_⟩
    exact (hx.2.trans hα.2).ne (hPi hxI ⟨by linarith, le_rfl⟩ (he.trans hP0.symm))
  have hcov : ∀ w ∈ J, w ≠ lineArc f s₀ → w ≠ lineArc f s₁ →
      w ∈ circ φ v '' Ioo α 0 ∨ w ∈ circ φ v '' Ioo (-(2 * Real.pi)) α := by
    intro w hw h0 h1
    obtain ⟨x, hx, rfl⟩ := hPs w hw
    have hx0 : x ≠ 0 := by rintro rfl; exact h1 hP0
    rcases lt_trichotomy x α with h2 | h2 | h2
    · exact Or.inr ⟨x, ⟨hx.1, h2⟩, rfl⟩
    · exact absurd (by rw [h2, hPα]) h0
    · exact Or.inl ⟨x, ⟨h2, lt_of_le_of_ne hx.2 hx0⟩, rfl⟩
  obtain ⟨sm, hsm⟩ := exists_between h.slt
  obtain ⟨tm, htm⟩ := exists_between h.tlt
  have hFm : lineArc f sm ∈ F := ⟨sm, Ioo_subset_Icc_self hsm, rfl⟩
  have hGm : lineArc g tm ∈ G := ⟨tm, Ioo_subset_Icc_self htm, rfl⟩
  have hFm' : lineArc f sm ∉ G := fun h1 => by
    rcases h.walls_inter hf hg hFm h1 with h2 | h2
    · exact (h.lower_open hf hsm).1 h2
    · exact (h.lower_open hf hsm).2 h2
  have hGm' : lineArc g tm ∉ F := fun h1 => by
    rcases h.walls_inter hf hg h1 hGm with h2 | h2
    · exact (h.upper_open hg htm).1 h2
    · exact (h.upper_open hg htm).2 h2
  have hRL : circ φ v '' Ioo α 0 ⊆ F ∧ circ φ v '' Ioo (-(2 * Real.pi)) α ⊆ G := by
    rcases harc hR0 with h1 | h1 <;> rcases harc hL0 with h2 | h2
    · exfalso
      rcases hcov _ (Or.inr hGm) (h.upper_open hg htm).1 (h.upper_open hg htm).2 with h3 | h3
      · exact hGm' (h1 h3)
      · exact hGm' (h2 h3)
    · exact ⟨h1, h2⟩
    · exfalso
      obtain ⟨m, hm, hmt⟩ := hφ.circ_turn hD hv1
      -- the turns of the two walls about the centre
      have hφ0 : φ 0 ∈ jordanIn J := hφ.mem (mem_ball_self one_pos)
      have hoffu : ∀ t ∈ Icc s₀ s₁, lineArc f t ∉ jordanIn J := fun t ht => hinJ _ (Or.inl ⟨t, ht, rfl⟩)
      have hoffv : ∀ t ∈ Icc t₀ t₁, lineArc g t ∉ jordanIn J := fun t ht => hinJ _ (Or.inr ⟨t, ht, rfl⟩)
      have k1 := turn_sub_const h.slt.le h.tlt.le huc hvc h.opening h.closing
        (InteractingSLE.WangWu.isPreconnected_jordanIn hJ) hoffu hoffv hz hφ0
      have hpath : ∀ β : ℝ, Continuous fun t : ℝ => circ φ v (α + (β - α) * t) := fun β =>
        hPc.comp (by fun_prop)
      have k2 : turn (fun t => circ φ v (α + (0 - α) * t)) 0 1 (φ 0) = turn (lineArc g) t₀ t₁ (φ 0) := by
        refine turn_of_image h.tlt.le hvc hvi (hpath 0).continuousOn ?_ ?_ ?_
          fun t ht he => hoffv t ht (he ▸ hφ0)
        · rintro _ ⟨t, ht, rfl⟩
          rcases Icc_cases ht with rfl | rfl | ht'
          · simp only [mul_zero, add_zero]
            rw [hPα, h.opening]; exact ⟨t₀, left_mem_Icc.2 h.tlt.le, rfl⟩
          · simp only [mul_one, add_sub_cancel]
            rw [hP0, h.closing]; exact ⟨t₁, right_mem_Icc.2 h.tlt.le, rfl⟩
          · exact h1 ⟨_, ⟨by nlinarith [ht'.1, hα.2], by nlinarith [ht'.2, hα.2]⟩, rfl⟩
        · simp only [mul_zero, add_zero]; rw [hPα, h.opening]
        · simp only [mul_one, add_sub_cancel]; rw [hP0, h.closing]
      have k3 : turn (fun t => circ φ v (α + (-(2 * Real.pi) - α) * t)) 0 1 (φ 0) =
          turn (lineArc f) s₀ s₁ (φ 0) := by
        refine turn_of_image h.slt.le huc hui (hpath _).continuousOn ?_ ?_ ?_
          fun t ht he => hoffu t ht (he ▸ hφ0)
        · rintro _ ⟨t, ht, rfl⟩
          rcases Icc_cases ht with rfl | rfl | ht'
          · simp only [mul_zero, add_zero]
            rw [hPα]; exact ⟨s₀, left_mem_Icc.2 h.slt.le, rfl⟩
          · simp only [mul_one, add_sub_cancel]
            rw [hP2]; exact ⟨s₁, right_mem_Icc.2 h.slt.le, rfl⟩
          · exact h2 ⟨_, ⟨by nlinarith [ht'.2, hα.1], by nlinarith [ht'.1, hα.1]⟩, rfl⟩
        · simp only [mul_zero, add_zero]; rw [hPα]
        · simp only [mul_one, add_sub_cancel]; rw [hP2]
      rw [k1, ← k2, ← k3, hmt, hmt, hm] at ht
      have k4 : (m 0 - m α + ((-(2 * Real.pi) - α : ℝ) : ℂ) * Complex.I -
          (m 0 - m α + ((0 - α : ℝ) : ℂ) * Complex.I)).im = -(2 * Real.pi) := by
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [k4] at ht
      linarith
    · exfalso
      rcases hcov _ (Or.inl hFm) (h.lower_open hf hsm).1 (h.lower_open hf hsm).2 with h3 | h3
      · exact hFm' (h1 h3)
      · exact hFm' (h2 h3)
  have hcast : ∀ x : ℝ, φ (v * cayley ((x : ℂ) + a)) = circ φ v (ang (x + a)) := fun x => by
    rw [← hang]; push_cast; rfl
  have hr1 : (fun x : ℝ => φ (v * cayley ((x : ℂ) + a))) '' Ioi 0 = circ φ v '' Ioo α 0 := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx : 0 < x := hx
      exact ⟨ang (x + a), ⟨ang_strictMono (by linarith), (ang_mem _).2⟩, (hcast x).symm⟩
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨y, rfl⟩ := exists_ang ⟨hα.1.trans hβ.1, hβ.2⟩
      refine ⟨y - a, sub_pos.2 (ang_strictMono.lt_iff_lt.1 hβ.1), ?_⟩
      simp only [hcast, sub_add_cancel]
  have hr2 : (fun x : ℝ => φ (v * cayley ((x : ℂ) + a))) '' Iio 0 = circ φ v '' Ioo (-(2 * Real.pi)) α := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx : x < 0 := hx
      exact ⟨ang (x + a), ⟨(ang_mem _).1, ang_strictMono (by linarith)⟩, (hcast x).symm⟩
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨y, rfl⟩ := exists_ang ⟨hβ.1, hβ.2.trans hα.2⟩
      refine ⟨y - a, sub_neg.2 (ang_strictMono.lt_iff_lt.1 hβ.2), ?_⟩
      simp only [hcast, sub_add_cancel]
  refine ⟨v, a, hv1, by rw [ha, hsx], hvy, ?_, ?_⟩
  · rw [hr1]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_open (hRL.1 ⟨x, hx, rfl⟩) (hR0 x hx).1 (hR0 x hx).2
    · rintro _ ⟨t, ht, rfl⟩
      have h3 : lineArc f t ∈ F := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      rcases hcov _ (Or.inl h3) (h.lower_open hf ht).1 (h.lower_open hf ht).2 with h4 | h4
      · exact h4
      · rcases h.walls_inter hf hg h3 (hRL.2 h4) with h5 | h5
        · exact absurd h5 (h.lower_open hf ht).1
        · exact absurd h5 (h.lower_open hf ht).2
  · rw [hr2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_open (hRL.2 ⟨x, hx, rfl⟩) (h.opening ▸ (hL0 x hx).1) (h.closing ▸ (hL0 x hx).2)
    · rintro _ ⟨t, ht, rfl⟩
      have h3 : lineArc g t ∈ G := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      rcases hcov _ (Or.inr h3) (h.upper_open hg ht).1 (h.upper_open hg ht).2 with h4 | h4
      · rcases h.walls_inter hf hg (hRL.1 h4) h3 with h5 | h5
        · exact absurd h5 (h.upper_open hg ht).1
        · exact absurd h5 (h.upper_open hg ht).2
      · exact h4

end Cell

end IGBlueprint.Lib.N29_5Fin
