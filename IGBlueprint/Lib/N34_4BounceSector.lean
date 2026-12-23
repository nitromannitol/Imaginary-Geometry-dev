import IGBlueprint.Lib.N34_4BounceSide

/-!
# Node 34.4, the sector at a contact with a flat wall

A path from the origin in the closed upper half disc, off a cross arc `α`, and the two halves of the real axis: it
meets at most one half, and one half `β` can be chosen so that the path stays in one side of `α ∪ β`, which does not
reach the other half.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

/-- The half of the real axis on the side `s`, up to the radius `R`. -/
def halfAxis (s R : ℝ) : ℝ → ℂ := fun x => ((s * x * R : ℝ) : ℂ)

variable {R : ℝ} {α c : ℝ → ℂ} {τ b : ℝ}

/-- The side of `α` and of the half axis `s` in which the point `u` lies. -/
def flatSide (R : ℝ) (α : ℝ → ℂ) (s : ℝ) (u : ℂ) : Set ℂ :=
  connectedComponentIn (ball 0 R \ (α '' Icc 0 1 ∪ halfAxis s R '' Icc 0 1)) u

theorem mem_halfAxis {s : ℝ} (hs : s = 1 ∨ s = -1) (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) (h0 : z.im = 0)
    (h : 0 ≤ s * z.re) : z ∈ halfAxis s R '' Icc 0 1 := by
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have h1 : s * z.re ≤ R := by
    refine le_trans (le_abs_self _) ?_
    have : |s| = 1 := by rcases hs with h | h <;> simp [h]
    rw [abs_mul, this, one_mul]
    exact (Complex.abs_re_le_norm z).trans hz
  refine ⟨s * z.re / R, ⟨div_nonneg h hR.le, (div_le_one hR).2 h1⟩, Complex.ext ?_ (by simp [halfAxis, h0])⟩
  simp only [halfAxis, Complex.ofReal_re]
  field_simp
  linear_combination z.re * hs2

/-- **The path stays on one side**, up to its contacts with the half axis `s`. -/
theorem flat_stays {s : ℝ} (hs : s = 1 ∨ s = -1) (hR : 0 < R) (αc : ContinuousOn α (Icc 0 1))
    (cc : ContinuousOn c (Icc τ b)) (cR : ∀ v ∈ Ioc τ b, ‖c v‖ < R) (cu : ∀ v ∈ Ioc τ b, 0 ≤ (c v).im)
    (off : ∀ v ∈ Ioc τ b, c v ∉ α '' Icc 0 1) (side : ∀ v ∈ Ioc τ b, (c v).im = 0 → 0 ≤ s * (c v).re)
    {v₀ : ℝ} (h₀ : v₀ ∈ Ioc τ b) (im₀ : 0 < (c v₀).im) :
    ∀ v ∈ Ioc τ b, (c v ∈ flatSide R α s (c v₀) ∧ 0 < (c v).im) ∨ c v ∈ halfAxis s R '' Icc 0 1 := by
  set A := α '' Icc 0 1 with hA
  have Ac : IsClosed A := (isCompact_Icc.image_of_continuousOn αc).isClosed
  have Ane : A.Nonempty := (nonempty_Icc.2 zero_le_one).image α
  set r : ℝ → ℝ := fun v => min (infDist (c v) A) (R - ‖c v‖) with hr
  have rpos : ∀ v ∈ Ioc τ b, 0 < r v := fun v hv =>
    lt_min ((Ac.notMem_iff_infDist_pos Ane).1 (off v hv)) (sub_pos.2 (cR v hv))
  set B : ℝ → Set ℂ := fun v => ball (c v) (r v) ∩ {z | 0 < z.im} with hB
  have Bpc : ∀ v, IsPreconnected (B v) := fun v =>
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have Bin : ∀ v, B v ⊆ ball 0 R \ (A ∪ halfAxis s R '' Icc 0 1) := by
    rintro v z ⟨hz, him⟩
    rw [mem_ball] at hz
    refine ⟨?_, ?_⟩
    · have h1 := hz.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h1
      have h2 := norm_le_norm_sub_add z (c v)
      rw [mem_ball_zero_iff]
      linarith
    · rintro (h | ⟨x, -, rfl⟩)
      · have h1 := hz.trans_le (min_le_left _ _)
        rw [dist_comm] at h1
        exact absurd (infDist_le_dist_of_mem h) (not_le.2 h1)
      · simp [halfAxis] at him
  have near : ∀ v w : ℝ, v ∈ Ioc τ b → w ∈ Ioc τ b → dist (c w) (c v) < r v → 0 < r w → (B v ∩ B w).Nonempty := by
    intro v w _ hw hvw rw0
    set ε := min (r w) (r v - dist (c w) (c v)) / 2 with hε
    have ε0 : 0 < ε := half_pos (lt_min rw0 (sub_pos.2 hvw))
    have h1 : ε < r w := (half_lt_self (lt_min rw0 (sub_pos.2 hvw))).trans_le (min_le_left _ _)
    have h2 : ε < r v - dist (c w) (c v) :=
      (half_lt_self (lt_min rw0 (sub_pos.2 hvw))).trans_le (min_le_right _ _)
    set z := c w + (ε : ℂ) * Complex.I with hz
    have zim : 0 < z.im := by
      have := cu w hw
      simp [hz]
      linarith
    have zd : dist z (c w) = ε := by
      rw [dist_eq_norm, hz]
      simp [abs_of_pos ε0]
    refine ⟨z, ⟨?_, zim⟩, ⟨?_, zim⟩⟩
    · rw [mem_ball]
      linarith [dist_triangle z (c w) (c v)]
    · rw [mem_ball, zd]; exact h1
  have rc : ContinuousOn r (Ioc τ b) := by
    have c' : ContinuousOn c (Ioc τ b) := cc.mono Ioc_subset_Icc_self
    have h1 : ContinuousOn (fun x => infDist (c x) A) (Ioc τ b) := (continuous_infDist_pt A).comp_continuousOn c'
    have h2 : ContinuousOn (fun x => R - ‖c x‖) (Ioc τ b) := continuousOn_const.sub c'.norm
    exact fun x hx => (h1 x hx).min (h2 x hx)
  have step : ∀ v ∈ Ioc τ b, ∀ᶠ w in 𝓝[Ioc τ b] v, (B v ∩ B w).Nonempty ∧ w ∈ Ioc τ b := by
    intro v hv
    have h1 : ∀ᶠ w in 𝓝[Ioc τ b] v, dist (c w) (c v) < r v :=
      (cc v (Ioc_subset_Icc_self hv)).mono Ioc_subset_Icc_self |>.tendsto.eventually (ball_mem_nhds _ (rpos v hv))
    filter_upwards [h1, self_mem_nhdsWithin] with w hw wI
    exact ⟨near v w hv wI hw (rpos w wI), wI⟩
  set T : ℝ → ℝ → Prop := Relation.ReflTransGen fun v w => (B v ∩ B w).Nonempty ∧ v ∈ Ioc τ b ∧ w ∈ Ioc τ b with hT
  have Tsymm : ∀ v w, T v w → T w v := by
    intro v w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih =>
      exact Relation.ReflTransGen.head ⟨by rw [inter_comm]; exact h2.1, h2.2.2, h2.2.1⟩ ih
  have chain : ∀ v ∈ Ioc τ b, ∀ w ∈ Ioc τ b, T v w := fun v hv w hw =>
    isPreconnected_Ioc.induction₂ T (fun x hx => (step x hx).mono fun y hy =>
      Relation.ReflTransGen.single ⟨hy.1, hx, hy.2⟩) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
      (fun x y _ _ h => Tsymm x y h) hv hw
  have mem : ∀ v ∈ Ioc τ b, 0 < (c v).im → c v ∈ B v := fun v hv h => ⟨mem_ball_self (rpos v hv), h⟩
  have sub : ∀ v w, T v w → B v ⊆ flatSide R α s (c v₀) → B w ⊆ flatSide R α s (c v₀) := by
    intro v w h
    induction h with
    | refl => exact id
    | tail _ hxy ih =>
      intro hv
      obtain ⟨z, zx, zy⟩ := hxy.1
      have h1 := (Bpc _).subset_connectedComponentIn zy (Bin _)
      unfold flatSide at *
      rwa [connectedComponentIn_eq (ih hv zx)]
  have base : B v₀ ⊆ flatSide R α s (c v₀) :=
    (Bpc v₀).subset_connectedComponentIn (mem v₀ h₀ im₀) (Bin v₀)
  intro v hv
  rcases (cu v hv).lt_or_eq with h | h
  · exact Or.inl ⟨sub v₀ v (chain v₀ h₀ v hv) base (mem v hv h), h⟩
  · exact Or.inr (mem_halfAxis hs hR (cR v hv).le h.symm (side v hv h.symm))

/-- A path from `u` in the upper half disc off `α` to a point of the half axis `s`. -/
def Sees (R : ℝ) (α : ℝ → ℂ) (s : ℝ) (u : ℂ) : Prop :=
  ∃ P : ℝ → ℂ, ContinuousOn P (Icc 0 1) ∧ P 0 = u ∧ (∀ v ∈ Ico (0 : ℝ) 1, 0 < (P v).im) ∧
    ((P 1).im = 0 ∧ 0 < s * (P 1).re) ∧ (∀ v ∈ Icc (0 : ℝ) 1, ‖P v‖ < R) ∧ ∀ v ∈ Icc (0 : ℝ) 1, P v ∉ α '' Icc 0 1

theorem not_sees_both (αc : ContinuousOn α (Icc 0 1)) (α0 : α 0 = 0) (α1 : R ≤ ‖α 1‖)
    (αu : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (α x).im) {u : ℂ} (h1 : Sees R α (-1) u) (h2 : Sees R α 1 u) : False := by
  obtain ⟨P, Pc, P0, Pu, P1, PR, Pα⟩ := h1
  obtain ⟨Q, Qc, Q0, Qu, Q1, QR, Qα⟩ := h2
  exact upper_once αc α0 α1 αu Pc Qc (P0.trans Q0.symm) Pu Qu ⟨P1.1, by linarith [P1.2]⟩
    ⟨Q1.1, by linarith [Q1.2]⟩ PR QR Pα Qα

/-- The piece of the path from a time off the axis to the nearest contact is seen. -/
theorem sees_of_hit (cc : ContinuousOn c (Icc τ b)) (cR : ∀ v ∈ Ioc τ b, ‖c v‖ < R)
    (cu : ∀ v ∈ Ioc τ b, 0 ≤ (c v).im) (off : ∀ v ∈ Ioc τ b, c v ∉ α '' Icc 0 1)
    (nz : ∀ v ∈ Ioc τ b, c v ≠ 0) {v₀ v₁ : ℝ} (h₀ : v₀ ∈ Ioc τ b) (h₁ : v₁ ∈ Ioc τ b) (im₀ : 0 < (c v₀).im)
    (im₁ : (c v₁).im = 0) :
    ∃ w ∈ uIcc v₀ v₁, (c w).im = 0 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (c w).re ∧ Sees R α s (c v₀) := by
  have sub : uIcc v₀ v₁ ⊆ Ioc τ b := ordConnected_Ioc.uIcc_subset h₀ h₁
  set m : ℝ → ℝ := fun t => v₀ + t * (v₁ - v₀) with hm
  have mc : Continuous m := by fun_prop
  have min : ∀ t ∈ Icc (0 : ℝ) 1, m t ∈ uIcc v₀ v₁ := fun t ht => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, by simp [hm]⟩
  set Z : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ (c (m t)).im = 0} with hZ
  have m1 : m 1 = v₁ := by simp [hm]
  have m0 : m 0 = v₀ := by simp [hm]
  have cm : ContinuousOn (fun t => c (m t)) (Icc 0 1) :=
    cc.comp mc.continuousOn fun t ht => Ioc_subset_Icc_self (sub (min t ht))
  have Zc : IsClosed Z := (Complex.continuous_im.comp_continuousOn cm).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton
  have Zne : Z.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by rw [m1]; exact im₁⟩
  have Zb : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf Z with ht₀
  have t₀Z : t₀ ∈ Z := Zc.csInf_mem Zne Zb
  have t₀0 : 0 < t₀ := lt_of_le_of_ne t₀Z.1.1 fun h => by
    have := t₀Z.2
    rw [← h, m0] at this
    exact im₀.ne' this
  have le1 : t₀ ≤ 1 := t₀Z.1.2
  have inI : ∀ t ∈ Icc (0 : ℝ) 1, t₀ * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg t₀0.le ht.1, mul_le_one₀ le1 ht.1 ht.2⟩
  set P : ℝ → ℂ := fun t => c (m (t₀ * t)) with hP
  have P1 : P 1 = c (m t₀) := by simp [hP]
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, m (t₀ * t) ∈ Ioc τ b := fun t ht => sub (min _ (inI t ht))
  have w : m t₀ ∈ uIcc v₀ v₁ := min _ t₀Z.1
  have re0 : (c (m t₀)).re ≠ 0 := fun h => nz _ (sub w) (Complex.ext h t₀Z.2)
  obtain ⟨s, hs, hsre⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (c (m t₀)).re := by
    rcases lt_or_gt_of_ne re0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨m t₀, w, t₀Z.2, s, hs, hsre, P, ?_, by simp [hP, m0], fun t ht => ?_, ⟨by rw [P1]; exact t₀Z.2,
    by rw [P1]; exact hsre⟩, fun t ht => cR _ (mem t ht), fun t ht => off _ (mem t ht)⟩
  · exact cm.comp (continuous_const.mul continuous_id).continuousOn inI
  · have hI := inI t ⟨ht.1, ht.2.le⟩
    refine lt_of_le_of_ne (cu _ (mem t ⟨ht.1, ht.2.le⟩)) fun h => ?_
    have : t₀ ≤ t₀ * t := csInf_le Zb ⟨hI, h.symm⟩
    have h2 : t₀ * t < t₀ * 1 := mul_lt_mul_of_pos_left ht.2 t₀0
    linarith

/-- **One half of the wall.** See the head of the file. -/
theorem flat_choice (hR : 0 < R) (αc : ContinuousOn α (Icc 0 1)) (α0 : α 0 = 0) (α1 : R ≤ ‖α 1‖)
    (αu : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (α x).im) (cc : ContinuousOn c (Icc τ b)) (cR : ∀ v ∈ Ioc τ b, ‖c v‖ < R)
    (cu : ∀ v ∈ Ioc τ b, 0 ≤ (c v).im) (off : ∀ v ∈ Ioc τ b, c v ∉ α '' Icc 0 1)
    {v₀ : ℝ} (h₀ : v₀ ∈ Ioc τ b) (im₀ : 0 < (c v₀).im) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ v ∈ Ioc τ b, (c v).im = 0 → 0 ≤ s * (c v).re) ∧ ¬ Sees R α (-s) (c v₀) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have nz : ∀ v ∈ Ioc τ b, c v ≠ 0 := fun v hv h => off v hv ⟨0, h01, α0.trans h.symm⟩
  have both : ∀ u, Sees R α (-1) u → Sees R α 1 u → False := fun u h1 h2 => not_sees_both αc α0 α1 αu h1 h2
  -- the path meets at most one half
  have one : ∀ v ∈ Ioc τ b, ∀ w ∈ Ioc τ b, (c v).im = 0 → (c v).re < 0 → (c w).im = 0 → 0 < (c w).re → False := by
    intro v hv w hw vi vr wi wr
    have sub : uIcc v w ⊆ Ioc τ b := ordConnected_Ioc.uIcc_subset hv hw
    set m : ℝ → ℝ := fun t => v + t * (w - v) with hm
    have mc : Continuous m := by fun_prop
    have m0 : m 0 = v := by simp [hm]
    have m1 : m 1 = w := by simp [hm]
    have min : ∀ t ∈ Icc (0 : ℝ) 1, m t ∈ uIcc v w := fun t ht => by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨t, ht, by simp [hm]⟩
    have cm : ContinuousOn (fun t => c (m t)) (Icc 0 1) :=
      cc.comp mc.continuousOn fun t ht => Ioc_subset_Icc_self (sub (min t ht))
    have cim : ContinuousOn (fun t => (c (m t)).im) (Icc 0 1) := Complex.continuous_im.comp_continuousOn cm
    have cre : ContinuousOn (fun t => (c (m t)).re) (Icc 0 1) := Complex.continuous_re.comp_continuousOn cm
    have nre : ∀ t ∈ Icc (0 : ℝ) 1, (c (m t)).im = 0 → (c (m t)).re ≠ 0 := fun t ht h1 h2 =>
      nz _ (sub (min t ht)) (Complex.ext h2 h1)
    set Z₁ : Set ℝ := Icc 0 1 ∩ (fun t => (c (m t)).im) ⁻¹' {0} ∩ {t | t ∈ Icc (0 : ℝ) 1 ∧ (c (m t)).re ≤ 0} with hZ₁
    have c1 : IsClosed Z₁ := (cim.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).inter
      (cre.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ))))
    have o1 : (0 : ℝ) ∈ Z₁ := ⟨⟨left_mem_Icc.2 zero_le_one, by simp [m0, vi]⟩, left_mem_Icc.2 zero_le_one, by
      rw [m0]; exact vr.le⟩
    have b1 : BddAbove Z₁ := ⟨1, fun t ht => ht.1.1.2⟩
    set tn := sSup Z₁ with htn
    have tnZ : tn ∈ Z₁ := c1.csSup_mem ⟨0, o1⟩ b1
    have tnI : tn ∈ Icc (0 : ℝ) 1 := tnZ.1.1
    have tnim : (c (m tn)).im = 0 := tnZ.1.2
    have tnre : (c (m tn)).re < 0 := lt_of_le_of_ne tnZ.2.2 (nre _ tnI tnim)
    have s1 : Icc tn 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left tnI.1
    set Z₂ : Set ℝ := Icc tn 1 ∩ (fun t => (c (m t)).im) ⁻¹' {0} ∩ {t | t ∈ Icc tn 1 ∧ 0 ≤ (c (m t)).re} with hZ₂
    have c2 : IsClosed Z₂ := ((cim.mono s1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).inter
      ((cre.mono s1).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ))))
    have o2 : (1 : ℝ) ∈ Z₂ := ⟨⟨right_mem_Icc.2 tnI.2, by simp [m1, wi]⟩, right_mem_Icc.2 tnI.2, by
      rw [m1]; exact wr.le⟩
    have b2 : BddBelow Z₂ := ⟨tn, fun t ht => ht.1.1.1⟩
    set tp := sInf Z₂ with htp
    have tpZ : tp ∈ Z₂ := c2.csInf_mem ⟨1, o2⟩ b2
    have tpI : tp ∈ Icc tn 1 := tpZ.1.1
    have tpim : (c (m tp)).im = 0 := tpZ.1.2
    have tpre : 0 < (c (m tp)).re := lt_of_le_of_ne tpZ.2.2 (nre _ (s1 tpI) tpim).symm
    have lt : tn < tp := lt_of_le_of_ne tpI.1 fun h => by
      rw [h] at tnre
      linarith
    have free : ∀ t ∈ Ioo tn tp, (c (m t)).im ≠ 0 := fun t ht h => by
      have tI : t ∈ Icc (0 : ℝ) 1 := ⟨tnI.1.trans ht.1.le, ht.2.le.trans tpI.2⟩
      rcases le_total (c (m t)).re 0 with hr | hr
      · have : t ≤ tn := le_csSup b1 ⟨⟨tI, h⟩, tI, hr⟩
        exact absurd this (not_le.2 ht.1)
      · have h2 : t ∈ Icc tn 1 := ⟨ht.1.le, tI.2⟩
        have : tp ≤ t := csInf_le b2 ⟨⟨h2, h⟩, h2, hr⟩
        exact absurd this (not_le.2 ht.2)
    set tm := (tn + tp) / 2 with htm
    have tmm : tm ∈ Ioo tn tp := ⟨by simp only [htm]; linarith, by simp only [htm]; linarith⟩
    have tmI : tm ∈ Icc (0 : ℝ) 1 := ⟨tnI.1.trans tmm.1.le, tmm.2.le.trans tpI.2⟩
    have mim : 0 < (c (m tm)).im :=
      lt_of_le_of_ne (cu _ (sub (min _ tmI))) (free tm tmm).symm
    -- from the middle of the excursion both halves are seen
    have see : ∀ t₁ ∈ Icc (0 : ℝ) 1, (c (m t₁)).im = 0 → (∀ t ∈ uIcc tm t₁, t = t₁ ∨ t ∈ Ioo tn tp) →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (c (m t₁)).re ∧ Sees R α s (c (m tm)) := by
      intro t₁ ht₁ i1 h1
      obtain ⟨p, hp, pim, s, hs, psre, ps⟩ := sees_of_hit cc cR cu off nz (sub (min _ tmI)) (sub (min _ ht₁)) mim i1
      have img : uIcc (m tm) (m t₁) = m '' uIcc tm t₁ := by
        have : m = (fun x => x + v) ∘ fun t => (w - v) * t := by
          funext t; simp only [hm, Function.comp]; ring
        rw [this, image_comp, image_const_mul_uIcc, image_add_const_uIcc]
        simp
      rw [img] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      rcases h1 t ht with h | h
      · rw [h] at psre
        exact ⟨s, hs, psre, ps⟩
      · exact absurd pim (free t h)
    obtain ⟨s, hs, sre, ss⟩ := see tn tnI tnim fun t ht => by
      rw [uIcc_of_ge tmm.1.le] at ht
      rcases ht.1.lt_or_eq with h | h
      · exact Or.inr ⟨h, ht.2.trans_lt tmm.2⟩
      · exact Or.inl h.symm
    obtain ⟨s', hs', sre', ss'⟩ := see tp (s1 tpI) tpim fun t ht => by
      rw [uIcc_of_le tmm.2.le] at ht
      rcases ht.2.lt_or_eq with h | h
      · exact Or.inr ⟨tmm.1.trans_le ht.1, h⟩
      · exact Or.inl h
    have e : s = -1 := by
      rcases hs with rfl | rfl
      · linarith
      · rfl
    have e' : s' = 1 := by
      rcases hs' with rfl | rfl
      · rfl
      · linarith
    exact both _ (e ▸ ss) (e' ▸ ss')
  by_cases hp : ∃ w ∈ Ioc τ b, (c w).im = 0 ∧ 0 < (c w).re
  · obtain ⟨w, hw, wi, wr⟩ := hp
    refine ⟨1, Or.inl rfl, fun v hv vi => ?_, fun h => ?_⟩
    · rw [one_mul]
      exact not_lt.1 fun vr => one v hv w hw vi vr wi wr
    · obtain ⟨p, hp', pim, s, hs, psre, ps⟩ := sees_of_hit cc cR cu off nz h₀ hw im₀ wi
      rcases hs with rfl | rfl
      · exact both _ h ps
      · exact one p (ordConnected_Ioc.uIcc_subset h₀ hw hp') w hw pim (by linarith) wi wr
  by_cases hn : ∃ w ∈ Ioc τ b, (c w).im = 0 ∧ (c w).re < 0
  · obtain ⟨w, hw, wi, wr⟩ := hn
    refine ⟨-1, Or.inr rfl, fun v hv vi => ?_, fun h => ?_⟩
    · have : (c v).re ≤ 0 := not_lt.1 fun vr => hp ⟨v, hv, vi, vr⟩
      linarith
    · rw [neg_neg] at h
      obtain ⟨p, hp', pim, s, hs, psre, ps⟩ := sees_of_hit cc cR cu off nz h₀ hw im₀ wi
      rcases hs with rfl | rfl
      · exact hp ⟨p, ordConnected_Ioc.uIcc_subset h₀ hw hp', pim, by linarith⟩
      · exact both _ ps h
  have zero : ∀ v ∈ Ioc τ b, (c v).im = 0 → False := fun v hv vi => by
    rcases lt_trichotomy (c v).re 0 with h | h | h
    · exact hn ⟨v, hv, vi, h⟩
    · exact nz v hv (Complex.ext h vi)
    · exact hp ⟨v, hv, vi, h⟩
  by_cases h : Sees R α 1 (c v₀)
  · exact ⟨1, Or.inl rfl, fun v hv vi => (zero v hv vi).elim, fun h' => both _ h' h⟩
  · exact ⟨-1, Or.inr rfl, fun v hv vi => (zero v hv vi).elim, by rw [neg_neg]; exact h⟩

end IGBlueprint.Lib.N34_4

namespace IGBlueprint.Lib.N34_4

open Set Filter Topology Metric Function

/-- A side which does not see the other half of the axis lies in the upper half plane. -/
theorem flat_free {R s : ℝ} {α : ℝ → ℂ} {u z : ℂ} (hs : s = 1 ∨ s = -1) (hR : 0 < R)
    (αc : ContinuousOn α (Icc 0 1)) (α0 : α 0 = 0) (um : u ∈ ball 0 R \ (α '' Icc 0 1 ∪ halfAxis s R '' Icc 0 1))
    (ui : 0 < u.im) (no : ¬ Sees R α (-s) u) (hz : z ∈ flatSide R α s u) : 0 < z.im := by
  by_contra zi
  rw [not_lt] at zi
  set F := ball (0 : ℂ) R \ (α '' Icc 0 1 ∪ halfAxis s R '' Icc 0 1) with hF
  have Fo : IsOpen F := by
    refine isOpen_ball.sdiff (IsClosed.union (isCompact_Icc.image_of_continuousOn αc).isClosed ?_)
    exact (isCompact_Icc.image_of_continuousOn (by unfold halfAxis; fun_prop)).isClosed
  have pc : IsPathConnected (connectedComponentIn F u) :=
    (Fo.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 um)
  obtain ⟨p, hp⟩ := pc.joinedIn u (mem_connectedComponentIn um) z hz
  set P : ℝ → ℂ := ⇑p.extend with hP
  have Pc : Continuous P := p.continuous_extend
  have PF : ∀ t, P t ∈ F := fun t => by
    have : P t ∈ range p := by rw [← p.extend_range]; exact mem_range_self t
    obtain ⟨x, hx⟩ := this
    exact hx ▸ connectedComponentIn_subset _ _ (hp x)
  set Z : Set ℝ := Icc 0 1 ∩ {t | (P t).im ≤ 0} with hZ
  have Zc : IsClosed Z := isClosed_Icc.inter (isClosed_le (Complex.continuous_im.comp Pc) continuous_const)
  have Zne : Z.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by
    show (P 1).im ≤ 0
    rw [hP, p.extend_one]
    exact zi⟩
  have Zb : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf Z with ht₀
  have t₀Z : t₀ ∈ Z := Zc.csInf_mem Zne Zb
  have t₀0 : 0 < t₀ := lt_of_le_of_ne t₀Z.1.1 fun h => by
    have h2 : (P t₀).im ≤ 0 := t₀Z.2
    rw [← h, hP, p.extend_zero] at h2
    linarith
  have before : ∀ t ∈ Ico (0 : ℝ) t₀, 0 < (P t).im := fun t ht => by
    by_contra h
    have : t₀ ≤ t := csInf_le Zb ⟨⟨ht.1, ht.2.le.trans t₀Z.1.2⟩, not_lt.1 h⟩
    exact absurd this (not_le.2 ht.2)
  have im0 : (P t₀).im = 0 := by
    refine le_antisymm t₀Z.2 ?_
    have : t₀ ∈ closure (Ico (0 : ℝ) t₀) := by
      rw [closure_Ico t₀0.ne]
      exact right_mem_Icc.2 t₀0.le
    exact le_on_closure (fun t ht => (before t ht).le) continuousOn_const
      (Complex.continuous_im.comp Pc).continuousOn this
  have mF := PF t₀
  have nR : ‖P t₀‖ < R := mem_ball_zero_iff.1 mF.1
  have re0 : (P t₀).re ≠ 0 := fun h => mF.2 (Or.inl ⟨0, left_mem_Icc.2 zero_le_one, by
    rw [α0]; exact (Complex.ext h im0).symm⟩)
  have sre : 0 < -s * (P t₀).re := by
    by_contra h
    refine mF.2 (Or.inr (mem_halfAxis hs hR nR.le im0 ?_))
    linarith [not_lt.1 h]
  have inI : ∀ t ∈ Icc (0 : ℝ) 1, t₀ * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg t₀0.le ht.1, mul_le_one₀ t₀Z.1.2 ht.1 ht.2⟩
  refine no ⟨fun t => P (t₀ * t), (Pc.comp (continuous_const.mul continuous_id)).continuousOn, ?_, fun t ht => ?_,
    ⟨by simp only [mul_one]; exact im0, by simp only [mul_one]; exact sre⟩,
    fun t _ => mem_ball_zero_iff.1 (PF _).1, fun t _ h => (PF _).2 (Or.inl h)⟩
  · simp only [mul_zero, hP, p.extend_zero]
  · refine before _ ⟨mul_nonneg t₀0.le ht.1, ?_⟩
    have := mul_lt_mul_of_pos_left ht.2 t₀0
    rwa [mul_one] at this

end IGBlueprint.Lib.N34_4
