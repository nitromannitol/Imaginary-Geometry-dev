import IGBlueprint.Lib.N29_5FinOrd

/-!
# Node 29.5: the components of the open region between two ordered lines

A `Cell` is a pair of parameter intervals of the two lines between two consecutive contacts. Its two
arcs form a Jordan curve in diamond coordinates, whose inside is a component of the open gap
(`Cell.comp_eq`), and every component arises in this way (`exists_cell`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1

/-- The open gap between two lines. -/
def Gap (f g : ℝ → ℂ) : Set ℂ := upSet f ∩ downSet g

/-- Two parameter intervals between consecutive contacts. -/
structure Cell (f g : ℝ → ℂ) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  s0 : 0 ≤ s₀
  slt : s₀ < s₁
  s1 : s₁ ≤ 1
  t0 : 0 ≤ t₀
  tlt : t₀ < t₁
  t1 : t₁ ≤ 1
  opening : lineArc f s₀ = lineArc g t₀
  closing : lineArc f s₁ = lineArc g t₁
  free : ∀ s ∈ Ioo s₀ s₁, ∀ t ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g t

/-- The boundary curve of a cell. -/
def loop (f g : ℝ → ℂ) (s₀ s₁ t₀ t₁ : ℝ) : Set ℂ := lineArc f '' Icc s₀ s₁ ∪ lineArc g '' Icc t₀ t₁

/-- A piece of a path on the unit interval. -/
def sub (u : ℝ → ℂ) (a b t : ℝ) : ℂ := u (a + (b - a) * t)

theorem sub_param {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * t ∈ Icc a b := by
  constructor <;> nlinarith [ht.1, ht.2]

theorem sub_image {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) : arc (sub u a b) = u '' Icc a b := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, sub_param hab ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rcases hab.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [sub, le_antisymm hs.2 hs.1]; simp⟩
    · refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 h).le,
        (div_le_one (sub_pos.2 h)).2 (sub_le_sub_right hs.2 _)⟩, ?_⟩
      rw [sub, mul_div_cancel₀ _ (sub_pos.2 h).ne', add_sub_cancel]

theorem isArcFrom_sub {u : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn u (Icc a b))
    (hi : InjOn u (Icc a b)) : IsArcFrom (sub u a b) (u a) (u b) := by
  refine ⟨hc.comp (by fun_prop) fun t ht => sub_param hab.le ht, fun s hs t ht h => ?_, by simp [sub],
    by simp [sub]⟩
  have := hi (sub_param hab.le hs) (sub_param hab.le ht) h
  have h2 := (sub_pos.2 hab).ne'
  have h3 : (b - a) * s = (b - a) * t := by linarith
  exact mul_left_cancel₀ h2 h3

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

namespace Cell

variable (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g)

include h in
theorem sIcc : Icc s₀ s₁ ⊆ Icc 0 1 := Icc_subset_Icc h.s0 h.s1

include h in
theorem tIcc : Icc t₀ t₁ ⊆ Icc 0 1 := Icc_subset_Icc h.t0 h.t1

include h in
theorem s0I : s₀ ∈ Icc (0 : ℝ) 1 := h.sIcc (left_mem_Icc.2 h.slt.le)

include h in
theorem s1I : s₁ ∈ Icc (0 : ℝ) 1 := h.sIcc (right_mem_Icc.2 h.slt.le)

include h in
theorem t0I : t₀ ∈ Icc (0 : ℝ) 1 := h.tIcc (left_mem_Icc.2 h.tlt.le)

include h in
theorem t1I : t₁ ∈ Icc (0 : ℝ) 1 := h.tIcc (right_mem_Icc.2 h.tlt.le)

include h hf hg in
theorem jordan : LQGMetric.JordanMap.IsJordanCurve (loop f g s₀ s₁ t₀ t₁) := by
  have hu := isArcFrom_sub h.slt ((lineArc_continuousOn hf).mono h.sIcc)
    ((lineArc_injOn hf).mono h.sIcc)
  have hv := isArcFrom_sub h.tlt ((lineArc_continuousOn hg).mono h.tIcc)
    ((lineArc_injOn hg).mono h.tIcc)
  rw [← h.opening, ← h.closing] at hv
  have := isJordanCurve_arc_union hu hv ?_
  · rwa [sub_image h.slt.le, sub_image h.tlt.le] at this
  · rw [sub_image h.slt.le, sub_image h.tlt.le]
    rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩
    rcases hs.1.eq_or_lt with h1 | h1
    · exact Or.inl (by rw [h1])
    rcases hs.2.eq_or_lt with h2 | h2
    · exact Or.inr (by rw [h2]; rfl)
    · exact absurd he.symm (h.free s ⟨h1, h2⟩ t (h.tIcc ht))

include h in
theorem loop_sub : loop f g s₀ s₁ t₀ t₁ ⊆ Diam ∪ {1, -1} := by
  have key : ∀ (k : ℝ → ℂ), ∀ t ∈ Icc (0 : ℝ) 1, lineArc k t ∈ Diam ∪ {1, -1} := by
    intro k t ht
    rcases Icc_cases ht with rfl | rfl | h'
    · rw [lineArc_zero]; exact Or.inr (Or.inr rfl)
    · rw [lineArc_one]; exact Or.inr (Or.inl rfl)
    · exact Or.inl (lineArc_mem h')
  rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact key f s (h.sIcc hs)
  · exact key g s (h.tIcc hs)

include h hf hg hfg in
theorem loop_adm : loop f g s₀ s₁ t₀ t₁ ⊆ Adm f g := by
  rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact arc_mem_Adm hf (Below.refl f) hfg (h.sIcc hs)
  · exact arc_mem_Adm hg hfg (Below.refl g) (h.tIcc hs)

/-- The inside lies in the diamond. -/
theorem in_Diam {J : Set ℂ} (hJ : J ⊆ Diam ∪ {1, -1}) : jordanIn J ⊆ Diam := by
  intro w hw
  by_contra hwD
  set S : Set ℂ := (fun t : ℝ => (t : ℂ) * w) '' Ici 1 with hS
  have hSc : IsPreconnected S :=
    isPreconnected_Ici.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hwD (show |(0 : ℂ).re| + |(0 : ℂ).im| < 1 by simp)
  have hSu : ¬ IsBounded S := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    have hp := norm_pos_iff.2 hw0
    have h1 := hC _ ⟨max 1 ((|C| + 1) / ‖w‖), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : (|C| + 1) / ‖w‖ ≤ |max 1 ((|C| + 1) / ‖w‖)| := (le_max_right _ _).trans (le_abs_self _)
    rw [div_le_iff₀ hp] at h2
    linarith [le_abs_self C]
  have hSJ : Disjoint S J := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hJt
    have ht1 : (1 : ℝ) ≤ t := ht
    have hn := Diam_smul hwD ht1
    have hreal : ∀ ε : ℝ, |ε| = 1 → (t : ℂ) * w = (ε : ℂ) → False := by
      intro ε hε he
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht1).ne'
      have hwr : w = ((ε / t : ℝ) : ℂ) := by
        push_cast; rw [← he]; field_simp
      have h3 : 1 ≤ |ε / t| := by
        by_contra h4
        apply hwD
        show |w.re| + |w.im| < 1
        rw [hwr, Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero]
        exact not_le.1 h4
      rw [abs_div, hε, abs_of_pos (zero_lt_one.trans_le ht1), le_div_iff₀ (zero_lt_one.trans_le ht1),
        one_mul] at h3
      have h5 : t = 1 := le_antisymm h3 ht1
      apply hw.1
      simp only [h5, Complex.ofReal_one, one_mul] at hJt
      exact hJt
    rcases hJ hJt with h | h | h
    · exact hn h
    · exact hreal 1 (by simp) (by rw [show (t : ℂ) * w = 1 from h]; simp)
    · exact hreal (-1) (by simp) (by rw [show (t : ℂ) * w = -1 from h]; simp)
  have h1 := InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected hSc hSu hSJ
    (⟨1, mem_Ici.2 le_rfl, by simp⟩ : w ∈ S)
  exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hw h1

include h in
theorem inside_Diam : jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ Diam := in_Diam h.loop_sub

/-- A connected set in the diamond reaching an end of the vertical axis lies outside a curve in the
closed region which it misses. -/
theorem outside_of_axis {J S : Set ℂ} (hJ : J ⊆ Diam ∪ {1, -1}) (hS : IsPreconnected S)
    (hSJ : Disjoint S J) {ε : ℝ} (hε : |ε| = 1) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyS : ∀ s ∈ Ico y 1, ((ε * s : ℝ) : ℂ) * Complex.I ∈ S) : S ⊆ jordanOut J := by
  set R : Set ℂ := (fun s : ℝ => ((ε * s : ℝ) : ℂ) * Complex.I) '' Ici y with hR
  have hRc : IsPreconnected R := isPreconnected_Ici.image _
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
  have hc : IsPreconnected (S ∪ R) :=
    hS.union _ (hyS y ⟨le_rfl, hy.2⟩) ⟨y, mem_Ici.2 le_rfl, rfl⟩ hRc
  have hb : ¬ IsBounded (S ∪ R) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset subset_union_right)
    have h := hC _ ⟨max y (|C| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε,
      one_mul] at h
    linarith [le_max_right y (|C| + 1), le_abs_self (max y (|C| + 1)), le_abs_self C]
  refine subset_union_left.trans (InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected hc hb
    (hSJ.union_left ?_))
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ hJs
  have hys : y ≤ s := hs
  rcases lt_or_ge s 1 with h' | h'
  · exact Set.disjoint_left.1 hSJ (hyS s ⟨hs, h'⟩) hJs
  · rcases hJ hJs with h | h | h
    · exact I_mul_notMem_Diam (by rw [abs_mul, hε, one_mul]; exact h'.trans (le_abs_self s)) h
    · have := congrArg Complex.re h; simp at this
    · have := congrArg Complex.re h; simp at this

include h hf hg hfg in
/-- **The inside of the boundary curve lies in the open gap.** -/
theorem inside_gap : jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ pk '' Gap f g := by
  have hJ := h.jordan hf hg
  have hA := h.loop_adm hf hg hfg
  obtain ⟨y₁, hy₁, hy₁S⟩ := exists_top hg
  obtain ⟨y₂, hy₂, hy₂S⟩ := exists_bot hf
  have o1 := outside_of_axis h.loop_sub (image_preconnected hg.sides'.2.2.2.2.1)
    (Set.disjoint_left.2 fun w hw hwJ => (hA hwJ).2.1 hw) (ε := 1) (by simp) hy₁
    (fun s hs => by rw [one_mul]; exact hy₁S s hs)
  have o2 := outside_of_axis h.loop_sub (image_preconnected hf.sides'.2.2.2.2.2.1)
    (Set.disjoint_left.2 fun w hw hwJ => (hA hwJ).2.2 hw) (ε := -1) (by simp) hy₂
    (fun s hs => by rw [neg_one_mul]; exact hy₂S s hs)
  have hop := InteractingSLE.WangWu.isOpen_jordanIn hJ
  have hdj := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut (loop f g s₀ s₁ t₀ t₁)
  intro w hw
  obtain ⟨z, rfl⟩ : w ∈ range pk := range_pk ▸ h.inside_Diam hw
  have key : ∀ S : Set ℂ, pk '' S ⊆ jordanOut (loop f g s₀ s₁ t₀ t₁) → z ∉ closure S := by
    intro S hS hz
    obtain ⟨z', hz'1, hz'2⟩ := mem_closure_iff.1 hz _ (hop.preimage continuous_pk) hw
    exact Set.disjoint_left.1 hdj hz'1 (hS ⟨z', hz'2, rfl⟩)
  refine ⟨z, ⟨?_, ?_⟩, rfl⟩
  · by_contra hz
    exact key _ o2 ((mem_closure_downSet hf).2 hz)
  · by_contra hz
    exact key _ o1 ((mem_closure_upSet hg).2 hz)

include h in
theorem gap_off_loop (hf : ProperLine f) (hg : ProperLine g) {z : ℂ} (hz : z ∈ Gap f g) :
    pk z ∉ loop f g s₀ s₁ t₀ t₁ := by
  rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
  · have h1 := mem_Ioo_of_Diam (h.sIcc hs) (he ▸ pk_mem z)
    rw [lineArc_mid h1] at he
    exact (range_notMem_sides hf _).1 (pk_injective he ▸ hz.1)
  · have h1 := mem_Ioo_of_Diam (h.tIcc hs) (he ▸ pk_mem z)
    rw [lineArc_mid h1] at he
    exact (range_notMem_sides hg _).2 (pk_injective he ▸ hz.2)

include h hf hg hfg in
/-- **The inside of a cell is a component of the gap.** -/
theorem comp_eq {z : ℂ} (hz : pk z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁)) :
    connectedComponentIn (Gap f g) z = pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁) := by
  have hJ := h.jordan hf hg
  have hsub : pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ Gap f g := fun w hw =>
    pk_image_iff.1 (h.inside_gap hf hg hfg hw)
  refine Subset.antisymm (fun w hw => ?_) ?_
  · have h1 : IsPreconnected (pk '' connectedComponentIn (Gap f g) z) :=
      image_preconnected isPreconnected_connectedComponentIn
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ h1 (Set.disjoint_left.2 ?_)
      ⟨pk z, ⟨z, mem_connectedComponentIn (hsub hz), rfl⟩, hz⟩ ⟨w, hw, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h.gap_off_loop hf hg (connectedComponentIn_subset _ _ hx)
  · have h1 : pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁) = unpk '' jordanIn (loop f g s₀ s₁ t₀ t₁) := by
      ext w
      constructor
      · intro hw; exact ⟨pk w, hw, unpk_pk w⟩
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage, pk_unpk (h.inside_Diam hx)]; exact hx
    have h2 : IsPreconnected (pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
      rw [h1]
      exact (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).image _
        (continuousOn_unpk.mono h.inside_Diam)
    exact h2.subset_connectedComponentIn hz hsub

end Cell

/-! ### Existence -/

/-- **Every point of the gap lies in a cell**, and the boundary turns once around it. -/
theorem exists_cell (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {z : ℂ}
    (hz : z ∈ Gap f g) : ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧
      pk z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) ∧
      2 * Real.pi ≤ (turn (lineArc f) s₀ s₁ (pk z) - turn (lineArc g) t₀ t₁ (pk z)).im := by
  set u := lineArc f with hu
  set v := lineArc g with hv
  have huc : ContinuousOn u (Icc 0 1) := lineArc_continuousOn hf
  have hvc : ContinuousOn v (Icc 0 1) := lineArc_continuousOn hg
  have hui : InjOn u (Icc 0 1) := lineArc_injOn hf
  have hvi : InjOn v (Icc 0 1) := lineArc_injOn hg
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have offU : ∀ t ∈ Icc (0 : ℝ) 1, u t ∉ pk '' upSet f := fun t ht =>
    (arc_mem_Adm hf (Below.refl f) (Below.refl f) ht).2.1
  have offV : ∀ t ∈ Icc (0 : ℝ) 1, v t ∉ pk '' downSet g := fun t ht =>
    (arc_mem_Adm hg (Below.refl g) (Below.refl g) ht).2.2
  have hz1 : pk z ∈ pk '' upSet f := ⟨z, hz.1, rfl⟩
  have hz2 : pk z ∈ pk '' downSet g := ⟨z, hz.2, rfl⟩
  have offu : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ pk z := fun t ht h => offU t ht (h ▸ hz1)
  have offv : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ pk z := fun t ht h => offV t ht (h ▸ hz2)
  obtain ⟨L, hL⟩ := exists_liftOn zero_le_one huc offu
  obtain ⟨M, hM⟩ := exists_liftOn zero_le_one hvc offv
  obtain ⟨y₁, hy₁, hy₁S⟩ := exists_top hf
  obtain ⟨y₂, hy₂, hy₂S⟩ := exists_bot hg
  have e1 := turn_of_top huc lineArc_zero lineArc_one (fun t ht =>
    (arc_mem_Adm hf (Below.refl f) (Below.refl f) ht).1) (image_preconnected hf.sides'.2.2.2.2.1)
    (image_subset_Diam _) offU hy₁ hy₁S hz1
  have e2 := turn_of_bot hvc lineArc_zero lineArc_one (fun t ht =>
    (arc_mem_Adm hg (Below.refl g) (Below.refl g) ht).1) (image_preconnected hg.sides'.2.2.2.2.2.1)
    (image_subset_Diam _) offV hy₂ hy₂S hz2
  have e3 := turn_bot_sub_top (Diam_subset_ball (pk_mem z))
  rw [← e1, ← e2, hL.turn_eq zero_le_one, hM.turn_eq zero_le_one] at e3
  -- the index function on contacts
  set n : ℝ × ℝ → ℝ := fun p => ((L p.1 - L 0) - (M p.2 - M 0)).im with hn
  set K : Set (ℝ × ℝ) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ u p.1 = v p.2} with hK
  have hIc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hu2 : ContinuousOn (fun p : ℝ × ℝ => u p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    huc.comp continuous_fst.continuousOn fun p hp => hp.1
  have hv2 : ContinuousOn (fun p : ℝ × ℝ => v p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hvc.comp continuous_snd.continuousOn fun p hp => hp.2
  have hKc : IsCompact K := by
    have h1 : IsClosed ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (fun p : ℝ × ℝ => (u p.1, v p.2)) ⁻¹' {q : ℂ × ℂ | q.1 = q.2}) :=
      (hu2.prodMk hv2).preimage_isClosed_of_isClosed hIc.isClosed (isClosed_eq continuous_fst continuous_snd)
    exact hIc.of_isClosed_subset h1 fun p hp => hp.1
  have hnc : ContinuousOn n K := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => L p.1) K :=
      hL.1.comp continuous_fst.continuousOn fun p hp => hp.1.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => M p.2) K :=
      hM.1.comp continuous_snd.continuousOn fun p hp => hp.1.2
    exact Complex.continuous_im.comp_continuousOn
      ((h1.sub continuousOn_const).sub (h2.sub continuousOn_const))
  have hnZ : ∀ p ∈ K, ∃ k : ℤ, n p = k * (2 * Real.pi) := by
    intro p hp
    have h1 : Complex.exp ((L p.1 - L 0) - (M p.2 - M 0)) = 1 := by
      have a1 := hL.2 _ hp.1.1
      have a2 := hL.2 _ h01
      have b1 := hM.2 _ hp.1.2
      have b2 := hM.2 _ h01
      have c1 : v p.2 - pk z ≠ 0 := sub_ne_zero.2 (offv _ hp.1.2)
      have c2 : u 0 - pk z ≠ 0 := sub_ne_zero.2 (offu _ h01)
      have c3 : v 0 = u 0 := by rw [hu, hv, lineArc_zero, lineArc_zero]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, a1, a2, b1, b2, hp.2, c3]
      field_simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨k, ?_⟩
    show ((L p.1 - L 0) - (M p.2 - M 0)).im = _
    rw [hk]
    simp
  have hpi := Real.pi_pos
  -- first contact at which the index is positive
  set K₁ : Set (ℝ × ℝ) := K ∩ n ⁻¹' Ici (2 * Real.pi) with hK₁
  have hK₁c : IsCompact K₁ := hKc.of_isClosed_subset
    (hnc.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici) inter_subset_left
  have h1K₁ : ((1 : ℝ), (1 : ℝ)) ∈ K₁ := by
    refine ⟨⟨⟨h11, h11⟩, by show u 1 = v 1; rw [hu, hv, lineArc_one, lineArc_one]⟩, ?_⟩
    show 2 * Real.pi ≤ ((L 1 - L 0) - (M 1 - M 0)).im
    rw [e3]; simp
  obtain ⟨⟨s₁, t₁⟩, hp₁, hmin⟩ := hK₁c.exists_isMinOn ⟨_, h1K₁⟩ continuous_fst.continuousOn
  have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := hp₁.1.1.1
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := hp₁.1.1.2
  have hc₁ : u s₁ = v t₁ := hp₁.1.2
  set K₀ : Set (ℝ × ℝ) := K ∩ (n ⁻¹' Iic 0) ∩ {p | p.1 ≤ s₁} with hK₀
  have hK₀c : IsCompact K₀ := (hKc.of_isClosed_subset
    (hnc.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic) inter_subset_left).inter_right
      (isClosed_le continuous_fst continuous_const)
  have h0K₀ : ((0 : ℝ), (0 : ℝ)) ∈ K₀ := by
    refine ⟨⟨⟨⟨h01, h01⟩, by show u 0 = v 0; rw [hu, hv, lineArc_zero, lineArc_zero]⟩, ?_⟩, hs₁.1⟩
    show ((L 0 - L 0) - (M 0 - M 0)).im ≤ 0
    simp
  obtain ⟨⟨s₀, t₀⟩, hp₀, hmax⟩ := hK₀c.exists_isMaxOn ⟨_, h0K₀⟩ continuous_fst.continuousOn
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := hp₀.1.1.1.1
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := hp₀.1.1.1.2
  have hc₀ : u s₀ = v t₀ := hp₀.1.1.2
  have hn₀ : n (s₀, t₀) ≤ 0 := hp₀.1.2
  have hn₁ : 2 * Real.pi ≤ n (s₁, t₁) := hp₁.2
  have hslt : s₀ < s₁ := by
    refine lt_of_le_of_ne hp₀.2 fun he => ?_
    subst he
    have : t₀ = t₁ := hvi ht₀ ht₁ (hc₀.symm.trans hc₁)
    subst this
    linarith
  have hfree : ∀ s ∈ Ioo s₀ s₁, ∀ t ∈ Icc (0 : ℝ) 1, u s ≠ v t := by
    intro s hs t ht he
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.trans hs.1.le, hs.2.le.trans hs₁.2⟩
    have hpK : (s, t) ∈ K := ⟨⟨hsI, ht⟩, he⟩
    obtain ⟨k, hk⟩ := hnZ _ hpK
    rcases le_or_gt k 0 with h | h
    · have h2 : (s, t) ∈ K₀ := by
        refine ⟨⟨hpK, ?_⟩, hs.2.le⟩
        show n (s, t) ≤ 0
        rw [hk]
        have : (k : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      have h3 : s ≤ s₀ := hmax h2
      exact absurd hs.1 (not_lt.2 h3)
    · have h2 : (s, t) ∈ K₁ := by
        refine ⟨hpK, ?_⟩
        show 2 * Real.pi ≤ n (s, t)
        rw [hk]
        have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith
      have h3 : s₁ ≤ s := hmin h2
      exact absurd hs.2 (not_lt.2 h3)
  have htlt : t₀ < t₁ := contact_lt hf hg hfg hs₀ ht₀ hs₁ ht₁ hc₀ hc₁ hslt
  have hcell : Cell f g s₀ s₁ t₀ t₁ :=
    ⟨hs₀.1, hslt, hs₁.2, ht₀.1, htlt, ht₁.2, hc₀, hc₁, hfree⟩
  have hturn : 2 * Real.pi ≤ (turn u s₀ s₁ (pk z) - turn v t₀ t₁ (pk z)).im := by
    rw [(hL.mono hcell.sIcc).turn_eq hslt.le, (hM.mono hcell.tIcc).turn_eq htlt.le]
    have : (L s₁ - L s₀ - (M t₁ - M t₀)).im = n (s₁, t₁) - n (s₀, t₀) := by
      show _ = ((L s₁ - L 0) - (M t₁ - M 0)).im - ((L s₀ - L 0) - (M t₀ - M 0)).im
      simp only [Complex.sub_im]; ring
    rw [this]
    linarith
  refine ⟨s₀, s₁, t₀, t₁, hcell, ?_, hturn⟩
  have hJ := hcell.jordan hf hg
  refine mem_jordanIn_of_not_mem_jordanOut (hcell.gap_off_loop hf hg hz) fun hout => ?_
  have h1 := turn_eq_of_unbounded hslt.le htlt.le (huc.mono hcell.sIcc) (hvc.mono hcell.tIcc) hc₀ hc₁
    (InteractingSLE.WangWu.isPreconnected_jordanOut hJ)
    (fun t ht h => h.1 (Or.inl ⟨t, ht, rfl⟩)) (fun t ht h => h.1 (Or.inr ⟨t, ht, rfl⟩))
    (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.1 hout
  rw [h1, sub_self, Complex.zero_im] at hturn
  linarith

end IGBlueprint.Lib.N29_5Fin
