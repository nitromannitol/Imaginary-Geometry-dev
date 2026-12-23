import IGBlueprint.Lib.N63_5FinLne
import IGBlueprint.Lib.N63_5FinLog

/-!
# Node 63.5: a path between two walls does not go back behind the opening of a cell

`no_loop`: a path between the two lines which starts and ends at the opening of a cell and stays behind it has the winding number zero about each
point which has one copy, inside the cell. `next_end`: so a path whose lift about this point is injective goes from the opening to the closing in the
closed cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric Bornology

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {a c : Passage} {s₀ s₁ t₀ t₁ : ℝ}

/-- Two joins on the two sides of a contact cannot meet. -/
theorem To.absurd (H : Str a c) {w : ℂ} {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e : lineArc a.pos s = lineArc c.pos t)
    (h : To a c w (lineArc a.pos s) (-1)) (h' : To a c w (lineArc a.pos s) 1) : False := by
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := h
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := h'
  exact (contact H (v1.union u1 ⟨w, v3, u3⟩) (.inl v4) (.inr u4) (union_subset v2 u2) hs ht e).elim v5 u5

/-- A join may be prolonged. -/
theorem To.ext {w w' q ε : ℂ} (h : To a c w q ε) {U : Set ℂ} (hU : IsPathConnected U) (hA : U ⊆ Adm a.pos c.pos) (h1 : w ∈ U) (h2 : w' ∈ U)
    (hq : q ∉ U) : To a c w' q ε := by
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := h
  exact ⟨U ∪ V, hU.union v1 ⟨w, h1, v3⟩, union_subset hA v2, .inl h2, .inr v4, fun h => h.elim hq v5⟩

section
variable {b : ℝ → ℂ} (hb : Continuous b) (hu : ∀ r, b r ∉ upSet c.pos) (hd : ∀ r, b r ∉ downSet a.pos)
include hb hu hd

/-- A piece of the path. -/
theorem piece {r r' : ℝ} (h : r ≤ r') : IsPathConnected ((pk ∘ b) '' Icc r r') ∧ (pk ∘ b) '' Icc r r' ⊆ Adm a.pos c.pos :=
  ⟨((convex_Icc r r').isPathConnected ⟨r, left_mem_Icc.2 h⟩).image' (continuous_pk.comp hb).continuousOn, by
    rintro _ ⟨t, -, rfl⟩; exact pk_mem_Adm (hu t) (hd t)⟩

/-- The rest of the path, with the end. -/
theorem rest (ht : Tendsto (Complex.re ∘ b) atTop atTop) (r : ℝ) :
    IsPathConnected (insert 1 ((pk ∘ b) '' Ici r)) ∧ insert 1 ((pk ∘ b) '' Ici r) ⊆ Adm a.pos c.pos := by
  refine ⟨?_, insert_subset one_mem_Adm (by rintro _ ⟨t, -, rfl⟩; exact pk_mem_Adm (hu t) (hd t))⟩
  set γ : ℝ → ℂ := fun t => if t < 1 then pk (b (r + t / (1 - t))) else 1 with hγ
  have himg : γ '' Icc 0 1 = insert 1 ((pk ∘ b) '' Ici r) := by
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t < 1
      · right
        refine ⟨r + t / (1 - t), ?_, by simp only [hγ, ite_eq_left h]; rfl⟩
        have : 0 ≤ t / (1 - t) := div_nonneg ht.1 (by linarith)
        show r ≤ _; linarith
      · left; simp only [hγ, ite_eq_right h]
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hγ]⟩
      · have hx' : r ≤ x := hx
        have h1 : 0 < 1 + (x - r) := by linarith
        have h2 : (x - r) / (1 + (x - r)) < 1 := (div_lt_one h1).2 (by linarith)
        refine ⟨(x - r) / (1 + (x - r)), ⟨div_nonneg (by linarith) h1.le, h2.le⟩, ?_⟩
        simp only [hγ, ite_eq_left h2, comp]
        congr 2
        have h3 : 1 - (x - r) / (1 + (x - r)) = 1 / (1 + (x - r)) := by field_simp; ring
        rw [h3]; field_simp; ring
  rw [← himg]
  refine ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩).image' fun t ht' => ?_
  rcases ht'.2.eq_or_lt with rfl | h
  · have h1 : γ 1 = 1 := by simp [hγ]
    rw [← continuousWithinAt_sdiff_self]
    show Tendsto γ _ (𝓝 (γ 1))
    rw [h1]
    have h2 : Tendsto (fun t : ℝ => r + t / (1 - t)) (𝓝[Icc 0 1 \ {1}] 1) atTop := by
      refine tendsto_atTop_add_const_left _ _ ?_
      refine Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) (Tendsto.comp tendsto_inv_nhdsGT_zero ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 1 := lt_of_le_of_ne ht.1.2 ht.2
        show 0 < 1 - t; linarith
    refine (tendsto_pk_right (g := fun t : ℝ => b (r + t / (1 - t))) (ht.comp h2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t < 1 := lt_of_le_of_ne ht.1.2 ht.2
    simp only [hγ, ite_eq_left this]
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => pk (b (r + t / (1 - t)))) t :=
      (continuous_pk.comp hb).continuousAt.comp (continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by
        show 1 - t ≠ 0; linarith)))
    refine h1.congr ?_
    filter_upwards [gt_mem_nhds h] with t ht
    simp only [hγ, ite_eq_left ht]

end

/-- The two sides of a line are unbounded. -/
theorem sides_unb {f : ℝ → ℂ} (h : ProperLine f) : ¬ IsBounded (upSet f) ∧ ¬ IsBounded (downSet f) := by
  have key : ∀ (S : Set ℂ) (Y e : ℝ), (e = 1 ∨ e = -1) → (∀ y : ℝ, Y ≤ e * y → (y : ℂ) * Complex.I ∈ S) → ¬ IsBounded S := by
    intro S Y e he hY hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall 0
    have h1 := hR (hY (e * (|Y| + |R| + 1)) (by
      have : e * (e * (|Y| + |R| + 1)) = |Y| + |R| + 1 := by rcases he with rfl | rfl <;> ring
      rw [this]; linarith [le_abs_self Y, abs_nonneg R]))
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul] at h1
    have h2 : |e| = 1 := by rcases he with rfl | rfl <;> simp
    rw [h2, one_mul, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R, abs_nonneg Y]
  obtain ⟨-, -, -, -, -, -, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := h.sides
  exact ⟨key _ Y 1 (.inl rfl) fun y hy => hY y (by linarith), key _ (-Y') (-1) (.inr rfl) fun y hy => hY' y (by linarith)⟩

section
variable (H : Str a c) (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) {b 𝓁 : ℝ → ℂ} {α : ℂ} (hα : pk α ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁))
  (hi : InjOn Complex.exp (Gap a.pos c.pos)) (ha : ∀ t, Complex.exp (a.pos t) ≠ Complex.exp α) (hc : ∀ t, Complex.exp (c.pos t) ≠ Complex.exp α)
  (hb : Continuous b) (hu : ∀ r, b r ∉ upSet c.pos) (hd : ∀ r, b r ∉ downSet a.pos)
  (h𝓁 : Continuous 𝓁) (he : ∀ r, Complex.exp (𝓁 r) = Complex.exp (b r) - Complex.exp α) (hj : Injective 𝓁)
include H C hα hi ha hc hb hu hd h𝓁 he hj

/-- **No loop behind the opening.** -/
theorem no_loop {r₁ r₂ : ℝ} (hr : r₁ < r₂) (e : b r₁ = b r₂)
    (hl : ∀ r ∈ Icc r₁ r₂, pk (b r) = lineArc a.pos s₀ ∨ To a c (pk (b r)) (lineArc a.pos s₀) (-1)) : False := by
  have hQ : IsCompact (b '' Icc r₁ r₂) := isCompact_Icc.image hb
  -- the points of the cell are not on the path
  have off : ∀ r ∈ Icc r₁ r₂, pk (b r) ∉ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) ∨ pk (b r) = lineArc a.pos s₀ ∨ pk (b r) = lineArc a.pos s₁ :=
    fun r hr => by
      by_contra hn
      push Not at hn
      have h1 := (hl r hr).resolve_left hn.2.1
      exact To.absurd H C.s0I C.t0I C.opening h1 (to_of_mem H C hn.1 hn.2.1 hn.2.2).1
  have h01 : ∀ y ∈ Ioo s₀ s₁, lineArc a.pos y ≠ lineArc a.pos s₀ ∧ lineArc a.pos y ≠ lineArc a.pos s₁ := fun y hy =>
    ⟨fun h => hy.1.ne' (lineArc_injOn H.la (C.sIcc (Ioo_subset_Icc_self hy)) C.s0I h),
      fun h => hy.2.ne (lineArc_injOn H.la (C.sIcc (Ioo_subset_Icc_self hy)) C.s1I h)⟩
  obtain ⟨L, hL, hL'⟩ := hasLog_exp hQ (α := α) fun n => by
    set z := α + n * (2 * Real.pi * Complex.I) with hz
    have ez : Complex.exp z = Complex.exp α := Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩
    have hza : z ∉ range a.pos := by rintro ⟨t, h⟩; exact ha t (h ▸ ez)
    have hzc : z ∉ range c.pos := by rintro ⟨t, h⟩; exact hc t (h ▸ ez)
    by_cases hG : z ∈ Gap a.pos c.pos
    · -- the point in the cell
      obtain ⟨α', hα', e1⟩ := C.inside_gap H.la H.lc H.h1 hα
      have e2 : z = α := hi hG (pk_injective e1 ▸ hα') ez
      rw [e2]
      obtain ⟨y, hy, hjn⟩ := exists_door H.la H.lc C
      have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨C.s0.trans_lt hy.1, hy.2.trans_le C.s1⟩
      set J := jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) ∪ {lineArc a.pos y} with hJ
      have hJp : IsPathConnected J := by
        refine ⟨lineArc a.pos y, .inr rfl, ?_⟩
        rintro w (hw | rfl)
        · exact hjn w hw
        · exact JoinedIn.refl (.inr rfl)
      have hJD : J ⊆ Diam := union_subset (fun w hw => C.inside_Diam hw) (singleton_subset_iff.2 (lineArc_mem hy'))
      have hJ' : IsPreconnected (unpk '' J) := hJp.isConnected.isPreconnected.image _ (continuousOn_unpk.mono hJD)
      have hy2 : a.pos (lt y) ∈ unpk '' J := ⟨_, .inr rfl, by rw [lineArc_mid hy', unpk_pk]⟩
      have hcl : a.pos (lt y) ∈ closure (downSet a.pos) := (H.la.subset_closure_sides ⟨_, rfl⟩).2
      have hD : IsPreconnected (insert (a.pos (lt y)) (downSet a.pos)) :=
        H.la.sides.2.2.2.2.2.1.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
      refine ⟨unpk '' J ∪ insert (a.pos (lt y)) (downSet a.pos), hJ'.union _ hy2 (mem_insert _ _) hD,
        fun h => (sides_unb H.la).2 (h.subset fun w hw => .inr (.inr hw)), ?_, .inl ⟨pk α, .inl hα, unpk_pk _⟩⟩
      refine disjoint_left.2 ?_
      have h2 : ∀ r ∈ Icc r₁ r₂, pk (b r) ∉ J := by
        rintro r hr (h | h)
        · rcases off r hr with h' | h' | h'
          · exact h' (subset_closure h)
          · exact To.off_a H C C.s0I (h' ▸ h)
          · exact To.off_a H C C.s1I (h' ▸ h)
        · have h : pk (b r) = lineArc a.pos y := h
          rcases off r hr with h' | h' | h'
          · refine h' ?_
            rw [h, InteractingSLE.WangWu.closure_jordanIn (H.jor C)]
            exact .inr (.inl ⟨y, Ioo_subset_Icc_self hy, rfl⟩)
          · exact (h01 y hy).1 (h.symm.trans h')
          · exact (h01 y hy).2 (h.symm.trans h')
      rintro _ (⟨w, hw, rfl⟩ | h | h) ⟨r, hr, e3⟩
      · exact h2 r hr (by rw [e3, pk_unpk (hJD hw)]; exact hw)
      · exact h2 r hr (.inr (by rw [e3, h, lineArc_mid hy']; rfl))
      · exact hd r (e3 ▸ h)
    · -- the other points are beyond one of the two lines
      have h1 := H.la.sides'.2.2.2.1.ge (show z ∈ (range a.pos)ᶜ from hza)
      have h2 := H.lc.sides'.2.2.2.1.ge (show z ∈ (range c.pos)ᶜ from hzc)
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · refine ⟨_, H.lc.sides.2.2.2.2.1, (sides_unb H.lc).1, disjoint_left.2 ?_, h2⟩
          rintro _ h ⟨r, -, rfl⟩; exact hu r h
        · exact absurd ⟨h1, h2⟩ hG
      · refine ⟨_, H.la.sides.2.2.2.2.2.1, (sides_unb H.la).2, disjoint_left.2 ?_, h1⟩
        rintro _ h ⟨r, -, rfl⟩; exact hd r h
  have hs : 0 ≤ r₂ - r₁ := by linarith
  have hm : ∀ t ∈ Icc 0 (r₂ - r₁), r₁ + t ∈ Icc r₁ r₂ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := N49_3Fin.lift_const (θ := fun t => 𝓁 (r₁ + t)) (θ' := fun t => L (b (r₁ + t))) hs (h𝓁.comp (continuous_const.add continuous_id)).continuousOn
    (hL.comp (hb.comp (continuous_const.add continuous_id)).continuousOn fun t ht => ⟨_, hm t ht, rfl⟩) (fun t ht => by
      show _ = Complex.exp (L (b (r₁ + t)))
      rw [he, hL' _ ⟨_, hm t ht, rfl⟩]) (right_mem_Icc.2 hs)
  simp only [add_sub_cancel, add_zero] at h3
  rw [e] at h3
  have h4 : 𝓁 r₂ = 𝓁 r₁ := by linear_combination -h3
  exact hr.ne' (hj h4)

/-- **From the opening to the closing in the closed cell.** -/
theorem next_end (hs : s₁ < 1) (ht : Tendsto (Complex.re ∘ b) atTop atTop) {r₀ : ℝ} (h0 : pk (b r₀) = lineArc a.pos s₀) :
    ∃ T ≥ r₀, pk (b T) = lineArc a.pos s₁ ∧ ∀ r ∈ Icc r₀ T, pk (b r) ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
  have hcb : Continuous (pk ∘ b) := continuous_pk.comp hb
  have cl0 : lineArc a.pos s₀ ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [InteractingSLE.WangWu.closure_jordanIn (H.jor C)]; exact .inr (.inl ⟨s₀, left_mem_Icc.2 C.slt.le, rfl⟩)
  have cl1 : lineArc a.pos s₁ ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [InteractingSLE.WangWu.closure_jordanIn (H.jor C)]; exact .inr (.inl ⟨s₁, right_mem_Icc.2 C.slt.le, rfl⟩)
  -- the opening is joined to the first end, the closing to the second one
  have lo : To a c (lineArc a.pos s₀) (lineArc a.pos s₁) (-1) := To.a_lo H C.s0 C.slt C.s1
  have hi' : To a c (lineArc a.pos s₁) (lineArc a.pos s₀) 1 := To.a_hi H C.s1 C.slt C.s0
  -- the first visit of the closing
  obtain ⟨R, hR0, hR⟩ : ∃ R ≥ r₀, pk (b R) = lineArc a.pos s₁ := by
    by_contra hn
    push Not at hn
    obtain ⟨V, v1, v2, v3, v4, v5⟩ := lo
    obtain ⟨u1, u2⟩ := rest hb hu hd ht r₀
    rcases contact H (v1.union u1 ⟨_, v3, .inr ⟨r₀, self_mem_Ici, h0⟩⟩) (.inl v4) (.inr (mem_insert _ _)) (union_subset v2 u2) C.s1I C.t1I C.closing with
      h | h | ⟨r, hr, h⟩
    · exact v5 h
    · exact hs.ne (lineArc_injOn H.la C.s1I ⟨zero_le_one, le_rfl⟩ (h.trans lineArc_one.symm))
    · exact hn r hr h
  have hEc : IsCompact (Icc r₀ R ∩ (pk ∘ b) ⁻¹' {lineArc a.pos s₁}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hcb)
  obtain ⟨T, ⟨hT1, hT2⟩, hmin⟩ := hEc.exists_isLeast ⟨R, right_mem_Icc.2 hR0, hR⟩
  have hT2 : pk (b T) = lineArc a.pos s₁ := hT2
  have hbef : ∀ r ∈ Ico r₀ T, pk (b r) ≠ lineArc a.pos s₁ := fun r hr h => (hr.2.trans_le (hmin ⟨⟨hr.1, hr.2.le.trans hT1.2⟩, h⟩)).false
  refine ⟨T, hT1.1, hT2, fun r hr => ?_⟩
  by_contra hn
  have hrT : r < T := lt_of_le_of_ne hr.2 fun h => hn (by rw [h, hT2]; exact cl1)
  have hr0 : r₀ < r := lt_of_le_of_ne hr.1 fun h => hn (by rw [← h, h0]; exact cl0)
  -- the point is behind the opening
  have h1 : To a c (pk (b r)) (lineArc a.pos s₀) (-1) := by
    refine (to_of_not_mem H C (hu r) (hd r) hn).resolve_right fun h => ?_
    obtain ⟨p1, p2⟩ := piece hb hu hd hr.1
    refine To.absurd H C.s1I C.t1I C.closing (lo.ext p1 p2 ⟨r₀, left_mem_Icc.2 hr.1, h0⟩ ⟨r, right_mem_Icc.2 hr.1, rfl⟩ ?_) h
    rintro ⟨σ, hσ, h'⟩; exact hbef σ ⟨hσ.1, hσ.2.trans_lt hrT⟩ h'
  -- the visits of the opening before and after
  have hE1 : IsCompact (Icc r₀ r ∩ (pk ∘ b) ⁻¹' {lineArc a.pos s₀}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hcb)
  obtain ⟨r₁, ⟨h2, h3⟩, hmax⟩ := hE1.exists_isGreatest ⟨r₀, left_mem_Icc.2 hr.1, h0⟩
  have h3 : pk (b r₁) = lineArc a.pos s₀ := h3
  obtain ⟨R', hR'1, hR'⟩ : ∃ R' ∈ Icc r T, pk (b R') = lineArc a.pos s₀ := by
    by_contra hn'
    push Not at hn'
    obtain ⟨p1, p2⟩ := piece hb hu hd hrT.le
    refine To.absurd H C.s0I C.t0I C.opening h1 (hi'.ext p1 p2 ⟨T, right_mem_Icc.2 hrT.le, hT2⟩ ⟨r, left_mem_Icc.2 hrT.le, rfl⟩ ?_)
    rintro ⟨σ, hσ, h'⟩; exact hn' σ hσ h'
  have hE2 : IsCompact (Icc r R' ∩ (pk ∘ b) ⁻¹' {lineArc a.pos s₀}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hcb)
  obtain ⟨r₂, ⟨h4, h5⟩, hmin'⟩ := hE2.exists_isLeast ⟨R', right_mem_Icc.2 hR'1.1, hR'⟩
  have h5 : pk (b r₂) = lineArc a.pos s₀ := h5
  have hrc : pk (b r) ≠ lineArc a.pos s₀ := fun h => hn (h ▸ cl0)
  have h12 : r₁ < r₂ := by
    refine (h2.2.trans h4.1).lt_of_ne fun h => hrc ?_
    rw [← h3, le_antisymm h2.2 (h ▸ h4.1)]
  refine no_loop H C hα hi ha hc hb hu hd h𝓁 he hj h12 (pk_injective (h3.trans h5.symm)) fun σ hσ => ?_
  by_cases hσ0 : pk (b σ) = lineArc a.pos s₀
  · exact .inl hσ0
  refine .inr ?_
  rcases le_total σ r with h | h
  · obtain ⟨p1, p2⟩ := piece hb hu hd h
    refine h1.ext p1 p2 ⟨r, right_mem_Icc.2 h, rfl⟩ ⟨σ, left_mem_Icc.2 h, rfl⟩ ?_
    rintro ⟨ρ, hρ, h'⟩
    have h6 : ρ ≤ r₁ := hmax ⟨⟨(h2.1.trans hσ.1).trans hρ.1, hρ.2⟩, h'⟩
    exact hσ0 (by rw [show σ = ρ from le_antisymm hρ.1 (h6.trans hσ.1)]; exact h')
  · obtain ⟨p1, p2⟩ := piece hb hu hd h
    refine h1.ext p1 p2 ⟨r, left_mem_Icc.2 h, rfl⟩ ⟨σ, right_mem_Icc.2 h, rfl⟩ ?_
    rintro ⟨ρ, hρ, h'⟩
    have h6 : r₂ ≤ ρ := hmin' ⟨⟨hρ.1, (hρ.2.trans hσ.2).trans h4.2⟩, h'⟩
    exact hσ0 (by rw [show σ = ρ from le_antisymm (hσ.2.trans h6) hρ.2]; exact h')

end

end IGBlueprint.Lib.N63_5Fin
