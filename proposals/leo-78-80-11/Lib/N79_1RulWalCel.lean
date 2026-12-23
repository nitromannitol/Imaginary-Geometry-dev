import IGBlueprint.Lib.N79_1RulHldCha

/-!
# `WallStep` (step 1b of 79.1): a component between two ordered lines in the strip

`Duet F K …`: two ordered lines which come from the left on one horizontal half line and leave the strip `0 < re < M` at two heights `Y < Y'`.
`Cel F K M U`: a connected set `U` between them in the strip whose frontier lies on the lines and on the edges.
`Cel.front`: the frontier is on the lines or on the piece `[Y, Y']` of the right edge. `Cel.bdd`: `U` is bounded.
`Cel.one`: if `U` reaches the right edge then its closure has at most one common point of the lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_5Fin N79_1RulHld

variable {F K : ℝ → ℂ} {T T' h₀ M Y Y' : ℝ} {U : Set ℂ}

/-- A connected set off the line which has a point above it is above it. -/
theorem stay_up {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ range f) {z : ℂ} (hz : z ∈ S)
    (hu : z ∈ upSet f) : S ⊆ upSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  exact hS.subset_left_of_subset_union hU hD hdis (fun w hw => by rw [hcov]; exact hd w hw) ⟨z, hz, hu⟩

theorem stay_down {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ range f) {z : ℂ} (hz : z ∈ S)
    (hu : z ∈ downSet f) : S ⊆ downSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  exact hS.subset_right_of_subset_union hU hD hdis (fun w hw => by rw [hcov]; exact hd w hw) ⟨z, hz, hu⟩

structure Duet (F K : ℝ → ℂ) (T T' h₀ M Y Y' : ℝ) : Prop where
  sF : Side1 F T M Y
  sK : Side1 K T' M Y'
  b : Below F K
  ends : Y < Y'
  lF : ∀ t ≤ 0, F t = (t : ℂ) + (h₀ : ℂ) * Complex.I
  lK : ∀ t ≤ 0, K t = (t : ℂ) + (h₀ : ℂ) * Complex.I
  pF : ∀ t, 0 ≤ t → 0 ≤ (F t).re
  pK : ∀ t, 0 ≤ t → 0 ≤ (K t).re
  wide : 0 < M

structure Cel (F K : ℝ → ℂ) (M : ℝ) (U : Set ℂ) : Prop where
  conn : IsPreconnected U
  gap : U ⊆ Gap F K
  strip : ∀ z ∈ U, z.re ∈ Ioo 0 M
  front : ∀ w ∈ closure U, w ∉ U → w.re ∈ Ioo 0 M → w ∈ range F ∨ w ∈ range K

/-- What is needed of one line. -/
theorem left_up {f : ℝ → ℂ} (hf : ProperLine f) (hl : ∀ t ≤ 0, f t = (t : ℂ) + (h₀ : ℂ) * Complex.I) (hp : ∀ t, 0 ≤ t → 0 ≤ (f t).re)
    {w : ℂ} (h0 : w.re = 0) (hy : h₀ < w.im) (hw : w ∉ range f) : w ∈ upSet f := by
  have neg : ∀ t, (f t).re < 0 → (f t).im = h₀ := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · rw [hl t h]; simp
    · linarith [hp t h.le]
  set S : Set ℂ := {z | z.re ≤ 0} ∩ {z | z.im = w.im} with hS
  have hSc : IsPreconnected S := ((convex_halfSpace_re_le 0).inter (convex_hyperplane Complex.imLm.isLinear w.im)).isPreconnected
  have hz : ((-1 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I ∈ upSet f := by
    refine hf.mem_upSet_of_ray fun t ht => ?_
    rintro ⟨u, hu⟩
    have h1 := neg u (by rw [hu]; simp)
    rw [hu] at h1; simp at h1; linarith
  refine stay_up hf hSc ?_ (z := ((-1 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I) ⟨by simp, by simp⟩ hz ⟨h0.le, rfl⟩
  rintro z ⟨h1, h2⟩ ⟨u, rfl⟩
  have h1 : (f u).re ≤ 0 := h1
  have h2 : (f u).im = w.im := h2
  rcases h1.lt_or_eq with h3 | h3
  · rw [neg u h3] at h2; exact hy.ne h2
  · exact hw ⟨u, Complex.ext (h3.trans h0.symm) h2⟩

theorem left_down {f : ℝ → ℂ} (hf : ProperLine f) (hl : ∀ t ≤ 0, f t = (t : ℂ) + (h₀ : ℂ) * Complex.I) (hp : ∀ t, 0 ≤ t → 0 ≤ (f t).re)
    {w : ℂ} (h0 : w.re = 0) (hy : w.im < h₀) (hw : w ∉ range f) : w ∈ downSet f := by
  have h1 := left_up (h₀ := -h₀) (proper_cj hf) (fun t ht => by
      show star (f t) = _; rw [hl t ht]; apply Complex.ext <;> simp) (fun t ht => by show 0 ≤ (star (f t)).re; simpa using hp t ht)
    (w := star w) (by simpa using h0) (by simpa using hy) (by
      rintro ⟨u, hu⟩; exact hw ⟨u, star_injective hu⟩)
  rwa [mem_up_cj] at h1

/-- Above all points of the line on the same vertical line. -/
theorem ray_up {f : ℝ → ℂ} (hf : ProperLine f) {w : ℂ} (h : ∀ t, (f t).re = w.re → (f t).im < w.im) : w ∈ upSet f :=
  hf.mem_upSet_of_ray fun t ht => by
    rintro ⟨u, hu⟩
    have h1 := h u (by rw [hu]; simp)
    rw [hu] at h1; simp at h1; linarith

theorem ray_down {f : ℝ → ℂ} (hf : ProperLine f) {w : ℂ} (h : ∀ t, (f t).re = w.re → w.im < (f t).im) : w ∈ downSet f :=
  hf.mem_downSet_of_ray fun t ht => by
    rintro ⟨u, hu⟩
    have h1 := h u (by rw [hu]; simp)
    rw [hu] at h1; simp at h1; linarith

theorem im_bdd {f : ℝ → ℂ} {T M y : ℝ} (hf : Side1 f T M y) (hl : ∀ t ≤ 0, f t = (t : ℂ) + (h₀ : ℂ) * Complex.I) :
    ∃ C, ∀ t, (f t).re ∈ Icc 0 M → |(f t).im| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).bddAbove_image (f := fun t => |(f t).im|)
    (continuous_abs.comp (Complex.continuous_im.comp hf.proper.cont)).continuousOn
  refine ⟨C, fun t ht => hC ⟨t, ⟨?_, ?_⟩, rfl⟩⟩
  · by_contra h
    have := ht.1; rw [hl t (not_le.1 h).le] at this; simp at this; exact h this
  · by_contra h
    have h1 := hf.re_right (not_le.1 h).le
    have := ht.2; linarith [not_le.1 h]

namespace Cel
variable (D : Duet F K T T' h₀ M Y Y') (C : Cel F K M U)
include D C

theorem not_up {w : ℂ} (hw : w ∈ closure U) : w ∉ upSet K := fun h => by
  have h1 := closure_mono (C.gap.trans inter_subset_right) hw
  exact ((mem_closure_downSet D.sK.proper).1 h1) h

theorem not_down {w : ℂ} (hw : w ∈ closure U) : w ∉ downSet F := fun h => by
  have h1 := closure_mono (C.gap.trans inter_subset_left) hw
  exact ((mem_closure_upSet D.sF.proper).1 h1) h

omit D in
theorem re_cl {w : ℂ} (hw : w ∈ closure U) : w.re ∈ Icc 0 M :=
  closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 M}) (fun z hz => Ioo_subset_Icc_self (C.strip z hz)) (isClosed_Icc.preimage Complex.continuous_re) hw

/-- **The frontier.** -/
theorem frontier {w : ℂ} (hw : w ∈ closure U) (hn : w ∉ U) : w ∈ range F ∨ w ∈ range K ∨ (w.re = M ∧ w.im ∈ Icc Y Y') := by
  have hre := C.re_cl hw
  rcases hre.1.lt_or_eq with h1 | h1
  · rcases hre.2.lt_or_eq with h2 | h2
    · rcases C.front w hw hn ⟨h1, h2⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h2, ?_, ?_⟩)
      · by_contra h
        refine C.not_down D hw (ray_down D.sF.proper fun t ht => ?_)
        rw [D.sF.edge (ht.trans h2), D.sF.im_right le_rfl]; exact not_le.1 h
      · by_contra h
        refine C.not_up D hw (ray_up D.sK.proper fun t ht => ?_)
        rw [D.sK.edge (ht.trans h2), D.sK.im_right le_rfl]; exact not_le.1 h
  · by_contra hcon
    push Not at hcon
    rcases lt_trichotomy w.im h₀ with h | h | h
    · exact C.not_down D hw (left_down D.sF.proper D.lF D.pF h1.symm h hcon.1)
    · refine hcon.1 ⟨0, ?_⟩
      rw [D.lF 0 le_rfl]; apply Complex.ext <;> simp [h1.symm, h]
    · exact C.not_up D hw (left_up D.sK.proper D.lK D.pK h1.symm h hcon.2.1)

theorem bdd : IsBounded U := by
  obtain ⟨c, hc⟩ := im_bdd D.sF D.lF
  obtain ⟨c', hc'⟩ := im_bdd D.sK D.lK
  refine isBounded_iff_forall_norm_le.2 ⟨M + (|c| + |c'|), fun z hz => ?_⟩
  have hre := C.strip z hz
  have h1 : z.im ≤ |c'| := by
    by_contra h
    refine C.not_up D (subset_closure hz) (ray_up D.sK.proper fun t ht => ?_)
    have := hc' t (by rw [ht]; exact Ioo_subset_Icc_self hre)
    linarith [(abs_le.1 this).2, le_abs_self c', not_le.1 h]
  have h2 : -|c| ≤ z.im := by
    by_contra h
    refine C.not_down D (subset_closure hz) (ray_down D.sF.proper fun t ht => ?_)
    have := hc t (by rw [ht]; exact Ioo_subset_Icc_self hre)
    linarith [(abs_le.1 this).1, le_abs_self c, not_le.1 h]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h3 : |z.re| ≤ M := abs_le.2 ⟨by linarith [hre.1, hre.2], hre.2.le⟩
  have h4 : |z.im| ≤ |c| + |c'| := abs_le.2 ⟨by linarith [abs_nonneg c'], by linarith [abs_nonneg c]⟩
  linarith

end Cel

/-- Contacts are left of the edge. -/
theorem Duet.contact (D : Duet F K T T' h₀ M Y Y') {s t : ℝ} (h : F s = K t) : s < T ∧ t < T' := by
  have key : s < T := by
    by_contra h0
    have h1 := D.sF.re_right (not_lt.1 h0)
    have h2 := D.sF.im_right (not_lt.1 h0)
    rcases lt_or_ge t T' with h3 | h3
    · have := D.sK.re t h3; rw [← h] at this; linarith [not_lt.1 h0]
    · have := D.sK.im_right h3; rw [← h] at this; linarith [D.ends]
  refine ⟨key, ?_⟩
  by_contra h0
  have := D.sK.re_right (not_lt.1 h0)
  rw [← h] at this
  linarith [D.sF.re s key, not_lt.1 h0]

theorem ray_line (m : ℂ) : ProperLine fun t : ℝ => m + (t : ℂ) where
  cont := by fun_prop
  inj := fun s t h => by simpa using h
  lo := by
    have : (Complex.re ∘ fun t : ℝ => m + (t : ℂ)) = fun t => m.re + t := by funext t; simp
    rw [this]; exact tendsto_atBot_add_const_left _ _ tendsto_id
  hi := by
    have : (Complex.re ∘ fun t : ℝ => m + (t : ℂ)) = fun t => m.re + t := by funext t; simp
    rw [this]; exact tendsto_atTop_add_const_left _ _ tendsto_id

/-- **A component which reaches the edge has at most one contact.** -/
theorem Cel.one (D : Duet F K T T' h₀ M Y Y') (C : Cel F K M U) {m : ℂ} (hm : m ∈ closure U) (hmM : m.re = M) :
    ∃ p₀ : ℂ, ∀ p ∈ closure U, p ∈ range F → p ∈ range K → p = p₀ := by
  have hF := D.sF.proper
  have hK := D.sK.proper
  obtain ⟨z, hz⟩ : U.Nonempty := closure_nonempty_iff.1 ⟨m, hm⟩
  obtain ⟨a, b, c, d, X, hz', -⟩ := exists_cell hF hK D.b (C.gap hz)
  have hJ := X.jordan hF hK
  have h1 : U ⊆ pk ⁻¹' jordanIn (loop F K a b c d) := by
    rw [← X.comp_eq hF hK D.b hz']; exact C.conn.subset_connectedComponentIn hz C.gap
  have h2 : closure U ⊆ pk ⁻¹' (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
    have h3 : IsClosed (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact isClosed_closure
    exact closure_minimal (h1.trans fun w hw => Or.inl hw) (h3.preimage continuous_pk)
  have pt_mid : ∀ {G : ℝ → ℂ} {s : ℝ} {p : ℂ}, s ∈ Icc (0:ℝ) 1 → lineArc G s = pk p → s ∈ Ioo (0:ℝ) 1 ∧ G (lt s) = p := by
    intro G s p hs e
    rcases Icc_cases hs with h | h | h
    · rw [h, lineArc_zero] at e; exact absurd (e ▸ pk_mem p) neg_one_notMem_Diam
    · rw [h, lineArc_one] at e; exact absurd (e ▸ pk_mem p) one_notMem_Diam
    · rw [lineArc_mid h] at e; exact ⟨h, pk_injective e⟩
  -- the cell goes to infinity
  have hb1 : b = 1 := by
    by_contra hb
    have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨X.s0.trans_lt X.slt, lt_of_le_of_ne X.s1 hb⟩
    have e0 := X.closing
    rw [lineArc_mid hbI] at e0
    obtain ⟨hdI, e1⟩ := pt_mid X.t1I e0.symm
    obtain ⟨c1, c2⟩ := D.contact e1.symm
    have key : ∀ p, pk p ∈ loop F K a b c d → p.re < M := by
      rintro p (⟨s, hs, e⟩ | ⟨s, hs, e⟩)
      · obtain ⟨h3, rfl⟩ := pt_mid (X.sIcc hs) e
        exact D.sF.re _ (lt_of_le_of_lt (lt_strictMono.monotoneOn h3 hbI hs.2) c1)
      · obtain ⟨h3, rfl⟩ := pt_mid (X.tIcc hs) e
        exact D.sK.re _ (lt_of_le_of_lt (lt_strictMono.monotoneOn h3 hdI hs.2) c2)
    rcases h2 hm with h | h
    · obtain ⟨σ, hσ, hσ'⟩ := N29_5Fin.exists_lt 0
      have hG := ray_line m
      set G : ℝ → ℂ := fun t => m + (t : ℂ) with hGdef
      have hS : IsPreconnected (lineArc G '' Icc σ 1) :=
        isPreconnected_Icc.image _ ((lineArc_continuousOn hG).mono (Icc_subset_Icc hσ.1.le le_rfl))
      have h4 : lineArc G '' Icc σ 1 ⊆ jordanIn (loop F K a b c d) := by
        refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ hS (Set.disjoint_left.2 ?_)
          ⟨pk m, ⟨σ, ⟨le_rfl, hσ.2.le⟩, by rw [lineArc_mid hσ, hσ']; simp [hGdef]⟩, h⟩
        rintro _ ⟨s, hs, rfl⟩ hl
        rcases hs.2.lt_or_eq with h5 | h5
        · have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨hσ.1.trans_le hs.1, h5⟩
          rw [lineArc_mid hsI] at hl
          have h6 := key _ hl
          have h7 := lt_strictMono.monotoneOn hσ hsI hs.1
          rw [hσ'] at h7
          have h8 : (G (lt s)).re = m.re + lt s := by simp [hGdef]
          rw [h8] at h6; linarith
        · rw [h5, lineArc_one] at hl
          rcases hl with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
          · have := lineArc_injOn hF (X.sIcc hs) ⟨zero_le_one, le_rfl⟩ (e.trans lineArc_one.symm)
            exact hbI.2.not_ge (this ▸ hs.2)
          · have := lineArc_injOn hK (X.tIcc hs) ⟨zero_le_one, le_rfl⟩ (e.trans lineArc_one.symm)
            exact hdI.2.not_ge (this ▸ hs.2)
      have h9 := h4 ⟨1, ⟨hσ.2.le, le_rfl⟩, lineArc_one⟩
      exact one_notMem_Diam (X.inside_Diam h9)
    · exact (key m h).ne hmM
  refine ⟨unpk (lineArc F a), fun p hp hpF hpK => ?_⟩
  obtain ⟨u, hu⟩ := hpF
  obtain ⟨v, hv⟩ := hpK
  obtain ⟨σ, hσ, hσ'⟩ := N29_5Fin.exists_lt u
  obtain ⟨τ, hτ, hτ'⟩ := N29_5Fin.exists_lt v
  have eσ : lineArc F σ = pk p := by rw [lineArc_mid hσ, hσ', hu]
  have eτ : lineArc K τ = pk p := by rw [lineArc_mid hτ, hτ', hv]
  have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.le⟩
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hloop : pk p ∈ loop F K a b c d := by
    rcases h2 hp with h | h
    · have := pk_image_iff.1 (X.inside_gap hF hK D.b h)
      exact absurd (hu ▸ this.1) (range_notMem_sides hF u).1
    · exact h
  have hac : a ≤ σ := by
    rcases hloop with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · rw [← lineArc_injOn hF (X.sIcc ht) hσI (he.trans eσ.symm)]; exact ht.1
    · have h4 := lineArc_injOn hK (X.tIcc ht) hτI (he.trans eτ.symm)
      rw [h4] at ht
      by_contra h
      have := contact_lt hF hK D.b hσI hτI X.s0I X.t0I (eσ.trans eτ.symm) X.opening (not_le.1 h)
      exact absurd ht.1 (not_le.2 this)
  rcases hac.eq_or_lt with h | h
  · rw [h, eσ, unpk_pk]
  · exact absurd (eσ.trans eτ.symm) (X.free σ ⟨h, hb1 ▸ hσ.2⟩ τ hτI)

end IGBlueprint.Lib.N79_1RulWal
