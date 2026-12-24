import IGBlueprint.Lib.N72_3FinCfgTim

/-!
# Node 72.3, `CfgStep`: the real points of the walls

`half_up`: next to an open segment point of the axis between the foot and the root the left half plane is above the lower line. `real_nw'`: a new wall point on the axis at `r` with `j = ⌈r⌉` has `r < j + q`, or `r = 1 + q` on the upper wall and the two walls run on one line.
`Cy.real`: the clause of `Root`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid Diam)
open IGBlueprint.Lib.N48_4Fin (Str Con sig_mem lt_sig arc_sig sig_lt)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N77_2Fin (deck_cancel)
open Real (sigmoid)

theorem line_emb {f : ℝ → ℂ} (hf : ProperLine f) : IsClosedEmbedding f := by
  refine .of_continuous_injective_isClosedMap hf.cont hf.inj ((isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩).isClosedMap)
  have h1 : Tendsto (fun s => ‖f s‖) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup ?_ ?_
    · exact tendsto_atTop_mono (fun s => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (tendsto_neg_atBot_atTop.comp hf.lo)
    · exact tendsto_atTop_mono (fun s => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hf.hi
  rw [← Metric.cobounded_eq_cocompact (α := ℂ)]; exact tendsto_norm_atTop_iff_cobounded.1 h1

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem half_up {r : ℝ} (hr : r ∈ Ioo q 0) : ∃ ε > 0, ball (ax r) ε ∩ Hl ⊆ upSet (Fl a b E y₁ q) := by
  have hf := h.line_f
  have hq := h.hq.2
  have hft := ft_pos
  obtain ⟨g1, g2, g3⟩ := h.seg (Ioo_subset_Icc_self hr)
  have hrq : 0 < 1 - r / q := by
    have := (div_lt_one_of_neg hq).2 hr.1
    linarith
  -- the wall part is far
  have h1 : IsClosed (Fl a b E y₁ q '' Iic y₁) := (line_emb hf).isClosedMap _ isClosed_Iic
  have h2 : ax r ∉ Fl a b E y₁ q '' Iic y₁ := by
    rintro ⟨x, hx, e1⟩
    have := hf.inj (e1.trans g3.symm)
    have hx' : x ≤ y₁ := hx
    linarith
  have h3 : {z : ℂ | fullTurn * q < z.im ∧ z.im < 0} ∈ 𝓝 (ax r) := by
    refine ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨?_, ?_⟩
    · show _ < (ax r).im; rw [ax_im]; exact mul_lt_mul_of_pos_left hr.1 hft
    · show (ax r).im < _; rw [ax_im]; exact mul_neg_of_pos_of_neg hft hr.2
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 (inter_mem (h1.isOpen_compl.mem_nhds h2) h3)
  refine ⟨ε, hε, ?_⟩
  have h5 : ∀ z ∈ ball (ax r) ε, 0 ≤ z.re → z ∉ upSet (Fl a b E y₁ q) := fun z hz h6 h7 => by
    obtain ⟨-, h8, h9⟩ := h4 hz
    rcases h6.eq_or_lt with h10 | h10
    · obtain ⟨r', rfl⟩ := ax_of h10.symm
      rw [ax_im] at h8 h9
      have h11 : r' ∈ Icc q 0 := ⟨(lt_of_mul_lt_mul_left h8 hft.le).le, by by_contra h12; exact absurd h9 (not_lt.2 (mul_pos hft (not_le.1 h12)).le)⟩
      exact (N29_5Fin.range_notMem_sides hf _).1 ((h.seg h11).2.2 ▸ h7)
    · exact Set.disjoint_left.1 hf.sides.2.2.1 h7 (h.low_f h6 h9 fun h11 => absurd h11 h10.ne')
  have h6 : Disjoint (ball (ax r) ε ∩ Hl) (range (Fl a b E y₁ q)) := Set.disjoint_left.2 fun z hz h7 => by
    obtain ⟨x, rfl⟩ := h7
    rcases le_or_gt x y₁ with h8 | h8
    · exact (h4 hz.1).1 ⟨x, h8, rfl⟩
    · have : (Fl a b E y₁ q x).re < 0 := hz.2
      rw [fl_ge h8.le] at this
      exact absurd this (not_lt.2 (tl_re _ _))
  obtain ⟨z, hz, h7⟩ := mem_closure_iff_nhds.1 (hf.subset_closure_sides ⟨_, g3⟩).1 _ (ball_mem_nhds _ hε)
  have h8 : z ∈ Hl := not_le.1 fun h9 => h5 z hz h9 h7
  exact ((convex_ball _ _).inter (convex_halfSpace_re_lt 0)).isPreconnected.subset_left_of_subset_union hf.sides.1 hf.sides.2.1 hf.sides.2.2.1
    (by rw [hf.sides.2.2.2.1]; exact fun w hw hr => Set.disjoint_left.1 h6 hw hr) ⟨z, ⟨hz, h8⟩, h7⟩

/-- **A new wall point on the axis is not over the open segment from the foot to the root.** -/
theorem not_seg {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) {j : ℤ} (hj : 1 ≤ j) {r : ℝ} (hr : r ∈ Ioo q 0) : Fw b E u ≠ deck j (ax r) := by
  intro e1
  obtain ⟨ε, hε, h1⟩ := h.half_up hr
  have h2 : (deck (-j)) ⁻¹' ball (ax r) ε ∈ 𝓝 (Fw b E u) := by
    refine (deck_cont _).continuousAt.preimage_mem_nhds ?_
    rw [e1, deck_cancel]; exact ball_mem_nhds _ hε
  obtain ⟨z, hz, h3, h4⟩ := mem_closure_iff_nhds.1 (h.fw_down_g hu) _ h2
  have h5 := h1 ⟨hz, show (deck (-j) z).re < 0 by rw [deck_re]; exact h3⟩
  have h6 : deck (-1) z ∈ downSet (Fl a b E y₁ q) := (N55_1Fin.side1 h.line_f (-1) z).2.1 (by rw [neg_add_cancel, dz]; exact h.bel_gf.1 h4)
  exact N55_1Fin.low_mono h.str z (n := -j) (m := -1) (by omega) (fun h7 => Set.disjoint_left.1 h.line_f.sides.2.2.1 h5 h7) h6

/-- The foot point of the ray is visited twice. -/
theorem foot_two : ∃ t ≤ s, d.L t = a.pos y₁ := (h.old_a y₁).2 le_rfl

/-- **The real points of the new walls.** -/
theorem real_nw' {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) {r : ℝ} (hr : Fw b E u = ax r) :
    (∃ j : ℕ, 1 ≤ j ∧ r ∈ Ioo ((j : ℝ) - 1) (j + q)) ∨ (e ∧ r = 1 + q ∧ u ∉ range a.pos) := by
  obtain ⟨h1, h2, t, ht, h3⟩ := h.real_nw hu hr
  set j := ⌈r⌉
  have hjn : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rcases lt_trichotomy r (j + q) with h4 | h4 | h4
  · exact Or.inl ⟨j.toNat, by omega, by rw [hjn]; exact ⟨h2.1, h4⟩⟩
  · right
    obtain ⟨t', ht', h5⟩ := h.foot_two
    have h6 : u = deck j (a.pos y₁) := by
      rw [← (h.fw_spec hu).2, hr, h4, add_comm, ← ax_deck, h.per, ← h.Yt, h.tim t₁ h.t1.le, h.Lt]
    have hne : t' ≠ t₁ := (ht'.trans_lt h.t1).ne
    have h7 : ∀ i : ℤ, deck i (a.pos y₁) ∈ range a.pos → deck i (a.pos y₁) ∉ range b.pos := fun i h8 h9 =>
      hne (h.sf.con _ ⟨h8, h9⟩ (-i) t' t₁ (by rw [deck_cancel, h5]) (by rw [deck_cancel, h.Lt]))
    obtain ⟨h8, h9⟩ := h.sheets h1 (h.a_bd y₁) (h6 ▸ h.nw_bd hu)
    have h10 : j = 1 := by
      by_contra hn
      exact h7 1 (h8 1 (by omega) (by omega)) (h9 1 (by omega) (by omega))
    rw [h10] at h6 h4 h9
    refine ⟨?_, by rw [h4]; simp, fun h11 => h7 1 (h6 ▸ h11) (h9 1 (by omega) le_rfl)⟩
    by_contra he
    exact hne ((h.sf.once he (a.pos y₁) (h6 ▸ h.nw_bd hu) (h.a_bd y₁) t' t₁).1 h5 h.Lt)
  · exfalso
    refine h.not_seg hu h1 (r := r - j) ⟨by linarith, by linarith [h2.2]⟩ ?_
    rw [ax_deck, sub_add_cancel, hr]

/-- **The real points of the walls.** -/
theorem real : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, (Zb a b E x₀ y₁ q k).run t ∈ range realPt →
    (∃ j : ℕ, 1 ≤ j ∧ (Zb a b E x₀ y₁ q k).run t ∈ realPt '' Ioo ((j : ℝ) - 1) ((j : ℝ) + q)) ∨
      (e ∧ k = .left ∧ (value ((Zb a b E x₀ y₁ q k).run t)).re ∈ Icc 0 (1 + q)) := by
  have key : ∀ {f : ℝ → ℂ} {σ : ℝ} (hf : ProperLine f) (hσ : σ ∈ Ioo (0:ℝ) 1) {t : ℝ}, t ∈ Ioo (0:ℝ) 1 → (wp f σ).run t ∈ range realPt →
      ∃ x r, sigmoid x < σ ∧ (wp f σ).run t = realPt r ∧ f x = ax r := by
    intro f σ hf hσ t ht h1
    obtain ⟨ψ, W⟩ := exists_wc hf hσ
    obtain ⟨u, hu, rfl⟩ := W.surj t (Ioo_subset_Icc_self ht)
    have h2 : u ≠ 0 := fun h3 => ht.1.ne' (by rw [h3, W.zero])
    have h3 : u ≠ σ := fun h3 => ht.2.ne (by rw [h3, W.one])
    have h4 : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hu.1 h2.symm, hu.2.trans_lt hσ.2⟩
    obtain ⟨r, hr⟩ := h1
    refine ⟨N29_5Fin.lt u, r, by rw [sig_lt h4]; exact lt_of_le_of_ne hu.2 h3, hr.symm, ?_⟩
    rw [W.run u hu, wf_mid f h4, show realPt r = pt (sc (ax r)) by rw [sc_ax]; rfl] at hr
    exact (ptsc_inj hr).symm
  rintro (_ | _) t ht h1
  · obtain ⟨x, r, h2, h3, h4⟩ := key h.line_g (sig_mem x₀) ht h1
    have h5 := sig_iff.1 h2
    rw [gl_lt h5] at h4
    have h3' : (Zb a b E x₀ y₁ q .left).run t = realPt r := h3
    rw [h3']
    rcases h.real_nw' (h.nwb h5) h4 with ⟨j, h6, h7⟩ | ⟨h6, h7, -⟩
    · exact Or.inl ⟨j, h6, r, h7, rfl⟩
    · refine Or.inr ⟨h6, rfl, ?_⟩
      show ((r : ℝ) : ℂ).re ∈ _
      rw [Complex.ofReal_re, h7]
      exact ⟨by linarith [h.hq.1], le_rfl⟩
  · obtain ⟨x, r, h2, h3, h4⟩ := key h.line_f (sig_mem y₁) ht h1
    have h5 := sig_iff.1 h2
    rw [fl_lt h5] at h4
    have h3' : (Zb a b E x₀ y₁ q .right).run t = realPt r := h3
    rw [h3']
    rcases h.real_nw' (h.nwa h5) h4 with ⟨j, h6, h7⟩ | ⟨-, -, h7⟩
    · exact Or.inl ⟨j, h6, r, h7, rfl⟩
    · exact absurd ⟨x, rfl⟩ h7

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
