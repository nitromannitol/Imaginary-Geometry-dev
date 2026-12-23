import IGBlueprint.Lib.N72_3FinCfgSpl
import IGBlueprint.Lib.N72_3FinRooRay

/-!
# Node 72.3, `CfgStep`: the band in the plane

`Bn`: the closed band from the root in the logarithmic plane. `closed_eq`: the closed band of `Zf` is its image with the pole. `bn_re`: it is on the left of the axis. `bn_of`: it contains the band of the two lines on the left of the axis.
`conn`: its complement is connected. `Bn.bdd`, `cone_inj`, `cone_cont`: the closed band over the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid Diam)
open IGBlueprint.Lib.N48_4Fin (Str Con sig_mem lt_sig arc_sig sig_lt)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open Real (sigmoid)

local notation "I" => unitInterval

/-- The closed band of the walls up to the root. -/
def Bn (a b : Passage) (E : ℂ → ℂ) (x₀ y₁ q : ℝ) : Set ℂ := {z | pk z ∈ Sd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) true (sigmoid (y₁ + 1)) (sigmoid x₀)}

theorem pk_arc {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : lineArc f t = pk z) : t ∈ Ioo (0:ℝ) 1 ∧ z = f (N29_5Fin.lt t) := by
  have h5 := N29_5Fin.mem_Ioo_of_Diam ht (h ▸ N29_5Fin.pk_mem _)
  rw [lineArc_mid h5] at h
  exact ⟨h5, (N29_5Fin.pk_injective h).symm⟩

theorem one_off : (1 : ℂ) ∉ Diam := N29_5Fin.one_notMem_Diam

theorem im_bdd {a c : Passage} (S : Str a c) (M : ℝ) : ∃ C, ∀ z ∈ Bd a c, |z.re| ≤ M → |z.im| ≤ C := by
  obtain ⟨H, hH⟩ := S.la.exists_im_bound (-M) M
  obtain ⟨H', hH'⟩ := S.lc.exists_im_bound (-M) M
  refine ⟨max H H', fun z hz hM => abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra hn
    refine hz.1 (S.la.mem_downSet_of_ray fun t ht => ?_)
    rintro ⟨x, hx⟩
    have h1 := congrArg Complex.re hx
    have h2 := congrArg Complex.im hx
    simp at h1 h2
    have h3 := (abs_lt.1 (hH x (by rw [h1]; exact abs_le.1 hM))).1
    linarith [le_max_left H H']
  · by_contra hn
    refine hz.2 (S.lc.mem_upSet_of_ray fun t ht => ?_)
    rintro ⟨x, hx⟩
    have h1 := congrArg Complex.re hx
    have h2 := congrArg Complex.im hx
    simp at h1 h2
    have h3 := (abs_lt.1 (hH' x (by rw [h1]; exact abs_le.1 hM))).2
    linarith [le_max_right H H']

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem f_re {y : ℝ} (hy : y ≤ y₁ + 1) : (Fl a b E y₁ q y).re ≤ 0 := by
  rcases lt_or_ge y y₁ with h8 | h8
  · rw [fl_lt h8]; exact (h.fw_spec (h.nwa h8)).1
  · rw [fl_ge h8, tl_axis (by linarith), ax_re]
theorem g_re {x : ℝ} (hx : x ≤ x₀) : (Gl b E x₀ x).re ≤ 0 := by
  rcases hx.eq_or_lt with h8 | h8
  · rw [h8, gl_x₀]; simp
  · rw [gl_lt h8]; exact (h.fw_spec (h.nwb h8)).1

theorem bn_sub : Bn a b E x₀ y₁ q ⊆ Bd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) := by
  have S := h.str
  rintro z (⟨s₀, s₁, t₀, t₁, hc, -, hz⟩ | ⟨t, ht, e1⟩ | ⟨t, ht, e1⟩)
  · obtain ⟨h1, h2⟩ := N29_5Fin.pk_image_iff.1 (hc.inside_gap h.line_f h.line_g h.bel_fg hz)
    exact ⟨fun h3 => Set.disjoint_left.1 h.line_f.sides.2.2.1 h1 h3, fun h3 => Set.disjoint_left.1 h.line_g.sides.2.2.1 h3 h2⟩
  · obtain ⟨-, rfl⟩ := pk_arc ⟨ht.1, ht.2.trans (sig_mem _).2.le⟩ e1
    exact N55_1Fin.wl_band S (Or.inl ⟨_, rfl⟩)
  · obtain ⟨-, rfl⟩ := pk_arc ⟨ht.1, ht.2.trans (sig_mem _).2.le⟩ e1
    exact N55_1Fin.wl_band S (Or.inr ⟨_, rfl⟩)

theorem bn_re {z : ℂ} (hz : z ∈ Bn a b E x₀ y₁ q) : z.re ≤ 0 := by
  rcases hz with ⟨s₀, s₁, t₀, t₁, hc, h1, hz⟩ | ⟨t, ht, e1⟩ | ⟨t, ht, e1⟩
  · exact le_of_lt (h.cell_left (sig_mem _) (lt_sig _) hc (h1 (right_mem_Icc.2 hc.slt.le)).2 hz)
  · obtain ⟨h2, rfl⟩ := pk_arc ⟨ht.1, ht.2.trans (sig_mem _).2.le⟩ e1
    exact h.f_re (by rw [← lt_sig (y₁ + 1)]; exact N29_5Fin.lt_strictMono.monotoneOn h2 (sig_mem _) ht.2)
  · obtain ⟨h2, rfl⟩ := pk_arc ⟨ht.1, ht.2.trans (sig_mem _).2.le⟩ e1
    exact h.g_re (by rw [← lt_sig x₀]; exact N29_5Fin.lt_strictMono.monotoneOn h2 (sig_mem _) ht.2)

theorem out_re {z : ℂ} (hz : pk z ∈ Sd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) false (sigmoid (y₁ + 1)) (sigmoid x₀)) : 0 < z.re ∨ z = 0 := by
  rcases hz with ⟨s₀, s₁, t₀, t₁, hc, h1, hz⟩ | ⟨t, ht, e1⟩ | ⟨t, ht, e1⟩
  · exact Or.inl (h.cell_right (sig_mem _) (lt_sig _) hc (h1 (left_mem_Icc.2 hc.slt.le)).1 hz)
  · obtain ⟨h2, rfl⟩ := pk_arc ⟨(sig_mem _).1.le.trans ht.1, ht.2⟩ e1
    have h3 : y₁ + 1 ≤ N29_5Fin.lt t := by rw [← lt_sig (y₁ + 1)]; exact N29_5Fin.lt_strictMono.monotoneOn (sig_mem _) h2 ht.1
    rcases h3.eq_or_lt with h4 | h4
    · right; show Fl a b E y₁ q _ = 0; rw [← h4, fl_root]
    · left; show 0 < (Fl a b E y₁ q _).re; rw [fl_ge (by linarith)]
      exact lt_of_lt_of_le (by linarith) (le_max_right (0:ℝ) _)
  · obtain ⟨h2, rfl⟩ := pk_arc ⟨(sig_mem _).1.le.trans ht.1, ht.2⟩ e1
    have h3 : x₀ ≤ N29_5Fin.lt t := by rw [← lt_sig x₀]; exact N29_5Fin.lt_strictMono.monotoneOn (sig_mem _) h2 ht.1
    rcases h3.eq_or_lt with h4 | h4
    · right; show Gl b E x₀ _ = 0; rw [← h4, gl_x₀]
    · left; show 0 < (Gl b E x₀ _).re; rw [gl_ge (by linarith), tg_re]; linarith

theorem bn_zero : (0 : ℂ) ∈ Bn a b E x₀ y₁ q := by
  refine Or.inr (Or.inl ⟨_, ⟨(sig_mem _).1.le, le_rfl⟩, ?_⟩)
  show lineArc (Fl a b E y₁ q) _ = _
  rw [arc_sig, fl_root]

/-- A point of the band is in `Bn` or right of the axis. -/
theorem bn_or {z : ℂ} (hz : z ∈ Bd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀))) : z ∈ Bn a b E x₀ y₁ q ∨ 0 < z.re := by
  rcases sd_cover h.str (Ioo_subset_Icc_self (sig_mem (y₁ + 1))) (Ioo_subset_Icc_self (sig_mem x₀)) h.root_con hz with h1 | h1
  · exact Or.inl h1
  · rcases h.out_re h1 with h2 | rfl
    · exact Or.inr h2
    · exact Or.inl h.bn_zero

theorem bn_closed : IsClosed (Bn a b E x₀ y₁ q) :=
  (sd_closed h.str (Ioo_subset_Icc_self (sig_mem (y₁ + 1))) (Ioo_subset_Icc_self (sig_mem x₀)) h.root_con true).preimage N29_5Fin.continuous_pk

/-- **The closed band.** -/
theorem closed_eq : (Zf a b E x₀ y₁ q).closed = insert pole (pt '' (sc '' Bn a b E x₀ y₁ q)) := by
  rw [h.closedF]
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    by_cases h1 : w ∈ Diam
    · obtain ⟨z, rfl⟩ : w ∈ range pk := N29_5Fin.range_pk ▸ h1
      exact Or.inr ⟨_, ⟨z, hw, rfl⟩, (Qs_pk z).symm⟩
    · exact Or.inl (Qs_off h1)
  · rintro (rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · refine ⟨_, ⟨-1, Or.inr (Or.inl ⟨0, ⟨le_rfl, (sig_mem _).1.le⟩, N29_5Fin.lineArc_zero⟩), rfl⟩, Qs_off N29_5Fin.neg_one_notMem_Diam⟩
    · exact ⟨_, ⟨_, hz, rfl⟩, Qs_pk z⟩

/-- **The complement of the band is connected.** -/
theorem conn : IsPreconnected (Zf a b E x₀ y₁ q).closedᶜ := by
  have hf := h.line_f
  have hg := h.line_g
  have h0 : (Zf a b E x₀ y₁ q).closedᶜ = (fun z => pt (sc z)) '' (upSet (Gl b E x₀) ∪ {z | 0 < z.re} ∪ downSet (Fl a b E y₁ q)) := by
    rw [h.closed_eq]
    ext x
    constructor
    · intro hx
      induction x using OnePoint.rec with
      | infty => exact absurd (Or.inl rfl) hx
      | coe w =>
        refine ⟨w * (fullTurn * Complex.I), ?_, congrArg pt (sc_back w)⟩
        by_contra hn
        have h1 : w * (fullTurn * Complex.I) ∈ Bd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) := ⟨fun h3 => hn (Or.inr h3), fun h3 => hn (Or.inl (Or.inl h3))⟩
        rcases h.bn_or h1 with h2 | h2
        · exact hx (Or.inr ⟨_, ⟨_, h2, sc_back w⟩, rfl⟩)
        · exact hn (Or.inl (Or.inr h2))
    · rintro ⟨z, hz, rfl⟩ (h1 | ⟨_, ⟨z', h1, rfl⟩, h2⟩)
      · exact OnePoint.coe_ne_infty _ h1
      · obtain rfl := sc_inj (OnePoint.coe_injective h2)
        rcases hz with (hz | hz) | hz
        · exact (h.bn_sub h1).2 hz
        · exact absurd (h.bn_re h1) (not_le.2 hz)
        · exact (h.bn_sub h1).1 hz
  rw [h0]
  refine IsPreconnected.image ?_ _ (OnePoint.continuous_coe.comp sch.continuous).continuousOn
  obtain ⟨M, hM⟩ := N55_1Fin.high_up hg 1
  obtain ⟨N, hN⟩ := N55_1Fin.low_down hf 1
  have hr : ∀ n : ℤ, 0 < (deck n 1).re := fun n => by rw [deck_re]; exact one_pos
  exact ((hg.sides.2.2.2.2.1.union _ (hM M le_rfl) (hr M) (convex_halfSpace_re_gt 0).isPreconnected).union _ (Or.inr (hr N)) (hN N le_rfl) hf.sides.2.2.2.2.2.1)

/-- **The closed band is one to one over the disk.** -/
theorem cone_inj : ∀ z ∈ (Zf a b E x₀ y₁ q).occupied, ∀ w ∈ (Zf a b E x₀ y₁ q).closed, ConeCollision.raw z = ConeCollision.raw w → z = w := by
  intro z hz w hw e1
  have S := h.str
  obtain ⟨u, hu, hu', rfl⟩ : ∃ u, u ∈ Gap (Fl a b E y₁ q) (Gl b E x₀) ∧ u ∈ Bd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) ∧ z = pt (sc u) := by
    obtain ⟨C, hC, hz⟩ := mem_iUnion₂.1 hz
    rw [h.disksF] at hC
    obtain ⟨s₀, s₁, t₀, t₁, hc, h1, rfl⟩ := hC
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := N29_5Fin.pk_image_iff.1 (hc.inside_gap h.line_f h.line_g h.bel_fg hu)
    exact ⟨u, ⟨h1, h2⟩, ⟨fun h3 => Set.disjoint_left.1 h.line_f.sides.2.2.1 h1 h3, fun h3 => Set.disjoint_left.1 h.line_g.sides.2.2.1 h3 h2⟩, rfl⟩
  have hn : ∀ v : ℂ, ConeCollision.raw (pt (sc v)) = pt (Complex.exp v) := fun v => by
    unfold ConeCollision.raw
    rw [if_neg (show pt (sc v) ≠ pole from OnePoint.coe_ne_infty _)]
    congr 2
    show _ * sc v = v
    unfold sc fullTurn
    rw [mul_div_assoc', div_eq_iff (by push_cast; simp [Real.pi_ne_zero])]
    push_cast; ring
  rw [h.closed_eq] at hw
  rcases hw with rfl | ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · rw [hn] at e1
    unfold ConeCollision.raw at e1
    rw [if_pos rfl] at e1
    exact absurd (OnePoint.coe_injective e1) (Complex.exp_ne_zero _)
  rw [hn, hn] at e1
  obtain ⟨n, h1⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e1).symm
  have h2 : v = deck n u := by rw [h1]; unfold deck fullTurn; push_cast; ring
  have h3 : u ∉ Wl (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) := by
    rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact (N29_5Fin.range_notMem_sides h.line_f x).1 hu.1
    · exact (N29_5Fin.range_notMem_sides h.line_g x).2 hu.2
  have h4 := (N55_1Fin.inner_sheet S h3 hu' n).1 (h2 ▸ h.bn_sub hv)
  rw [h2, h4, dz]

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
