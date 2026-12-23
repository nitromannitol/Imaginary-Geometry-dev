import IGBlueprint.Lib.N72_3FinCfgBel

/-!
# Node 72.3, `CfgStep`: the band of the two lines

`str`: the lines `Fl`, `Gl` are two lines with lenses between them (`N48_4Fin.Str`). `con_iff`: their contacts are the images of the new contacts of the walls, and the root.
`cell_left`, `cell_right`: the lenses before the root are in the left half-plane, the lens after it in the right one. `path_bd`: the later path is in the band of the two lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk unpk lineArc lineArc_mid Diam continuousOn_unpk isOpen_Diam unpk_pk pk_mem)
open IGBlueprint.Lib.N48_4Fin (Str)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)

/-- A line as a passage. -/
def Pa (f : ℝ → ℂ) : Passage := ⟨univ, f, fun _ _ => 0, 0⟩

theorem pk_closure {S : Set ℂ} {z : ℂ} (h : pk z ∈ closure (S ∩ Diam)) : z ∈ closure (pk ⁻¹' S) := by
  have h1 : (𝓝[S ∩ Diam] (pk z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h
  have h2 : Tendsto unpk (𝓝[S ∩ Diam] (pk z)) (𝓝 z) := by
    have := (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds (pk_mem z))).tendsto
    rw [unpk_pk] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨v, rfl⟩ : w ∈ range pk := N29_5Fin.range_pk ▸ hw.2
  rw [mem_preimage, unpk_pk]; exact hw.1

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

/-- **The contacts of the two lines.** -/
theorem con_cases {y x : ℝ} (e1 : Fl a b E y₁ q y = Gl b E x₀ x) : (y < y₁ ∧ x < x₀ ∧ a.pos y = b.pos x) ∨ (y = y₁ + 1 ∧ x = x₀) := by
  rcases lt_or_ge y y₁ with hy | hy <;> rcases lt_or_ge x x₀ with hx | hx
  · rw [fl_lt hy, gl_lt hx] at e1
    exact Or.inl ⟨hy, hx, h.fw_inj (h.nwa hy) (h.nwb hx) e1⟩
  · rw [fl_lt hy, gl_ge hx] at e1
    exfalso
    have h1 : (Fw b E (a.pos y)).re = x - x₀ := by rw [e1]; rfl
    have h2 := (h.fw_spec (h.nwa hy)).1
    have h3 : x - x₀ = 0 := le_antisymm (h1 ▸ h2) (by linarith)
    have h4 := h.fw_axis (h.nwa hy) (h1.trans h3)
    rw [e1, tg_im, h3, min_eq_left zero_le_one] at h4
    exact lt_irrefl _ h4
  · rw [fl_ge hy, gl_lt hx] at e1
    exact absurd e1.symm (h.fw_ne_tl (h.nwb hx) _)
  · rw [fl_ge hy, gl_ge hx] at e1
    have h1 : (tl q (y - y₁)).re = x - x₀ := by rw [e1]; rfl
    have h2 : (tl q (y - y₁)).im = min (x - x₀) 1 := by rw [e1]; rfl
    rcases hx.eq_or_lt with h3 | h3
    · subst h3
      rw [sub_self] at h1 h2
      rw [min_eq_left zero_le_one] at h2
      exact Or.inr ⟨by linarith [tl_zero h.hq.2 h1 h2], rfl⟩
    · rw [tl_right (by rw [h1]; linarith)] at h2
      have : 0 < min (x - x₀) 1 := lt_min (by linarith) one_pos
      linarith

theorem con_of {y x : ℝ} (hy : y < y₁) (hx : x < x₀) (e1 : a.pos y = b.pos x) : Fl a b E y₁ q y = Gl b E x₀ x := by rw [fl_lt hy, gl_lt hx, e1]

theorem str : Str (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) := by
  refine ⟨h.line_f, h.line_g, h.bel_fg, h.bel_gf, fun u v huv hs => ?_, fun u v huv hs => ?_⟩
  · rcases lt_or_ge u y₁ with hu | hu
    · have hw : u < min v ((u + y₁) / 2) := lt_min huv (by linarith)
      refine h.sf.str.na u _ hw ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : y < y₁ := by have := hy.2.trans (min_le_right _ _); linarith
      obtain ⟨x, hx⟩ := hs ⟨y, ⟨hy.1, hy.2.trans (min_le_left _ _)⟩, rfl⟩
      rcases h.con_cases hx.symm with ⟨-, -, h1⟩ | ⟨h1, -⟩
      · exact ⟨x, h1.symm⟩
      · linarith
    · have key : ∀ y ∈ Icc u v, y = y₁ + 1 := fun y hy => by
        obtain ⟨x, hx⟩ := hs ⟨y, hy, rfl⟩
        rcases h.con_cases hx.symm with ⟨h1, -⟩ | ⟨h1, -⟩
        · linarith [hy.1]
        · exact h1
      linarith [key u ⟨le_rfl, huv.le⟩, key v ⟨huv.le, le_rfl⟩]
  · rcases lt_or_ge u x₀ with hu | hu
    · have hw : u < min v ((u + x₀) / 2) := lt_min huv (by linarith)
      refine h.sf.str.nc u _ hw ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : y < x₀ := by have := hy.2.trans (min_le_right _ _); linarith
      obtain ⟨x, hx⟩ := hs ⟨y, ⟨hy.1, hy.2.trans (min_le_left _ _)⟩, rfl⟩
      rcases h.con_cases hx with ⟨-, -, h1⟩ | ⟨-, h1⟩
      · exact ⟨x, h1⟩
      · linarith
    · have key : ∀ y ∈ Icc u v, y = x₀ := fun y hy => by
        obtain ⟨x, hx⟩ := hs ⟨y, hy, rfl⟩
        rcases h.con_cases hx with ⟨-, h1, -⟩ | ⟨-, h1⟩
        · linarith [hy.1]
        · exact h1
      linarith [key u ⟨le_rfl, huv.le⟩, key v ⟨huv.le, le_rfl⟩]

/-! ### The gap off the axis -/

theorem low_f {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.im < 0) (h3 : z.re = 0 → z.im < fullTurn * q) : z ∈ downSet (Fl a b E y₁ q) := by
  refine h.line_f.mem_downSet_of_ray fun t ht => ?_
  rintro ⟨x, e1⟩
  have a1 : (Fl a b E y₁ q x).re = z.re := by rw [e1]; simp
  have a2 : (Fl a b E y₁ q x).im = z.im - t := by rw [e1]; simp
  rcases h1.eq_or_lt with h4 | h4
  · have h5 := h3 h4.symm
    rcases lt_or_ge x y₁ with hx | hx
    · rw [fl_lt hx] at a1 a2
      have := h.fw_axis (h.nwa hx) (a1.trans h4.symm); linarith
    · rw [fl_ge hx] at a2
      have h6 : fullTurn * q ≤ (tl q (x - y₁)).im := by
        have h7 : max 0 (1 - (x - y₁)) ≤ 1 := max_le zero_le_one (by linarith)
        show _ ≤ fullTurn * (q * max 0 (1 - (x - y₁)))
        have : q ≤ q * max 0 (1 - (x - y₁)) := by nlinarith [h.hq.2]
        exact mul_le_mul_of_nonneg_left this ft_pos.le
      linarith
  · have := h.fl_right x (by rw [a1]; exact h4)
    linarith

/-- The gap does not meet the axis; on the right it is a wedge at the root. -/
theorem gap_cases {z : ℂ} (hz : z ∈ Gap (Fl a b E y₁ q) (Gl b E x₀)) : z ∈ Hl ∨ (0 < z.re ∧ 0 < z.im ∧ z.im ≤ z.re) := by
  obtain ⟨h1, h2⟩ := hz
  have h3 : z ∉ downSet (Fl a b E y₁ q) := fun h3 => Set.disjoint_left.1 h.line_f.sides.2.2.1 h1 h3
  rcases lt_or_ge z.re 0 with h4 | h4
  · exact Or.inl h4
  have h5 : z.im ≤ z.re := not_lt.1 fun h5 => h.cone_g h4 h5 h2
  have hno : ∀ r : ℝ, 0 ≤ r → z ≠ tl q r := fun r hr e1 =>
    (N29_5Fin.range_notMem_sides h.line_f (y₁ + r)).1 (by rw [fl_ge (by linarith), add_sub_cancel_left, ← e1]; exact h1)
  rcases h4.eq_or_lt with h6 | h6
  · exfalso
    refine h3 (h.low_f h4 (lt_of_le_of_ne (h6 ▸ h5) fun h7 => ?_) fun _ => not_le.1 fun h7 => ?_)
    · exact hno 1 zero_le_one (by rw [tl_axis le_rfl]; simp only [sub_self, mul_zero, ax_zero]; exact Complex.ext h6.symm h7)
    · have hq := h.hq.2
      have hz0 : z.im ≤ 0 := h6 ▸ h5
      have h8 : 0 ≤ z.im / (fullTurn * q) := div_nonneg_of_nonpos hz0 (by nlinarith [ft_pos])
      have h9 : z.im / (fullTurn * q) ≤ 1 := (div_le_one_of_neg (by nlinarith [ft_pos])).2 h7
      refine hno (1 - z.im / (fullTurn * q)) (by linarith) ?_
      rw [tl_axis (by linarith), sub_sub_cancel]
      refine Complex.ext (by rw [ax_re, h6]) ?_
      rw [ax_im]; field_simp [ft_pos.ne', hq.ne]
  · refine Or.inr ⟨h6, not_le.1 fun h7 => ?_, h5⟩
    rcases h7.eq_or_lt with h8 | h8
    · refine hno (z.re + 1) (by linarith) (Complex.ext ?_ ?_)
      · show _ = max 0 (z.re + 1 - 1); rw [add_sub_cancel_right, max_eq_right h4]
      · rw [h8, tl_right]; show 0 < max 0 (z.re + 1 - 1); rw [add_sub_cancel_right, max_eq_right h4]; exact h6
    · exact h3 (h.low_f h4 h8 fun h9 => absurd h9 h6.ne')

/-- A cell is on one side of the axis. -/
theorem cell_or {s₀ s₁ σ₀ σ₁ : ℝ} (hc : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) :
    pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) ⊆ Hl ∨
      pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) ⊆ {z | 0 < z.re ∧ 0 < z.im ∧ z.im ≤ z.re} := by
  set C := pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁)
  have hg : C ⊆ Gap (Fl a b E y₁ q) (Gl b E x₀) := fun w hw => N29_5Fin.pk_image_iff.1 (hc.inside_gap h.line_f h.line_g h.bel_fg hw)
  rcases C.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0]; exact Or.inl (empty_subset _)
  have hp : IsPreconnected C := by
    rw [show C = _ from (hc.comp_eq h.line_f h.line_g h.bel_fg hz).symm]; exact isPreconnected_connectedComponentIn
  have h1 : C ⊆ Hl ∪ {z | 0 < z.re} := fun w hw => (h.gap_cases (hg hw)).imp id fun h => h.1
  have hd : Disjoint Hl {z : ℂ | 0 < z.re} := Set.disjoint_left.2 fun z (h1 : z.re < 0) (h2 : 0 < z.re) => by linarith
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rcases h1 hz with h2 | h2
  · exact Or.inl (hp.subset_left_of_subset_union open_Hl ho hd h1 ⟨z, hz, h2⟩)
  · have h3 := hp.subset_right_of_subset_union open_Hl ho hd h1 ⟨z, hz, h2⟩
    exact Or.inr fun w hw => (h.gap_cases (hg hw)).resolve_left fun h4 => Set.disjoint_left.1 hd h4 (h3 hw)

/-- The arc of a cell on the lower line is in the closure of the cell. -/
theorem arc_cl {s₀ s₁ σ₀ σ₁ : ℝ} (hc : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) {u : ℝ} (hu : u ∈ Ioo s₀ s₁) :
    Fl a b E y₁ q (N29_5Fin.lt u) ∈ closure (pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁)) := by
  have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hc.s0.trans_lt hu.1, hu.2.trans_le hc.s1⟩
  refine pk_closure ?_
  rw [inter_eq_left.2 hc.inside_Diam, InteractingSLE.WangWu.closure_jordanIn (hc.jordan h.line_f h.line_g), ← lineArc_mid hu1]
  exact Or.inr (Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩)

variable {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (hσ' : N29_5Fin.lt σ = y₁ + 1)
include hσ hσ'

theorem cell_left {s₀ s₁ σ₀ σ₁ : ℝ} (hc : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) (hs : s₁ ≤ σ) :
    pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) ⊆ Hl := by
  refine (h.cell_or hc).resolve_right fun h1 => ?_
  obtain ⟨u, hu⟩ := exists_between hc.slt
  have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hc.s0.trans_lt hu.1, hu.2.trans_le hc.s1⟩
  have h2 := closure_mono h1 (h.arc_cl hc hu)
  have h3 : closure {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.im ≤ z.re} ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ z.re} :=
    closure_minimal (fun z hz => ⟨hz.2.1.le, hz.2.2⟩) ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im Complex.continuous_re))
  obtain ⟨h4, h5⟩ := h3 h2
  have h6 : N29_5Fin.lt u < y₁ + 1 := hσ' ▸ N29_5Fin.lt_strictMono hu1 hσ (hu.2.trans_le hs)
  have h7 : (Fl a b E y₁ q (N29_5Fin.lt u)).re ≤ 0 := by
    rcases lt_or_ge (N29_5Fin.lt u) y₁ with h8 | h8
    · rw [fl_lt h8]; exact (h.fw_spec (h.nwa h8)).1
    · rw [fl_ge h8, tl_axis (by linarith), ax_re]
  have h8 : Fl a b E y₁ q (N29_5Fin.lt u) = Fl a b E y₁ q (y₁ + 1) := by
    rw [fl_root]; exact Complex.ext (le_antisymm h7 (h4.trans h5)) (le_antisymm (h5.trans h7) h4)
  exact h6.ne (h.line_f.inj h8)

theorem cell_right {s₀ s₁ σ₀ σ₁ : ℝ} (hc : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) (hs : σ ≤ s₀) :
    pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ σ₀ σ₁) ⊆ {z | 0 < z.re} := by
  refine Subset.trans ((h.cell_or hc).resolve_left fun h1 => ?_) fun z hz => hz.1
  obtain ⟨u, hu⟩ := exists_between hc.slt
  have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hc.s0.trans_lt hu.1, hu.2.trans_le hc.s1⟩
  have h2 := closure_mono h1 (h.arc_cl hc hu)
  have h3 : closure Hl ⊆ {z : ℂ | z.re ≤ 0} := closure_minimal (fun z hz => le_of_lt (show z.re < 0 from hz)) (isClosed_le Complex.continuous_re continuous_const)
  have h6 : y₁ + 1 < N29_5Fin.lt u := hσ' ▸ N29_5Fin.lt_strictMono hσ hu1 (hs.trans_lt hu.1)
  have h4 : (Fl a b E y₁ q (N29_5Fin.lt u)).re ≤ 0 := h3 h2
  rw [fl_ge (by linarith)] at h4
  have : N29_5Fin.lt u - y₁ - 1 ≤ 0 := (le_max_right _ _).trans h4
  linarith

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
