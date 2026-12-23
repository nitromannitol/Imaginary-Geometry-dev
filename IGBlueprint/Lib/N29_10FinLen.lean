import IGBlueprint.Lib.N29_10FinCel

/-!
# Node 29.10, step 3: the two lenses

If the loop `[u,v]` is a contact `(u,v)`, the point of time `v` on the lower wall is no contact and its lens opens between the
times `s` and `v`; the point of time `s` on the upper wall is no contact and its lens closes at `(u,v)`. If the loop is a contact
`(v,u)`, the walls change their roles.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_10Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin

local notation "sg" => N24_5Ray.sig

/-- A finite point of a compactified line has a time. -/
theorem time_of {g : ℝ → ℂ} {x : ℝ} {z : ℂ} (hx : x ∈ Icc (0 : ℝ) 1) (h : lineArc g x = pk z) : ∃ y, x = sg y ∧ g y = z := by
  have h1 := mem_Ioo_of_Diam hx (h ▸ pk_mem z)
  refine ⟨N29_5Fin.lt x, (N28_4Fin.sig_log' h1.1 h1.2).symm, ?_⟩
  rw [lineArc_mid h1] at h
  exact pk_injective h

theorem sg_lt {x y : ℝ} : sg x < sg y ↔ x < y := N24_5Ray.sig_strictMono.lt_iff_lt
theorem sg_le {x y : ℝ} : sg x ≤ sg y ↔ x ≤ y := N24_5Ray.sig_strictMono.le_iff_le

/-- **Step 3.** -/
theorem step_lens : StepLens := by
  intro a c η u s v t ha hc hB hη L hC
  have hB' : Below a.pos (deck 1 ∘ a.pos) := hc ▸ hB
  have hcl : ProperLine c.pos := hc ▸ properLine_deck ha 1
  have huv := L.us.trans L.sv
  have hex : ∀ {x y : ℝ}, Contact a.pos x y → η x = η y := fun h => by rw [← hη, ← hη, h.exp]
  have hdk : ∀ x, Complex.exp (deck 1 (a.pos x)) = η x := fun x => by
    rw [← hη, Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by simp only [deck, fullTurn]; push_cast; ring⟩
  have hcp : ∀ x, c.pos x = deck 1 (a.pos x) := fun x => congrFun hc x
  have arc : ∀ {x y : ℝ}, Contact a.pos x y → lineArc a.pos (sg x) = lineArc c.pos (sg y) := fun h => by
    rw [arc_sig, arc_sig, hcp]; exact congrArg pk h
  -- a contact as an equation of the compactified lines
  have low : ∀ {x r : ℝ}, r ∈ Icc (0 : ℝ) 1 → lineArc a.pos (sg x) = lineArc c.pos r → ∃ y, r = sg y ∧ Contact a.pos x y :=
    fun {x r} hr h => by
      obtain ⟨y, h1, h2⟩ := time_of (g := c.pos) hr (h.symm.trans (arc_sig _ _))
      exact ⟨y, h1, by rw [hcp] at h2; exact h2.symm⟩
  have upp : ∀ {y r : ℝ}, r ∈ Icc (0 : ℝ) 1 → lineArc a.pos r = lineArc c.pos (sg y) → ∃ x, r = sg x ∧ Contact a.pos x y :=
    fun {y r} hr h => by
      obtain ⟨x, h1, h2⟩ := time_of (g := a.pos) hr (h.trans (arc_sig _ _))
      exact ⟨x, h1, by rw [hcp] at h2; exact h2⟩
  have hlate : ∀ w ≥ t, η w ≠ η v := fun w hw he => by
    rcases L.base w he with h | h <;> linarith [L.vt]
  rcases hC with ⟨c1, t', ht', c2⟩ | ⟨c1, t', ht', c2⟩
  · -- the loop is the contact `(u,v)`
    have noC : ∀ {w r : ℝ}, r ∈ Ioo u v → ¬ Contact a.pos w r := fun {w r} hr h => by
      rcases le_or_gt w u with h1 | h1
      · exact L.fresh w h1 r hr (hex h)
      · exact absurd (c1.lt ha hB' h h1) (not_lt.2 hr.2.le)
    constructor
    · obtain ⟨s₀, s₁, t₀, t₁, h, hv⟩ := cell_lower ha hcl hB (sig_Ioo v) fun r hr he => by
        obtain ⟨y, -, h1⟩ := low hr he
        rcases L.base y (hex h1).symm with rfl | rfl
        · exact absurd (c1.lt ha hB' h1 huv) (not_lt.2 huv.le)
        · exact h1.ne rfl
      have h0 : sg s ≤ s₀ := by
        by_contra! h1
        exact h.free _ ⟨h1, (sg_lt.2 L.sv).trans hv.2⟩ _ (N24_5Ray.sig_mem t') (arc c2)
      have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨(N24_5Ray.sig_pos s).trans_le h0, hv.1.trans (N24_5Ray.sig_lt_one v)⟩
      obtain ⟨x, hx, -⟩ := time_of (g := a.pos) h.s0I (lineArc_mid hs0)
      rw [hx] at h0 hv
      obtain ⟨l, hl, hen, -, hd⟩ := lens_of_cell ha hc hB h
      refine ⟨l, hl, u, a.pos x, by rw [hen, hx, arc_sig], ?_, fun w hw => ?_⟩
      · rw [L.loop, ← hη]
        exact wall_frontier ha hc hB h hl hd (Or.inl ⟨sg v, ⟨by rw [hx]; exact hv.1.le, hv.2.le⟩, arc_sig _ _⟩) rfl
      · rw [hη]; exact L.fresh w hw x ⟨L.us.trans_le (sg_le.1 h0), sg_lt.1 hv.1⟩
    · obtain ⟨s₀, s₁, t₀, t₁, h, hv⟩ := cell_upper ha hcl hB (sig_Ioo s) fun r hr he => by
        obtain ⟨x, -, h1⟩ := upp hr he
        exact noC ⟨L.us, L.sv⟩ h1
      have h1 : t₁ ≤ sg v := by
        by_contra! h1
        exact free_upper ha hcl hB h (N24_5Ray.sig_mem u) ⟨hv.1.trans (sg_lt.2 L.sv), h1⟩ (arc c1)
      have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨(N24_5Ray.sig_pos s).trans hv.2, h1.trans_lt (N24_5Ray.sig_lt_one v)⟩
      obtain ⟨y, hy, -⟩ := time_of (g := c.pos) h.t1I (lineArc_mid ht1)
      have hcy := h.closing
      rw [hy] at hcy h1 hv
      obtain ⟨x, hx, h2⟩ := upp h.s1I hcy
      have hyv : y = v := by
        by_contra hne
        exact noC ⟨L.us.trans (sg_lt.1 hv.2), lt_of_le_of_ne (sg_le.1 h1) hne⟩ h2
      obtain ⟨l, hl, -, hxt, hd⟩ := lens_of_cell ha hc hB h
      refine ⟨l, hl, t, a.pos x, by rw [hxt, hx, arc_sig], ?_,
        lens_bounded ha hc h hd (hx ▸ N24_5Ray.sig_lt_one x), fun w hw => ?_⟩
      · rw [← L.back, ← hdk]
        exact wall_frontier ha hc hB h hl hd (Or.inr ⟨sg s, ⟨hv.1.le, by rw [hy]; exact hv.2.le⟩, by rw [arc_sig, hcp]⟩)
          ((hdk s).trans (hη s).symm)
      · rw [hη, hex h2, hyv]; exact hlate w hw
  · -- the loop is the contact `(v,u)`
    have noC : ∀ {w r : ℝ}, r ∈ Ioo u v → ¬ Contact a.pos r w := fun {w r} hr h =>
      L.fresh w (h.lt ha hB' c1 hr.2).le r hr (hex h).symm
    constructor
    · obtain ⟨s₀, s₁, t₀, t₁, h, hv⟩ := cell_upper ha hcl hB (sig_Ioo v) fun r hr he => by
        obtain ⟨x, -, h1⟩ := upp hr he
        rcases L.base x (hex h1) with rfl | rfl
        · exact absurd (h1.lt ha hB' c1 huv) (not_lt.2 huv.le)
        · exact h1.ne rfl
      have h0 : sg s ≤ t₀ := by
        by_contra! h1
        exact free_upper ha hcl hB h (N24_5Ray.sig_mem t') ⟨h1, (sg_lt.2 L.sv).trans hv.2⟩ (arc c2)
      have ht0 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨(N24_5Ray.sig_pos s).trans_le h0, hv.1.trans (N24_5Ray.sig_lt_one v)⟩
      obtain ⟨y, hy, -⟩ := time_of (g := c.pos) h.t0I (lineArc_mid ht0)
      rw [hy] at h0 hv
      obtain ⟨l, hl, hen, -, hd⟩ := lens_of_cell ha hc hB h
      refine ⟨l, hl, u, deck 1 (a.pos y), by rw [hen, h.opening, hy, arc_sig, hcp], ?_, fun w hw => ?_⟩
      · rw [L.loop, ← hdk]
        exact wall_frontier ha hc hB h hl hd (Or.inr ⟨sg v, ⟨by rw [hy]; exact hv.1.le, hv.2.le⟩, by rw [arc_sig, hcp]⟩)
          ((hdk v).trans (hη v).symm)
      · rw [hdk]; exact L.fresh w hw y ⟨L.us.trans_le (sg_le.1 h0), sg_lt.1 hv.1⟩
    · obtain ⟨s₀, s₁, t₀, t₁, h, hv⟩ := cell_lower ha hcl hB (sig_Ioo s) fun r hr he => by
        obtain ⟨y, -, h1⟩ := low hr he
        exact noC ⟨L.us, L.sv⟩ h1
      have h1 : s₁ ≤ sg v := by
        by_contra! h1
        exact h.free _ ⟨hv.1.trans (sg_lt.2 L.sv), h1⟩ _ (N24_5Ray.sig_mem u) (arc c1)
      have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨(N24_5Ray.sig_pos s).trans hv.2, h1.trans_lt (N24_5Ray.sig_lt_one v)⟩
      obtain ⟨x, hx, -⟩ := time_of (g := a.pos) h.s1I (lineArc_mid hs1)
      have hcx := h.closing
      rw [hx] at hcx h1 hv
      obtain ⟨y, -, h2⟩ := low h.t1I hcx
      have hxv : x = v := by
        by_contra hne
        exact noC ⟨L.us.trans (sg_lt.1 hv.2), lt_of_le_of_ne (sg_le.1 h1) hne⟩ h2
      obtain ⟨l, hl, -, hxt, hd⟩ := lens_of_cell ha hc hB h
      refine ⟨l, hl, t, a.pos x, by rw [hxt, hx, arc_sig], ?_, lens_bounded ha hc h hd hs1.2, fun w hw => ?_⟩
      · rw [← L.back, ← hη]
        exact wall_frontier ha hc hB h hl hd (Or.inl ⟨sg s, ⟨hv.1.le, by rw [hx]; exact hv.2.le⟩, arc_sig _ _⟩) rfl
      · rw [hη, hxv]; exact hlate w hw

end IGBlueprint.Lib.N29_10Fin
