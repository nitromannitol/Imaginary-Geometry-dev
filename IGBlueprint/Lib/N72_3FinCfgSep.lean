import IGBlueprint.Lib.N48_4FinGeo
import IGBlueprint.Lib.N55_1FinVwA

/-!
# Node 72.3, `CfgStep`: a contact separates the band

`Str a c`, a contact at the times `σ` (on `a`) and `τ` (on `c`) of the compact clocks. `Sd a c lo σ τ`: the cells on one side of the contact with the pieces of the lines there.
Both are closed, they cover the band and have only the contact in common (`sd_*`). `path_sep`: a path in the band which meets the contact once crosses there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N48_4Fin (Str)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)

/-- The times of the lines before (`true`) or after a contact. -/
def Rg : Bool → ℝ → Set ℝ
  | true, σ => Icc 0 σ
  | false, σ => Icc σ 1

/-- The part of the band on one side of a contact, in the compact plane. -/
def Sd (a c : Passage) (b : Bool) (σ τ : ℝ) : Set ℂ :=
  {w | ∃ s₀ s₁ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧ Icc s₀ s₁ ⊆ Rg b σ ∧ w ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)} ∪
    (lineArc a.pos '' Rg b σ ∪ lineArc c.pos '' Rg b τ)

variable {a c : Passage} {σ τ : ℝ}

theorem rg_closed (b : Bool) (σ : ℝ) : IsCompact (Rg b σ) := by cases b <;> exact isCompact_Icc
theorem rg_sub {b : Bool} (h : σ ∈ Icc (0 : ℝ) 1) : Rg b σ ⊆ Icc 0 1 := by
  cases b
  · exact Icc_subset_Icc_left h.1
  · exact Icc_subset_Icc_right h.2

section
variable (H : Str a c) (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (e : lineArc a.pos σ = lineArc c.pos τ)
include H hσ hτ e

/-- The cells on a side have both arcs there. -/
theorem rg_both {b : Bool} {s₀ s₁ t₀ t₁ : ℝ} (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (hs : Icc s₀ s₁ ⊆ Rg b σ) : Icc t₀ t₁ ⊆ Rg b τ := by
  have h0 := hs (left_mem_Icc.2 h.slt.le)
  have h1 := hs (right_mem_Icc.2 h.slt.le)
  cases b
  · refine Icc_subset_Icc ?_ h.t1
    by_contra hn
    exact absurd ((H.lt_iff h.s0I hσ h.t0I hτ h.opening e).2 (not_le.1 hn)) (not_lt.2 h0.1)
  · refine Icc_subset_Icc h.t0 ?_
    by_contra hn
    exact absurd ((H.lt_iff hσ h.s1I hτ h.t1I e h.closing).2 (not_le.1 hn)) (not_lt.2 h1.2)

theorem loop_sd {b : Bool} {s₀ s₁ t₀ t₁ : ℝ} (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (hs : Icc s₀ s₁ ⊆ Rg b σ) :
    loop a.pos c.pos s₀ s₁ t₀ t₁ ⊆ lineArc a.pos '' Rg b σ ∪ lineArc c.pos '' Rg b τ :=
  union_subset_union (image_mono hs) (image_mono (rg_both H hσ hτ e h hs))

theorem sd_cell {b : Bool} {s₀ s₁ t₀ t₁ : ℝ} (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (hs : Icc s₀ s₁ ⊆ Rg b σ) :
    closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) ⊆ Sd a c b σ τ := by
  rw [InteractingSLE.WangWu.closure_jordanIn (H.jor h)]
  exact union_subset (fun w hw => Or.inl ⟨_, _, _, _, h, hs, hw⟩) fun w hw => Or.inr (loop_sd H hσ hτ e h hs hw)

theorem sd_closed (b : Bool) : IsClosed (Sd a c b σ τ) := by
  have h1 : IsClosed (lineArc a.pos '' Rg b σ ∪ lineArc c.pos '' Rg b τ) :=
    (((rg_closed b σ).image_of_continuousOn ((lineArc_continuousOn H.la).mono (rg_sub hσ))).union
      ((rg_closed b τ).image_of_continuousOn ((lineArc_continuousOn H.lc).mono (rg_sub hτ)))).isClosed
  refine isClosed_of_closure_subset fun w hw => ?_
  by_cases h2 : w ∈ lineArc a.pos '' Rg b σ ∪ lineArc c.pos '' Rg b τ
  · exact Or.inr h2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h1.isOpen_compl w h2
  obtain ⟨v, hv1, hv2⟩ := Metric.mem_closure_iff.1 hw ε hε
  have hvb : v ∈ ball w ε := by rwa [mem_ball, dist_comm]
  rcases hv1 with ⟨s₀, s₁, t₀, t₁, h, hs, hv⟩ | hv
  · refine Or.inl ⟨s₀, s₁, t₀, t₁, h, hs, ?_⟩
    exact InteractingSLE.WangWu.IsPreconnected.subset_jordanIn (H.jor h) (convex_ball w ε).isPreconnected
      (Set.disjoint_left.2 fun z hz hz' => hb hz (loop_sd H hσ hτ e h hs hz')) ⟨v, hvb, hv⟩ (mem_ball_self hε)
  · exact absurd hv (hb hvb)

theorem sd_cover {u : ℂ} (hu : u ∈ Bd a c) : pk u ∈ Sd a c true σ τ ∪ Sd a c false σ τ := by
  have hp : ∀ {f : ℝ → ℂ} {ρ : ℝ} (x : ℝ), pk (f x) ∈ lineArc f '' Rg true ρ ∨ pk (f x) ∈ lineArc f '' Rg false ρ := fun {f ρ} x => by
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt x
    rcases le_total t ρ with h | h
    · exact Or.inl ⟨t, ⟨ht.1.le, h⟩, lineArc_mid ht⟩
    · exact Or.inr ⟨t, ⟨h, ht.2.le⟩, lineArc_mid ht⟩
  by_cases h1 : u ∈ range a.pos
  · obtain ⟨x, rfl⟩ := h1
    exact (hp (ρ := σ) x).imp (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inl h)
  by_cases h2 : u ∈ range c.pos
  · obtain ⟨x, rfl⟩ := h2
    exact (hp (ρ := τ) x).imp (fun h => Or.inr (Or.inr h)) fun h => Or.inr (Or.inr h)
  have h3 : u ∈ Gap a.pos c.pos := ⟨by_contra fun h => h1 (mem_range_of_notMem H.la h hu.1), by_contra fun h => h2 (mem_range_of_notMem H.lc hu.2 h)⟩
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, -⟩ := exists_cell H.la H.lc H.h1 h3
  have h4 : σ ∉ Ioo s₀ s₁ := fun h5 => h.free σ h5 τ hτ e
  rcases le_or_gt s₁ σ with h5 | h5
  · exact Or.inl (Or.inl ⟨_, _, _, _, h, Icc_subset_Icc h.s0 h5, hin⟩)
  · exact Or.inr (Or.inl ⟨_, _, _, _, h, Icc_subset_Icc (not_lt.1 fun h6 => h4 ⟨h6, h5⟩) h.s1, hin⟩)

theorem sd_inter {w : ℂ} (h1 : w ∈ Sd a c true σ τ) (h2 : w ∈ Sd a c false σ τ) : w = lineArc a.pos σ := by
  have hin : ∀ {s₀ s₁ t₀ t₁ : ℝ}, Cell a.pos c.pos s₀ s₁ t₀ t₁ → w ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) →
      ¬ (w ∈ lineArc a.pos '' Icc 0 1 ∨ w ∈ lineArc c.pos '' Icc 0 1) := fun {s₀ s₁ t₀ t₁} h hw => by
    obtain ⟨z, rfl⟩ : w ∈ range pk := range_pk ▸ h.inside_Diam hw
    have hg : z ∈ Gap a.pos c.pos := pk_image_iff.1 (h.inside_gap H.la H.lc H.h1 hw)
    have hf : ∀ {f : ℝ → ℂ}, z ∉ range f → pk z ∉ lineArc f '' Icc 0 1 := fun {f} hz => by
      rintro ⟨t, ht, e⟩
      rcases Icc_cases ht with rfl | rfl | h
      · rw [lineArc_zero] at e; exact neg_one_notMem_Diam (e ▸ pk_mem z)
      · rw [lineArc_one] at e; exact one_notMem_Diam (e ▸ pk_mem z)
      · rw [lineArc_mid h] at e; exact hz ⟨_, pk_injective e⟩
    rintro (h | h)
    · exact hf (fun ⟨t, e⟩ => (range_notMem_sides H.la t).1 (e ▸ hg.1)) h
    · exact hf (fun ⟨t, e⟩ => (range_notMem_sides H.lc t).2 (e ▸ hg.2)) h
  have hs : ∀ {b : Bool}, w ∈ lineArc a.pos '' Rg b σ ∪ lineArc c.pos '' Rg b τ → w ∈ lineArc a.pos '' Icc 0 1 ∨ w ∈ lineArc c.pos '' Icc 0 1 := fun h =>
    h.imp (fun h => image_mono (rg_sub hσ) h) fun h => image_mono (rg_sub hτ) h
  rcases h1 with ⟨s₀, s₁, t₀, t₁, h, h3, h4⟩ | h1
  · rcases h2 with ⟨s₀', s₁', t₀', t₁', h', h3', h4'⟩ | h2
    · obtain ⟨rfl, rfl, -, -⟩ := H.meet_cell h h' (subset_closure h4) (subset_closure h4') fun h5 => hin h h4 (Or.inl h5.1)
      have a1 : s₁ ≤ σ := (h3 (right_mem_Icc.2 h.slt.le)).2
      have a2 : σ ≤ s₀ := (h3' (left_mem_Icc.2 h.slt.le)).1
      exact absurd h.slt (not_lt.2 (a1.trans a2))
    · exact absurd (hs h2) (hin h h4)
  · rcases h2 with ⟨s₀', s₁', t₀', t₁', h', h3', h4'⟩ | h2
    · exact absurd (hs h1) (hin h' h4')
    · rcases h1 with ⟨s, hs1, rfl⟩ | ⟨s, hs1, rfl⟩ <;> rcases h2 with ⟨t, ht, e2⟩ | ⟨t, ht, e2⟩
      · have := lineArc_injOn H.la (rg_sub hσ ht) (rg_sub hσ hs1) e2
        subst this; rw [le_antisymm hs1.2 ht.1]
      · rcases hs1.2.eq_or_lt with h | h
        · rw [h]
        · exact absurd ((H.lt_iff (rg_sub hσ hs1) hσ (rg_sub hτ ht) hτ e2.symm e).1 h) (not_lt.2 ht.1)
      · rcases ht.1.eq_or_lt with h | h
        · rw [← e2, h]
        · exact absurd ((H.lt_iff hσ (rg_sub hσ ht) hτ (rg_sub hτ hs1) e e2).1 h) (not_lt.2 hs1.2)
      · have := lineArc_injOn H.lc (rg_sub hτ ht) (rg_sub hτ hs1) e2
        subst this; rw [e, le_antisymm hs1.2 ht.1]

end

/-- **A path in the band which meets a contact once crosses there.** `J`: an interval of times on one side of the meeting. -/
theorem path_sep (H : Str a c) (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (e : lineArc a.pos σ = lineArc c.pos τ) {T : Type*} [TopologicalSpace T] {L : T → ℂ}
    {J : Set T} (hJ : IsPreconnected J) (hL : ContinuousOn L J) (hB : ∀ t ∈ J, L t ∈ Bd a c) (hno : ∀ t ∈ J, pk (L t) ≠ lineArc a.pos σ) (b : Bool)
    (h : ∃ t ∈ J, pk (L t) ∈ Sd a c b σ τ) : ∀ t ∈ J, pk (L t) ∈ Sd a c b σ τ := by
  have h1 : IsPreconnected ((fun t => pk (L t)) '' J) := hJ.image _ (continuous_pk.comp_continuousOn hL)
  obtain ⟨t, ht, hm⟩ := h
  have h2 : ((fun t => pk (L t)) '' J) ⊆ Sd a c b σ τ ∪ Sd a c (!b) σ τ := by
    rintro _ ⟨s, hs, rfl⟩
    have := sd_cover H hσ hτ e (hB s hs)
    cases b
    · exact this.symm
    · exact this
  have h3 := isPreconnected_iff_subset_of_disjoint_closed.1 h1 _ _ (sd_closed H hσ hτ e b) (sd_closed H hσ hτ e (!b)) h2 (by
    ext w
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨⟨s, hs, rfl⟩, h4, h5⟩
    refine hno s hs ?_
    cases b
    · exact sd_inter H hσ hτ e h5 h4
    · exact sd_inter H hσ hτ e h4 h5)
  intro s hs
  rcases h3 with h3 | h3
  · exact h3 ⟨s, hs, rfl⟩
  · refine absurd ?_ (hno t ht)
    have h4 := h3 ⟨t, ht, rfl⟩
    cases b
    · exact sd_inter H hσ hτ e h4 hm
    · exact sd_inter H hσ hτ e hm h4

end IGBlueprint.Lib.N72_3Fin.Cfg
