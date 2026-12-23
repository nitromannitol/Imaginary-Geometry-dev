import IGBlueprint.Lib.N53_1FinCOrd

/-!
# Node 53.1: the past of a path through the lenses

For a path `S` with its lenses (`Run`): a contact is visited once (`Run.once`), the points of a wall which are visited before a contact are farther out
(`Run.outer`), a point of an open lens is visited only in the time interval of the lens (`Run.time_lens`). `sheets_closed`: a union of sheets of a past is closed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}
  {l l' : Lens} {P : ℝ → ℝ}

theorem sI (x : ℝ) : Real.sigmoid x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (sig_mem x)

/-- The two walls with the positions of the path. -/
structure Walls2 (a c : Passage) (T : Set Lens) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (s₀ s₁ t₀ t₁ : Lens → ℝ) (P P' : ℝ → ℝ) : Prop where
  C : ∀ l ∈ T, Cof a c l (s₀ l) (s₁ l) (t₀ l) (t₁ l)
  W : Wal a c T a.pos (Con a c) s₀ s₁
  W' : Wal a c T c.pos (Con c a) t₀ t₁
  p : Pst T φ S a.pos (Con a c) s₀ s₁ P
  p' : Pst T φ S c.pos (Con c a) t₀ t₁ P'

theorem Run.walls2 (H : Run a c T B φ S) : ∃ s₀ s₁ t₀ t₁ P P', Walls2 a c T φ S s₀ s₁ t₀ t₁ P P' := by
  obtain ⟨s₀, s₁, t₀, t₁, hC, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨P', hP'⟩ := H.exists_pos W'
  exact ⟨s₀, s₁, t₀, t₁, P, P', hC, W, W', hP, hP'⟩

theorem once_of (W : Wal a c T f Z u w) (hP : Pst T φ S f Z u w P) {s t : ℝ} (ht : S t ∈ range a.pos ∩ range c.pos) (e : S s = S t) : s = t := by
  obtain ⟨y, hy, h⟩ := W.hit _ ht
  exact Real.sigmoid_injective (hP.once hy (sI s) (sI t) (by rw [stp_sig, e, h]) (by rw [stp_sig, h]))

theorem outer_of (H : Run a c T B φ S) (W : Wal a c T f Z u w) (hP : Pst T φ S f Z u w P) {s t x x' : ℝ}
    (ht : S t ∈ range a.pos ∩ range c.pos) (e : f x = S t) (e' : f x' = S s) (h : s < t) : x < x' := by
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h1 | h1
  · exact h.ne (once_of W hP ht (by rw [← e', h1, e]))
  obtain ⟨r, hr, h2, h3⟩ := H.order W hP (sI x').1 (Real.sigmoid_lt h1) (sI x).2 (sI s) (by rw [stp_sig, arc_sig, e'])
  rw [arc_sig, e] at h3
  rcases Icc_cases hr with rfl | rfl | h4
  · rw [stp_zero] at h3; exact one_notMem_Diam (h3 ▸ pk_mem _)
  · rw [stp_one] at h3; exact neg_one_notMem_Diam (h3 ▸ pk_mem _)
  · rw [stp_mid S h4] at h3
    have h5 := once_of W hP ht (pk_injective h3)
    rw [← sig_lt h4, h5] at h2
    exact absurd (Real.sigmoid_lt_iff.1 h2) (not_lt.2 h.le)

namespace Run

theorem once (H : Run a c T B φ S) {s t : ℝ} (ht : S t ∈ range a.pos ∩ range c.pos) (e : S s = S t) : s = t := by
  obtain ⟨_, _, _, _, _, _, h⟩ := walls2 H
  exact once_of h.W h.p ht e

/-- **On both walls the past before a contact is farther out.** -/
theorem outer (H : Run a c T B φ S) {s t : ℝ} (ht : S t ∈ range a.pos ∩ range c.pos) (h : s < t) :
    (∀ x x', a.pos x = S t → a.pos x' = S s → x < x') ∧ ∀ x x', c.pos x = S t → c.pos x' = S s → x < x' := by
  obtain ⟨_, _, _, _, _, _, k⟩ := walls2 H
  exact ⟨fun x x' e e' => outer_of H k.W k.p ht e e' h, fun x x' e e' => outer_of H k.W' k.p' ht e e' h⟩

variable (H : Run a c T B φ S)
include H

theorem dom_gap (hl : l ∈ T) : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := by
  obtain ⟨z₀, -, h1⟩ := (H.inc l hl).2.1
  exact h1 ▸ connectedComponentIn_subset _ _

theorem dom_conn (hl : l ∈ T) : IsPreconnected (points l.dom) := by
  obtain ⟨z₀, -, h1⟩ := (H.inc l hl).2.1
  exact h1 ▸ isPreconnected_connectedComponentIn

theorem dom_ne (hl : l ∈ T) : (points l.dom).Nonempty := by
  obtain ⟨z₀, h, h1⟩ := (H.inc l hl).2.1
  exact ⟨z₀, h1 ▸ mem_connectedComponentIn h⟩

theorem mem_cl (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : S (φ l v) ∈ closure (points l.dom) := by
  rw [H.path l hl v hv]; exact H.toBase.lp_mem hl hv

theorem dom_eq (hl : l ∈ T) (hl' : l' ∈ T) {z : ℂ} (h : z ∈ points l.dom) (h' : z ∈ points l'.dom) : l = l' := by
  obtain ⟨z₀, -, h1⟩ := (H.inc l hl).2.1
  obtain ⟨z₁, -, h2⟩ := (H.inc l' hl').2.1
  refine H.one l hl l' hl' ?_
  rw [h1] at h ⊢; rw [h2] at h' ⊢
  rw [connectedComponentIn_eq h, connectedComponentIn_eq h']

/-- **A point of an open lens is visited in the time of the lens.** -/
theorem time_lens (hl : l ∈ T) {t : ℝ} (h : S t ∈ points l.dom) : t ∈ φ l '' Ioo 0 1 := by
  rcases H.cov t with ⟨l', hl', v, hv, e⟩ | ⟨⟨x, hx⟩, -⟩
  · have h1 := mem_cl H hl' (Ioo_subset_Icc_self hv)
    rw [e] at h1
    obtain ⟨z, h2, h3⟩ := mem_closure_iff.1 h1 _ l.dom.isOpen h
    rw [dom_eq H hl hl' h2 h3]
    exact ⟨v, hv, e⟩
  · exact absurd (hx ▸ (dom_gap H hl h).1) (range_notMem_sides H.str.la x).1

/-- The ends of a lens are contacts. -/
theorem end_con (hl : l ∈ T) : S (φ l 0) ∈ range a.pos ∩ range c.pos ∧ S (φ l 1) ∈ range a.pos ∩ range c.pos := by
  have key : ∀ v ∈ ({0, 1} : Set ℝ), S (φ l v) ∈ range a.pos ∩ range c.pos := by
    intro v hv
    have hvI : v ∈ Icc (0:ℝ) 1 := by rcases hv with rfl | rfl; exacts [i0, i1]
    rcases H.cov (φ l v) with ⟨l', hl', v', hv', e⟩ | h
    · exfalso
      -- near the end the path is in both lenses
      have hB := H.toBase
      have e0 : φ l' v' ∈ φ l' '' Ioo 0 1 := ⟨v', hv', rfl⟩
      have ho : ∀ᶠ r in 𝓝 v', r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds hv'.1 hv'.2
      have h0 : φ l' 0 < φ l v := e ▸ H.mono l' hl' i0 (Ioo_subset_Icc_self hv') hv'.1
      have h1 : φ l v < φ l' 1 := e ▸ H.mono l' hl' (Ioo_subset_Icc_self hv') i1 hv'.2
      have h2 : ∀ᶠ r in 𝓝[Icc 0 1] v, φ l r ∈ Ioo (φ l' 0) (φ l' 1) := (H.cont l hl v hvI).eventually_mem (Ioo_mem_nhds h0 h1)
      obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo (0:ℝ) 1, φ l r ∈ Ioo (φ l' 0) (φ l' 1) := by
        have h3 : v ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hvI
        have h4 := mem_closure_iff_nhdsWithin_neBot.1 h3
        exact ((h2.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and self_mem_nhdsWithin).exists.imp fun r h => ⟨h.2, h.1⟩
      obtain ⟨r', hr1, hr2⟩ := intermediate_value_Ioo zero_le_one (H.cont l' hl') hr'
      have := H.disj l hl l' hl' ⟨_, ⟨r, hr, rfl⟩, r', hr1, hr2⟩
      subst this
      have h5 := (H.mono l hl).injOn (Ioo_subset_Icc_self hv') hvI e
      rcases hv with rfl | rfl
      · exact hv'.1.ne' h5
      · exact hv'.2.ne h5
    · exact h
  exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩

/-- A lens with a time after the end of `l` is later than `l`. -/
theorem later (hl : l ∈ T) (hl' : l' ∈ T) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (h : φ l 1 < φ l' v) : φ l 1 ≤ φ l' 0 := by
  by_contra hn
  obtain ⟨r, hr, e⟩ := intermediate_value_Ioo hv.1.le ((H.cont l' hl').mono (Icc_subset_Icc_right hv.2.le)) ⟨not_le.1 hn, h⟩
  have h1 := end_con H hl
  have h2 : φ l 1 ∈ φ l' '' Ioo 0 1 := ⟨r, ⟨hr.1, hr.2.trans hv.2⟩, e⟩
  -- a contact is not inside the time of a lens
  have h3 := end_con H hl'
  have h0 : φ l' 0 < φ l 1 := not_le.1 hn
  have h4 : ∀ᶠ s in 𝓝[Icc 0 1] (1:ℝ), φ l s ∈ Ioo (φ l' 0) (φ l' v) := (H.cont l hl 1 i1).eventually_mem (Ioo_mem_nhds h0 h)
  have h5 : (𝓝[Ioo 0 1] (1:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact i1)
  obtain ⟨s, hs, hs'⟩ := ((h4.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and self_mem_nhdsWithin).exists
  obtain ⟨r', hr1, hr2⟩ := intermediate_value_Ioo hv.1.le ((H.cont l' hl').mono (Icc_subset_Icc_right hv.2.le)) hs
  have := H.disj l hl l' hl' ⟨_, ⟨s, hs', rfl⟩, r', ⟨hr1.1, hr1.2.trans hv.2⟩, hr2⟩
  subst this
  exact absurd (H.mono l hl (Ioo_subset_Icc_self hv) i1 hv.2) (not_lt.2 h.le)

/-- The past is compact on each half-plane to the left. -/
theorem past_cpt (τ R : ℝ) : IsCompact (S '' Iic τ ∩ {z | z.re ≤ R}) := by
  obtain ⟨m, hm⟩ := (H.top.eventually_gt_atTop R).exists_forall_of_atBot
  have h1 : IsCompact (Icc m τ ∩ S ⁻¹' {z | z.re ≤ R}) := isCompact_Icc.inter_right
    ((isClosed_le Complex.continuous_re continuous_const).preimage H.cS)
  have e : S '' Iic τ ∩ {z | z.re ≤ R} = S '' (Icc m τ ∩ S ⁻¹' {z | z.re ≤ R}) := by
    ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, h⟩
      refine ⟨s, ⟨⟨?_, hs⟩, h⟩, rfl⟩
      by_contra hn
      exact absurd h (not_le.2 (hm s (not_le.1 hn).le))
    · rintro ⟨s, ⟨hs, h⟩, rfl⟩
      exact ⟨⟨s, hs.2, rfl⟩, h⟩
  rw [e]; exact h1.image H.cS

end Run

end IGBlueprint.Lib.N53_1Fin
