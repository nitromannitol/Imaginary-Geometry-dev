import IGBlueprint.Lib.N69_1FinOri
import IGBlueprint.Lib.N48_4FinDor
import IGBlueprint.Lib.N54_2FinLoc

/-!
# Node 69.1: a chamber between two lines is a lens

`left_hit`, `right_hit`: the boundary points of a lens on the two walls. `Nst`: a conformal map of the half-plane which runs along a sheet of the lower line
on the right and along a sheet of the upper line on the left. `Nst.zero`: the sheets are next to each other; `Nst.lens`: the image is a lens.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk Below mem_range_of_notMem range_notMem_sides)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N48_4Fin (Str Cof)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {l : Lens} {a c : Passage}

/-- Two ordered lines, the second one below the next sheet of the first one. -/
structure Pr (a c : Passage) : Prop where
  la : ProperLine a.pos
  lc : ProperLine c.pos
  h1 : Below a.pos c.pos
  h2 : Below c.pos (deck 1 ∘ a.pos)

theorem i_mem : Complex.I ∈ IGBlueprint.H := show 0 < Complex.I.im by simp

theorem Pr.of (H : Str a c) : Pr a c := ⟨H.la, H.lc, H.h1, H.h2⟩

theorem ne_line {f g : ℝ → ℂ} {t : ℝ} (h : f t ∉ range g) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : packed (f t) ≠ pt (N29_5Fin.lineArc g s) := fun e => by
  have h1 := N54_2Fin.arc_ne h s hs
  rw [N29_5Fin.lineArc_mid (N29_8Geo.il_mem t), N29_8Geo.lt_il] at h1
  exact h1 (OnePoint.coe_injective e)

/-- A boundary point of a lens which is on one wall only. -/
theorem wall_hit (H : Pr a c) (hl : l.incident a c) {v : ℂ} (h1 : v ∈ closure (points l.dom)) (h2 : v ∉ points l.dom)
    (h3 : packed v ≠ l.entry) (h3' : packed v ≠ l.exit) : ∃ x : ℝ, x ≠ 0 ∧ l.liftMap x = v := by
  obtain ⟨hL, -⟩ := N29_7Fin.exists_walls H.la H.lc hl.1 hl.2.2
  have h4 : packed v ∈ closure l.room := (OnePoint.continuous_coe.comp continuous_pk).closure_preimage_subset _
    (closure_mono (fun z hz => show packed z ∈ l.room from ⟨z, hz, rfl⟩) h1)
  obtain ⟨p, hp, ep⟩ := hl.1.2.2.2.1.surjOn h4
  have h5 : p ∉ half := fun h => by
    obtain ⟨w, hw, ew⟩ := hl.1.2.1 h
    exact h2 (N29_5Fin.pk_injective (OnePoint.coe_injective (ew.trans ep)) ▸ hw)
  rcases N48_4Fin.bdry_cases hp h5 with rfl | ⟨x, rfl⟩
  · exact absurd ep.symm h3'
  · have hx : x ≠ 0 := by
      rintro rfl
      have h6 : l.chart (realPt 0) = l.entry := by simp [Lens.entry, realPt]
      exact h3 (ep.symm.trans h6)
    refine ⟨x, hx, N29_5Fin.pk_injective (OnePoint.coe_injective ((hL.chart _ ⟨N29_7Fin.ofReal_clH _, by simpa using hx⟩).symm.trans ep))⟩

theorem dom_gap (hl : l.incident a c) : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := by
  obtain ⟨z, -, h⟩ := hl.2.1
  rw [h]; exact connectedComponentIn_subset _ _

theorem left_hit (H : Pr a c) (hl : l.incident a c) {t : ℝ} (h1 : c.pos t ∈ closure (points l.dom)) (h2 : c.pos t ∉ range a.pos) :
    ∃ x < 0, l.liftMap ((x : ℝ) : ℂ) = c.pos t := by
  obtain ⟨-, τ, σ, hW⟩ := N29_7Fin.exists_walls H.la H.lc hl.1 hl.2.2
  obtain ⟨s₀, s₁, t₀, t₁, hC, e1, e2, -⟩ := N40_4Fin.cell_of_incident H.la H.lc H.h1 hl
  obtain ⟨x, hx, e⟩ := wall_hit H hl h1 (fun h => (range_notMem_sides H.lc t).2 (dom_gap hl h).2)
    (by rw [e1]; exact ne_line h2 hC.s0I) (by rw [e2]; exact ne_line h2 hC.s1I)
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨x, h, e⟩
  · exact absurd ⟨_, (hW.right x h).symm.trans e⟩ h2

theorem right_hit (H : Pr a c) (hl : l.incident a c) {t : ℝ} (h1 : a.pos t ∈ closure (points l.dom)) (h2 : a.pos t ∉ range c.pos) :
    ∃ x > 0, l.liftMap ((x : ℝ) : ℂ) = a.pos t := by
  obtain ⟨-, τ, σ, hW⟩ := N29_7Fin.exists_walls H.la H.lc hl.1 hl.2.2
  obtain ⟨s₀, s₁, t₀, t₁, hC, e1, e2, -⟩ := N40_4Fin.cell_of_incident H.la H.lc H.h1 hl
  obtain ⟨x, hx, e⟩ := wall_hit H hl h1 (fun h => (range_notMem_sides H.la t).1 (dom_gap hl h).1)
    (by rw [e1, hC.opening]; exact ne_line h2 hC.t0I) (by rw [e2, hC.closing]; exact ne_line h2 hC.t1I)
  rcases lt_or_gt_of_ne hx with h | h
  · exact absurd ⟨_, (hW.left x h).symm.trans e⟩ h2
  · exact ⟨x, h, e⟩

/-- A connected set off a line is on one side. -/
theorem side_of {f : ℝ → ℂ} (hf : ProperLine f) {V : Set ℂ} (hV : IsPreconnected V) (h : Disjoint V (range f)) : V ⊆ upSet f ∨ V ⊆ downSet f := by
  obtain ⟨hU, hD, hd, hc, -⟩ := hf.sides'
  exact hV.subset_or_subset hU hD hd (by rw [hc]; exact h.subset_compl_right)

/-- The passage with the line moved by a deck transformation. -/
def shp (n : ℤ) (c : Passage) : Passage := { c with pos := deck n ∘ c.pos }

theorem deck_deck (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ (deck n ∘ f) = deck (m + n) ∘ f := by
  funext t; simp only [comp_apply, deck]; push_cast; ring

theorem Pr.dn (H : Pr a c) : Pr (shp (-1) c) a := by
  have h := N29_9Fin.below_shift H.lc (properLine_deck H.la 1) H.h2 (-1)
  rw [deck_deck, neg_add_cancel, N29_5Fin.deck_zero_comp] at h
  refine ⟨properLine_deck H.lc _, H.la, h, ?_⟩
  show Below a.pos (deck 1 ∘ (deck (-1) ∘ c.pos))
  rw [deck_deck, add_neg_cancel, N29_5Fin.deck_zero_comp]; exact H.h1

theorem Pr.aa (H : Pr a c) {m n : ℤ} (h : m ≤ n) : Below (deck m ∘ a.pos) (deck n ∘ a.pos) :=
  N48_1Fin.below_all H.la (H.h1.trans H.h2) h

theorem Pr.cc (H : Pr a c) {m n : ℤ} (h : m ≤ n) : Below (deck m ∘ c.pos) (deck n ∘ c.pos) :=
  N48_1Fin.below_all H.lc (H.h2.trans (N29_9Fin.below_shift H.la H.lc H.h1 1)) h

/-- **An open connected part of the gap without boundary in the gap is a lens.** -/
theorem Pr.lens (H : Pr a c) {V : Set ℂ} (h0 : V.Nonempty) (hV : IsPreconnected V) (ho : IsOpen V) (hs : V ⊆ upSet a.pos ∩ downSet c.pos)
    (hc : ∀ v ∈ closure V, v ∈ upSet a.pos → v ∈ downSet c.pos → v ∈ V) : ∃ l : Lens, l.incident a c ∧ points l.dom = V := by
  obtain ⟨z, hz⟩ := h0
  obtain ⟨l, hl, e⟩ := N40_4Fin.exists_incident H.la H.lc H.h1 H.h2 (z := z) (hs hz)
  refine ⟨l, hl, e.trans (Subset.antisymm ?_ (hV.subset_connectedComponentIn hz hs))⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho ⟨z, mem_connectedComponentIn (hs hz), hz⟩ fun w hw => ?_
  have h := connectedComponentIn_subset _ _ hw.2
  exact hc w hw.1 h.1 h.2

/-- **A map of the half-plane that runs along two sheets.** -/
structure Nst (a c : Passage) (m : ℤ) (Φ : ℂ → ℂ) (p q : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ Φ H
  inj : InjOn Φ H
  offa : ∀ j : ℤ, Disjoint (Φ '' H) (range (deck j ∘ a.pos))
  offc : ∀ j : ℤ, Disjoint (Φ '' H) (range (deck j ∘ c.pos))
  rim : closure (Φ '' H) ⊆ Φ '' H ∪ (range a.pos ∪ range (deck m ∘ c.pos))
  right : ∀ x > 0, Tendsto Φ (𝓝[H] ((x : ℝ) : ℂ)) (𝓝 (a.pos (p x)))
  left : ∀ x < 0, Tendsto Φ (𝓝[H] ((x : ℝ) : ℂ)) (𝓝 (deck m (c.pos (q x))))
  pm : StrictMonoOn p (Ioi 0)
  pc : ContinuousOn p (Ioi 0)
  freea : ∃ x > 0, a.pos (p x) ∉ range c.pos ∧ a.pos (p x) ∉ range (deck (-1) ∘ c.pos)
  freec : ∃ x < 0, c.pos (q x) ∉ range a.pos ∧ c.pos (q x) ∉ range (deck 1 ∘ a.pos)

namespace Nst
variable {m : ℤ} {Φ : ℂ → ℂ} {p q : ℝ → ℝ}

theorem conn (N : Nst a c m Φ p q) : IsPreconnected (Φ '' H) :=
  ((convex_halfSpace_im_gt 0).isPreconnected).image _ N.diff.continuousOn

theorem opn (N : Nst a c m Φ p q) : IsOpen (Φ '' H) :=
  QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H N.diff N.inj

theorem clos (_N : Nst a c m Φ p q) {x : ℝ} {v : ℂ} (h : Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 v)) : v ∈ closure (Φ '' H) := by
  have : (𝓝[H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
  exact mem_closure_of_tendsto h (by filter_upwards [self_mem_nhdsWithin] with w hw using ⟨w, hw, rfl⟩)

/-- **The image is above the lower line.** -/
theorem above (N : Nst a c m Φ p q) (H : Pr a c) : Φ '' IGBlueprint.H ⊆ upSet a.pos := by
  have ha0 := N.offa 0
  rw [N29_5Fin.deck_zero_comp] at ha0
  refine (side_of H.la N.conn ha0).resolve_right fun hD => ?_
  obtain ⟨x₀, hx₀, h1, h2⟩ := N.freea
  have H' := H.dn
  -- the image is above the sheet below
  have hU : Φ '' IGBlueprint.H ⊆ upSet (deck (-1) ∘ c.pos) := by
    refine (side_of H'.la N.conn (N.offc (-1))).resolve_right fun hd => ?_
    exact h2 (mem_range_of_notMem H'.la ((N29_5Fin.mem_closure_downSet H'.la).1 (closure_mono hd (N.clos (N.right x₀ hx₀))))
      (H'.h1.up H.la _))
  have hin : ∀ v ∈ closure (Φ '' IGBlueprint.H), v ∈ upSet (deck (-1) ∘ c.pos) → v ∈ downSet a.pos → v ∈ Φ '' IGBlueprint.H := by
    intro v hv h3 h4
    rcases N.rim hv with h | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact h
    · exact absurd h4 (range_notMem_sides H.la t).2
    · exfalso
      rcases le_or_gt m (-1) with h | h
      · exact (H.cc h).down (properLine_deck H.lc m) t h3
      · have h5 := H.cc (show 0 ≤ m by omega)
        rw [N29_5Fin.deck_zero_comp] at h5
        exact (H.h1.trans h5).up (properLine_deck H.lc m) t h4
  obtain ⟨l, hl, e⟩ := H'.lens ⟨_, mem_image_of_mem Φ i_mem⟩ N.conn N.opn (fun v hv => ⟨hU hv, hD hv⟩) hin
  obtain ⟨hL, τ, σ, hW⟩ := N29_7Fin.exists_walls H'.la H'.lc hl.1 hl.2.2
  -- the times near the free time
  have h3 : ∀ᶠ x in 𝓝 x₀, 0 < x ∧ a.pos (p x) ∉ range (deck (-1) ∘ c.pos) := by
    refine (lt_mem_nhds hx₀).and ?_
    exact ((H.la.cont.continuousAt.comp (N.pc.continuousAt (Ioi_mem_nhds hx₀)))).eventually
      ((N29_9Fin.line_embedding H'.la).isClosed_range.isOpen_compl.mem_nhds h2)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 h3
  rw [Real.ball_eq_Ioo] at hB
  refine orient hl.1 hL hW N.diff N.inj (fun w hw => e ▸ ⟨w, hw, rfl⟩) (show x₀ - ε < x₀ + ε by linarith)
    (N.pm.monotoneOn.mono fun x hx => (hB x hx).1) fun x hx => ⟨N.right x (hB x hx).1, ?_⟩
  obtain ⟨y, hy, ey⟩ := left_hit H' hl (t := p x) (e ▸ N.clos (N.right x (hB x hx).1)) (hB x hx).2
  exact ⟨y, hy, H.la.inj ((hW.left y hy).symm.trans ey)⟩

theorem below (N : Nst a c m Φ p q) (H : Pr a c) : Φ '' IGBlueprint.H ⊆ downSet c.pos := by
  have hc0 := N.offc 0
  rw [N29_5Fin.deck_zero_comp] at hc0
  obtain ⟨x₀, hx₀, h1, -⟩ := N.freea
  refine (side_of H.lc N.conn hc0).resolve_left fun hU => h1 (mem_range_of_notMem H.lc (H.h1.down H.la _) ?_)
  exact (N29_5Fin.mem_closure_upSet H.lc).1 (closure_mono hU (N.clos (N.right x₀ hx₀)))

/-- **The sheets are next to each other.** -/
theorem zero (N : Nst a c m Φ p q) (H : Pr a c) : m = 0 := by
  obtain ⟨x, hx, h1, h2⟩ := N.freec
  have hv := N.clos (N.left x hx)
  have la1 := properLine_deck H.la 1
  rcases lt_trichotomy m 0 with h | h | h
  · exfalso
    have h3 : c.pos (q x) ∈ downSet (deck 1 ∘ a.pos) := by
      by_contra hn; exact h2 (mem_range_of_notMem la1 (H.h2.down H.lc _) hn)
    have h4 := ((N29_5Fin.side_deck H.la 1 m _).2.2 h3)
    have h5 := (H.aa (show 1 + m ≤ 0 by omega)).1 h4
    rw [N29_5Fin.deck_zero_comp] at h5
    exact (N29_5Fin.mem_closure_upSet H.la).1 (closure_mono (N.above H) hv) h5
  · exact h
  · exfalso
    have h3 : c.pos (q x) ∈ upSet (deck 0 ∘ a.pos) := by
      rw [N29_5Fin.deck_zero_comp]
      by_contra hn; exact h1 (mem_range_of_notMem H.la hn (H.h1.up H.lc _))
    have h4 := ((N29_5Fin.side_deck H.la 0 m _).1.2 h3)
    have h5 := H.h2.2 ((H.aa (show 1 ≤ 0 + m by omega)).2 h4)
    exact (N29_5Fin.mem_closure_downSet H.lc).1 (closure_mono (N.below H) hv) h5

/-- **The image is a lens.** -/
theorem lens (N : Nst a c m Φ p q) (H : Pr a c) : ∃ l : Lens, l.incident a c ∧ points l.dom = Φ '' IGBlueprint.H := by
  have hm := N.zero H
  subst hm
  refine H.lens ⟨_, mem_image_of_mem Φ i_mem⟩ N.conn N.opn (fun v hv => ⟨N.above H hv, N.below H hv⟩) fun v hv h3 h4 => ?_
  rcases N.rim hv with h | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact h
  · exact absurd h3 (range_notMem_sides H.la t).1
  · rw [N29_5Fin.deck_zero_comp] at h4
    exact absurd h4 (range_notMem_sides H.lc t).2

end Nst

end IGBlueprint.Lib.N69_1Fin
