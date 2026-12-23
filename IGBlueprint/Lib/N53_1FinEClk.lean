import IGBlueprint.Lib.N53_1FinETop

/-!
# Node 53.1, `EraseStep`: the clock of the erasure

Two paths run through the same cells, and in each cell there is a monotone change of time `q l` from the first to the second. `ck`: the change of time on
the whole line. It is monotone, continuous, onto, is `q l` inside the cell `l`, and carries the visit of a contact to the visit of this contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (pk lineArc)

variable {a c : Passage} {T : Set Lens} {B B' : Lens → Curve} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {l l' : Lens}

/-- Two paths through the same cells, with changes of time in the cells. -/
structure Two (a c : Passage) (T : Set Lens) (B B' : Lens → Curve) (φ ψ : Lens → ℝ → ℝ) (S S' : ℝ → ℂ) (q : Lens → ℝ → ℝ) : Prop where
  one : Run a c T B φ S
  two : Run a c T B' ψ S'
  mono : ∀ l ∈ T, MonotoneOn (q l) (Icc 0 1)
  img : ∀ l ∈ T, q l '' Icc 0 1 = Icc 0 1

/-- The change of time. -/
def ck (T : Set Lens) (φ ψ q : Lens → ℝ → ℝ) (x : ℝ) : ℝ := sSup {y | ∃ l ∈ T, ∃ r ∈ Icc (0:ℝ) 1, φ l r ≤ x ∧ y = ψ l (q l r)}

namespace Two

variable (H : Two a c T B B' φ ψ S S' q)
include H

theorem maps (hl : l ∈ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : q l r ∈ Icc (0:ℝ) 1 := H.img l hl ▸ mem_image_of_mem _ hr

/-- **The cells have the same order on both paths.** -/
theorem sep (hl : l ∈ T) (hl' : l' ∈ T) (hn : l ≠ l') : (φ l' 1 ≤ φ l 0 ∧ ψ l' 1 ≤ ψ l 0) ∨ (φ l 1 ≤ φ l' 0 ∧ ψ l 1 ≤ ψ l' 0) := by
  obtain ⟨u, w, t₀, t₁, -, W, -⟩ := exists_wal H.one.str H.one.inc H.one.all H.one.one
  obtain ⟨P, hP⟩ := H.one.exists_pos W
  obtain ⟨P', hP'⟩ := H.two.exists_pos W
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  have key : ∀ {l l'}, l ∈ T → l' ∈ T → w l ≤ u l' → φ l' 1 ≤ φ l 0 ∧ ψ l' 1 ≤ ψ l 0 := fun {l l'} hl hl' h => by
    constructor
    · rw [← hP.at0 l hl, ← hP.at1 l' hl'] at h
      exact Real.sigmoid_le_iff.1 ((hP.anti.le_iff_ge (sI _) (sI _)).1 h)
    · rw [← hP'.at0 l hl, ← hP'.at1 l' hl'] at h
      exact Real.sigmoid_le_iff.1 ((hP'.anti.le_iff_ge (sI _) (sI _)).1 h)
  rcases W.sep hl hl' hn with h | h
  · exact .inl (key hl hl' h)
  · exact .inr (key hl' hl h)

theorem rel (hl : l ∈ T) (hl' : l' ∈ T) {r r' : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hr' : r' ∈ Icc (0:ℝ) 1) (h : φ l r ≤ φ l' r') :
    ψ l (q l r) ≤ ψ l' (q l' r') := by
  have m1 := H.one.mono l hl
  have m2 := H.two.mono l hl
  by_cases hn : l = l'
  · subst hn
    exact m2.monotoneOn (H.maps hl hr) (H.maps hl hr') (H.mono l hl hr hr' ((m1.le_iff_le hr hr').1 h))
  · have k1 := m2.monotoneOn (H.maps hl hr) i1 (H.maps hl hr).2
    have k2 := (H.two.mono l' hl').monotoneOn i0 (H.maps hl' hr') (H.maps hl' hr').1
    have k3 := m2.monotoneOn i0 (H.maps hl hr) (H.maps hl hr).1
    have k4 := (H.two.mono l' hl').monotoneOn (H.maps hl' hr') i1 (H.maps hl' hr').2
    rcases H.sep hl hl' hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- the only possibility is a common end
      have g1 := (H.one.mono l' hl').monotoneOn hr' i1 hr'.2
      have g2 := m1.monotoneOn i0 hr hr.1
      have g3 : φ l r = φ l 0 := le_antisymm (h.trans (g1.trans h1)) g2
      have g4 : φ l' r' = φ l' 1 := le_antisymm g1 (h1.trans (g2.trans h))
      have e1 : r = 0 := m1.injOn hr i0 g3
      have e2 : r' = 1 := (H.one.mono l' hl').injOn hr' i1 g4
      -- both ends are at the same contact
      obtain ⟨u, w, t₀, t₁, -, W, -⟩ := exists_wal H.one.str H.one.inc H.one.all H.one.one
      obtain ⟨P, hP⟩ := H.one.exists_pos W
      obtain ⟨P', hP'⟩ := H.two.exists_pos W
      have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
      have g5 : φ l 0 = φ l' 1 := le_antisymm (by rw [← g3, ← g4]; exact h) h1
      have g6 : w l = u l' := by rw [← hP.at0 l hl, ← hP.at1 l' hl', g5]
      have g7 : ψ l 0 = ψ l' 1 := by
        rw [← hP'.at0 l hl, ← hP'.at1 l' hl'] at g6
        exact Real.sigmoid_injective (hP'.anti.injOn (sI _) (sI _) g6)
      have q0 : q l 0 = 0 := by
        obtain ⟨x, hx, e⟩ := (H.img l hl).symm ▸ i0
        exact le_antisymm ((H.mono l hl i0 hx hx.1).trans e.le) (H.maps hl i0).1
      have q1 : q l' 1 = 1 := by
        obtain ⟨x, hx, e⟩ := (H.img l' hl').symm ▸ i1
        exact le_antisymm (H.maps hl' i1).2 (e.symm.le.trans (H.mono l' hl' hx i1 hx.2))
      rw [e1, e2, q0, q1, g7]
    · exact k1.trans (h2.trans k2)

theorem nonempty (x : ℝ) : {y | ∃ l ∈ T, ∃ r ∈ Icc (0:ℝ) 1, φ l r ≤ x ∧ y = ψ l (q l r)}.Nonempty := by
  obtain ⟨l, hl, _, h, r, hr, rfl⟩ := H.one.dens (x - 1) x (by linarith)
  exact ⟨_, l, hl, r, Ioo_subset_Icc_self hr, h.2.le, rfl⟩

theorem ub {x : ℝ} (hl : l ∈ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : x ≤ φ l r) :
    ψ l (q l r) ∈ upperBounds {y | ∃ l ∈ T, ∃ r ∈ Icc (0:ℝ) 1, φ l r ≤ x ∧ y = ψ l (q l r)} := by
  rintro _ ⟨l', hl', r', hr', h', rfl⟩
  exact H.rel hl' hl hr' hr (h'.trans h)

theorem bdd (x : ℝ) : BddAbove {y | ∃ l ∈ T, ∃ r ∈ Icc (0:ℝ) 1, φ l r ≤ x ∧ y = ψ l (q l r)} := by
  obtain ⟨l, hl, _, h, r, hr, rfl⟩ := H.one.dens x (x + 1) (by linarith)
  exact ⟨_, H.ub hl (Ioo_subset_Icc_self hr) h.1.le⟩

/-- **In a cell the change of time is the one of the cell.** -/
theorem ck_cell (hl : l ∈ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : ck T φ ψ q (φ l r) = ψ l (q l r) :=
  le_antisymm (csSup_le (H.nonempty _) (H.ub hl hr le_rfl)) (le_csSup (H.bdd _) ⟨l, hl, r, hr, le_rfl, rfl⟩)

theorem ck_mono : Monotone (ck T φ ψ q) := fun x y h =>
  csSup_le_csSup (H.bdd y) (H.nonempty x) fun _ ⟨l, hl, r, hr, h1, e⟩ => ⟨l, hl, r, hr, h1.trans h, e⟩

theorem ck_dense : DenseRange (ck T φ ψ q) := by
  refine dense_iff_exists_between.2 fun x y h => ?_
  obtain ⟨l, hl, _, h1, r, hr, rfl⟩ := H.two.dens x y h
  obtain ⟨s, hs, e⟩ := (H.img l hl).symm ▸ (Ioo_subset_Icc_self hr)
  exact ⟨_, ⟨φ l s, rfl⟩, by rw [H.ck_cell hl hs, e]; exact h1⟩

theorem ck_cont : Continuous (ck T φ ψ q) := H.ck_mono.continuous_of_denseRange H.ck_dense

theorem ck_top : Tendsto (ck T φ ψ q) atTop atTop := tendsto_atTop_atTop_of_monotone H.ck_mono fun b => by
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := (H.ck_dense.exists_gt b); exact ⟨x, h.le⟩

theorem ck_bot : Tendsto (ck T φ ψ q) atBot atBot := tendsto_atBot_atBot_of_monotone H.ck_mono fun b => by
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := (H.ck_dense.exists_lt b); exact ⟨x, h.le⟩

theorem ck_surj : Function.Surjective (ck T φ ψ q) := H.ck_cont.surjective H.ck_top H.ck_bot

/-- **The visit of a contact.** -/
theorem ck_contact {x : ℝ} (hx : S x ∈ range a.pos ∩ range c.pos) : S' (ck T φ ψ q x) = S x := by
  obtain ⟨u, w, t₀, t₁, -, W, -⟩ := exists_wal H.one.str H.one.inc H.one.all H.one.one
  obtain ⟨P, hP⟩ := H.one.exists_pos W
  obtain ⟨P', hP'⟩ := H.two.exists_pos W
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  obtain ⟨y₀, hy₀, e⟩ := W.hit _ hx
  have e1 : P (Real.sigmoid x) = y₀ := (hP.con _ (sI x) y₀ hy₀).1 (by rw [stp_sig, e])
  -- the visit on the second path
  obtain ⟨t, ht, e2⟩ := hP'.surj W (W.Zs hy₀)
  have e3 := (hP'.con t ht y₀ hy₀).2 e2
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
    · rw [stp_zero, e] at e3; exact absurd (e3 ▸ N29_5Fin.pk_mem _) N29_5Fin.one_notMem_Diam
    · rw [stp_one, e] at e3; exact absurd (e3 ▸ N29_5Fin.pk_mem _) N29_5Fin.neg_one_notMem_Diam
    · exact h
  set y := N29_5Fin.lt t with hy
  have hty : Real.sigmoid y = t := sig_lt ht'
  have e4 : S' y = S x := by
    rw [← hty, stp_sig, e] at e3; exact N29_5Fin.pk_injective e3
  -- the cells before and after
  have before : ∀ l ∈ T, ∀ r ∈ Ioo (0:ℝ) 1, φ l r < x → ck T φ ψ q (φ l r) ≤ y := fun l hl r hr h => by
    have h1 : y₀ < w l := by
      rw [← e1, ← hP.at0 l hl]
      exact hP.anti (sI _) (sI _) (Real.sigmoid_lt ((H.one.mono l hl i0 (Ioo_subset_Icc_self hr) hr.1).trans h))
    have h2 : y₀ ≤ u l := not_lt.1 fun h' => W.free l hl y₀ ⟨h', h1⟩ hy₀
    rw [← e2, ← hP'.at1 l hl, ← hty] at h2
    rw [H.ck_cell hl (Ioo_subset_Icc_self hr)]
    exact ((H.two.mono l hl).monotoneOn (H.maps hl (Ioo_subset_Icc_self hr)) i1 (H.maps hl (Ioo_subset_Icc_self hr)).2).trans
      (Real.sigmoid_le_iff.1 ((hP'.anti.le_iff_ge (sI _) (sI _)).1 h2))
  have after : ∀ l ∈ T, ∀ r ∈ Ioo (0:ℝ) 1, x < φ l r → y ≤ ck T φ ψ q (φ l r) := fun l hl r hr h => by
    have h1 : u l < y₀ := by
      rw [← e1, ← hP.at1 l hl]
      exact hP.anti (sI _) (sI _) (Real.sigmoid_lt (h.trans (H.one.mono l hl (Ioo_subset_Icc_self hr) i1 hr.2)))
    have h2 : w l ≤ y₀ := not_lt.1 fun h' => W.free l hl y₀ ⟨h1, h'⟩ hy₀
    rw [← e2, ← hP'.at0 l hl, ← hty] at h2
    rw [H.ck_cell hl (Ioo_subset_Icc_self hr)]
    exact (Real.sigmoid_le_iff.1 ((hP'.anti.le_iff_ge (sI _) (sI _)).1 h2)).trans
      ((H.two.mono l hl).monotoneOn i0 (H.maps hl (Ioo_subset_Icc_self hr)) (H.maps hl (Ioo_subset_Icc_self hr)).1)
  have h1 : ck T φ ψ q x = y := by
    rcases lt_trichotomy (ck T φ ψ q x) y with h | h | h
    · obtain ⟨z', z, hz, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (H.ck_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))
      obtain ⟨l, hl, _, h3, r, hr, rfl⟩ := H.one.dens x z hz.2
      exact absurd (h2 ⟨hz.1.trans h3.1, h3.2⟩) (not_lt.2 (after l hl r hr h3.1))
    · exact h
    · obtain ⟨z, z', hz, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (H.ck_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))
      obtain ⟨l, hl, _, h3, r, hr, rfl⟩ := H.one.dens z x hz.1
      exact absurd (h2 ⟨h3.1, h3.2.trans hz.2⟩) (not_lt.2 (before l hl r hr h3.2))
  rw [h1, e4]

/-- **At a time at which the clock does not rest the two paths are at the same point.** -/
theorem ck_run (hq : ∀ l ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, s < r → r < u → q l s ≠ q l u) →
    (B l).run r = (B' l).run (q l r)) {x : ℝ} (hx : ∀ s u, s < x → x < u → ck T φ ψ q s ≠ ck T φ ψ q u) : S' (ck T φ ψ q x) = S x := by
  rcases H.one.cov x with ⟨l, hl, r, hr, rfl⟩ | h
  · have hrI := Ioo_subset_Icc_self hr
    rw [H.ck_cell hl hrI, H.two.path l hl _ (H.maps hl hrI), H.one.path l hl r hrI]
    show unpack (l.chart (exchange ((B' l).run (q l r)))) = unpack (l.chart (exchange ((B l).run r)))
    rw [hq l hl r hrI fun s hs u hu h1 h2 e => hx _ _ (H.one.mono l hl hs hrI h1) (H.one.mono l hl hrI hu h2)
      (by rw [H.ck_cell hl hs, H.ck_cell hl hu, e])]
  · exact H.ck_contact h

end Two

end IGBlueprint.Lib.N53_1Fin
