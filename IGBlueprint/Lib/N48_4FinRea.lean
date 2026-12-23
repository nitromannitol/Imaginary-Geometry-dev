import IGBlueprint.Lib.N48_4FinPrm

/-!
# Node 48.4: the lens structure of one realization

`Rlz.exists_in`: in each time interval before the visit to the origin the contour enters a lens. `Rlz.pre`: with the chords of the lenses, the
inverted ray in the logarithmic plane has the lens structure `Pre`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N36_2Fin (vis Lev rm)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {D : Set ℂ} {c : Contour} {A P : Passage} {i : Inward} {x : PlaneRay} {T : Set Lens}
  {B : Lens → Curve} {l l' : Lens}

/-- The window at the origin. -/
theorem win_zero (l : Lens) : points (l.window 0) = Complex.exp '' points l.dom := by
  rw [N34_5FinPrj.points_window]
  show (fun x => x + 0) '' (Complex.exp '' points l.dom) = _
  simp

/-- The lenses with their chords and their blocks. -/
structure Lns (c : Contour) (A P : Passage) (T : Set Lens) (B : Lens → Curve) : Prop where
  inc : ∀ l ∈ T, l.incident A P
  all : ∀ l : Lens, l.incident A P → ∃ l' ∈ T, points l'.dom = points l.dom
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  cpt : ∀ l ∈ T, IsCompact (closure (points l.dom))
  ext : ∀ l ∈ T, Extended (l.chartAt 0) half (vis l 0)
  blk : ∀ l ∈ T, l.orderedBlock 0 (c.outward 0 .left)
  cho : ∀ l ∈ T, ∃ Q, Cho (l.lowerBlock 0 c) (B l) Q
  chd : ∀ l ∈ T, Chd (B l)

namespace Rlz

variable (H : Rlz k e e' D c A P i x)
include H

theorem mark (t : ℝ) : c.η t = 0 ↔ t = c.through 0 :=
  ⟨fun h => H.F.once 0 H.hv t h, fun h => h ▸ H.F.thru.val 0 H.hv⟩

/-- **The contour enters a lens in each time interval.** -/
theorem exists_in (L : Lns c A P T B) {t₁ t₂ : ℝ} (h : t₁ < t₂) (h2 : t₂ ≤ c.through 0) :
    ∃ l ∈ T, ∃ r ∈ Ioo t₁ t₂, c.η r ∈ Complex.exp '' points l.dom := by
  obtain ⟨d, hd, hP⟩ := H.alt
  obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := H.F.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  have h4 : Lt e q 0 := (H.F.thru.lt q hq 0 H.hv).2 (h3.2.trans_le h2)
  obtain ⟨a, ha, ea⟩ := lf_of_lt H.W hq H.hv hd h4
  have hs := H.str
  have ha' : a ∈ A.gapRegion P := by
    show a ∈ upSet A.pos ∩ downSet P.pos
    rw [H.hA, hP]; exact ha
  obtain ⟨l, h5, h6⟩ := N40_4Fin.exists_incident hs.la hs.lc hs.h1 hs.h2 ha'
  obtain ⟨l', h7, h8⟩ := L.all l h5
  refine ⟨l', h7, _, h3, ?_⟩
  rw [H.F.thru.val q hq, h8, ← ea]
  exact ⟨a, h6 ▸ mem_connectedComponentIn ha', by simp⟩

/-- Two lenses are disjoint after the exponential map. -/
theorem disj (L : Lns c A P T B) (hl : l ∈ T) (hl' : l' ∈ T) (h : l ≠ l') :
    Disjoint (Complex.exp '' points l.dom) (Complex.exp '' points l'.dom) := by
  have hG : ∀ l ∈ T, points l.dom ⊆ A.gapRegion P := fun l hl => by
    obtain ⟨z, -, e⟩ := (L.inc l hl).2.1
    rw [e]; exact connectedComponentIn_subset _ _
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have h1 := H.inj (hG l' hl' hw) (hG l hl hz) e
  subst h1
  refine h (L.one l hl l' hl' ?_)
  obtain ⟨z, -, e⟩ := (L.inc l hl).2.1
  obtain ⟨z', -, e'⟩ := (L.inc l' hl').2.1
  rw [e] at hz ⊢
  rw [e'] at hw ⊢
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hw]

/-- The last time at a level and the first time at a later level. -/
theorem between {s t : ℝ} (hst : s < t) : ∃ t₁ t₂, t₁ < t₂ ∧ t₂ < c.through 0 ∧ ∀ r ∈ Ioo t₁ t₂, i.A r ∈ Ioo s t := by
  obtain ⟨a, ha, ea⟩ := H.lev.onto s
  obtain ⟨b, hb, eb⟩ := H.lev.onto t
  have hab : a < b := by
    by_contra hn
    have := H.lev.mono (mem_Iio.2 hb) (mem_Iio.2 ha) (not_lt.1 hn)
    rw [ea, eb] at this; linarith
  have hc : ContinuousOn i.A (Icc a b) := H.lev.cont.mono fun r hr => hr.2.trans_lt hb
  have hK : ∀ y, IsCompact (Icc a b ∩ i.A ⁻¹' {y}) := fun y =>
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t₁, h1, h1'⟩ := (hK s).exists_isGreatest ⟨a, ⟨le_rfl, hab.le⟩, ea⟩
  obtain ⟨t₂, h2, h2'⟩ := (hK t).exists_isLeast ⟨b, ⟨hab.le, le_rfl⟩, eb⟩
  have m1 : t₁ < c.through 0 := h1.1.2.trans_lt hb
  have m2 : t₂ < c.through 0 := h2.1.2.trans_lt hb
  have e1 : i.A t₁ = s := h1.2
  have e2 : i.A t₂ = t := h2.2
  have h12 : t₁ < t₂ := by
    by_contra hn
    have := H.lev.mono (mem_Iio.2 m2) (mem_Iio.2 m1) (not_lt.1 hn)
    rw [e1, e2] at this; linarith
  refine ⟨t₁, t₂, h12, m2, fun r hr => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_ne (e1 ▸ H.lev.mono (mem_Iio.2 m1) (mem_Iio.2 (hr.2.trans m2)) hr.1.le) fun h => ?_
    exact absurd (h1' ⟨⟨h1.1.1.trans hr.1.le, hr.2.le.trans h2.1.2⟩, h.symm⟩) (not_le.2 hr.1)
  · refine lt_of_le_of_ne (e2 ▸ H.lev.mono (mem_Iio.2 (hr.2.trans m2)) (mem_Iio.2 m2) hr.2.le) fun h => ?_
    exact absurd (h2' ⟨⟨h1.1.1.trans hr.1.le, hr.2.le.trans h2.1.2⟩, h⟩) (not_le.2 hr.2)

/-- **The lens structure of the inverted ray.** -/
theorem pre (L : Lns c A P T B) : ∃ φ, Pre A P T B φ fun s => -x.tipLog s := by
  have hs := H.str
  have hcη : Continuous c.η := H.F.area.1.1
  obtain ⟨d, hd, hP⟩ := H.alt
  obtain ⟨u, w, p, q, hC, -, -⟩ := exists_wal hs L.inc L.all L.one
  have hbl : ∀ l : Lens, ∃ θ, l ∈ T → Blk c (l.chartAt 0 ∘ exchange) (Complex.exp '' points l.dom) (l.lowerBlock 0 c) θ := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨θ, h⟩ := exists_blk H.F.area H.mark (L.inc l hl).1 (L.cpt l hl) (L.ext l hl) (L.blk l hl)
      rw [win_zero] at h
      exact ⟨θ, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hl⟩
  choose θ hB using hbl
  have hG : ∀ l ∈ T, points l.dom ⊆ upSet A.pos ∩ downSet P.pos := fun l hl => by
    obtain ⟨z, -, e⟩ := (L.inc l hl).2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hDo : ∀ l ∈ T, Door c (l.chartAt 0 ∘ exchange) (θ l) := fun l hl =>
    door H.W H.dy H.F H.hv hd hs H.hA hP (L.inc l hl).1 (L.cpt l hl) (hG l hl) (hC l hl) (hB l hl).cont (hB l hl).ran
  have hph : ∀ l : Lens, ∃ φ : ℝ → ℝ, l ∈ T → StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      φ '' Icc 0 1 = Icc (i.A (θ l 0)) (i.A (θ l 1)) ∧
      ∀ v ∈ Icc (0:ℝ) 1, invert ((l.chartAt 0 ∘ exchange) ((B l).run v)) = pt (x.η (φ v)) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨Q, hQ⟩ := L.cho l hl
      obtain ⟨φ, h⟩ := (hB l hl).path hQ (hDo l hl) H.lev H.conv H.dom H.eta H.proj
      exact ⟨φ, fun _ => h⟩
    · exact ⟨id, fun h => absurd h hl⟩
  choose φ hφ using hph
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle : ∀ l ∈ T, i.A (θ l 0) ≤ i.A (θ l 1) := fun l hl =>
    H.lev.mono (mem_Iio.2 ((hB l hl).lt 0)) (mem_Iio.2 ((hB l hl).lt 1)) ((hB l hl).mono.monotone zero_le_one)
  have h0 : ∀ l ∈ T, φ l 0 = i.A (θ l 0) := fun l hl => by
    obtain ⟨h1, -, h3, -⟩ := hφ l hl
    refine le_antisymm ?_ (h3 ▸ mem_image_of_mem _ i0).1
    obtain ⟨v, hv, e⟩ := h3.superset ⟨le_rfl, hle l hl⟩
    rw [← e]; exact h1.monotoneOn i0 hv hv.1
  have h1 : ∀ l ∈ T, φ l 1 = i.A (θ l 1) := fun l hl => by
    obtain ⟨h1, -, h3, -⟩ := hφ l hl
    refine le_antisymm (h3 ▸ mem_image_of_mem _ i1).2 ?_
    obtain ⟨v, hv, e⟩ := h3.superset ⟨hle l hl, le_rfl⟩
    rw [← e]; exact h1.monotoneOn hv i1 hv.2
  have hop : ∀ l ∈ T, φ l '' Ioo 0 1 = Ioo (φ l 0) (φ l 1) := fun l hl => by
    refine Subset.antisymm ?_ (intermediate_value_Ioo zero_le_one (hφ l hl).2.1)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hφ l hl).1 i0 (Ioo_subset_Icc_self hv) hv.1, (hφ l hl).1 (Ioo_subset_Icc_self hv) i1 hv.2⟩
  have hA : ∀ {r r'}, r ≤ r' → r' < c.through 0 → i.A r ≤ i.A r' := fun h h' => H.lev.mono (mem_Iio.2 (h.trans_lt h')) (mem_Iio.2 h') h
  refine ⟨φ, ⟨hs, L.inc, L.all, L.one, L.cpt, H.lift_cont.neg, ?_, ?_, fun l hl => (hφ l hl).1, fun l hl => (hφ l hl).2.1, ?_, ?_, L.chd⟩, ?_, ?_⟩
  · exact (tendsto_neg_atBot_atTop.comp H.lift_bot).congr fun s => by simp
  · exact (tendsto_neg_atTop_atBot.comp H.lift_top).congr fun s => by simp
  · intro s t hst
    obtain ⟨t₁, t₂, h2, h3, h4⟩ := H.between hst
    obtain ⟨l, hl, r, hr, hrC⟩ := H.exists_in L h2 h3.le
    obtain ⟨v, rfl⟩ := (hB l hl).ran r (hr.2.trans h3).le hrC
    have h5 := h4 _ hr
    have h6 : φ l 0 ≤ i.A (θ l v) := h0 l hl ▸ hA ((hB l hl).mono.monotone v.2.1) ((hB l hl).lt v)
    have h7 : i.A (θ l v) ≤ φ l 1 := h1 l hl ▸ hA ((hB l hl).mono.monotone v.2.2) ((hB l hl).lt 1)
    have h8 : φ l 0 < φ l 1 := (hφ l hl).1 i0 i1 zero_lt_one
    obtain ⟨y, y1, y2⟩ := exists_between (max_lt (lt_min hst (h5.1.trans_le h7)) (lt_min (h6.trans_lt h5.2) h8) :
      max s (φ l 0) < min t (φ l 1))
    exact ⟨l, hl, y, ⟨(le_max_left _ _).trans_lt y1, y2.trans_le (min_le_left _ _)⟩,
      (hop l hl).superset ⟨(le_max_right _ _).trans_lt y1, y2.trans_le (min_le_right _ _)⟩⟩
  · rintro l hl l' hl' ⟨y, hy, hy'⟩
    by_contra hne
    rw [hop l hl] at hy
    rw [hop l' hl'] at hy'
    rcases (hB l hl).sep (hB l' hl') hcη (H.disj L hl hl' hne) with h | h
    · have := hA h ((hB l' hl').lt 0)
      rw [← h1 l hl, ← h0 l' hl'] at this
      linarith [hy.2, hy'.1]
    · have := hA h ((hB l hl).lt 0)
      rw [← h1 l' hl', ← h0 l hl] at this
      linarith [hy.1, hy'.2]
  · intro l hl v hv
    have e1 := (hφ l hl).2.2.2 v hv
    have hx : exchange ((B l).run v) ∈ closure half := exch_closure ((L.chd l hl).sub ⟨v, hv, rfl⟩)
    obtain ⟨e2, -⟩ := lens_point (L.inc l hl).1 (L.cpt l hl) hx
    have e3 : (l.chartAt 0 ∘ exchange) ((B l).run v) = pt (Complex.exp (lp B l v)) := by
      show translate 0 (expPacked (l.chart (exchange ((B l).run v)))) = _
      rw [← e2, packed_eq, N34_5FinPrj.expPacked_pk]
      show pt (_ + 0) = _
      rw [add_zero]; rfl
    rw [e3] at e1
    have e4 : invert (pt (Complex.exp (lp B l v))) = pt (Complex.exp (lp B l v))⁻¹ := by
      show (if Complex.exp (lp B l v) = 0 then pole else _) = _
      rw [ite_eq_right (Complex.exp_ne_zero _)]
    rw [e4] at e1
    show Complex.exp (-x.tipLog (φ l v)) = _
    rw [Complex.exp_neg, H.exp_tip, ← OnePoint.coe_injective e1, inv_inv]
  · intro l hl l' hl' s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' Z Z' hss
    have hd1 := Z.dom_eq hs
    have hd2 := Z'.dom_eq hs
    have hne : l ≠ l' := by
      rintro rfl
      have := (hs.cof_uniq Z Z'.cell hd2).1
      linarith [Z.cell.slt]
    obtain ⟨Q, hQ⟩ := L.cho l' hl'
    have hb : Bornology.IsBounded (points l'.dom) := (L.cpt l' hl').isBounded.subset subset_closure
    have b1 := hB l hl
    have b2 := hB l' hl'
    have b3 := H.disj L hl hl' hne
    rw [hd1] at b1
    rw [hd2] at b2 hb
    rw [hd1, hd2] at b3
    have h2 := seq H.W H.dy H.F H.hv hd hs H.hA hP Z.cell Z'.cell hss hb b3 b1 b2 hQ (hDo l' hl') H.lev H.conv
    rw [h1 l' hl', h0 l hl]
    exact hA h2 ((hB l hl).lt 0)

end Rlz

end IGBlueprint.Lib.N48_4Fin
