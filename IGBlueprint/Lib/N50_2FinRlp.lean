import IGBlueprint.Lib.N50_2FinRlu

/-!
# Node 50.2: the lens structure of one realization, seen from a label

`path_clk`: the chord of a disk is a piece of the inward ray, with the clock. `Lnu`: the lenses with their blocks and chords. `Rlu.pre`: the
inverted ray in the logarithmic plane at `u` has the lens structure `Pre`; the clock of each lens is the level of the contour. The proofs are
those of node 48.4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N48_4Fin IGBlueprint.Lib.N48_4Fin.Blk
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N36_2Fin (vis Lev rm rm_open Sv Past Prj exists_cell isClosed_past)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap Cell.free
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "I" => unitInterval

section Clk
variable {c : Contour} {f : SphereMap} {C : Set ℂ} {a b : Curve} {θ : I → ℝ} {Q : ℝ → ℝ} {e : Inward}

/-- **The chord of the disk is a piece of the inward ray.** -/
theorem path_clk (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lev c 0 e) (hu : Conv c) (hI : e.I = Iio (c.through 0))
    (hη : ∀ t ∈ e.I, e.η t = c.η t) {x : PlaneRay} (hx : ∀ t, e.increasingAt t → invert (pt (e.η t)) = pt (x.η (e.A t))) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ φ '' Icc 0 1 = Icc (e.A (θ 0)) (e.A (θ 1)) ∧
      (∀ v ∈ Icc (0:ℝ) 1, invert (f (b.run v)) = pt (x.η (φ v))) ∧ ∀ r (hr : r ∈ Icc (0:ℝ) 1), φ (Q r) = e.A (θ ⟨r, hr⟩) := by
  set A : ℝ → ℝ := fun r => e.A (θ (projIcc 0 1 zero_le_one r)) with hA
  have hAr : ∀ r (hr : r ∈ Icc (0:ℝ) 1), A r = e.A (θ ⟨r, hr⟩) := fun r hr => by
    show e.A (θ (projIcc 0 1 zero_le_one r)) = _
    rw [projIcc_of_mem zero_le_one hr]
  have hAc : ContinuousOn A (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact H.cont.comp_continuous (B.cont.comp continuous_projIcc) fun r => B.lt _
  have hAm : MonotoneOn A (Icc 0 1) := fun r _ t _ hrt =>
    H.mono (B.lt _) (B.lt _) (B.mono.monotone (monotone_projIcc _ hrt))
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_match (B := A) K.prj.mono K.prj.img hAm hAc fun r hr t ht => by
    rw [hAr r hr, hAr t ht]; exact B.lvl_iff K D H hu ⟨r, hr⟩ ⟨t, ht⟩
  refine ⟨φ, h1, h2, ?_, fun v hv => ?_, fun r hr => (h4 r hr).trans (hAr r hr)⟩
  · rw [h3, hAr 0 ⟨le_rfl, zero_le_one⟩, hAr 1 ⟨zero_le_one, le_rfl⟩]; rfl
  -- the first time with this value
  have hSc : IsCompact (Icc (0:ℝ) 1 ∩ Q ⁻¹' {v}) := isCompact_Icc.of_isClosed_subset
    (K.prj.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hSn : (Icc (0:ℝ) 1 ∩ Q ⁻¹' {v}).Nonempty := by
    have hv' : v ∈ Q '' Icc 0 1 := K.prj.img.symm ▸ hv
    obtain ⟨r, hr, er⟩ := hv'
    exact ⟨r, hr, er⟩
  obtain ⟨m, ⟨hm, em⟩, hmin⟩ := hSc.exists_isLeast hSn
  have em : Q m = v := em
  have hl : ∀ r ∈ Icc (0:ℝ) 1, r < m → Q r ≠ Q m := fun r hr hrm h' => absurd (hmin ⟨hr, h'.trans em⟩) (not_le.2 hrm)
  have e1 : a.run m = b.run v := by
    rw [← em]
    refine K.prj.run m hm fun r hr u hu' h5 h6 h7 => hl r hr h5 ?_
    exact le_antisymm (K.prj.mono hr hm h5.le) (h7 ▸ K.prj.mono hm hu' h6.le)
  have hinc : e.increasingAt (θ ⟨m, hm⟩) := by
    refine ⟨hI ▸ B.lt _, ?_⟩
    rintro ⟨u, hu1, w, hw1, h5, h6, h7⟩
    rw [hI] at hu1 hw1
    have h8 : e.A u = e.A (θ ⟨m, hm⟩) := le_antisymm (H.mono hu1 (B.lt _) h5.le) (h7 ▸ H.mono (B.lt _) hw1 h6.le)
    rcases hm.1.eq_or_lt with h0 | h0
    · -- the start
      have h9 : ∃ r : I, 0 < r ∧ θ r < w := by
        have : ∀ᶠ r in 𝓝 (0:I), θ r < w := B.cont.continuousAt.eventually_lt_const (by
          have : (⟨m, hm⟩ : I) = 0 := Subtype.ext h0.symm
          rw [this] at h6; exact h6)
        have h10 : ∃ᶠ r in 𝓝 (0:I), 0 < r := by
          have : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
          exact (frequently_mem_iff_neBot.2 (by simpa [nhdsWithin] using this) : ∃ᶠ r in 𝓝 (0:I), r ∈ Ioi (0:I))
        exact (h10.and_eventually this).exists
      obtain ⟨r, r1, r2⟩ := h9
      have h10 : (⟨m, hm⟩ : I) < r := by rw [show (⟨m, hm⟩ : I) = 0 from Subtype.ext h0.symm]; exact r1
      have h11 : e.A (θ ⟨m, hm⟩) = e.A (θ r) := le_antisymm (H.mono (B.lt _) (B.lt _) (B.mono h10).le)
        ((H.mono (B.lt _) hw1 r2.le).trans (h7 ▸ h8.le))
      have h12 := (B.lvl_iff K D H hu _ _).1 h11
      rw [show ((⟨m, hm⟩ : I) : ℝ) = 0 from h0.symm] at h12
      exact B.clock_start K r.2 r1 h12
    · have h9 : ∃ r : I, r < ⟨m, hm⟩ ∧ u < θ r := by
        have : ∀ᶠ r in 𝓝 (⟨m, hm⟩ : I), u < θ r := B.cont.continuousAt.eventually_const_lt h5
        have h10 : ∃ᶠ r in 𝓝 (⟨m, hm⟩ : I), r < ⟨m, hm⟩ := by
          have : (𝓝[<] (⟨m, hm⟩ : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
          exact (frequently_mem_iff_neBot.2 (by simpa [nhdsWithin] using this) : ∃ᶠ r in 𝓝 (⟨m, hm⟩ : I), r ∈ Iio (⟨m, hm⟩ : I))
        exact (h10.and_eventually this).exists
      obtain ⟨r, r1, r2⟩ := h9
      have h11 : e.A (θ r) = e.A (θ ⟨m, hm⟩) := le_antisymm (H.mono (B.lt _) (B.lt _) (B.mono r1).le)
        (h8 ▸ H.mono hu1 (B.lt _) r2.le)
      exact hl r r.2 r1 ((B.lvl_iff K D H hu _ _).1 h11)
  have h5 := hx _ hinc
  rw [hη _ hinc.1] at h5
  rw [← e1, show f (a.run m) = _ from B.eq ⟨m, hm⟩, h5, ← em, h4 m hm, hAr m hm]

end Clk

/-- The lenses with their blocks `a` on the contour, the clocks `θ` of the blocks, and their chords `B`. -/
structure Lnu (c : Contour) (u : ℂ) (A P : Passage) (T : Set Lens) (B a : Lens → Curve) (θ : Lens → I → ℝ) (Q : Lens → ℝ → ℝ) : Prop where
  inc : ∀ l ∈ T, l.incident A P
  all : ∀ l : Lens, l.incident A P → ∃ l' ∈ T, points l'.dom = points l.dom
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  cpt : ∀ l ∈ T, IsCompact (closure (points l.dom))
  blk : ∀ l ∈ T, Blk (trc c u) (l.chartAt 0 ∘ exchange) (Complex.exp '' points l.dom) (a l) (θ l)
  cho : ∀ l ∈ T, Cho (a l) (B l) (Q l)
  chd : ∀ l ∈ T, N48_4Fin.Chd (B l)

namespace Rlu

variable {k : ℝ} {e e' : ℂ → PlaneRay} {D : Set ℂ} {c : Contour} {u : ℂ} {A P : Passage} {i : Inward} {x : PlaneRay}
  (H : Rlu k e e' D c u A P i x) {T : Set Lens} {B a : Lens → Curve} {θ : Lens → I → ℝ} {Q : Lens → ℝ → ℝ}
include H

/-- **The lens structure of the inverted ray.** -/
theorem pre (L : Lnu c u A P T B a θ Q) : ∃ φ, Pre A P T B φ (fun s => -x.tipLog s) ∧
    ∀ l ∈ T, ∀ r (hr : r ∈ Icc (0:ℝ) 1), φ l (Q l r) = i.A (θ l ⟨r, hr⟩) := by
  have hs := H.str
  have hcη : Continuous (trc c u).η := H.F.area.1.1.sub continuous_const
  obtain ⟨d, hd, hP⟩ := H.alt
  obtain ⟨s₀, s₁, t₀, t₁, hC, -, -⟩ := exists_wal hs L.inc L.all L.one
  have hB := L.blk
  have hG : ∀ l ∈ T, points l.dom ⊆ upSet A.pos ∩ downSet P.pos := fun l hl => by
    obtain ⟨z, -, e⟩ := (L.inc l hl).2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hDo : ∀ l ∈ T, Door (trc c u) (l.chartAt 0 ∘ exchange) (θ l) := fun l hl =>
    door_at H.W H.dy H.F H.hv hd hs H.hA hP (L.inc l hl).1 (L.cpt l hl) (hG l hl) (hC l hl) (hB l hl).cont fun t ht h =>
      (hB l hl).ran t (by rw [trc_through]; exact ht) h
  have hph : ∀ l : Lens, ∃ φ : ℝ → ℝ, l ∈ T → StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      φ '' Icc 0 1 = Icc (i.A (θ l 0)) (i.A (θ l 1)) ∧
      (∀ v ∈ Icc (0:ℝ) 1, invert ((l.chartAt 0 ∘ exchange) ((B l).run v)) = pt (x.η (φ v))) ∧
      ∀ r (hr : r ∈ Icc (0:ℝ) 1), φ (Q l r) = i.A (θ l ⟨r, hr⟩) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨φ, h⟩ := path_clk (hB l hl) (L.cho l hl) (hDo l hl) H.lev H.conv H.dom H.eta H.proj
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
  have hA : ∀ {r r'}, r ≤ r' → r' < (trc c u).through 0 → i.A r ≤ i.A r' := fun h h' => H.lev.mono (mem_Iio.2 (h.trans_lt h')) (mem_Iio.2 h') h
  refine ⟨φ, ⟨⟨hs, L.inc, L.all, L.one, L.cpt, H.lift_cont.neg, ?_, ?_, fun l hl => (hφ l hl).1, fun l hl => (hφ l hl).2.1, ?_, ?_, L.chd⟩, ?_, ?_⟩, fun l hl => (hφ l hl).2.2.2.2⟩
  · exact (tendsto_neg_atBot_atTop.comp H.lift_bot).congr fun s => by simp
  · exact (tendsto_neg_atTop_atBot.comp H.lift_top).congr fun s => by simp
  · intro s t hst
    obtain ⟨t₁, t₂, h2, h3, h4⟩ := H.between hst
    obtain ⟨l, hl, r, hr, hrC⟩ := H.exists_in L.all h2 h3.le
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
    rcases (hB l hl).sep (hB l' hl') hcη (H.disj L.inc L.one hl hl' hne) with h | h
    · have := hA h ((hB l' hl').lt 0)
      rw [← h1 l hl, ← h0 l' hl'] at this
      linarith [hy.2, hy'.1]
    · have := hA h ((hB l hl).lt 0)
      rw [← h1 l' hl', ← h0 l hl] at this
      linarith [hy.1, hy'.2]
  · intro l hl v hv
    have e1 := (hφ l hl).2.2.2.1 v hv
    have hx : exchange ((B l).run v) ∈ closure half := exch_closure ((L.chd l hl).sub ⟨v, hv, rfl⟩)
    obtain ⟨e2, -⟩ := lens_point (L.inc l hl).1 (L.cpt l hl) hx
    have e3 : (l.chartAt 0 ∘ exchange) ((B l).run v) = pt (Complex.exp (N48_4Fin.lp B l v)) := by
      show translate 0 (expPacked (l.chart (exchange ((B l).run v)))) = _
      rw [← e2, packed_eq, N34_5FinPrj.expPacked_pk]
      show pt (_ + 0) = _
      rw [add_zero]; rfl
    rw [e3] at e1
    have e4 : invert (pt (Complex.exp (N48_4Fin.lp B l v))) = pt (Complex.exp (N48_4Fin.lp B l v))⁻¹ := by
      show (if Complex.exp (N48_4Fin.lp B l v) = 0 then pole else _) = _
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
    have hb : Bornology.IsBounded (points l'.dom) := (L.cpt l' hl').isBounded.subset subset_closure
    have b1 := hB l hl
    have b2 := hB l' hl'
    have b3 := H.disj L.inc L.one hl hl' hne
    rw [hd1] at b1
    rw [hd2] at b2 hb
    rw [hd1, hd2] at b3
    have h2 := seq_at H.W H.dy H.F H.hv hd hs H.hA hP Z.cell Z'.cell hss hb b3 b1 b2 (L.cho l' hl') (hDo l' hl') H.lev H.conv
    rw [h1 l' hl', h0 l hl]
    exact hA h2 ((hB l hl).lt 0)


end Rlu

end IGBlueprint.Lib.N50_2Fin
