import IGBlueprint.Lib.N53_1FinEOnc

/-!
# Node 53.1, `FillStep`: the path in its cells

`run_at_cell`: at a time inside a cell at which the path is in the open band it is at an inner point of the cell, and the curve of the cell is at the
corresponding point of the half-plane. `run_one_time`: a label which each curve of a cell visits at most once is visited at one time only.
`run_fat`: the image of each interval of time has inner points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk packed_eq pk_injective)
open IGBlueprint.Lib.N36_2Fin (Once)

variable {p : Seed} {d : Walls} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {v z : ℂ}

theorem open_band (la : ProperLine (wallLines p d).1.pos) (lc : ProperLine (wallLines p d).2.pos) : IsOpen (sectorInterior p d) :=
  la.sides'.1.inter lc.sides'.2.1

/-- A point of the band in the closure of a cell is in the cell. -/
theorem in_dom (hi : l.incident (wallLines p d).1 (wallLines p d).2) (hz : z ∈ closure (points l.dom)) (hb : z ∈ sectorInterior p d) : z ∈ points l.dom := by
  obtain ⟨z₀, h0, h1⟩ := hi.2.1
  rw [h1] at hz ⊢
  have h2 : IsPreconnected (insert z (connectedComponentIn (sectorInterior p d) z₀)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  exact h2.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn h0))
    (insert_subset hb (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem lens_ok (la : ProperLine (wallLines p d).1.pos) (lc : ProperLine (wallLines p d).2.pos)
    (hi : l.incident (wallLines p d).1 (wallLines p d).2) : N29_7Fin.LiftOK l := (N29_7Fin.exists_walls la lc hi.1 hi.2.2).1

variable (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S)
include R

/-- **The path inside a cell.** -/
theorem run_at_cell (hl : l ∈ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hb : S (φ l r) ∈ sectorInterior p d) :
    S (φ l r) ∈ points l.dom ∧ ∃ w ∈ H, l.liftMap w = S (φ l r) ∧ (B l).run r = pt (-w⁻¹) := by
  have hi := R.inc l hl
  have ok := lens_ok R.str.la R.str.lc hi
  have h1 := R.path l hl r hr
  have h2 : S (φ l r) ∈ points l.dom := in_dom hi (h1 ▸ R.toBase.lp_mem hl hr) hb
  obtain ⟨w, hw, e⟩ := ok.surj h2
  refine ⟨h2, w, hw, e, ?_⟩
  have h3 : l.chart (pt w) = l.chart (exchange ((B l).run r)) := by
    rw [← R.toBase.lp_packed hl hr, ← h1, ← e, ok.chart w (N36_2Fin.H_sub hw), packed_eq]
  have h4 := hi.1.2.2.2.1.injOn (subset_closure ⟨w, hw, rfl⟩) (R.toBase.mem_cl hl hr) h3
  rw [← (exch_H hw).2, h4, N3_2.exchange_exchange]

/-- The path is in the closed band. -/
theorem run_in_closed (s : ℝ) : S s ∈ sectorClosed p d := by
  obtain ⟨h1, h2⟩ := R.in_gap s
  exact ⟨(N29_5Fin.mem_closure_upSet R.str.la).2 h1, (N29_5Fin.mem_closure_downSet R.str.lc).2 h2⟩

/-- **A label is visited at one time.** -/
theorem run_one_time (ho : Off p v d) (h : ∀ l ∈ T, ∀ w ∈ H, Complex.exp (l.liftMap w) = v → Once (B l) (-w⁻¹))
    {s s' : ℝ} (e : Complex.exp (S s) = v) (e' : Complex.exp (S s') = v) : s = s' := by
  have b1 := ho.band (run_in_closed R s) e
  have b2 := ho.band (run_in_closed R s') e'
  have hz : S s = S s' := ho.inj b1 b2 (e.trans e'.symm)
  have key : ∀ {s}, Complex.exp (S s) = v → ∃ l ∈ T, ∃ r ∈ Icc (0:ℝ) 1, φ l r = s := fun {s} e => by
    rcases R.cov s with ⟨l, hl, r, hr, h⟩ | ⟨⟨t, ht⟩, -⟩
    · exact ⟨l, hl, r, Ioo_subset_Icc_self hr, h⟩
    · exact absurd (ht ▸ e) (ho.off t).1
  obtain ⟨l, hl, r, hr, rfl⟩ := key e
  obtain ⟨l', hl', r', hr', rfl⟩ := key e'
  obtain ⟨c1, w, hw, c2, c3⟩ := run_at_cell R hl hr b1
  obtain ⟨c1', w', hw', c2', c3'⟩ := run_at_cell R hl' hr' b2
  have hd : points l.dom = points l'.dom := by
    obtain ⟨z₀, -, h1⟩ := (R.inc l hl).2.1
    obtain ⟨z₁, -, h2⟩ := (R.inc l' hl').2.1
    rw [hz] at c1
    rw [h1] at c1 ⊢; rw [h2] at c1' ⊢
    rw [connectedComponentIn_eq c1, connectedComponentIn_eq c1']
  obtain rfl := R.one l hl l' hl' hd
  have ok := lens_ok R.str.la R.str.lc (R.inc l hl)
  have hww : w = w' := ok.inj (N36_2Fin.H_sub hw) (N36_2Fin.H_sub hw') (c2.trans (hz.trans c2'.symm))
  rw [← hww] at c3'
  exact congrArg _ ((h l hl w hw (by rw [c2]; exact e)).unique ⟨hr, c3⟩ ⟨hr', c3'⟩)

/-- **The image of an interval of time has inner points.** -/
theorem run_fat (hinj : InjOn Complex.exp (sectorInterior p d)) (hB : ∀ l ∈ T, (B l).trace = closure half) (hT : ∀ l ∈ T, Thick (B l)) {s t : ℝ} (hst : s < t) :
    ∃ O : Set ℂ, IsOpen O ∧ O.Nonempty ∧ O ⊆ (fun u => Complex.exp (S u)) '' Ioo s t := by
  obtain ⟨l, hl, _, h1, r, hr, rfl⟩ := R.dens s t hst
  have hi := R.inc l hl
  have ok := lens_ok R.str.la R.str.lc hi
  have hc := ((R.cont l hl).mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2)
  obtain ⟨a, b, hab, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hc.preimage_mem_nhds (Ioo_mem_nhds h1.1 h1.2)) (Ioo_mem_nhds hr.1 hr.2))
  -- a point visited once, in this interval
  have hlt : max a 0 < min b 1 := max_lt (lt_min (hab.1.trans hab.2) (hab.1.trans hr.2)) (lt_min (hr.1.trans hab.2) one_pos)
  obtain ⟨w, hw, τ, hτ, h3⟩ := hT l hl (max a 0) (min b 1) (le_max_right _ _) hlt (min_le_right _ _)
  set E : Set Sph := (B l).run '' (Icc 0 1 \ Ioo (max a 0) (min b 1)) with hE
  have cE : IsClosed E := ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run (B l))).isClosed
  have hwE : pt w ∉ E := by
    rintro ⟨q, ⟨hq, hq'⟩, e⟩
    have : q ∈ (B l).times (pt w) := ⟨hq, e⟩
    rw [h3, mem_singleton_iff] at this
    exact hq' (this ▸ hτ)
  -- the points of the half-plane which are visited in this interval only
  set V : Set ℂ := {y | y ∈ H ∧ exchange (pt y) ∉ E} with hV
  have oV : IsOpen V := QuantumZipper.isOpen_H.inter
    (cE.isOpen_compl.preimage (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe))
  have sV : V ⊆ H := fun y hy => hy.1
  obtain ⟨c1, c2, -⟩ := N40_4Fin.project_conf hi hinj
  refine ⟨l.project '' V, QuantumZipper.CA.isOpen_image_of_injOn' oV (c1.mono sV) (c2.mono sV),
    ⟨_, -w⁻¹, ⟨(exch_H hw).1, ?_⟩, rfl⟩, ?_⟩
  · rw [← (exch_H hw).2, N3_2.exchange_exchange]; exact hwE
  · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    have h4 : exchange (pt y) ∈ (B l).trace := by
      rw [hB l hl]; exact exch_closure (subset_closure ⟨y, hy, rfl⟩)
    obtain ⟨q, hq, e⟩ := h4
    have h5 : q ∈ Ioo (max a 0) (min b 1) := by
      by_contra h; exact hy' ⟨q, ⟨hq, h⟩, e⟩
    refine ⟨φ l q, (h2 ⟨(le_max_left _ _).trans_lt h5.1, h5.2.trans_le (min_le_left _ _)⟩).1, ?_⟩
    show Complex.exp (S (φ l q)) = Complex.exp (l.liftMap y)
    rw [R.path l hl q hq]
    show Complex.exp (unpack (l.chart (exchange ((B l).run q)))) = _
    rw [e, N3_2.exchange_exchange]; rfl

end IGBlueprint.Lib.N53_1Fin
