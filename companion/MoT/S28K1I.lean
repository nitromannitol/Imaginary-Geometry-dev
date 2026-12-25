import MoT.S28K1F
import MoT.S28K1H

/-!
# Piece 28.K1, proof, part 8: the pieces between the walls are the lenses

`piece_lens`, `lens_isPiece`: the pieces of the sector with the left wall `pj c` and the right wall `pj a` are the projected lenses.
`piece_chart`: the chart of a piece is the chart of its lens after a dilation, and its time intervals are those of the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (proper_deck)

variable {a c : Passage} {l : Lens} {e i e' i' : ℝ → ℝ} {s₀ s₁ t₀ t₁ : ℝ} {p : Piece}

theorem Sec.next' (hS : Sec a c) : Str (a.translate 1) (c.translate 1) := by
  refine ⟨proper_deck hS.str.la 1, proper_deck hS.str.lc 1, N77_2Fin.below_trans hS.str.la hS.str.lc hS.str.h1 1, ?_, ?_, ?_⟩
  · exact N77_2Fin.below_trans hS.str.lc (proper_deck hS.str.la 1) hS.str.h2 1
  · exact fun u v huv h => hS.str.na u v huv ((N77_2Fin.sub_trans 1).1 h)
  · exact fun u v huv h => hS.str.nc u v huv ((N77_2Fin.sub_trans 1).1 h)

/-- A component of the band between two walls is the domain of a lens. -/
theorem lens_of_comp (hS : Str a c) {U : Set ℂ} (hU : IsComp (a.gapRegion c) U) : ∃ l : Lens, l.incident a c ∧ points l.dom = U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact N40_4Fin.exists_incident hS.la hS.lc hS.h1 hS.h2 hz

/-- A piece with the left bank on `pj c` and the right bank on `pj a` does not come from the second band. -/
theorem not_band2 (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') {F : SphereMap} {V : Region} {U : Set ℂ} (hU : IsComp (band2 a c) U)
    (hF : Extended F half V) (hV : V ⊆ proj '' U) {α β α' β' : ℝ} {u u' : ℝ → ℝ} (h : RunsAlong F .left (pj c) α β u)
    (h' : RunsAlong F .right (pj a) α' β' u') : False := by
  rcases hS.nxt with H' | ⟨o, ho⟩
  · obtain ⟨l, hi, rfl⟩ := lens_of_comp H' hU
    obtain ⟨g1, g2, -, g3⟩ := hc.runs h
    obtain ⟨k1, -, -, k3⟩ := ha.runs h'
    refine no_swap (hS.next H') hS.next' hi hF hV g1 g2 k1 (fun x hx => ?_) fun x hx => ?_
    · have := g3 x hx; simpa only [Side.sign] using this
    · have := k3 x hx
      rw [pos_translate, comp_apply, proj_deck]; simpa only [Side.sign] using this
  · obtain ⟨z, hz, -⟩ := hU
    rw [band2_empty hS ho] at hz; exact hz

/-- **A piece between the walls is a lens.** -/
theorem piece_lens (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') (hp : IsPiece planeRegion (wal a c) p) :
    ∃ l : Lens, l.incident a c ∧ p.U = proj '' points l.dom := by
  obtain ⟨h1, h2⟩ := hp
  rcases (hS.isComp_iff hc ha p.U).1 h1 with ⟨U, hU, e1⟩ | ⟨U, hU, e1⟩
  · obtain ⟨l, hi, rfl⟩ := lens_of_comp hS.str hU
    exact ⟨l, hi, e1⟩
  · exact (not_band2 hS hc ha hU (h2 .left).1.1 e1.subset (h2 .left).2 (h2 .right).2).elim

theorem lens_comp (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') (hi : l.incident a c) :
    IsComp (Cpl a c) (proj '' points l.dom) :=
  (hS.isComp_iff hc ha _).2 (.inl ⟨_, hi.2.1, rfl⟩)

/-- **Every lens is a piece between the walls.** -/
theorem lens_isPiece (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') (hi : l.incident a c) :
    ∃ p, IsPiece planeRegion (wal a c) p ∧ p.U = proj '' points l.dom ∧ p.F = prc l := by
  obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := hS.str.cof hi
  obtain ⟨u, hu, -⟩ := lens_piece hS hi hc ha hC
  exact ⟨⟨_, prc l, _, _, u⟩, ⟨lens_comp hS hc ha hi, hu⟩, rfl, rfl⟩

theorem dil_half {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) half half := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(r : ℂ) * z, ?_, rfl⟩
  show 0 < ((r : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hr hz

theorem dil_cl {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) (closure half) (closure half) :=
  (dil_half hr).closure (N61_1.continuous_dilation hr.ne')

/-- **The chart and the time intervals of a piece.** -/
theorem piece_chart (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') (hp : IsPiece planeRegion (wal a c) p) (hi : l.incident a c)
    (hU : p.U = proj '' points l.dom) (hC : Cof a c l s₀ s₁ t₀ t₁) : (∃ r > 0, ∀ z ∈ closure half, p.F z = prc l (dilation r z)) ∧
      (∀ s, p.a s = cbeg e e' s₀ t₀ s) ∧ ∀ s, p.b s = cbeg e e' s₁ t₁ s := by
  obtain ⟨-, h2⟩ := hp
  obtain ⟨g1, g2, g4, g3⟩ := hc.runs (h2 .left).2
  obtain ⟨k1, k2, k4, k3⟩ := ha.runs (h2 .right).2
  have hF := (h2 .left).1.1
  obtain ⟨L, hL, hr, hL1, hL2⟩ := piece_std hS hi hF hU.subset g1 g2 k1 k2 (by simpa only [Side.sign] using g3) (by simpa only [Side.sign] using k3)
  obtain ⟨r, hr0, hLr⟩ := chart_eq hS hi hF.1.2.2.1 hU hL g1 g2 k1 k2 hL1 hL2
  obtain ⟨hl, -⟩ := exists_walls hS.str.la hS.str.lc hi.1 hi.2.2
  obtain ⟨u, hu, hv⟩ := lens_piece hS hi hc ha hC
  have lin : ∀ {x y : ℝ}, x ∈ Ioo (0:ℝ) 1 → y ∈ Ioo (0:ℝ) 1 → N29_5Fin.lt x = N29_5Fin.lt y → x = y := fun hx hy h =>
    N29_5Fin.lt_strictMono.injOn hx hy h
  have hur : ∀ s, ∀ x > 0, u s x ∈ Ioo (0:ℝ) 1 := fun s x hx => by
    cases s
    · exact (hc.runs (hu .left).2).2.2.1 x hx
    · exact (ha.runs (hu .right).2).2.2.1 x hx
  have e1 : ∀ x > 0, p.u .left x = u .left (r * x) := fun x hx => by
    have hrx : 0 < r * x := mul_pos hr0 hx
    have h3 := hL1 x hx
    rw [hLr _ ⟨ofReal_clH _, by simpa using hx.ne'⟩] at h3
    have h4 : ((r : ℝ) : ℂ) * ((-1 * x : ℝ) : ℂ) = ((-(r * x) : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ← (hv _ hrx).1] at h3
    have h5 := lin (hc.ti' (hur .left _ hrx)) (hc.ti' (g4 x hx)) (hS.str.lc.inj h3)
    exact (hc.mi.injOn (Ioo_subset_Icc_self (hur .left _ hrx)) (Ioo_subset_Icc_self (g4 x hx)) h5).symm
  have e2 : ∀ x > 0, p.u .right x = u .right (r * x) := fun x hx => by
    have hrx : 0 < r * x := mul_pos hr0 hx
    have h3 := hL2 x hx
    rw [hLr _ ⟨ofReal_clH _, by simpa using hx.ne'⟩] at h3
    have h4 : ((r : ℝ) : ℂ) * ((1 * x : ℝ) : ℂ) = ((r * x : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ← (hv _ hrx).2] at h3
    have h5 := lin (ha.ti' (hur .right _ hrx)) (ha.ti' (k4 x hx)) (hS.str.la.inj h3)
    exact (ha.mi.injOn (Ioo_subset_Icc_self (hur .right _ hrx)) (Ioo_subset_Icc_self (k4 x hx)) h5).symm
  have e3 : ∀ s, Ioo (p.a s) (p.b s) = Ioo (cbeg e e' s₀ t₀ s) (cbeg e e' s₁ t₁ s) := fun s => by
    rw [← (h2 s).2.2.2.2.2.2.1, ← (hu s).2.2.2.2.2.2.1]
    have e4 : ∀ x > 0, p.u s x = u s (r * x) := by cases s; exacts [e1, e2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨r * x, mul_pos hr0 hx, (e4 x hx).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : (0:ℝ) < x := hx
      refine ⟨x / r, div_pos hx' hr0, ?_⟩
      rw [e4 _ (div_pos hx' hr0), mul_div_cancel₀ _ hr0.ne']
  have e5 : ∀ s, p.a s = cbeg e e' s₀ t₀ s ∧ p.b s = cbeg e e' s₁ t₁ s := fun s => by
    have h3 := e3 s
    have l1 : p.a s < p.b s := (h2 s).2.2.1
    have l2 : cbeg e e' s₀ t₀ s < cbeg e e' s₁ t₁ s := (hu s).2.2.1
    constructor
    · have := congrArg sInf h3; rwa [csInf_Ioo l1, csInf_Ioo l2] at this
    · have := congrArg sSup h3; rwa [csSup_Ioo l1, csSup_Ioo l2] at this
  refine ⟨⟨r, hr0, ?_⟩, fun s => (e5 s).1, fun s => (e5 s).2⟩
  have hd := N61_1.continuous_dilation hr0.ne'
  refine EqOn.of_subset_closure (s := half) ?_ hF.2 ((prc_cont hS.str hi).comp hd.continuousOn (dil_cl hr0)) subset_closure Subset.rfl
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ((r : ℝ) : ℂ) * z ∈ H := by
    show 0 < ((r : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hr0 hz
  show p.F (pt z) = prc l (dilation r (pt z))
  rw [hL.eq z (H_sub hz), hLr z (H_sub hz)]
  exact (prc_mid hl (H_sub hz')).symm

end MoT.S28K1
