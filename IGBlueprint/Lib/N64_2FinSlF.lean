import IGBlueprint.Lib.N64_2FinSlE

/-!
# Node 64.2: a cell of the frame, with its code

`Hit K p τ x y`: `y` is a code of the cell of the point `τ` between the walks `x`, with the points which fix the scale and the target.
For a typical field: `Cel.valid`, `Cel.drawn`, `Cel.rel` (the place of the target), `Cel.fld` (the field in the cell).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-- The code of a cell, the number of the first point of the list in its image, a point over it, a point over the target. -/
abbrev Pk := (ℕ × ℕ) × Cod × ℂ × ℂ

structure Hit (K : ℝ) (p : Word × ℝ) (τ : ℂ) (x : Curve × Curve) (y : Pk) : Prop where
  rel : Rel K p x.1 x.2 y.1.1 y.2.1
  h0 : y.2.2.1 ∈ H
  e0 : roundOut Complex.I (pt (y.2.1.f y.2.2.1)) = pt (planeList y.1.2)
  lt : ∀ i < y.1.2, ¬ ∃ z ∈ H, roundOut Complex.I (pt (y.2.1.f z)) = pt (planeList i)
  h1 : y.2.2.2 ∈ H
  e1 : y.2.1.f y.2.2.2 = τ

/-- The point of the outward half-plane over the target. -/
def Over (K : ℝ) (w : Word) (e : Sph) (u τ : ℂ) : Prop := τ ∈ H ∧ (TargetFrame.mk K w e 0).toParent (roundOut Complex.I (pt τ)) = pt u

theorem exists_over (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H) : ∃ τ, Over K w e u τ := by
  have h1 : pt u ∈ (TargetFrame.mk K w e 0).toParent '' disc := by rw [par_open he h0]; exact mem_image_of_mem _ hu
  obtain ⟨x, hx, e1⟩ := h1
  obtain ⟨_, ⟨τ, hτ, rfl⟩, e2⟩ := out_strip.1.1.1.2.2.1.surjOn hx
  exact ⟨τ, hτ, by rw [e2]; exact e1⟩

/-- The whole chart of the frame. -/
theorem whole_inj (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    InjOn ((TargetFrame.mk K w e g).toParent ∘ roundOut Complex.I) (closure half) :=
  (par_inj he h0).comp out_strip.2 fun x hx => by
    rw [(N38_1Fin.frontier_strip out_strip).2.1]; exact mem_image_of_mem _ hx

/-- **The cell around the target is the one with the point `τ`.** -/
theorem Typ.sur_iff (h : Typ K w e g) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hτ : Over K w e u τ) {C : Chamber} :
    (TargetFrame.mk K w e g).surrounds C u ↔ ∃ D ∈ gaps (TargetFrame.mk K w e g).walks, pt τ ∈ D.U ∧ C = D.image (roundOut Complex.I) := by
  have e1 : (TargetFrame.mk K w e g).Z.disks = (fun C => C.image (roundOut Complex.I)) '' gaps (TargetFrame.mk K w e g).walks :=
    disks_eq (pre_map h.pre h.emb)
  unfold TargetFrame.surrounds
  rw [e1]
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, h2⟩
    refine ⟨D, hD, ?_, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, e2⟩ := h2
    have h3 := whole_inj (K := K) (w := w) (g := g) he h0 (subset_closure ((gap_sub hD).1 hx)) (subset_closure (mem_image_of_mem _ hτ.1)) (e2.trans hτ.2.symm)
    exact h3 ▸ hx
  · rintro ⟨D, hD, h2, rfl⟩
    exact ⟨⟨D, hD, rfl⟩, ⟨_, mem_image_of_mem _ h2, hτ.2⟩⟩

theorem wide_d₀ : Wide (Gx d₀ id) (fun _ => 0) (fun _ _ => 0) where
  cont := continuousOn_const
  arg := fun z w h => by
    have e1 : (Gx d₀ id w - Gx d₀ id z) / (w - z) = 1 := by
      unfold Gx; rw [loc_id]
      show (w + _ - (z + _)) / (w - z) = 1
      rw [add_sub_add_right_eq_sub]; exact div_self (sub_ne_zero.2 h.2.1.symm)
    rw [e1]
    exact ⟨⟨one_ne_zero, by simp [cis]⟩, rfl⟩
  diag := fun _ _ => tendsto_const_nhds
  far := fun _ _ => tendsto_const_nhds

/-- The scale. -/
def rho (y : Pk) : ℝ := if y.2.2.1 = 0 then 1 else ‖y.2.2.1‖

theorem rho_pos (y : Pk) : 0 < rho y := by
  unfold rho; split_ifs with h
  exacts [one_pos, norm_pos_iff.2 h]

/-- The chart of the cell. -/
def cel (y : Pk) (b : Steps) : RoundCell := cellAt d₀ Complex.I id (fun _ _ => 0) y.2.1 (rho y) b

/-- The step data of the cell, from the word of the code. -/
def BOK (K : ℝ) (v : Word) (y : Pk) (b : Steps) : Prop :=
  (∀ x, b.value x = (y.2.1.v.outerSteps K).value (rho y * x)) ∧ b.valid ∧ (∀ x ∉ b.changes, x ≠ 0 ∧ rho y * x ∉ (y.2.1.v.outerSteps K).changes) ∧
    (cel y b).inherits K v Complex.I

/-- What is known of a typical field whose target is in a cell. -/
structure Cel (K : ℝ) (w : Word) (e : Sph) (u τ : ℂ) (g : HField) (y : Pk) (b : Steps) : Prop where
  hK : 4 < K
  he : e ∈ frontier half
  h0 : e ≠ pt 0
  ov : Over K w e u τ
  typ : Typ K w e g
  nf : ¬ (wordAt K w e).filling K
  hit : Hit K (base K (wordAt K w e)) τ (two K w e g) y
  gap : y.2.1.cham ∈ gaps (TargetFrame.mk K w e g).walks
  bok : BOK K (wordAt K w e) y b

namespace Cel

variable {y : Pk} {b : Steps} (h : Cel K w e u τ g y b)
include h

theorem stq : Stq d₀ Complex.I id (Curve.const (pt 0)) (TargetFrame.mk K w e g).walks ((crd K w e g).map exchange) (fun _ => 0) :=
  h.typ.stq h.nf

theorem rel' : Rel K (base K (wordAt K w e)) ((TargetFrame.mk K w e g).walks .left) ((TargetFrame.mk K w e g).walks .right) y.1.1 y.2.1 := h.hit.rel

theorem mem : pt τ ∈ y.2.1.cham.U := ⟨_, ⟨_, h.hit.h1, h.hit.e1⟩, rfl⟩

theorem chamber {C : Chamber} (hC : (TargetFrame.mk K w e g).surrounds C u) : C = y.2.1.cham.image (d₀.place Complex.I ∘ id) := by
  obtain ⟨D, hD, h1, rfl⟩ := (h.typ.sur_iff h.he h.h0 h.ov).1 hC
  have : D = y.2.1.cham := by
    by_contra hne
    exact disjoint_left.1 (h.stq.pre.apart _ hD _ h.gap hne) h1 h.mem
  rw [this, place_d₀]; rfl

theorem sur : (TargetFrame.mk K w e g).surrounds (y.2.1.cham.image (roundOut Complex.I)) u :=
  (h.typ.sur_iff h.he h.h0 h.ov).2 ⟨_, h.gap, h.mem, rfl⟩

omit h in
theorem proj : (TargetFrame.mk K w e g).Z = (TargetFrame.mk K w e g).walks.projected (d₀.place Complex.I ∘ id) := by
  rw [place_d₀]; rfl

/-- **The data of the cell.** -/
theorem valid : (TargetFrame.mk K w e g).data (y.2.1.cham.image (d₀.place Complex.I ∘ id)) (cel y b) := by
  have hc := h.rel'
  have hρ := rho_pos y
  have hs := h.stq
  show (cel y b).valid K (wordAt K w e) Complex.I (TargetFrame.mk K w e g).Z _
  rw [proj]
  refine ⟨hs.cell_fits hc h.gap hρ, ?_, hs.cell_pins hc wide_d₀ hρ, h.bok.2.2.2⟩
  have hz := h.hit.h0
  have h1 : y.2.2.1 ≠ 0 := by intro e1; rw [e1] at hz; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hz)
  have e1 : rho y = ‖y.2.2.1‖ := by unfold rho; rw [ite_eq_right h1]
  have e2 : ((rho y : ℝ) : ℂ) * (((rho y)⁻¹ : ℝ) * y.2.2.1) = y.2.2.1 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]
  have e3 : sInf {i | pt (planeList i) ∈ (y.2.1.cham.image (d₀.place Complex.I ∘ id)).U} = y.1.2 := by
    rw [place_d₀]
    have hU : ∀ i, pt (planeList i) ∈ (y.2.1.cham.image (roundOut Complex.I ∘ id)).U ↔ ∃ z ∈ H, roundOut Complex.I (pt (y.2.1.f z)) = pt (planeList i) := by
      intro i
      constructor
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e4⟩; exact ⟨z, hz, e4⟩
      · rintro ⟨z, hz, e4⟩; exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e4⟩
    simp only [hU]
    refine le_antisymm (Nat.sInf_le ⟨_, hz, h.hit.e0⟩) (le_csInf ⟨_, _, hz, h.hit.e0⟩ fun i hi => ?_)
    by_contra h2
    exact h.hit.lt i (not_le.1 h2) hi
  refine ⟨((rho y)⁻¹ : ℝ) * y.2.2.1, dil_memH (inv_pos.2 hρ) hz, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le, e1, inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]
  · rw [e3, ← h.hit.e0]
    show d₀.place Complex.I (y.2.1.sp (pt (((rho y : ℝ) : ℂ) * (((rho y)⁻¹ : ℝ) * y.2.2.1)))) = _
    rw [e2, hc.val _ (subset_closure hz), place_d₀]

theorem fill : ((cel y b).b.innerWord K).filling K := ⟨h.bok.2.2.2.2.1, h.bok.2.2.2.2.2.1⟩

/-- **The field in the cell.** -/
theorem fld : (TargetFrame.mk K w e g).gapField (cel y b) = dilField (rho_pos y) (y.2.1.act K (outF K e g)) := by
  have h1 := h.stq.cell_field (b := b) h.rel' h.hK wide_d₀ (rho_pos y) far_id (fun z _ => rfl) (outF_coord (K := K) (w := w) (e := e) g)
  rw [h1, dil_back]; rfl

/-- **The piece of the branch in the cell.** -/
theorem drawn (hd : Drn K (base K (wordAt K w e)) y.2.1 (outF K e g))
    (h2 : (jointGraph ((K, b.innerWord K), (TargetFrame.mk K w e g).gapField (cel y b))).trace ⊆ closure half)
    (h3 : jointGraph ((K, y.2.1.v), y.2.1.act K (outF K e g)) =
      (jointGraph ((K, b.innerWord K), (TargetFrame.mk K w e g).gapField (cel y b))).map (dilation (rho y)⁻¹)) (h8 : K < 8) :
    N47_2Fin.drawn (cel y b) K Complex.I (y.2.1.cham.image (d₀.place Complex.I ∘ id)) (TargetFrame.mk K w e g).Y (TargetFrame.mk K w e g).h := by
  have hX : (TargetFrame.mk K w e g).Y = ((crd K w e g).map exchange).map (d₀.place Complex.I ∘ id) := by
    rw [h.typ.y_eq, place_d₀]; rfl
  unfold Drn at hd
  rw [h.typ.out_eq h.hK] at hd
  have h4 := (h.stq.cell_piece (L := fun _ _ => 0) (b := b) h.rel' h.gap (rho_pos y) hX hd h2 h3).1
  exact ⟨h4, fun h9 => absurd h8 (not_lt.2 h9)⟩

/-! ### The place of the target -/

theorem cell_val {z : ℂ} (hz : z ∈ closure H) : (TargetFrame.mk K w e g).toCell (cel y b) (exchange (pt z)) =
    (TargetFrame.mk K w e g).toParent (roundOut Complex.I (pt (y.2.1.f (rho y * z)))) := by
  show (TargetFrame.mk K w e g).toParent (d₀.place Complex.I (y.2.1.sp (dilation (rho y) (exchange (exchange (pt z)))))) = _
  rw [N3_2.exchange_exchange, place_d₀]
  show (TargetFrame.mk K w e g).toParent (roundOut Complex.I (y.2.1.sp (pt (rho y * z)))) = _
  rw [h.rel'.val _ (dil_mem (rho_pos y) hz)]

omit h in
theorem cell_pole' : (TargetFrame.mk K w e g).toCell (cel y b) (pt 0) = (TargetFrame.mk K w e g).toParent (roundOut Complex.I (y.2.1.sp pole)) := by
  show (TargetFrame.mk K w e g).toParent (d₀.place Complex.I (y.2.1.sp (dilation (rho y) (exchange (pt 0))))) = _
  rw [N59_2Fin.exchange_zero, place_d₀]; rfl

/-- **The place of the target in the cell.** -/
theorem rel : (TargetFrame.mk K w e g).relative (cel y b) u = -(rho y / y.2.2.2) ∧ -((rho y : ℂ) / y.2.2.2) ∈ H := by
  have hρ := rho_pos y
  have h1 := h.hit.h1
  have hne : y.2.2.2 ≠ 0 := by intro e1; rw [e1] at h1; exact lt_irrefl _ (show 0 < (0 : ℂ).im from h1)
  have hρ' : (rho y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hz : ((rho y)⁻¹ : ℝ) * y.2.2.2 ∈ H := dil_memH (inv_pos.2 hρ) h1
  have e1 : (rho y : ℂ) * (((rho y)⁻¹ : ℝ) * y.2.2.2) = y.2.2.2 := by push_cast; field_simp
  have e2 : exchange (pt (((rho y)⁻¹ : ℝ) * y.2.2.2)) = pt (-((rho y : ℂ) / y.2.2.2)) := by
    rw [N59_2Fin.exchange_of_ne (mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 hρ).ne') hne)]
    congr 1; push_cast; field_simp
  have hq : pt (-((rho y : ℂ) / y.2.2.2)) ∈ half := by rw [← e2]; exact N17_2Raw.mapsTo_exchange_half ⟨_, hz, rfl⟩
  have e3 : (TargetFrame.mk K w e g).toCell (cel y b) (pt (-((rho y : ℂ) / y.2.2.2))) = pt u := by
    rw [← e2, h.cell_val (subset_closure hz), e1, h.hit.e1]; exact h.ov.2
  have hinj : InjOn ((TargetFrame.mk K w e g).toCell (cel y b)) half := by
    intro a ha a' ha' e4
    obtain ⟨z, hz, e5⟩ := N17_2Raw.mapsTo_exchange_half ha
    obtain ⟨z', hz', e6⟩ := N17_2Raw.mapsTo_exchange_half ha'
    have e7 : a = exchange (pt z) := by rw [e5, N3_2.exchange_exchange]
    have e8 : a' = exchange (pt z') := by rw [e6, N3_2.exchange_exchange]
    rw [e7, e8, h.cell_val (subset_closure hz), h.cell_val (subset_closure hz')] at e4
    have hm := dil_memH hρ hz
    have hm' := dil_memH hρ hz'
    have e9 := whole_inj (K := K) (w := w) (g := g) h.he h.h0 (subset_closure ⟨_, h.rel'.up _ hm, rfl⟩) (subset_closure ⟨_, h.rel'.up _ hm', rfl⟩) e4
    have e10 := h.rel'.geom.ginj (subset_closure hm) (subset_closure hm') (OnePoint.coe_injective e9)
    rw [e7, e8, mul_left_cancel₀ hρ' e10]
  constructor
  · unfold TargetFrame.relative
    rw [← e3, N6_4Fin.inverseOn_eq hinj hq]; rfl
  · obtain ⟨z, hz, e4⟩ := hq
    exact OnePoint.coe_injective e4 ▸ hz

end Cel

end IGBlueprint.Lib.N64_2Fin
