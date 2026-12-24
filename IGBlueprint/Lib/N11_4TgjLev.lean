import IGBlueprint.Lib.N11_4TgaDefs
import IGBlueprint.Lib.N11_4TfaEps
import IGBlueprint.Lib.N11_4TfaCut
import IGBlueprint.Lib.N11_4TffLev

/-! # Node 11.4, `ReadStep`: levels, and what lies in the hull

In the picture (`scl J x` leads from the base coordinates to the strip): the hull `hull J₀`, the middle of `v`, the path before its last visit of `v` lie in `backN` as far as
they are in the closed half plane (`hull_back`, `vmid_back`, `past_back`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-! ## Dilations -/

theorem dil_add (a b : ℝ) (p : Sph) : dilation (Real.exp a) (dilation (Real.exp b) p) = dilation (Real.exp (a + b)) p := by
  rw [Real.exp_add]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((Real.exp a : ℝ) : ℂ) * (((Real.exp b : ℝ) : ℂ) * z) : ℂ) : Sph) = ((((Real.exp a * Real.exp b : ℝ) : ℂ) * z : ℂ) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

theorem dil_zero' (p : Sph) : dilation (Real.exp 0) p = p := by
  rw [Real.exp_zero]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((1 : ℝ) : ℂ) * z : ℂ) : Sph) = (z : Sph)
    rw [Complex.ofReal_one, one_mul]

theorem dil_neg (a : ℝ) (p : Sph) : dilation (Real.exp a) (dilation (Real.exp (-a)) p) = p := by rw [dil_add, add_neg_cancel, dil_zero']

theorem neg_dil (a : ℝ) (p : Sph) : dilation (Real.exp (-a)) (dilation (Real.exp a) p) = p := by rw [dil_add, neg_add_cancel, dil_zero']

theorem dil_ct (a : ℝ) : Continuous (dilation (Real.exp a)) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem mem_dil (a : ℝ) {S : Set Sph} {p : Sph} : p ∈ dilation (Real.exp a) '' S ↔ dilation (Real.exp (-a)) p ∈ S :=
  ⟨by rintro ⟨q, hq, rfl⟩; rwa [neg_dil], fun h => ⟨_, h, dil_neg a p⟩⟩

theorem dil_cl' (a : ℝ) {p : Sph} : dilation (Real.exp a) p ∈ closure half ↔ p ∈ closure half :=
  ⟨fun h => by have := N11_4Tff.dil_cl (Real.exp_pos (-a)) h; rwa [neg_dil] at this, fun h => N11_4Tff.dil_cl (Real.exp_pos _) h⟩

/-- The height of the box is base height and offset. -/
theorem dil_box (J : Junction) (x : MidChord) (p : Sph) :
    dilation (scl J x) (dilation (Real.exp (J.e.sign * (J.box .redraw).off)) p) = dilation (Real.exp (J.e.sign * x.height₀ J .redraw)) p := by
  unfold scl MidChord.height₀
  rw [dil_add, ← mul_add]

/-! ## The hull of the first end -/

theorem way_back {Q : Piece} (hQ : Q = J.box .redraw ∨ ∃ t, J.flank .redraw t = some Q) : wayBack J Q ⊆ backN J .redraw := by
  refine Subset.trans ?_ subset_closure
  rcases hQ with rfl | ⟨t, h⟩
  · exact fun p hp => Or.inl (Or.inr hp)
  · exact fun p hp => Or.inr (mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨Q, h, hp⟩⟩)

theorem backN_closed (J : Junction) : IsClosed (backN J .redraw) := isClosed_closure

theorem deep_ge (hJ : J.OK) (D : ℝ) : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hJ.pos.le)

/-- **What lies behind the cuts of the first end lies in the hull.** -/
theorem hull_back (hJ : J.OK) {p : Sph} (hp : p ∈ hull J .redraw x.D₀) (hc : p ∈ closure half) : p ∈ dilation (scl J x) '' backN J .redraw := by
  have hL := hJ.pos
  have base : dilation (Real.exp (-(J.e.sign * x.D₀))) p ∈ closure half := N11_4Tff.dil_cl (Real.exp_pos _) hc
  rcases hp with hp | hp
  · refine (mem_dil _).2 (subset_closure (Or.inl (Or.inl (Or.inl ⟨base, ?_⟩))))
    rw [N11_4F.near_dil]
    exact N11_4Rfl.closure_near_sub (by linarith) hp
  · obtain ⟨t, hp⟩ := mem_iUnion.1 hp
    unfold behind at hp
    split at hp
    · next P h =>
      obtain ⟨q, hq, rfl⟩ := hp
      have e : dilation (Real.exp (J.e.sign * (x.D₀ + P.off))) q = dilation (scl J x) (dilation (Real.exp (J.e.sign * P.off)) q) := by
        unfold scl; rw [dil_add, ← mul_add]
      rw [e]
      refine mem_image_of_mem _ ?_
      have hw : wayBack J P ⊆ backN J .redraw := way_back (Or.inr ⟨t, h⟩)
      rcases hq with hq | hq
      · exact hw (mem_image_of_mem _ (Or.inl hq))
      · refine closure_minimal hw (backN_closed J) (map_mem_closure (dil_ct _) hq fun y hy => mem_image_of_mem _ (Or.inr ?_))
        obtain ⟨r, hr, hy⟩ := mem_iUnion₂.1 hy
        exact ⟨hr.1 hy, mem_iUnion₂.2 ⟨r, ⟨hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩, hy⟩⟩
    · refine (mem_dil _).2 (subset_closure (Or.inl (Or.inl (Or.inr ⟨⟨base, fun k => ?_⟩, ?_⟩))))
      · exact half_no_ray ((dilP_half (Real.exp_pos _) p).1 k) hp.1
      · rw [N11_4F.near_dil]
        exact N11_4Rfl.closure_near_sub (by have := deep_ge hJ x.D₀; linarith) hp.2

theorem box_ok (hJ : J.OK) : (J.box .redraw).F.box = (J.box .redraw).X.B := (hJ.models.midBox J.i).box

theorem vmid_back (hJ : J.OK) : dilation (Real.exp (J.e.sign * x.height₀ J .redraw)) '' vMid (J.box .redraw).F.box ⊆ dilation (scl J x) '' backN J .redraw := by
  rintro _ ⟨q, hq, rfl⟩
  rw [box_ok hJ] at hq
  rw [← dil_box]
  exact mem_image_of_mem _ (way_back (Or.inl rfl) (mem_image_of_mem _ (Or.inl hq)))

/-- **The path before its last visit of `v` lies in the hull**, in the closed half plane. -/
theorem past_back (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ ((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).trace)
    (hc : q ∈ closure half) : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) q ∈ dilation (scl J₀ x) '' backN J₀ .redraw := by
  rw [← dil_box]
  refine mem_image_of_mem _ (way_back (Or.inl rfl) (mem_image_of_mem _ (Or.inr ⟨hc, mem_iUnion₂.2 ⟨((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).rev, ?_, ?_⟩⟩)))
  · obtain ⟨-, -, -, h4, h5⟩ := ok.front
    rw [box_ok hJ] at h4 h5 ⊢
    have h6 : (J₀.box .redraw).F.outer = (J₀.box .redraw).X.broad := (hJ.models.midBox J₀.i).outer
    refine ⟨?_, h6 ▸ h4, ?_⟩
    · have : ((J₀.box .redraw).X.B.toV (x.past J₀ .redraw)).rev.start = ((J₀.box .redraw).X.B.toV (x.past J₀ .redraw)).finish := N1_1J.part_start _ 1 0
      rw [this]; exact h5.1
    · rw [N14_1.rev_rev_curve _]; exact h5
  · rw [N11_4Rdn.trace_rev']; exact hq

end IGBlueprint.Lib.N11_4Tgj
