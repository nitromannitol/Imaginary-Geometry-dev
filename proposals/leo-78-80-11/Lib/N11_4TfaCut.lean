import IGBlueprint.Lib.N11_4TfaEps
import IGBlueprint.Lib.N11_4TfaWrd
import IGBlueprint.Lib.N11_4TfaWal

/-! # Node 11.4, the third gate: the flanks of a chord and their cuts

`chord_strand`: each flank of a chord is a strand, cut at the last visit of its gate (or of the level of the shields). `other_cut`: the first visit of the cut
at the other end comes after the strand. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

variable {J : Junction}

/-! ### Levels -/

theorem level_near (hL : 0 < J.L) {d : ℝ} {p : Sph} : p ∈ extendedLevel J.e d ↔ p ∉ J.e.near d ∧ ∀ d' < d, p ∈ J.e.near d' := by
  have e : -(-d / J.L * J.L) = d := by rw [div_mul_cancel₀ _ hL.ne', neg_neg]
  have e' : -d / J.L * J.L = -d := div_mul_cancel₀ _ hL.ne'
  have h := mem_level J (a := -d / J.L) (p := p)
  rw [e, e'] at h
  rw [h, mem_near]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => k.2.ne h2, fun d' hd => (mem_near J).2 ⟨h1, h2 ▸ Real.exp_lt_exp.2 (neg_lt_neg hd)⟩⟩
  · rintro ⟨h1, h2⟩
    have h3 := ((mem_near J).1 (h2 (d - 1) (by linarith))).1
    refine ⟨h3, le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (not_lt.1 fun k => h1 ⟨h3, k⟩)⟩
    have hy0 : 0 < y := (Real.exp_pos _).trans hy
    have h4 := ((mem_near J).1 (h2 (-Real.log y) (by have := (Real.lt_log_iff_exp_lt hy0).2 hy; linarith))).2
    rw [neg_neg, Real.exp_log hy0] at h4
    exact h4.le

/-- The level of the shields. -/
theorem level_deep (hL : 0 < J.L) {D : ℝ} {p : Sph} : p ∈ extendedLevel J.e (J.deep D) ↔ dn J D p ∈ extendedLevel J.e 0 := by
  rw [level_near hL, level_near hL, dn_near, zero_add]
  refine and_congr_right fun _ => ⟨fun h d hd => (dn_near _ _ _ _).2 (h _ (by linarith)), fun h d hd => ?_⟩
  have := (dn_near _ _ _ _).1 (h (d - J.deep D) (by linarith))
  rwa [sub_add_cancel] at this

theorem level_zero : ∀ p : Sph, p ∈ extendedLevel J.e 0 ↔ p ≠ farPt J ∧ rad J p = 1 := fun p => by
  have h := mem_level J (a := 0) (p := p)
  rwa [zero_mul, neg_zero, Real.exp_zero] at h

/-! ### The path of a flank -/

theorem path_ends {D : ℝ} {c : Curve} (hc : halfChord c) : path J D c 0 = endPt J ∧ path J D c 1 = farPt J := by
  have oc := outward_ends (e := J.e) (z := zoomEnd J.e (J.deep D) c) (N6_5.halfChord_map_dilation hc (Real.exp_pos _))
  have hF := pth_cont J.e (J.deep D) (N11_3Fin.run_cont c)
  rw [outward_zoom, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oc
  exact oc

theorem far_not_lev (a : ℝ) : farPt J ∉ lev J a := fun h => ((mem_lev J).1 h).1 rfl

theorem height_le (hJ : J.OK) (D : ℝ) : D + (J.box .redraw).off ≤ J.deep D := by
  have h1 : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have := mul_le_mul_of_nonneg_right h1 hJ.pos.le
  show D + (J.a : ℝ) * J.L ≤ D + _
  linarith

/-- **The cuts are closed.** -/
theorem cutOf_closed (hJ : J.OK) (t : Side) (D : ℝ) : IsClosed (cutOf J .redraw t D) := by
  unfold cutOf
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · rw [flank_none h]; exact N14_1.isClosed_atLevel _
  · rw [flank_some h]
    have hB := hJ.models.edgeBox J.h t h
    exact N11_4Rdn.gate_closed (hB.box ▸ hB.valid.1) _ _

/-- What a chord with the label gives for the label. -/
theorem use_go (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) {D k : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D k c) : Go J t ∧ (J.edgeK J.h t).Nonempty ∧ ∃ u ∈ I, c.run (dir J u) ∈ cutOf J .redraw t D := by
  have hL := hJ.pos
  have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some h]; rfl
  rw [flank_some h] at hf
  obtain ⟨⟨-, -, u3⟩, h2⟩ := hf
  have hB := hJ.models.edgeBox J.h t h
  have hK := (hJ.central.edgeCompact J.h t h).2
  obtain ⟨s, T, P, hv, hv', hw, h20, hm⟩ := flank_more hL (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h) (fun y hy => (hK y hy).2.2.2.1) hc sc u3 h2
  have hsI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  refine ⟨⟨_, hw, ?_⟩, ⟨_, P.arc⟩, s, hsI, ?_⟩
  · rw [(seg_ends (pth_cont J.e _ (N11_3Fin.run_cont c)) hsI I0).1]; exact hm
  · rw [hg, mem_gate]; exact hv

/-- A flank along the wall, as a path from the end. -/
theorem wall_of (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) = 0) {D : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) : ∃ τ, Wall J t (path J D c) τ := by
  have hL := hJ.pos
  obtain ⟨h0, h1⟩ := path_ends (J := J) (D := D) hc
  obtain ⟨τ, hτ, hr, -, ht⟩ := first_time J (path_cont J D c) I1 h0 (h1 ▸ far_not_lev 20)
  rw [flank_none h] at hf
  refine ⟨τ, hL, path_cont J D c, pth_inj J.e _ sc, pth_half J.e _ hc, h0, h1, hτ, hr, ht, fun u hu k => ?_⟩
  have h2 : c.run (dir J u) ∈ J.e.near (-(20 * J.L) + J.deep D) := (dn_near _ _ _ _).1 k
  have h3 : c.run (dir J u) ∈ closure t.physicalRay := hf ⟨⟨_, dir_mem J hu, rfl⟩, near_mono (by have := height_le hJ D; linarith) h2⟩
  rw [← up_ray J D t, up_path]; exact h3

/-- **Each flank of a chord is a strand.** -/
theorem chord_strand (hJ : J.OK) {N : Set Sph} {ε : ℝ} (X : Fixed J N ε) (t : Side) {D : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) :
    ∃ s τ T, Strand J (hid J t) (arcQ J t) ε (path J D c) s τ T ∧ s < τ ∧ c.run (dir J s) ∈ cutOf J .redraw t D ∧
      ∀ u ∈ I, s < u → c.run (dir J u) ∉ cutOf J .redraw t D := by
  have hL := hJ.pos
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · obtain ⟨τ, W⟩ := wall_of hJ h hc sc hf
    obtain ⟨s, hs, e, S⟩ := W.strand X.wall
    have hg : ∀ u, c.run (dir J u) ∈ cutOf J .redraw t D ↔ path J D c u ∈ extendedLevel J.e 0 := fun u => by
      unfold cutOf; rw [flank_none h]; exact level_deep hL
    have e1 : hid J t = closure t.physicalRay ∩ closure (lev J 0) := ite_eq_left h
    have e2 : arcQ J t = closure t.physicalRay ∩ (cap J 20 \ lev J 0) := ite_eq_left h
    refine ⟨s, τ, τ, e1 ▸ e2 ▸ S, hs, ?_, fun u hu hsu => ?_⟩
    · rw [hg, level_zero]; exact ⟨(W.cap ⟨S.s0, hs.le⟩).1, e⟩
    · rw [hg, level_zero]
      rintro ⟨k1, k2⟩
      rcases le_total u τ with h1 | h1
      · have := W.mono ⟨S.s0, hs.le⟩ ⟨hu.1, h1⟩ hsu
        exact (this.trans_eq (k2.trans e.symm)).false
      · refine W.gone hu h1 ((mem_lev J).2 ⟨k1, ?_⟩)
        rw [k2]; exact Real.one_lt_exp_iff.2 (by linarith)
  · exact shield_strand hJ h hc sc hf (X.arc t h)

/-- Every flank meets its cut. -/
theorem cut_met (hJ : J.OK) (t : Side) {D : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) : ∃ u ∈ I, c.run (dir J u) ∈ cutOf J .redraw t D := by
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · obtain ⟨h0, h1⟩ := path_ends (J := J) (D := D) hc
    obtain ⟨u, hu, -, -, k⟩ := first_time J (path_cont J D c) I1 h0 (h1 ▸ far_not_lev 0)
    rw [zero_mul, neg_zero] at k
    refine ⟨u, hu, ?_⟩
    unfold cutOf; rw [flank_none h]; exact (level_deep hJ.pos).2 k
  · exact (use_go hJ h hc sc hf).2.2

/-- The cut lies close to its height. -/
theorem cut_near (hJ : J.OK) (t : Side) (D : ℝ) : cutOf J .redraw t D ⊆ J.e.near (J.deep D - J.L) := fun p hp => by
  have hL := hJ.pos
  have key : dn J D p ∈ J.e.near (-J.L) := by
    unfold cutOf at hp
    by_cases h : J.e.wallValue (J.p.wall t) = 0
    · rw [flank_none h] at hp
      exact ((level_near hL).1 ((level_deep hL).1 hp)).2 _ (by linarith)
    · rw [flank_some h] at hp
      have h1 : dn J D p ∈ (J.A.edge J.h t).B.v := mem_gate.1 hp
      obtain ⟨z, hz, e⟩ := h1
      exact band_sub J.e (by linarith) ((hJ.valid.2.1 J.h t h).2.1 (e ▸ ⟨z, hz.1, rfl⟩))
  have := (dn_near _ _ _ _).1 key
  rwa [show -J.L + J.deep D = J.deep D - J.L by ring] at this

theorem dir_dir (u : ℝ) : dir J (dir J u) = u := by unfold dir; split_ifs <;> ring

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **The first visit of the cut at the other end.** -/
theorem other_cut (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) {τ : ℝ}
    (hr : ∀ u ∈ Ico 0 τ, path J₁ x.D₁ (x.c t) u ∈ lev J₁ 20) :
    ∃ r, τ ≤ r ∧ r ≤ 1 ∧ (x.c t).run (dir J₁ r) ∈ cutOf J₀ .redraw t x.D₀ ∧ ∀ u ∈ I, u < r → (x.c t).run (dir J₁ u) ∉ cutOf J₀ .redraw t x.D₀ := by
  have hL := E.ok₁.pos
  set X : ℝ → Sph := fun u => (x.c t).run (dir J₁ u) with hX
  have hXc : ContinuousOn X I := (N11_3Fin.run_cont (x.c t)).comp (by unfold dir; split_ifs <;> fun_prop) fun u hu => dir_mem J₁ hu
  set A : Set ℝ := I ∩ X ⁻¹' cutOf J₀ .redraw t x.D₀ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset (hXc.preimage_isClosed_of_isClosed isClosed_Icc (cutOf_closed E.ok₀ t x.D₀)) inter_subset_left
  obtain ⟨v, hv, k⟩ := cut_met E.ok₀ t (hx t).1 (hx t).2 (ok.flanks₀ t)
  have hAn : A.Nonempty := ⟨dir J₁ (dir J₀ v), dir_mem J₁ (dir_mem J₀ hv), by
    show (x.c t).run (dir J₁ (dir J₁ (dir J₀ v))) ∈ cutOf J₀ .redraw t x.D₀
    rw [dir_dir]; exact k⟩
  have wA := hAc.sInf_mem hAn
  refine ⟨sInf A, ?_, wA.1.2, wA.2, fun u hu h k => absurd (csInf_le hAc.bddBelow ⟨hu, k⟩) (not_le.2 h)⟩
  by_contra h
  have h1 := (dn_near _ _ _ _).1 (hr _ ⟨wA.1.1, not_le.1 h⟩)
  refine N11_4Tff.ends_apart E.other ?_ (cut_near E.ok₀ t x.D₀ wA.2) h1
  have a0 := height_le E.ok₀ x.D₀
  have a1 := height_le E.ok₁ x.D₁
  have a2 : 40 * J₀.L ≤ (x.D₀ + (J₀.box .redraw).off) + (x.D₁ + (J₁.box .redraw).off) := ok.apart
  have a3 := E.scale
  rw [a3] at a2 ⊢
  linarith

end IGBlueprint.Lib.N11_4Tfa
