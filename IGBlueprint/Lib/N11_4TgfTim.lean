import IGBlueprint.Lib.N11_4TfaCut
import IGBlueprint.Lib.N11_4TgaDefs
import IGBlueprint.Lib.N11_4SrbBak

/-! # Node 11.4, `TrimGateStmt`, L2: the flanks of a chord on the clock of the path

`G = base J D c` is the flank `c` from the end, in base coordinates.
* `times_of`: `s` is the last visit of the cut, `τ` the first visit of the level `-20L`, and `s < τ`. `far_cut`: the first visit of the cut at the other end comes after `τ`.
* `cutB_seg`: for a key whose flank is the piece of `G` from `a ≤ s` to `τ`, the flank after its cut is the piece from `s` to `τ`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga

local notation "I" => unitInterval

variable {J : Junction}

/-! ### The times -/

theorem rdist_nonneg (p q : Sph) : 2 * (0 : ℝ) ≤ rdist J p q := by
  rw [mul_zero]; exact norm_nonneg _

/-- The last visit of the cut comes before the first visit of the level `-20L`. -/
theorem times_of (hJ : J.OK) (t : Side) {D : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) :
    ∃ s τ, 0 ≤ s ∧ s < τ ∧ τ ≤ 1 ∧ (∀ u ∈ Ico 0 τ, path J D c u ∈ lev J 20) ∧ path J D c τ ∈ extendedLevel J.e (-(20 * J.L)) ∧
      c.run (N11_4Tfa.dir J s) ∈ cutOf J .redraw t D ∧ ∀ u ∈ I, s < u → c.run (N11_4Tfa.dir J u) ∉ cutOf J .redraw t D := by
  have hL := hJ.pos
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · obtain ⟨τ, W⟩ := wall_of hJ h hc sc hf
    obtain ⟨s, hs, e, S⟩ := W.strand (ε := 0) fun _ _ _ _ => rdist_nonneg _ _
    have hg : ∀ u, c.run (N11_4Tfa.dir J u) ∈ cutOf J .redraw t D ↔ path J D c u ∈ extendedLevel J.e 0 := fun u => by
      unfold cutOf; rw [flank_none h]; exact level_deep hL
    refine ⟨s, τ, S.s0, hs, W.τI.2, W.reach, W.top, ?_, fun u hu hsu => ?_⟩
    · rw [hg, level_zero]; exact ⟨(W.cap ⟨S.s0, hs.le⟩).1, e⟩
    · rw [hg, level_zero]
      rintro ⟨k1, k2⟩
      rcases le_total u τ with h1 | h1
      · have := W.mono ⟨S.s0, hs.le⟩ ⟨hu.1, h1⟩ hsu
        exact (this.trans_eq (k2.trans e.symm)).false
      · refine W.gone hu h1 ((mem_lev J).2 ⟨k1, ?_⟩)
        rw [k2]; exact Real.one_lt_exp_iff.2 (by linarith)
  · obtain ⟨s, τ, T, S, hs, h1, h2⟩ := shield_strand hJ h hc sc hf (ε := 0) fun _ _ _ _ _ _ _ _ _ _ _ _ => rdist_nonneg _ _
    exact ⟨s, τ, S.s0, hs, S.τI.2, S.reach, S.top, h1, h2⟩

/-- **The first visit of the cut at the other end** `J'` comes after the level `-20L`. -/
theorem far_cut {J' : Junction} (hJ : J.OK) (hJ' : J'.OK) (he : J.e ≠ J'.e) (hL : J.L = J'.L) (t : Side) {D D' : ℝ} {c : Curve}
    (hc : halfChord c) (sc : c.Simple) (hf : J'.flankOK (J'.flank .redraw t) t D' (D' + (J'.box .redraw).off) c)
    (ap : 40 * J.L ≤ (D + (J.box .redraw).off) + (D' + (J'.box .redraw).off)) {τ : ℝ} (hr : ∀ u ∈ Ico 0 τ, path J D c u ∈ lev J 20) :
    ∃ r, τ ≤ r ∧ r ≤ 1 ∧ c.run (N11_4Tfa.dir J r) ∈ cutOf J' .redraw t D' ∧ ∀ u ∈ I, u < r → c.run (N11_4Tfa.dir J u) ∉ cutOf J' .redraw t D' := by
  have L0 := hJ.pos
  set X : ℝ → Sph := fun u => c.run (N11_4Tfa.dir J u) with hX
  have hXc : ContinuousOn X I := (N11_3Fin.run_cont c).comp (by unfold N11_4Tfa.dir; split_ifs <;> fun_prop) fun u hu => dir_mem J hu
  set A : Set ℝ := I ∩ X ⁻¹' cutOf J' .redraw t D' with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset (hXc.preimage_isClosed_of_isClosed isClosed_Icc (cutOf_closed hJ' t D')) inter_subset_left
  obtain ⟨v, hv, k⟩ := cut_met hJ' t hc sc hf
  have hAn : A.Nonempty := ⟨N11_4Tfa.dir J (N11_4Tfa.dir J' v), dir_mem J (dir_mem J' hv), by
    show c.run (N11_4Tfa.dir J (N11_4Tfa.dir J (N11_4Tfa.dir J' v))) ∈ cutOf J' .redraw t D'
    rw [dir_dir]; exact k⟩
  have wA := hAc.sInf_mem hAn
  refine ⟨sInf A, ?_, wA.1.2, wA.2, fun u hu h k => absurd (csInf_le hAc.bddBelow ⟨hu, k⟩) (not_le.2 h)⟩
  by_contra h
  have h1 := (dn_near _ _ _ _).1 (hr _ ⟨wA.1.1, not_le.1 h⟩)
  refine N11_4Tff.ends_apart he.symm ?_ (cut_near hJ' t D' wA.2) h1
  have a0 := height_le hJ D
  have a1 := height_le hJ' D'
  linarith

/-! ### Base coordinates -/

/-- The flank from the end, in base coordinates. -/
def base (J : Junction) (D : ℝ) (c : Curve) (u : ℝ) : Sph := N11_4Rdn.zm J.e D (c.run (N11_4Tfa.dir J u))

theorem base_cont (D : ℝ) (c : Curve) : ContinuousOn (base J D c) I :=
  (zm_cont _ _).comp_continuousOn ((N11_3Fin.run_cont c).comp (by unfold N11_4Tfa.dir; split_ifs <;> fun_prop) fun _ hu => dir_mem J hu)

theorem back_base (D : ℝ) (c : Curve) (u : ℝ) : dilation (Real.exp (J.e.sign * D)) (base J D c u) = c.run (N11_4Tfa.dir J u) := by
  have h := N11_4Srb.zm_add J.e D (-D) (c.run (N11_4Tfa.dir J u))
  have e : N11_4Rdn.zm J.e (-D) = dilation (Real.exp (J.e.sign * D)) := by unfold N11_4Rdn.zm; rw [mul_neg, neg_neg]
  rw [e, add_neg_cancel] at h
  refine h.trans ?_
  show dilation (Real.exp (-(J.e.sign * 0))) _ = _
  rw [mul_zero, neg_zero, Real.exp_zero]
  induction c.run (N11_4Tfa.dir J u) using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]

/-- The cut in base coordinates. -/
theorem cut_shift (hJ : J.OK) (t : Side) {D : ℝ} {q : Sph} : N11_4Rdn.zm J.e D q ∈ cutOf J .redraw t 0 ↔ q ∈ cutOf J .redraw t D := by
  have e : N11_4Rdn.zm J.e (J.deep 0) (N11_4Rdn.zm J.e D q) = N11_4Rdn.zm J.e (J.deep D) q := by
    rw [N11_4Srb.zm_add]; congr 1; unfold Junction.deep; ring
  unfold cutOf
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · rw [flank_none h]
    refine (level_deep hJ.pos).trans (Iff.trans ?_ (level_deep hJ.pos).symm)
    show N11_4Rdn.zm J.e (J.deep 0) (N11_4Rdn.zm J.e D q) ∈ _ ↔ N11_4Rdn.zm J.e (J.deep D) q ∈ _
    rw [e]
  · rw [flank_some h]
    show _ ∈ (J.A.edge J.h t).gate J.e (J.deep 0) ↔ _ ∈ (J.A.edge J.h t).gate J.e (J.deep D)
    rw [mem_gate, mem_gate, e]

/-- The flank of a key in base coordinates. -/
theorem flankB_seg {k : Key} {t : Side} {D a b : ℝ} {c : Curve} (ha : a ∈ I) (hb : b ∈ I) (h : k.1 t = seg (path J D c) a b) :
    flankB J k t = seg (base J D c) a b := by
  unfold flankB
  rw [h, N11_4Srb.moved_eq, zoom_seg _ _ (path_cont J D c) ha hb]
  congr 1; funext u
  show N11_4Rdn.zm J.e _ (N11_4Rdn.zm J.e (J.deep D) _) = _
  rw [N11_4Srb.zm_add]
  unfold base Junction.deep
  congr 1; ring

theorem tail_seg {F : ℝ → Sph} (hF : ContinuousOn F I) {Z : Set Sph} (hZ : IsClosed Z) {a s b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b)
    (h1 : F s ∈ Z) (h2 : ∀ u ∈ I, s < u → F u ∉ Z) : tailOf Z (seg F a b) = seg F s b := by
  have hsI : s ∈ I := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  unfold tailOf
  rw [seg_rev hF ha hb, hit_down hF ha hb hs hZ (fun u hu h _ => h2 u hu h) h1, seg_rev hF hb hsI]

/-- **The flank after its cut.** -/
theorem cutB_seg (hJ : J.OK) {k : Key} {t : Side} {D a s τ : ℝ} {c : Curve} (ha : 0 ≤ a) (hs : a ≤ s) (hτ : s ≤ τ) (h1 : τ ≤ 1)
    (h : k.1 t = seg (path J D c) a τ) (vs : c.run (N11_4Tfa.dir J s) ∈ cutOf J .redraw t D)
    (os : ∀ u ∈ I, s < u → c.run (N11_4Tfa.dir J u) ∉ cutOf J .redraw t D) : cutB J .redraw k t = seg (base J D c) s τ := by
  have haI : a ∈ I := ⟨ha, (hs.trans hτ).trans h1⟩
  have hτI : τ ∈ I := ⟨ha.trans (hs.trans hτ), h1⟩
  unfold cutB
  rw [flankB_seg haI hτI h]
  exact tail_seg (base_cont D c) (cutOf_closed hJ t 0) haI hτI ⟨hs, hτ⟩ ((cut_shift hJ t).2 vs) fun u hu hsu k => os u hu hsu ((cut_shift hJ t).1 k)

end IGBlueprint.Lib.N11_4Tgf
