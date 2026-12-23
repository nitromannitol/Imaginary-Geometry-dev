import IGBlueprint.Lib.N44_2FinIdt

/-!
# Node 44.2, step `EdgeStep`: the identity of the means

`Frame.mean_id`: in the frame of the target the mean of the field behind the two arms is the force mean of the moved word, for the driving value
`Frame.drv`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (Arcs off off2 word Grows word_harm word_growth word_growth_inf isOpen_off2 off2_eq vanish chartBound_add chartBound_smul chartBound_bdd ivt)

variable {z : ℂ} {L R : Curve} {X : HalfPath} {t : ℝ≥0} {e p p' : ℝ} {K : ℝ} {w w' : Word} {M : HField}

/-- The points between the edges at which the chart is on the left arm. -/
def leftPts (X : HalfPath) (t : ℝ≥0) (e : ℝ) (L : Curve) : Set ℝ :=
  {y | y ∈ Icc (X.edge .left t) (X.edge .right t) ∧ Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ L.trace}

/-- **The driving value**: the point which separates the two arms. -/
def drv (X : HalfPath) (t : ℝ≥0) (e : ℝ) (L : Curve) : ℝ := sSup (insert (X.edge .left t) (leftPts X t e L))

namespace Frame
variable (G : Frame X t e z L R p p')
include G

theorem drv_bdd : BddAbove (insert (X.edge .left t) (leftPts X t e L)) :=
  ⟨X.edge .right t, by rintro y (rfl | h); exacts [N29_4Fin.LR G.va t, h.1.2]⟩

theorem drv_mem : drv X t e L ∈ Icc (X.edge .left t) (X.edge .right t) :=
  ⟨le_csSup G.drv_bdd (mem_insert _ _), csSup_le ⟨_, mem_insert _ _⟩ (by rintro y (rfl | h); exacts [N29_4Fin.LR G.va t, h.1.2])⟩

/-- The limits between the edges. -/
theorem between (v : Vals K w X t e L R M) {y c : ℝ} (hy : y ∈ Ioo (X.edge .left t) (X.edge .right t)) (hW : y ≠ drv X t e L)
    (hc : ∀ᶠ y' : ℝ in 𝓝 y, Tendsto (word (Fe X t e) (Th X t e) (chi K) M) (𝓝[H] (y' : ℂ)) (𝓝 c)) :
    c = if y < drv X t e L then -lam K else lam K := by
  set W := drv X t e L with hWd
  have hside : ∀ᶠ y' : ℝ in 𝓝 y, (y' < W ↔ y < W) ∧ y' ≠ W := by
    rcases lt_or_gt_of_ne hW with h | h
    · filter_upwards [Iio_mem_nhds h] with y' hy' using ⟨⟨fun _ => h, fun _ => hy'⟩, (ne_of_lt hy')⟩
    · filter_upwards [Ioi_mem_nhds h] with y' hy' using ⟨⟨fun h' => absurd h' (not_lt.2 (le_of_lt hy')), fun h' => absurd h' (not_lt.2 h.le)⟩, (ne_of_gt hy')⟩
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.and (hside.and (isOpen_Ioo.mem_nhds hy)))
  obtain ⟨s, a', b', h1, h2, h3, h4⟩ := G.inner (hab.1.trans hab.2) fun q hq => (hsub hq).2.2
  obtain ⟨u, hu, hl⟩ := v.arc s a' b' h2 h4
  obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := hsub (Ioo_subset_Ioo h1 h3 hu)
  have := line_neBot u
  have e1 := tendsto_nhds_unique k1 hl
  obtain ⟨m1, -, m2⟩ := h4 u hu
  rw [e1]
  cases s
  · have h5 : u ≤ W := le_csSup G.drv_bdd (mem_insert_of_mem _ ⟨Ioo_subset_Icc_self k4, m1, m2⟩)
    rw [ite_eq_left (k2.1 (lt_of_le_of_ne h5 k3))]; rfl
  · have h5 : ¬ u < W := fun h => by
      obtain ⟨q, hq, hqu⟩ := exists_lt_of_lt_csSup ⟨_, mem_insert _ _⟩ h
      rcases hq with rfl | hq
      · exact absurd k4.1 (not_lt.2 hqu.le)
      · exact absurd (G.order hq.2.1 m1 hq.2.2 m2) (not_le.2 hqu)
    rw [ite_eq_right fun h => h5 (k2.2 h)]; rfl

/-- **The mean behind the arms is the force mean.** -/
theorem mean_id (hw : Moved K w w' e) (v : Vals K w X t e L R M) : ∀ y ∈ H,
    word (Fe X t e) (Th X t e) (chi K) M y = Sp X K w' (bR K w') t (drv X t e L) y := by
  obtain ⟨E₁, f1, k1⟩ := G.outer_lim hw v
  obtain ⟨E₂, f2, k2⟩ := G.inner_lim v
  set W := drv X t e L with hW
  set E : Set ℝ := E₁ ∪ E₂ ∪ (range (VV X w' t) ∪ {X.edge .left t, X.edge .right t, W}) with hE
  have hEf : E.Finite := (f1.union f2).union ((finite_range _).union (toFinite _))
  have hS : IsOpen (H \ (L.finiteTrace ∪ R.finiteTrace)) := isOpen_off2 L R
  have hD : Harmonic H fun y => word (Fe X t e) (Th X t e) (chi K) M y - Sp X K w' (bR K w') t W y :=
    (word_harm (isOpen_off2 L R) sdiff_subset v.harm G.sub G.conf (Th_lift G.va G.ne)).sub sp_harm
  obtain ⟨C, hC⟩ := sp_bdd (X := X) (q := K) (w := w') (b := bR K w') (t := t) (W := W)
  have key := vanish hD hEf ?_ ?_ ?_
  · intro y hy; exact sub_eq_zero.1 (key y hy)
  · intro y hy
    simp only [hE, mem_union, mem_insert_iff, mem_singleton_iff, not_or, mem_range, not_exists] at hy
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hy
    have hs := sp_lim (X := X) (t := t) (q := K) (b := bR K w') (w := w') h6 fun i h => h3 i h.symm
    have goal : Tendsto (word (Fe X t e) (Th X t e) (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 (Sv X K w' (bR K w') t W y)) := by
      have out : ∀ d : Side, d.sign * X.edge d t < d.sign * y → y ≠ X.edge d t →
          Tendsto (word (Fe X t e) (Th X t e) (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 (Sv X K w' (bR K w') t W y)) := fun d hd hne => by
        obtain ⟨x, a1, a2, a3⟩ := k1 d y h1 hd
        rw [a2] at hne ⊢
        rw [sp_outer G.va hw.legal G.drv_mem a1 hne, ← a2]; exact a3
      rcases lt_or_gt_of_ne h4 with h | h
      · exact out .left (by show (-1:ℝ) * _ < -1 * _; linarith) h4
      · rcases lt_or_gt_of_ne h5 with h' | h'
        · obtain ⟨c, hc⟩ := k2 y h2
          rw [sp_inner G.va hw.legal ⟨h, h'⟩, ← G.between v ⟨h, h'⟩ h6 hc]
          exact hc.self_of_nhds
        · exact out .right (by show (1:ℝ) * _ < 1 * _; linarith) h5
    have := goal.sub hs
    rwa [sub_self] at this
  · intro x
    refine ⟨1, one_pos, ?_⟩
    have a1 := word_growth hS G.comp G.conf (Th_lift G.va G.ne) (χ := chi K) v.grows x
    have a2 := chartBound_add a1 (chartBound_smul (r := 1) (chartBound_bdd (f := fun y => Sp X K w' (bR K w') t W (y + x)) fun y _ => hC _) (-1))
    refine (congrArg (fun f => chartBound f 1) (funext fun y => ?_)).mp a2
    ring
  · refine ⟨1, one_pos, ?_⟩
    have a1 := word_growth_inf hS G.comp G.conf (Th_lift G.va G.ne) (χ := chi K) v.grows
    have a2 := chartBound_add a1 (chartBound_smul (r := 1) (chartBound_bdd (f := fun y => Sp X K w' (bR K w') t W (ivt y)) fun y _ => hC _) (-1))
    refine (congrArg (fun f => chartBound f 1) (funext fun y => ?_)).mp a2
    simp only [Function.comp_apply]; ring

end Frame

end IGBlueprint.Lib.N44_2Fin
