import IGBlueprint.Lib.N11_4TgfTim
import IGBlueprint.Lib.N11_4TfdRoot
import IGBlueprint.Lib.N11_4JnsDefs

/-! # Node 11.4, `TrimGateStmt`: L0 `FitsStep` and L2 `ArcStep`

`fitsStep`: the key of a chord fits, for every shape. `arcStep`: the arcs are Borel functions of the trimmed record, and trimmed flanks have the arcs of the flanks. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga

/-- **L0.** -/
theorem fitsStep (κ : Shape) : FitsStep κ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ x ok hx =>
  ⟨ok.front.2.2.1, fun t => ⟨x.c t, x.D₀, (hx t).1, (hx t).2, ok.flanks₀ t, rfl⟩⟩

/-! ### Measurability -/

theorem tail_meas {S : Set Sph} (hS : IsClosed S) : Measurable (tailOf S) :=
  N11_3Fin.meas_rev.comp ((N37_3.measurable_through hS).comp N11_3Fin.meas_rev)

theorem moved_meas (e : End) (t : ℝ) : Measurable (movedTo e t) := by
  have h : movedTo e t = zoomEnd e (-t) := funext fun c => N11_4Srb.moved_eq e t c
  rw [h]; exact N14_1FinTst.measurable_moveHeight _

theorem trimKey_meas (J : Junction) : Measurable (trimKey J) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) (measurable_snd.comp measurable_snd)
  have hd : Measurable fun z : (ℝ × ℝ) × Key => J.deep z.1.1 := (N11_4Tfd.deep_meas J).comp (measurable_fst.comp measurable_fst)
  have hc : Measurable fun z : (ℝ × ℝ) × Key => z.2.1 t := (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have h := (N11_4Tfd.near_meas J).comp (hd.prodMk hc)
  exact h

theorem cutB_meas {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (t : Side) : Measurable fun k => cutB J κ k t :=
  (tail_meas ((N11_4Jns.moving_cutOf hJ hκ t).closed 0)).comp ((moved_meas _ _).comp ((measurable_pi_apply t).comp measurable_fst))

theorem slim_meas {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) : Measurable (slim J κ) :=
  measurable_snd.prodMk (measurable_pi_iff.2 fun t => cutB_meas hJ hκ t)

theorem arcA_meas (J : Junction) (κ : Shape) : Measurable (arcA J κ) := (tail_meas isClosed_closure).comp ((moved_meas _ _).comp measurable_snd)

theorem arcB_meas {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (t : Side) : Measurable fun k => arcB J κ k t :=
  (tail_meas isClosed_closure).comp (cutB_meas hJ hκ t)

/-! ### The trimmed flanks -/

theorem tail_sub (S : Set Sph) (c : Curve) : (tailOf S c).trace ⊆ c.trace := by
  unfold tailOf
  rw [N14_1.trace_rev_eq]
  refine Subset.trans ?_ (N14_1.trace_rev_eq c).subset
  exact trace_part_sub _ ⟨le_rfl, zero_le_one⟩ (N15_3G1Cut.firstTime_mem _ _)

theorem slim_ext {J : Junction} {κ : Shape} {k k' : Key} (h : k.2 = k'.2) (h' : ∀ t, cutB J κ k t = cutB J κ k' t) : slim J κ k = slim J κ k' := by
  unfold slim
  rw [h, show cutB J κ k = cutB J κ k' from funext h']

theorem arcB_sub (J : Junction) (κ : Shape) (k : Key) (t : Side) : (arcB J κ k t).trace ⊆ (cutB J κ k t).trace := tail_sub _ _

/-- The two cuts of a flank. -/
def cuts (J₀ J₁ : Junction) (t : Side) (x : MidChord) : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ .redraw t x.D₀ else cutOf J₁ .redraw t x.D₁

theorem trim_flank (J₀ J₁ : Junction) (x : MidChord) (t : Side) : (trim J₀ J₁ .redraw x).2.1 t = (x.c t).betweenCuts (cuts J₀ J₁ t x) := rfl

theorem trim_key (J₀ J₁ : Junction) (x : MidChord) (t : Side) :
    (trimKey J₀ (trim J₀ J₁ .redraw x)).1 t = J₀.nearArc (J₀.deep x.D₀) ((x.c t).betweenCuts (cuts J₀ J₁ t x)) := rfl

theorem own_key (J₀ J₁ : Junction) (x : MidChord) (t : Side) : (x.key J₀ J₁ .redraw).2.1.1 t = J₀.nearArc (J₀.deep x.D₀) (x.c t) := rfl

theorem same_cross (J₀ J₁ : Junction) (x : MidChord) : (trimKey J₀ (trim J₀ J₁ .redraw x)).2 = (x.key J₀ J₁ .redraw).2.1.2 := rfl

/-- **One flank**: `k` is a key with the near flank, `k'` one with that of the trimmed flank. -/
theorem flank_same {J₀ J₁ : Junction} (E : MidChord.Ends J₀ J₁) {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord}
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) {k k' : Key} (hk : k.1 t = J₀.nearArc (J₀.deep x.D₀) (x.c t))
    (hk' : k'.1 t = J₀.nearArc (J₀.deep x.D₀) ((x.c t).betweenCuts (cuts J₀ J₁ t x))) :
    cutB J₀ .redraw k' t = cutB J₀ .redraw k t ∧
      dilation (Real.exp (J₀.e.sign * x.D₀)) '' (cutB J₀ .redraw k t).trace ⊆ ((x.c t).betweenCuts (cuts J₀ J₁ t x)).trace := by
  obtain ⟨s, τ, hs, hsτ, hτ, hr, ht, vs, os⟩ := times_of E.ok₀ t (hx t).1 (hx t).2 (ok.flanks₀ t)
  obtain ⟨r, hτr, hr1, vr, or⟩ := far_cut E.ok₀ E.ok₁ E.other E.scale t (hx t).1 (hx t).2 (ok.flanks₁ t) ok.apart hr
  have g0 : cuts J₀ J₁ t x J₀.e = cutOf J₀ .redraw t x.D₀ := ite_eq_left rfl
  have g1 : cuts J₀ J₁ t x J₁.e = cutOf J₁ .redraw t x.D₁ := ite_eq_right E.other.symm
  have gc : ∀ e, IsClosed (cuts J₀ J₁ t x e) := fun e => by
    unfold cuts
    by_cases h : e = J₀.e
    · rw [ite_eq_left h]; exact cutOf_closed E.ok₀ t _
    · rw [ite_eq_right h]; exact cutOf_closed E.ok₁ t _
  obtain ⟨e1, e2⟩ := rec_eq E.other (hx t).2 gc hs hsτ.le hτr (hsτ.trans_le hτr) hr1 (by rw [g0]; exact vs) (by rw [g0]; exact os)
    (by rw [g1]; exact vr) (by rw [g1]; exact or) hr ht
  have k1 := cutB_seg E.ok₀ le_rfl hs hsτ.le hτ (hk.trans (near_eq ⟨hs.trans hsτ.le, hτ⟩ hr ht)) vs os
  have k2 := cutB_seg E.ok₀ hs le_rfl hsτ.le hτ (hk'.trans e1) vs os
  refine ⟨k2.trans k1.symm, ?_⟩
  rw [k1]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (seg_mem (base_cont _ _) ⟨hs, hsτ.le.trans hτ⟩ ⟨hs.trans hsτ.le, hτ⟩ hsτ.le).1 hp
  rw [back_base]
  exact e2 u ⟨hu.1, hu.2.trans hτr⟩

/-- **L2.** -/
theorem arcStep : ArcStep .redraw := by
  intro J₀ J₁ E a₀ _
  refine ⟨trimKey_meas J₀, slim_meas E.ok₀ a₀, arcA_meas J₀ _, arcB_meas E.ok₀ a₀, fun r₀ r₁ ρ N₀ B₀ x ok hx => ?_⟩
  have key := fun t => flank_same E ok hx t (own_key J₀ J₁ x t) (trim_key J₀ J₁ x t)
  refine ⟨slim_ext (same_cross J₀ J₁ x) fun t => (key t).1, fun t => ?_⟩
  rw [trim_flank]
  exact (image_mono (arcB_sub _ _ _ _)).trans (key t).2

end IGBlueprint.Lib.N11_4Tgf
