import IGBlueprint.Lib.N11_4SchLeg
import IGBlueprint.Lib.N11_4ScaLan
import IGBlueprint.Lib.N11_4ScaVal
import IGBlueprint.Lib.N11_4SgsOff
import IGBlueprint.Lib.N11_4SdjRoot
import IGBlueprint.Lib.N12_2FinArc

/-! # Node 11.4, the middle of a walk, `IdleStep`: the windows of the ends

`gates_low`: the gates of an end which is not boxed lie on its side of the level `0`. `exists_mid`: a path from the one end to the other has a point between, with a
neighbourhood outside of all windows. `marks_far`: the marks of the wall are outside of the windows. `not_boxed`: a walk along the flank does not come to a gate of a box.
`lane_i`: the lane of either walk. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4She
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before oth lbl)
open IGBlueprint.Lib.N11_4Sdo (LaneV)
open IGBlueprint.Lib.N12_2Fin (tip near_iff tip_near near_anti near_disj level_near bp)
open IGBlueprint.Lib.N9_3Fin (Rim)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B Dm : ℝ}

/-! ### Levels -/

theorem near_oth {e : End} {q : Sph} {c : ℝ} (hc : 0 < c) (h : q ∉ (oth e).near 0) (h' : q ≠ tip e) : q ∈ e.near (-c) := by
  rw [near_iff] at h ⊢
  have h2 : (oth e).sign = -e.sign := by cases e <;> simp [oth, End.sign]
  push Not at h
  refine Or.inr ?_
  have h0 : q ≠ pt 0 ∧ q ≠ pole := by
    cases e
    · exact ⟨h', h.1⟩
    · exact ⟨h.1, h'⟩
  have h3 := h.2 h0.1 h0.2
  rw [h2] at h3
  exact ⟨h0.1, h0.2, by linarith⟩

theorem disj_oth (e : End) (c : ℝ) : Disjoint (e.near (-c)) ((oth e).near c) := by
  cases e
  · exact near_disj (by simp)
  · exact (near_disj (d := c) (d' := -c) (by simp)).symm

/-- A path from the one end to the other has a point between. -/
theorem exists_mid {g : ℝ → Sph} (hg : Continuous g) {r₀ r₁ : ℝ} (hr : r₀ ≤ r₁) {e : End} (h0 : g r₀ ∈ e.near 0) (h1 : g r₁ ∈ (oth e).near 0) :
    ∃ ρ, r₀ < ρ ∧ ρ < r₁ ∧ ∀ e : End, g ρ ∉ e.near 0 := by
  have dj : Disjoint (e.near 0) ((oth e).near 0) := by have := disj_oth e 0; rwa [neg_zero] at this
  by_contra hn
  push Not at hn
  have two : ∀ e' : End, e' = e ∨ e' = oth e := fun e' => by cases e <;> cases e' <;> simp [oth]
  have cov : Icc r₀ r₁ ⊆ g ⁻¹' e.near 0 ∪ g ⁻¹' (oth e).near 0 := fun r hr' => by
    rcases hr'.1.eq_or_lt with rfl | h2
    · exact Or.inl h0
    rcases hr'.2.eq_or_lt with rfl | h3
    · exact Or.inr h1
    obtain ⟨e', h4⟩ := hn r h2 h3
    rcases two e' with rfl | rfl
    exacts [Or.inl h4, Or.inr h4]
  obtain ⟨r, -, h2, h3⟩ := isPreconnected_Icc _ _ ((N12_2Fin.near_open e 0).preimage hg) ((N12_2Fin.near_open (oth e) 0).preimage hg) cov
    ⟨r₀, ⟨le_rfl, hr⟩, h0⟩ ⟨r₁, ⟨hr, le_rfl⟩, h1⟩
  exact disjoint_left.1 dj h2 h3

/-- Around it the path is outside of the windows. -/
theorem around_mid {g : ℝ → Sph} (hg : Continuous g) {ρ c : ℝ} (hc : 0 < c) (h : ∀ e : End, g ρ ∉ e.near 0) :
    ∀ᶠ r in 𝓝 ρ, ∀ e : End, g r ∉ e.near c := by
  have key : ∀ e : End, ∀ᶠ r in 𝓝 ρ, g r ∉ (oth e).near c := fun e => by
    have h1 : g ρ ∈ e.near (-c) := near_oth hc (h _) fun h2 => h e (h2 ▸ tip_near e 0)
    filter_upwards [((N12_2Fin.near_open e (-c)).preimage hg).mem_nhds h1] with r hr
    exact disjoint_left.1 (disj_oth e c) hr
  filter_upwards [key .bottom, key .top] with r h1 h2 e
  cases e
  exacts [h2, h1]

/-- All windows are in the parts beyond one level. -/
theorem windows (G : Geo Φ) (hD : 0 < Φ.D) : ∃ c : ℝ, 0 < c ∧ ∀ e : End, wnd Φ e ⊆ e.near c ∧ e.near (Φ.D / 2) ⊆ e.near c := by
  have L0 := G.pos
  refine ⟨min (Φ.D / 2) (40 * Φ.L), lt_min (by linarith) (by linarith), fun e => ⟨near_anti ?_, near_anti (min_le_left _ _)⟩⟩
  have := G.deep e
  exact (min_le_right _ _).trans (by linarith)

/-! ### The gates -/

theorem gateW_near {B : ArcLabel} {L d : ℝ} {e : End} (O : N11_4Rdn.TubeOK B e L) : N11_4Sdj.gateW B e d ⊆ e.near (d - 40 * L) := by
  intro q hq
  have hq' := N11_4Sdj.mem_gateW.1 hq
  have ha : N11_4Rdn.zm e d q ∈ B.B.area := image_mono (fun _ h => h.1) hq'
  have h1 := O.area ha
  have L0 := O.pos
  have h2 : N11_4Rdn.zm e d q ∈ half := O.box.2.2 ha
  have h3 : N11_4Rdn.zm e d q ∈ e.near (-(40 * L)) := by
    obtain ⟨z, -, hz⟩ := h2
    have hz0 : N11_4Rdn.zm e d q ≠ pt 0 := fun h => half_not_zero (h ▸ O.box.2.2 ha)
    have hzp : N11_4Rdn.zm e d q ≠ pole := by rw [← hz]; exact OnePoint.coe_ne_infty z
    refine near_iff.2 (Or.inr ⟨hz0, hzp, ?_⟩)
    have h4 : ¬(0 + L / 2 < level (N11_4Rdn.zm e d q)) := fun h => h1.1 (Or.inr ⟨hz0, h⟩)
    have h5 : ¬(level (N11_4Rdn.zm e d q) < 0 - L / 2) := fun h => h1.2 (Or.inr ⟨hzp, h⟩)
    cases e <;> simp only [End.sign] <;> linarith
  have h4 := (N11_4.zoom_mem_near _ _ _ _).1 h3
  exact near_anti (by linarith) h4

/-- The gates of an end. -/
theorem gates_low (G : Geo Φ) (e : End) : Φ.V e ⊆ e.near 0 ∧ Φ.W e ⊆ e.near 0 := by
  have L0 := G.pos
  have hd := G.deep e
  by_cases h : e.activePart Φ.u Φ.i
  · obtain ⟨h1, h2⟩ := N11_4Sdj.V_act h
    have O := G.tube e (N11_4Sdj.act_ne h)
    rw [h1, h2]
    exact ⟨(N11_4.gate_sub O.box O.area L0 e).trans (near_anti (by linarith)), (gateW_near O).trans (near_anti (by linarith))⟩
  · obtain ⟨h1, h2⟩ := N11_4Sdj.V_flat h
    rw [h1, h2]
    exact ⟨level_near (by linarith), level_near (by linarith)⟩

/-! ### The lane and the wall -/

theorem fp_cont (hφ : ContinuousOn φ (closure half)) (t : Side) : Continuous (fp t φ) :=
  hφ.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun _ => N7_3Fin.realPt_mem _

theorem eta_flk (Φ : Strand A) (x y : Curve) : N11_4Sdp.eta Φ.i Φ.s y = flk Φ x y Φ.s := by
  unfold N11_4Sdp.eta flk; rw [ite_eq_left rfl]

/-- The lane of either walk. -/
theorem lane_i (hx : Middle x) (hy : Before Φ y) (D : BedOf Φ x y w φ) :
    N11_4Sdp.Lane Φ.a Φ.s (flk Φ x y Φ.s) x (N11_4Sdp.chartSide Φ.i Φ.s) φ (φ '' half) := by
  rw [← eta_flk]
  cases hi : Φ.i
  · obtain ⟨a, v, hB, -, rfl⟩ := D.down hi
    have := N11_4Sca.lane₂ hi hx hB (hy hi).1 (hy hi).2.1
    rw [hi] at this; exact this
  · obtain ⟨-, rfl⟩ := D.up hi
    have := N11_4Sca.lane₁ (y := y) hi hx
    rw [hi] at this; exact this

theorem side_eq (Φ : Strand A) : N11_4Sdp.chartSide Φ.i Φ.s = sd Φ := rfl

/-- The marks of the wall are outside of the windows. -/
theorem marks_far (hp : Φ.p.valid) (L0 : 0 < Φ.L) (ok : Φ.OK Dm) (hx : Middle x) (hy : Before Φ y) (D : Bd Φ w φ n B x y)
    {e : End} (hb : ¬Boxed Φ.i e Φ.u) (j : w.Idx) : fp (sd Φ) φ (w.pos j) ∉ wnd Φ e := by
  have hd : Φ.p.clearEnds (Φ.h e - 40 * Φ.L) := N11_4Sdj.clear_mono ok.clear (sub_le_sub_right
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)) _)
  have La := lane_i hx hy D.bed
  cases hi : Φ.i
  · have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
    have hb' : ¬ e.wallValue Φ.u < 0 := by unfold N11_4Sde.Boxed at hb; rwa [ite_eq_right hn] at hb
    obtain ⟨a, v, Be, rfl, rfl⟩ := D.bed.down hi
    have es : sd Φ = Φ.s.opp := by unfold sd; rw [ite_eq_right hn]
    -- the wall is nonnegative
    have pos : ∀ r : ℝ, 0 < r → (∀ i, r ≠ v.flip.pos i) → 0 ≤ v.flip.val r := fun r hr h => by
      rw [D.read r hr h]
      unfold rdg
      rw [ite_eq_right hn]
      split_ifs
      · have h0 : ∀ q : ℝ, 0 ≤ -2 + max 0 q + 2 := fun q => by linarith [le_max_left (0 : ℝ) q]
        exact h0 _
      · linarith
    have hle : ∀ r, 0 ≤ r → v.val r ≤ 0 := fun r hr => by
      have f1 : (range v.flip.pos).Finite := finite_range _
      have f2 : (range v.pos).Finite := finite_range _
      obtain ⟨z, hz, h1, h2⟩ := N11_4Sca.val_again v r ((f1.image fun q => q⁻¹).union f2) (lt_add_one r)
      have z0 : 0 < z := hr.trans_lt hz.1
      rw [← h2]
      have h3 := pos z⁻¹ (inv_pos.2 z0) fun i e1 => h1 (Or.inl ⟨_, ⟨i, rfl⟩, by show (v.flip.pos i)⁻¹ = z; rw [← e1, inv_inv]⟩)
      rw [N7_3Fin.flip_val' Be.valid (inv_pos.2 z0) fun m hm e1 => h1 (Or.inr ?_), inv_inv] at h3
      · linarith
      · obtain ⟨i, hi'⟩ := List.get_of_mem hm
        exact ⟨i, by show (v.steps.get i).1 = z; rw [hi', e1, inv_inv]⟩
    have hT : N11_4Sge.thr Φ.s x a '' Rim Φ.s.opp = y.trace := by
      have h1 := La.wall
      rw [side_eq, es, N11_4Sdo.flk_down hi] at h1
      have h2 := congrArg Curve.trace h1
      rwa [N19_2.trace_map_eq (by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _) La.chart.2, N10_7Fin.rim_trace, N12_2Fin.out_trace] at h2
    have h := (N11_4Sca.val₂ hp hx Be hle hd e (fun h => absurd h hb') hT).2 j
    rw [es]; exact h
  · obtain ⟨rfl, rfl⟩ := D.bed.up hi
    have es : sd Φ = Φ.s := by unfold sd; rw [ite_eq_left hi]
    have h := (N11_4Sca.val₁ hp hx hd e).2 j
    rw [es]; exact h

/-- A walk along the flank does not come to a gate of a box. -/
theorem not_boxed (hp : Φ.p.valid) (G : Geo Φ) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hx : x ∈ Φ.mids false) (hy : Before Φ y)
    (D : BedOf Φ x y w φ) {r : ℝ} (hr : 0 < r) (h : fp (sd Φ) φ r ∈ Φ.V Φ.b) : ¬Boxed Φ.i Φ.b Φ.u := fun hb => by
  have h1 := (N11_4Sgs.offStep Φ Dm hp G B₁ ok hb x y w φ hx hy D).gate r hr
  rw [← (N11_4Sdg.gt_eq B₁ ok hb).2] at h1
  exact h1 h

end IGBlueprint.Lib.N11_4She
