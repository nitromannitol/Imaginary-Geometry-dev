import IGBlueprint.Lib.N15_8FinMove
import IGBlueprint.Lib.N6_3FinReach
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N5_3LiftDivide

/-!
# Node 15.8: the path of the field after a change of the target

The word `w` has a mark at `1`, which becomes the target in the coordinate `mv 1 1 x = x/(1+x)`. The path
of `w` and the path of the field read in the new coordinate, whose word is `v`, follow each other as long
as they stay off the boundary beyond the mark (`target_steps`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

local notation "I" => unitInterval

variable {c d : ℝ}

theorem lift_tw : Lift QuantumZipper.H (mv c d) (tw d) := by
  refine ⟨continuousOn_tw, fun z hz => ?_⟩
  rw [(hasDerivAt_mv (add_ne hz)).deriv]
  have h := N4_2.argOf_arg (add_ne (d := d) hz)
  have h0 : ArgOf 0 1 := by simpa using N4_5X.argOf_pos one_pos
  have h1 := N5_3LiftDivide.argOf_quotient h0 (N4_5X.argOf_mul h h)
  have e1 : (1 : ℂ) / ((z + d) * (z + d)) = ((z + d) ^ 2)⁻¹ := by rw [sq, one_div]
  have e2 : 0 - ((z + (d : ℂ)).arg + (z + (d : ℂ)).arg) = tw d z := by unfold tw; ring
  rwa [e1, e2] at h1

/-- The two coordinates at the seed. -/
theorem koe_change {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    koe 1 1 z + 1 ≠ 0 ∧ mv 1 1 (koe 1 1 z) = koe (-1) 1 z := by
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 : 1 - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hn
    exact lt_irrefl _ hn
  have h2 : 1 + z ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hn
    exact lt_irrefl _ hn
  have e : koe 1 1 z + 1 = (1 + z) ^ 2 / (1 - z) ^ 2 := by
    unfold koe
    push_cast
    field_simp
    ring
  refine ⟨by rw [e]; positivity, ?_⟩
  unfold mv
  push_cast
  rw [e]
  unfold koe
  push_cast
  have h3 : 1 - -1 * z = 1 + z := by ring
  rw [h3]
  field_simp
  ring

/-- The two words correspond in the coordinates of the two targets. -/
structure Turned (k : ℝ) (w v : Word) : Prop where
  data : ∀ x : ℝ, x ∉ v.marks → x ≠ -1 ∧ 1 - (x + 1)⁻¹ ∉ w.marks ∧
    v.heights k x = w.heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0
  marks : ∀ x : ℝ, -1 < x → x ∈ v.marks → 1 - (x + 1)⁻¹ ∈ w.marks

variable {k : ℝ} {w v : Word}

theorem isProb_field (k : ℝ) (w : Word) : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w

/-- **The field in the new coordinate has the new word.** -/
theorem turned_law (h : Turned k w v) : (w.field k).map (through 1 1 (chi k)) = v.field k := by
  have := isProb_field k w
  have hG := gff_mv (chi k) (N7_1F.mean_spec k w) (N7_1H.finite_marks v) (N7_1F.gff_word k w) h.data
  exact N14_1.map_eq_word_field_of_boundary hG k v Subset.rfl fun _ _ => rfl

/-- The curves step along each other in the two coordinates. -/
def Along (E Q : ℂ → ℂ) (e d : Curve) (r : ℝ) : Prop :=
  ∀ T ∈ I, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) r, e.run t = pt (E z)) →
    ∃ s ∈ I, (∃ z ∈ cdisk r, d.run s = pt (Q z) ∧ e.run T = pt (E z)) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 T, ∃ z ∈ cdisk r, d.run u = pt (Q z) ∧ e.run u' = pt (E z)

/-- **The two paths follow each other.** -/
theorem target_steps (hk : 0 < k) (h41 : Local41 k) (hw : w.ready) (hv : v.ready)
    (h : Turned k w v) : ∀ᵐ g ∂w.field k,
      ((graphPath k w g).run 0 = pt 0 ∧ (graphPath k w g).trace ⊆ closure half) ∧
      ((graphPath k v (through 1 1 (chi k) g)).run 0 = pt 0 ∧
        (graphPath k v (through 1 1 (chi k) g)).trace ⊆ closure half) ∧
      ∀ m, Along (koe (-1) 1) (koe 1 1) (graphPath k w g) (graphPath k v (through 1 1 (chi k) g))
        (rad (3 / 4) m) := by
  have hE : Sym 1 (koe (-1) 1) := sym_koe (by norm_num) one_pos
  have hQ : Sym 1 (koe 1 1) := sym_koe (by norm_num) one_pos
  obtain ⟨a, ha, ha0⟩ := hE.exists_lift
  obtain ⟨b, hb, hb0⟩ := hQ.exists_lift
  have r0 := fun m => rad_pos (θ := 1 / 4) (by norm_num) m
  have r1 := fun m => rad_lt_one (θ := 1 / 4) (by norm_num) m
  have hA := fun m => lau_valid (r₁ := rad (3 / 4) m) (r₂ := rad (1 / 2) m) hE (r0 m) (r1 m) hw ha
  have hB := fun m => lau_valid (r₁ := rad (3 / 4) m) (r₂ := rad (1 / 2) m) hQ (r0 m) (r1 m) hv hb
  -- the launches match
  have hreal : ∀ x : ℝ, |x| < 1 → -1 < (koe 1 1 x).re ∧
      (koe (-1) 1 x).re = 1 - ((koe 1 1 x).re + 1)⁻¹ := by
    intro x hx
    have hxb : (x : ℂ) ∈ ball (0 : ℂ) 1 := Sym.mem_ball_real.2 hx
    obtain ⟨h1, h2⟩ := koe_change hxb
    have e1 := hQ.real_eq hx
    constructor
    · have h3 := koe_mem (s := .right) one_pos hxb (Complex.ofReal_im x).ge
      have h4 : koe 1 1 x + ((1 * 1 : ℝ) : ℂ) ∈ openSide .right := h3
      rcases h4 with h4 | ⟨-, h4⟩
      · rw [e1, ← Complex.ofReal_add, Complex.ofReal_im] at h4
        exact absurd h4 (lt_irrefl _)
      · have h5 : 0 < Side.right.sign * (koe 1 1 (x : ℂ) + ((1 * 1 : ℝ) : ℂ)).re := h4
        rw [Complex.add_re, Complex.ofReal_re, show Side.right.sign = 1 from rfl] at h5
        linarith
    · rw [← h2, mv, e1, ← Complex.ofReal_add, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
        Complex.ofReal_re, Complex.ofReal_re]
  have hm := fun m => lau_matches (r₁ := rad (3 / 4) m) (r₂ := rad (1 / 2) m) (r1 m) (w := w) (v := v)
    ha ha0 hb hb0 k fun x hx => by
      obtain ⟨h1, h2⟩ := hreal x (hx.trans (r1 m))
      have h3 : (koe (-1) 1 (x : ℂ)).re ∈ w.marks ↔ (koe 1 1 (x : ℂ)).re ∈ v.marks := by
        rw [h2]
        refine ⟨fun h4 => ?_, h.marks _ h1⟩
        by_contra h5
        exact (h.data _ h5).2.1 h4
      refine ⟨h3, fun h4 => ?_⟩
      have h5 := (h.data _ (fun h6 => h4 (h3.2 h6))).2.2
      rw [ite_eq_right (not_lt.2 h1.le), add_zero, ← h2] at h5
      exact h5.symm
  have hex := fun m => (h41 (nestOf m) _ _ (nestOf_valid m) (hA m) (hB m) (hm m)).2
  choose G hG hGA hGB using hex
  -- the fields read from the two launches agree
  have hread : ∀ m g, coordField (hCap (rad (1 / 2) m)) (koe 1 1) b (chi k) (through 1 1 (chi k) g) =
      coordField (hCap (rad (1 / 2) m)) (koe (-1) 1) a (chi k) g := by
    intro m g
    have hV : points (hCap (rad (1 / 2) m)) ⊆ IGBlueprint.H ∩ ball (0 : ℂ) 1 := by
      rw [points_hCap]
      exact halfDisk_sub _ (rad_lt_one (by norm_num) m).le
    have hVb := hV.trans inter_subset_right
    have hD := isOpen_hball 1
    have hQm : MapsTo (koe 1 1) (IGBlueprint.H ∩ ball (0 : ℂ) 1) QuantumZipper.H :=
      fun z hz => hQ.up z hz.2 hz.1
    refine N14_1.coordField_comp_on (V := hWin) (U := hWin) (chi k) differentiableOn_mv injOn_mv
      (fun _ => mv_mem) continuousOn_tw (hQ.diff.mono hVb) (hQ.inj.mono hVb)
      (fun z hz => hQm (hV hz)) (hb.1.mono hVb) (fun z hz => (koe_change (hVb hz)).2) ?_ g
    have l1 := N14_1.lift_comp_on hD QuantumZipper.isOpen_H (differentiableOn_mv (c := 1) (d := 1))
      (hQ.diff.mono inter_subset_right) hQm lift_tw (lift_mono hb inter_subset_right)
    have l2 := lift_congr hD l1 (g := koe (-1) 1) fun z hz => (koe_change hz.2).2
    have := neBot_hball (R := 1) one_pos
    have hc : ∀ {f : ℂ → ℝ}, ContinuousOn f (ball 0 1) → f 0 = 0 →
        Tendsto f (𝓝[IGBlueprint.H ∩ ball (0 : ℂ) 1] 0) (𝓝 0) := by
      intro f hf h0
      have := (hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t1 := hc ha.1 (by simpa using ha0 0 (by simp))
    have t2 := hc hb.1 (by simpa using hb0 0 (by simp))
    have t3 : Tendsto (fun z => tw 1 (koe 1 1 z)) (𝓝[IGBlueprint.H ∩ ball (0 : ℂ) 1] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun z : ℂ => tw 1 (koe 1 1 z)) 0 := by
        have e0 : koe 1 1 0 = 0 := hQ.zero
        have h2 : ContinuousAt (fun y : ℂ => (y + ((1 : ℝ) : ℂ)).arg) (koe 1 1 0) := by
          refine ContinuousAt.comp (f := fun y : ℂ => y + ((1 : ℝ) : ℂ)) (g := Complex.arg) ?_
            (by fun_prop)
          refine Complex.continuousAt_arg (Or.inl ?_)
          rw [e0]
          simp
        have h3 := h2.comp (f := koe 1 1)
          (hQ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
        exact continuousAt_const.mul h3
      have h2 := h1.tendsto
      rw [show tw 1 (koe 1 1 0) = 0 by rw [hQ.zero]; simp [tw]] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have t4 := t3.add t2
    rw [add_zero] at t4
    exact (N14_1.lift_eq_of_common_limit (preconnected_hball 1) l2
      (lift_mono ha inter_subset_right) t4 t1).mono hV
  -- the graph maps
  have g1 := ae_graph hk hw.1 (N4_1.ae_paired_geom hk hw.1)
  have g2 := ae_graph hk hv.1 (N4_1.ae_paired_geom hk hv.1)
  have g3 := ae_all_iff.2 fun m => ae_graph hk hw.1 (hGA m).1
  have g4 := ae_all_iff.2 fun m => ae_graph hk hv.1 (hGB m).1
  rw [← turned_law h] at g2 g4
  have hT := (measurable_through (c := 1) (d := 1) (chi k)).aemeasurable (μ := w.field k)
  filter_upwards [g1, ae_of_ae_map hT g2, g3, ae_of_ae_map hT g4] with g h1 h2 h3 h4
  refine ⟨h1, h2, fun m T hT hin => ?_⟩
  have hseg : (lau v (koe 1 1) b).segment (nestOf m) (graphPath k v (through 1 1 (chi k) g)) =
      (lau w (koe (-1) 1) a).segment (nestOf m) (graphPath k w g) := by
    rw [← h3 m, ← h4 m]
    exact congrArg (G m) (hread m g)
  exact segment_step hQ hE (rad_pos (by norm_num) m) (rad_lt (by norm_num) m)
    (rad_lt (by norm_num) m) (r1 m) hv hw hb ha h1.1 h1.2 h2.1 h2.2 hseg hT hin

end IGBlueprint.Lib.N15_8Fin
