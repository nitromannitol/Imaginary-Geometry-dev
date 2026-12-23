import IGBlueprint.Lib.N79_1FedSnfFib
import IGBlueprint.Lib.N79_1FedTop

/-!
# Second line of node 79.1: fresh contacts

`near_at`, `fresh_off`: as in `N79_1FedTop`, `N79_1FedFre`. `edge_at`, `edge_zero`: from the disk field, shifted back by `p.d`, to the clause of the edge line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N79_1FedSnd (EdgeAtS)

variable {p : PairParameters} {I : AnnularCut} {x r₁ κ₀ : ℝ} {r : Radial} {A : Curve} {τ u₀ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {α : ℝ → ℝ} {G : Radial → Curve} {y : DiskPair}

/-- **A rational window** about a positive time. -/
theorem near_at (hr : Rs p I y.1) (hκ : 0 < κ₀) (h0 : 0 < u₀) {t : ℝ} (htt : t ∈ Ioo (0:ℝ) 1) (hb : (G y.1).run t ∈ I.base)
    (hT : radialCoverTip y.1.W u₀ = α (hgt G y t))
    (hoff : ∀ u < u₀, Complex.exp (Complex.I * radialCoverTip y.1.W u) ≠ Complex.exp (Complex.I * radialCoverTip y.1.W u₀)) :
    ∃ s d : ℚ≥0, 0 < d ∧ (2 * d : ℝ) ≤ κ₀^2 ∧ Short κ₀ s d y.1 ∧ Near (I := I) α G s d y t := by
  have hA := hr.gen
  obtain ⟨ρ, hρ, hW⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := u₀)) (κ₀ / 2) (by linarith)
  -- the length
  obtain ⟨d, d1, d2⟩ := N24_1Fin.exists_nnrat_btwn' (show (0 : ℝ≥0) < min ⟨κ₀^2 / 2, by positivity⟩ ⟨ρ / 4, by linarith⟩ from
    lt_min (show (0:ℝ) < κ₀^2/2 by positivity) (show (0:ℝ) < ρ/4 by linarith))
  have e1 : ((d : ℝ≥0) : ℝ) < κ₀^2 / 2 := NNReal.coe_lt_coe.2 (d2.trans_le (min_le_left _ _))
  have e2 : ((d : ℝ≥0) : ℝ) < ρ / 4 := NNReal.coe_lt_coe.2 (d2.trans_le (min_le_right _ _))
  have e3 : (0:ℝ) < ((d : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 d1
  -- the time
  obtain ⟨s, s1, s2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ - d < u₀ from tsub_lt_self h0 d1)
  have e4 : ((s : ℝ≥0) : ℝ) < u₀ := NNReal.coe_lt_coe.2 s2
  have e5 : (u₀ : ℝ) < ((s : ℝ≥0) : ℝ) + ((d : ℝ≥0) : ℝ) := by
    have h1 : u₀ < s + d := by
      by_contra h
      exact absurd (le_tsub_of_add_le_right (not_lt.1 h)) (not_le.2 s1)
    exact_mod_cast h1
  refine ⟨s, d, by exact_mod_cast d1, ?_, fun u hu => ?_, htt, hb, fun n => ?_, ?_⟩
  · have : ((d : ℝ≥0) : ℝ) = (d : ℝ) := rfl
    rw [← this]; linarith
  · have f1 : ((u : ℝ≥0) : ℝ) ≤ 2 * ((d : ℝ≥0) : ℝ) := by exact_mod_cast hu
    have f0 : (0:ℝ) ≤ ((u : ℝ≥0) : ℝ) := (u : ℝ≥0).2
    have g1 := hW (x := (s : ℝ≥0) + u) (by rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith)
    have g2 := hW (x := (s : ℝ≥0)) (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at g1 g2
    have := abs_sub_le (y.1.W ((s : ℝ≥0) + u)) (y.1.W u₀) (y.1.W s)
    rw [abs_sub_comm (y.1.W u₀)] at this
    linarith
  · obtain ⟨ρ', hρ', hW'⟩ := Metric.continuousAt_iff.1 (hr.cont.continuousAt (x := u₀)) (1 / ((n:ℝ) + 1)) (by positivity)
    obtain ⟨u, u1, u2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ - s < min (d : ℝ≥0) (u₀ - s + ⟨ρ', hρ'.le⟩) from
      lt_min (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub s2.le]; linarith) (lt_add_of_pos_right _ (show (0:ℝ) < ρ' from hρ')))
    refine ⟨u, by exact_mod_cast (u2.trans_le (min_le_left _ _)).le, ?_⟩
    have u3 : ((u : ℝ≥0) : ℝ) < ((u₀ - s : ℝ≥0) : ℝ) + ρ' := NNReal.coe_lt_coe.2 (u2.trans_le (min_le_right _ _))
    have u4 : ((u₀ - s : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 u1
    rw [NNReal.coe_sub s2.le] at u3 u4
    have := hW' (x := (s : ℝ≥0) + u) (by rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith)
    rw [tipZ_eq hA, ← hT, ← dist_eq_norm]; exact this.le
  · have hexp : Continuous fun u : ℝ≥0 => ‖Complex.exp (Complex.I * radialCoverTip y.1.W u) - Complex.exp (Complex.I * radialCoverTip y.1.W u₀)‖ :=
      ((Complex.continuous_exp.comp (continuous_const.mul hr.cont)).sub continuous_const).norm
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn ⟨0, ⟨le_rfl, zero_le⟩⟩ hexp.continuousOn
    have hpos := norm_pos_iff.2 (sub_ne_zero.2 (hoff m (hm.2.trans_lt s2)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun u hu => ?_⟩
    rw [tipZ_eq hA, ← hT]
    exact hn.le.trans (hmin ⟨zero_le, by exact_mod_cast hu⟩)

/-- **At a fresh contact** the tip is no earlier tip. -/
theorem fresh_off (hI : I.marked) (ht : TipRead I) (hr : Rs p I r) (hAs : A.Simple) (hP : Rp I x r A τ Pt) (hanti : StrictAnti α)
    (hper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) {t : ℝ} (htt : t ∈ Icc (0:ℝ) 1)
    (hf : Fresh A t) (h3 : u₀ ≤ τ) (hrun : A.run t = pt (Pt u₀)) (hre : (Pt u₀).re = 0) {u : ℝ≥0} (hu : u < u₀) :
    Complex.exp (Complex.I * radialCoverTip r.W u) ≠ Complex.exp (Complex.I * radialCoverTip r.W u₀) := by
  intro e
  have hA := hr.gen
  have huτ := hu.le.trans h3
  have hT0 := edge_val hA hr.cont hr.exp hα hP h3 hre
  have hn : ‖radialTip r.W u‖ = 1 := by
    rw [← hr.exp, e, hr.exp, tip_norm hr.exp, hT0, Complex.ofReal_im, neg_zero, Real.exp_zero]
  have hre' : (Pt u).re = 0 := by
    by_contra h
    have h1 := hP.ins u huτ (lt_of_le_of_ne (hP.re u huτ).1 (Ne.symm h))
    have h2 := (ref_read I hI ht).2.1 _ h1.1
    rw [h1.2.1, hn] at h2
    exact lt_irrefl _ h2
  have hT := edge_val hA hr.cont hr.exp hα hP huτ hre'
  rw [hT, hT0, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨k, hk⟩ := e
  have h4 : α (Pt u).im = α (Pt u₀).im + k * (2 * π) := by
    have h5 : ((α (Pt u).im : ℝ) : ℂ) = ((α (Pt u₀).im + k * (2 * π) : ℝ) : ℂ) := by
      refine mul_left_cancel₀ Complex.I_ne_zero (hk.trans ?_)
      push_cast; ring
    exact_mod_cast h5
  have h6 : (Pt u).im = (Pt u₀).im + (-k : ℤ) * (2 * π) := hanti.injective (by
    rw [alpha_turn hper, h4]; push_cast; ring)
  -- the time of `u` on the line
  obtain ⟨φ, hφ⟩ := hP.clock
  have hτ : (0:ℝ) < τ := by exact_mod_cast hP.pos
  have hm : ∀ w : ℝ≥0, w ≤ τ → (w : ℝ) / τ ∈ unitInterval := fun w hw => ⟨by positivity, (div_le_one hτ).2 (by exact_mod_cast hw)⟩
  have hrunw : ∀ w : ℝ≥0, ∀ hw : w ≤ τ, A.run (φ.symm ⟨w / τ, hm w hw⟩) = pt (Pt w) := fun w hw => by
    rw [hφ, φ.apply_symm_apply]
    show pt (Pt (((w : ℝ) / τ).toNNReal * τ)) = _
    rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hP.pos.ne']
  have ht0 : ((φ.symm ⟨u₀ / τ, hm u₀ h3⟩ : unitInterval) : ℝ) = t := hAs (φ.symm _).2 htt ((hrunw u₀ h3).trans hrun.symm)
  have hlt : ((φ.symm ⟨u / τ, hm u huτ⟩ : unitInterval) : ℝ) < t := by
    rw [← ht0]
    exact φ.symm.strictMono (show (⟨u / τ, hm u huτ⟩ : unitInterval) < ⟨u₀ / τ, hm u₀ h3⟩ from by
      show (u : ℝ) / τ < u₀ / τ
      gcongr)
  refine hf _ ⟨(φ.symm _).2.1, hlt⟩ (-k) ?_
  rw [hrunw u huτ, hrun]
  refine congrArg pt (Complex.ext ?_ ?_)
  · show (Pt u).re = (value (pt (Pt u₀)) + _).re
    simp [hre', value, hre]
  · show (Pt u).im = (value (pt (Pt u₀)) + _).im
    rw [h6]; simp [value]

/-- **The reader of the disk field is the reader of the window.** -/
theorem rdS_window (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x' : ℝ} (hx' : x' ∈ Ioo 0 I.modulus) {c ε : ℚ} {z : ℝ}
    (hz : OkS p I r₁ c ε z) (hr1 : r₁ ≤ x') {h : Fld I.window} {φ : DiskField} (hh : restrictField (collar I x') h = toCollar p I x' (IGBlueprint.shift φ (-p.d))) :
    rdS p I c ε z (readHalf p I c ε φ) = rd0 p I c ε z (I.edgeField p h c ε) := by
  have he := edge_is_read hp hI hs ht hx' hz.small (hz.lt.trans_le hr1) (c := (c : ℝ)) hh
  rw [he, read_shift hI ht hz.small]; rfl

/-- A reader with a piece of a simple curve is not constant. -/
theorem trace_in (hAs : A.Simple) {h : Fld I.window} {c ε : ℚ} {z a b : ℝ} (h1 : 0 ≤ a) (h2 : a < b) (h4 : b ≤ 1)
    (hsub : (A.part a b).subarc ((rd0 p I c ε z (I.edgeField p h c ε)).map rot)) :
    (Classical.epsilon (I.EdgeVersion p true c ε z) (I.edgeField p h c ε)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
  by_contra hn
  have e1 : rd0 p I c ε z (I.edgeField p h c ε) = Curve.const (pt 0) := by unfold rd0; rw [ite_eq_right hn]
  rw [e1] at hsub
  have h5 := sub_trace hsub
  rw [N15_1.trace_part A h1 h2.le h4, N54_1Fin.trace_map_on N79_1Edge.continuous_rot.continuousOn] at h5
  have h6 : ∀ s ∈ Icc a b, A.run s = rot (pt 0) := fun s hs => by
    obtain ⟨q, hq, e⟩ := h5 ⟨s, hs, rfl⟩
    rw [N40_4Fin.const_trace] at hq
    rw [← e, mem_singleton_iff.1 hq]
  exact h2.ne (hAs ⟨h1, h2.le.trans h4⟩ ⟨h1.trans h2.le, h4⟩ ((h6 a ⟨le_rfl, h2.le⟩).trans (h6 b ⟨h2.le, le_rfl⟩).symm))

/-- **The clause at a positive time.** -/
theorem edge_at (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x' : ℝ} (hx' : x' ∈ Ioo 0 I.modulus) (hr1 : r₁ ≤ x') {ρ : ℝ} (hr2 : r₁ ≤ ρ)
    (hAs : A.Simple) {h : Fld I.window} {φ : DiskField} (hh : restrictField (collar I x') h = toCollar p I x' (IGBlueprint.shift φ (-p.d))) {t : ℝ} {c ε z a b : ℚ}
    (hz : OkS p I r₁ c ε z) (h1 : 0 < a) (h2 : (a : ℝ) < t) (h3 : t < b) (h4 : (b : ℝ) < 1)
    (hsub : (A.part a b).subarc ((rdS p I c ε z (readHalf p I c ε φ)).map rot)) : EdgeAtS true p I h A t ρ := by
  rw [rdS_window hp hI hs ht hx' hz hr1 hh] at hsub
  have hin := trace_in hAs (by exact_mod_cast h1.le) (h2.trans h3) h4.le hsub
  refine ⟨c, ε, z, a, b, hz.pos, hz.small, hz.lt.trans_le hr2, hz.near, Or.inr ⟨by exact_mod_cast h1, h2, z, rfl⟩, stp_word hp c ε _ ▸ hz.ready, h3, h4, ?_⟩
  rw [edgeLine_rd0 hin]; exact hsub

/-- **The clause at the start.** -/
theorem edge_zero (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x' : ℝ} (hx' : x' ∈ Ioo 0 I.modulus) (hr1 : r₁ ≤ x') {ρ : ℝ} (hr2 : r₁ ≤ ρ)
    (hAs : (G y.1).Simple) {h : Fld I.window} (hh : restrictField (collar I x') h = toCollar p I x' (IGBlueprint.shift y.2 (-p.d)))
    (hy : y ∈ Zev p I r₁ G I.force) : EdgeAtS true p I h (G y.1) 0 ρ := by
  obtain ⟨c, ε, b, hz, h2, h3, hsub⟩ := hy
  have h2' : (0:ℝ) < b := by exact_mod_cast h2
  rw [rdS_window hp hI hs ht hx' hz hr1 hh] at hsub
  have hin := trace_in hAs le_rfl h2' h3.le hsub
  refine ⟨c, ε, I.force, 0, b, hz.pos, hz.small, hz.lt.trans_le hr2, hz.near, Or.inl ⟨rfl, rfl, rfl⟩, stp_word hp c ε _ ▸ hz.ready, h2', h3, ?_⟩
  rw [edgeLine_rd0 hin]; exact hsub


end IGBlueprint.Lib.N79_1FedSnf
