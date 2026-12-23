import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N79_2EdgeArg

/-!
# Step 1a of 79.1: the edge angle for every modulus, and `BandsStep`

`edge_zero`, `edge_turn`: `edgeAngle` is 0 at 0 and one turn up adds one turn. With `edgeAngle_mono` and `edgeAngle_continuous` (`N78_EdgeAngle`)
this is all `BandsStep` needs. No lower bound on the modulus.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N79_2 (cis_eq_cis const_of_two_pi)

variable {I : AnnularCut}

theorem turn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem edge_near (hm : 0 < I.modulus) (y : ℝ) : (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
  simpa using hm.le

theorem edge_zero (hI : I.marked) : I.edgeAngle 0 = 0 := by
  have := edge_near hI.2.2.2.1 0
  have h4 : Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + (0 : ℝ) * Complex.I)) (𝓝 0) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]; exact (N78_Member.diskLift_spec I hI).2.2
  show (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + (0 : ℝ) * Complex.I)) I.diskLift).im = 0
  rw [h4.limUnder_eq, Complex.zero_im]

/-- The disk coordinate goes to the exponential of a number whose imaginary part is the edge angle. -/
theorem edge_log (hI : I.marked) (y : ℝ) : ∃ L : ℂ, L.im = I.edgeAngle y ∧
    Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (Complex.exp L)) := by
  have := edge_near hI.2.2.2.1 y
  obtain ⟨L, hL⟩ := AnnularCut.exists_edge_limit I hI y
  refine ⟨L, ?_, ?_⟩
  · show _ = (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift).im
    rw [hL.limUnder_eq]
  · refine ((Complex.continuous_exp.tendsto L).comp hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (N78_Member.diskLift_spec I hI).2.1 w hw

theorem exp_im_turn {L L' : ℂ} (h : Complex.exp L = Complex.exp L') : ∃ k : ℤ, L.im = L'.im + k * (2 * π) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simpa using this

theorem diskLog_turn (w : ℂ) : I.diskLog (w + fullTurn * Complex.I) = I.diskLog w := by
  unfold AnnularCut.diskLog AnnularCut.logPoint fullTurn
  rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I - (I.modulus : ℂ) = w - I.modulus + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem edge_turn_int (hI : I.marked) (y : ℝ) : ∃ k : ℤ, I.edgeAngle (y + fullTurn) - I.edgeAngle y = k * (2 * π) := by
  obtain ⟨L, hL, h1⟩ := edge_log hI y
  obtain ⟨L', hL', h2⟩ := edge_log hI (y + fullTurn)
  have := edge_near hI.2.2.2.1 y
  have h3 : Tendsto (fun w : ℂ => w + fullTurn * Complex.I) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + (y + fullTurn : ℝ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have e : (I.modulus : ℂ) + (y + fullTurn : ℝ) * Complex.I = I.modulus + y * Complex.I + fullTurn * Complex.I := by push_cast; ring
      rw [e]
      exact ((by fun_prop : Continuous fun w : ℂ => w + fullTurn * Complex.I).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show (w + fullTurn * Complex.I).re ∈ Ioo 0 I.modulus
      have h5 : w.re ∈ Ioo 0 I.modulus := hw
      simpa using h5
  have h4 := (h2.comp h3).congr fun w => diskLog_turn w
  obtain ⟨k, hk⟩ := exp_im_turn (tendsto_nhds_unique h4 h1)
  exact ⟨k, by rw [← hL, ← hL', hk]; ring⟩

theorem edge_ne_turn (hI : I.marked) {y : ℝ} (hy : y ∈ Ioo 0 fullTurn) : I.edgeAngle y ≠ fullTurn := by
  intro he
  obtain ⟨L, hL, h1⟩ := edge_log hI y
  have := edge_near hI.2.2.2.1 y
  obtain ⟨a, ha, h2⟩ := hI.2.2.2.2.2.2.2.2.2.2 y hy
  obtain ⟨k, hk⟩ := exp_im_turn (L := L) (L' := a * Complex.I) (tendsto_nhds_unique h1 h2)
  have h3 : ((a : ℂ) * Complex.I).im = a := by simp
  rw [hL, he, h3] at hk
  unfold fullTurn at *
  have hp := Real.pi_pos
  have h4 : ((0 : ℤ) : ℝ) < ((1 - k : ℤ) : ℝ) := by push_cast; nlinarith [ha.1, ha.2]
  have h5 : ((1 - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [ha.1, ha.2]
  have h6 := Int.cast_lt.1 h4
  have h7 := Int.cast_lt.1 h5
  omega

/-- One turn up adds one turn. -/
theorem edge_turn (hI : I.marked) (y : ℝ) : I.edgeAngle (y + fullTurn) = I.edgeAngle y + fullTurn := by
  have hc := AnnularCut.edgeAngle_continuous I hI
  have hmo := AnnularCut.edgeAngle_mono I hI
  have hT := turn_pos
  have hcon := const_of_two_pi (S := univ) isPreconnected_univ (h := fun w : ℂ => I.edgeAngle (w.re + fullTurn) - I.edgeAngle w.re)
    (by fun_prop) (fun w _ => edge_turn_int hI w.re) (y : ℂ) trivial (0 : ℂ) trivial
  simp only [Complex.ofReal_re, Complex.zero_re, zero_add, edge_zero hI, sub_zero] at hcon
  have hle : I.edgeAngle fullTurn ≤ fullTurn := by
    by_contra hlt
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo hT.le hc.continuousOn (show fullTurn ∈ Ioo (I.edgeAngle 0) (I.edgeAngle fullTurn) from
      ⟨by rw [edge_zero hI]; exact hT, not_le.1 hlt⟩)
    exact edge_ne_turn hI hz he
  have hpos : 0 < I.edgeAngle fullTurn := by have := hmo hT; rwa [edge_zero hI] at this
  obtain ⟨k, hk⟩ := edge_turn_int hI 0
  rw [zero_add, edge_zero hI, sub_zero] at hk
  have hp := Real.pi_pos
  have h1 : ((0 : ℤ) : ℝ) < (k : ℝ) := by rw [hk] at hpos; push_cast; nlinarith
  have h2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by rw [hk] at hle; unfold fullTurn at hle; push_cast; nlinarith
  have h3 : k = 1 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
  rw [h3] at hk
  have h4 : I.edgeAngle fullTurn = fullTurn := by rw [hk]; unfold fullTurn; push_cast; ring
  linarith

theorem edge_turns (hI : I.marked) (y : ℝ) (n : ℤ) : I.edgeAngle (y - fullTurn * n) = I.edgeAngle y - fullTurn * n := by
  have h : ∀ (n : ℕ) (y : ℝ), I.edgeAngle (y + fullTurn * n) = I.edgeAngle y + fullTurn * n := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [show y + fullTurn * ((n + 1 : ℕ) : ℝ) = y + fullTurn * n + fullTurn by push_cast; ring, edge_turn hI, ih]
      push_cast; ring
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · have := h k (y - fullTurn * k)
    rw [sub_add_cancel] at this
    push_cast; linarith
  · have := h k y
    push_cast
    rw [mul_neg, sub_neg_eq_add, this]; ring

/-- Every angle is read somewhere. -/
theorem edge_surj (hI : I.marked) (a : ℝ) : ∃ y, I.edgeAngle y = a := by
  have hT := turn_pos
  have hc := AnnularCut.edgeAngle_continuous I hI
  have e : ∀ n : ℤ, I.edgeAngle (-(fullTurn * n)) = -(fullTurn * n) := fun n => by
    have := edge_turns hI 0 n
    rwa [edge_zero hI, zero_sub] at this
  set n : ℤ := ⌊a / fullTurn⌋
  have h1 : (n : ℝ) * fullTurn ≤ a := (le_div_iff₀ hT).1 (Int.floor_le _)
  have h2 : a < (n + 1 : ℝ) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
  have e1 := e (-n)
  have e2 := e (-(n + 1))
  push_cast at e1 e2
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (a := -(fullTurn * -(n : ℝ))) (b := -(fullTurn * -((n : ℝ) + 1)))
    (by nlinarith) hc.continuousOn (show a ∈ Icc _ _ by
      constructor
      · rw [e1]; linarith
      · rw [e2]; linarith)
  exact ⟨y, hy⟩

theorem bandsStep : BandsStep := by
  intro p I hI hs hM
  have hT := turn_pos
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hc := AnnularCut.edgeAngle_continuous I hI
  have hmo := AnnularCut.edgeAngle_mono I hI
  have hr : ∀ j, (I.outer.receiverEnds j).1 < (I.outer.receiverEnds j).2 := hI.1.2.2.2.2.2.2.2.1
  choose z hz using fun j : Bool =>
    edge_surj hI (((I.outer.receiverEnds j).1 + (I.outer.receiverEnds j).2) / 2 + fullTurn * I.outer.offsets j)
  have hin : ∀ j, I.edgeAngle (z j) - fullTurn * I.outer.offsets j ∈ I.outer.receivers j := fun j => by
    rw [hz j]; constructor <;> linarith [hr j]
  have h1 := hM.1 _ (hin false) _ (hin true)
  rw [sub_add_cancel, sub_add_cancel] at h1
  have h2 : z false < z true := hmo.lt_iff_lt.1 (by linarith [h1.1])
  have h3 : z true < z false + fullTurn := hmo.lt_iff_lt.1 (by rw [edge_turn hI]; linarith [h1.2])
  -- room around the ends
  have hroom : ∀ j, ∃ δ > 0, ∀ w, |w - z j| < δ → I.edgeAngle w - fullTurn * I.outer.offsets j ∈ I.outer.receivers j := fun j => by
    have ho : IsOpen {w | I.edgeAngle w - fullTurn * I.outer.offsets j ∈ I.outer.receivers j} :=
      (isOpen_Ioo : IsOpen (I.outer.receivers j)).preimage (hc.sub continuous_const)
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 ho (z j) (hin j)
    exact ⟨δ, hδ, fun w hw => h (by rw [Metric.mem_ball, Real.dist_eq]; exact hw)⟩
  choose δ hδ hδr using hroom
  obtain ⟨c, hc0, hcl⟩ : ∃ c > 0, c ≤ δ false ∧ c ≤ δ true ∧ c ≤ I.force - I.driver ∧ c ≤ fullTurn - (I.force - I.driver) ∧
      c ≤ z true - z false ∧ c ≤ fullTurn - (z true - z false) := by
    refine ⟨min (δ false) (min (δ true) (min (I.force - I.driver) (min (fullTurn - (I.force - I.driver))
      (min (z true - z false) (fullTurn - (z true - z false)))))), ?_, ?_⟩
    · exact lt_min (hδ _) (lt_min (hδ _) (lt_min hs.1 (lt_min (by linarith [hs.2]) (lt_min (by linarith) (by linarith)))))
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have hl : ∀ j, N80_3Fin.landing I (fun j => (z j - mark I j) / I.modulus) j = z j := fun j => by
    unfold N80_3Fin.landing mark
    rw [div_mul_cancel₀ _ hm.ne']; ring
  have h5 : 5 * (c / (5 * I.modulus)) * I.modulus = c := by field_simp
  have h6 : 2 * (c / (5 * I.modulus)) * I.modulus = 2 / 5 * c := by field_simp
  refine ⟨fun j => (z j - mark I j) / I.modulus, c / (5 * I.modulus), by positivity, fun j w hw => ?_, ?_, ?_⟩
  · rw [hl, h6] at hw
    exact hδr j w (hw.trans_lt (by cases j <;> linarith [hcl.1, hcl.2.1]))
  · rw [h5]; exact ⟨hcl.2.2.1, by linarith [hcl.2.2.2.1]⟩
  · rw [hl, hl, h5]; exact ⟨hcl.2.2.2.2.1, by linarith [hcl.2.2.2.2.2]⟩

end IGBlueprint.Lib.N79_1Pos
