import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N28_4Simple
import IGBlueprint.Lib.N22_1PlaneSplit
import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.ExtWangWuLevelTwo
import IGBlueprint.WallArrival
import IGBlueprint.RayFamilies
import IGBlueprint.Boundary
import IGBlueprint.Lib.N27_6FinJnt
import IGBlueprint.Lib.N27_3K6Low
import InteractingSLE.Spec.Supplement.GB7aCmp
import InteractingSLE.Spec.Supplement.ThresholdVisit
import InteractingSLE.Spec.Supplement.GW2aPieceChart
import InteractingSLE.Spec.Supplement.W5CommonSeedShift
import InteractingSLE.Spec.Restart.FCK2TermSource
import InteractingSLE.Spec.Restart.FCK2BdryVisit
import InteractingSLE.Spec.Exist.StagedLawData
import InteractingSLE.Spec.Sec7.FlowReflectFlow

/-!
# IG IV, Theorem 1.7, last sentence: a segment of the boundary in place of the second line

The domain is the upper half-plane and the boundary data are piecewise constant. The line which
stops is the *arriving* line `η₁`; the boundary has taken the place of `η₂`, so there is nothing
else which could stop. (The print says `η₂`.)

`Δ` is the signed height difference: positive for a bounce, zero for a merge, negative for a
crossing. A landing has two sides. For a side `e` the wall used is the part of the real line at
the inputs `e.opp`, as in node 27.6: `e = right` is the wall to the left of the landing point,
`e = left` the wall to its right. A line from an interior point has both sides; a line from the
real line goes on, if at all, on the side of infinity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV
open scoped Classical

/-- The half-disk of radius `r` at the point `y` of the real line, in the coordinate centred at
`z`. The value on the wall is the one of the field with the angle `θ` added. -/
def flatCollar (k θ : ℝ) (b : Steps) (z : ℂ) (y r : ℝ) : WallCollar where
  r := r
  f w := w + (y - z)
  arg _ := 0
  turn _ _ := 0
  branch w := (w + (y - z)).arg
  value := b.value y + θ * chi k

/-- Without a change point in between the data are constant. -/
theorem value_eq_of_disjoint {b : Steps} (hb : b.valid) {y r x : ℝ}
    (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) (hx : x ∈ Ioo (y - r) (y + r)) :
    b.value x = b.value y := by
  have hr : 0 < r := by linarith [hx.1, hx.2]
  have hyI : y ∈ Ioo (y - r) (y + r) := ⟨by linarith, by linarith⟩
  exact InteractingSLE.Sec4.eq_of_mem_Ioo_of_isPiecewiseConstant hb
    (fun z hz h => Set.disjoint_left.1 hy h (Finset.mem_coe.2 hz)) hyI hx

/-- The mean minus the wall value is odd across the segment. -/
theorem flat_odd {b : Steps} (hb : b.valid) {y r : ℝ} (hr : 0 < r)
    (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    oddAcross r (fun w => b.mean (w + y) - b.value y) := by
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := Lib.N42_1WordField.steps_mean_spec hb
  have hsh : ∀ w ∈ H, w + (y : ℂ) ∈ H := fun w hw => by
    show 0 < (w + (y : ℂ)).im
    have : 0 < w.im := hw
    simpa using this
  have hf : Harmonic (halfDisk r) (fun w => b.mean (w + y) - b.value y) := fun w hw =>
    (Lib.N25_2.harmonicAt_comp_add (h1 _ (hsh w hw.1))).sub
      (InnerProductSpace.harmonicAt_const (b.value y))
  have hlim : ∀ x ∈ Ioo (-r) r, Tendsto (fun w => b.mean (w + y) - b.value y) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx
    have hx' : x + y ∈ Ioo (y - r) (y + r) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hn : x + y ∉ (b.changes : Set ℝ) := fun h => Set.disjoint_left.1 hy hx' h
    have ht : Tendsto (fun w : ℂ => w + (y : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + y : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hsh⟩
      have : Tendsto (fun w : ℂ => w + (y : ℂ)) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) + y)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [Complex.ofReal_add]
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := ((h3 _ hn).comp ht).sub_const (b.value y)
    rwa [value_eq_of_disjoint hb hy hx', sub_self] at h4
  have hcb : chartBound (fun w => b.mean (w + y) - b.value y) r := by
    intro u _
    refine ⟨|C| + |b.value y| + 1, by positivity, fun w hw => ?_⟩
    have a1 : |b.mean (w + y) - b.value y| ≤ |C| + |b.value y| + 1 := by
      have := abs_sub (b.mean (w + y)) (b.value y)
      have := hC _ (hsh w hw.1)
      have := le_abs_self C
      linarith
    refine a1.trans (le_mul_of_one_le_right (by positivity) ?_)
    linarith [le_max_left (0 : ℝ) (-Real.log w.im)]
  exact (Lib.N26_2.removable_access r hr _ hf hcb 0 ⟨by linarith, hr⟩ fun x hx _ => hlim x hx).2

theorem flat_good {k θ : ℝ} {z : ℂ} (hk : flowing k) {b : Steps} (hb : b.valid) {y r : ℝ} (hr : 0 < r)
    (hrz : r ≤ z.im) (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    (flatCollar k θ b z y r).good (.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * chi k) := by
  have him : ∀ w ∈ halfDisk r, (w + ((y : ℂ) - z)).im < 0 := fun w hw => by
    have h1 : |w.im| < r := (Complex.abs_im_le_norm w).trans_lt (by simpa using hw.2)
    have := le_abs_self w.im
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]
    linarith
  have hne : ∀ w ∈ halfDisk r, w + ((y : ℂ) - z) ≠ 0 := fun w hw h => by
    have := him w hw; rw [h] at this; simp at this
  have hd : ∀ w : ℂ, deriv (fun w : ℂ => w + ((y : ℂ) - z)) w = 1 := fun w => by
    rw [deriv_add_const]; exact deriv_id w
  have h1 : ArgOf 0 1 := ⟨one_ne_zero, by simp [cis]⟩
  refine ⟨⟨hr, by fun_prop, fun a _ c _ h => add_right_cancel h, fun w hw => ?_, fun x _ L hL hLc => ?_⟩,
    ⟨continuousOn_const, fun w _ => ?_⟩, ⟨continuousOn_const, fun a _ c _ hac => ⟨?_, rfl⟩⟩,
    fun _ _ => tendsto_const_nhds, ?_, fun w hw => ?_, ?_⟩
  · refine Lib.N25_1Fin.mem_around.2 ?_
    show 0 < (w + ((y : ℂ) - z) + z).im
    have : 0 < w.im := hw.1
    simpa using this
  · have hx : (x : ℂ) + ((y : ℂ) - z) ∉ L := fun h => by
      have h2 := Lib.N25_1Fin.mem_around.1 (hL h)
      have h3 : 0 < ((x : ℂ) + ((y : ℂ) - z) + z).im := h2
      simp at h3
    have hc : Tendsto (fun w : ℂ => w + ((y : ℂ) - z)) (𝓝[halfDisk r] (x : ℂ)) (𝓝 ((x : ℂ) + ((y : ℂ) - z))) :=
      ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    exact hc.eventually (hLc.isClosed.isOpen_compl.mem_nhds hx)
  · show ArgOf 0 (deriv (fun w : ℂ => w + ((y : ℂ) - z)) w)
    rw [hd]; exact h1
  · show ArgOf 0 ((c + ((y : ℂ) - z) - (a + ((y : ℂ) - z))) / (c - a))
    rw [add_sub_add_right_eq_sub, div_self (sub_ne_zero.2 (Ne.symm hac))]; exact h1
  · intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    exact (Complex.continuousAt_arg (Or.inr (him w hw).ne)).comp
      (f := fun w : ℂ => w + ((y : ℂ) - z)) (by fun_prop)
  · refine ⟨hne w hw, ?_⟩
    show w + ((y : ℂ) - z) = _
    unfold cis
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · have h := flat_odd hb hr hy
    have e : (fun w => (fun w => b.mean (w + z) + θ * chi k) ((flatCollar k θ b z y r).f w) +
        (flatCollar k θ b z y r).correction (.flow k 0 0) w - (flatCollar k θ b z y r).value) =
        fun w => b.mean (w + y) - b.value y := by
      funext w
      have hA := Lib.N28_4.flow_A hk
      have e1 : w + ((y : ℂ) - z) + z = w + y := by ring
      simp only [WallCollar.correction, flatCollar, hA, e1]
      simp [Seed.flow]
    show oddAcross r _
    rw [e]; exact h

/-- The centred half-plane with the shifted mean is a proper window. -/
theorem flat_proper {k : ℝ} {z : ℂ} (θ : ℝ) {b : Steps} (hb : b.valid) (hz : z ∈ points hWin) :
    properData (around hWin z) (fun w => b.mean (w + z) + θ * chi k) := by
  have h0 := Lib.N25_6.proper_seed_steps hb hz
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun w hw => ?_⟩
  exact (h0.2.2.2.2 w hw).add (InnerProductSpace.harmonicAt_const (θ * chi k))

/-- **Interior start, stop or bounce.** Given the whole ray, at a landing inside the segment and
on each side `e`: for `Δ ≤ 0` the word of the field seen from the landing point is at the
threshold, so the line cannot go on along that side. This part is arithmetic. For `0 < Δ` the word
is legal and the line of the conditional field from the landing point along that side exists and is
determined by the field. The two `Δ` add up to `2λ - 2πχ`, so the other side can be positive when
one is not. The ray itself ends, by its definition, at its first landing. The statement is
`landingRule` of 27.6 for the half-disk at `y`. -/
theorem wall_rule_interior {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (y r : ℝ) (hr : 0 < r) (hrz : r ≤ z.im) (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    let V := around hWin z
    (flatCollar k θ b z y r).good (.flow k 0 0) V (fun w => b.mean (w + z) + θ * chi k) ∧
    Conditional P γ (fun ω => moveField V z (θ * chi k) (h ω))
      ((flatCollar k θ b z y r).landingRule (.flow k 0 0)) := by
  intro V
  have hW := flat_good (θ := θ) hk hb hr hrz hy
  refine ⟨hW, ?_⟩
  obtain ⟨hz, hm, hL⟩ := hγ
  have hU : ¬ (Background.proper hWin b.mean).U = ⊤ := Lib.N25_6Fin.hWin_ne_top
  dsimp only at hL
  rw [ite_eq_right hU] at hL
  have hpd := flat_proper (k := k) θ hb hz
  have hC := n27_6 (.flow k 0 0) V _ _ (Lib.N25_6.ordinary_seed_good hk) hk.2 hpd hW
  refine Lib.ExtWangWuLevel.conditional_of_law hm hL.1.snd ?_ hC
  exact hL.2.trans Measure.map_id.symm

section Range
open Lib.N25_6Fin (Alive posAt)
open Lib.N27_6Fin (arm_I arm_pos arm_arg arm_offset lg)

variable {k θ : ℝ} {z : ℂ} {b : Steps} {γ : Ray} {y₀ r y : ℝ} {p : Seed} {j : ℤ}

theorem flat_inv {w : ℂ} (hw : w - (y₀ - z) ∈ halfDisk r) :
    (flatCollar k θ b z y₀ r).inv w = w - (y₀ - z) := by
  have h : ∃ u, u ∈ halfDisk r ∧ u + ((y₀ : ℂ) - z) = w := ⟨_, hw, sub_add_cancel _ _⟩
  exact eq_sub_of_add_eq (Classical.epsilon_spec h).2

/-- A ray that lands at `y` tends to `y - y₀` in the chart. -/
theorem flat_tendsto (hl : Ray.lands hWin z γ (realPt y)) :
    Tendsto (fun t => posAt (around hWin z) γ t - (y₀ - z)) (late (Alive (around hWin z) γ))
      (𝓝 ((y - y₀ : ℝ) : ℂ)) := by
  have h1 := (Lib.N29_1.tendsto_value_pt (y : ℂ)).comp (Lib.N25_6Fin.tendsto_of_lands hl)
  have h2 := h1.sub_const (y₀ : ℂ)
  rw [Complex.ofReal_sub]
  refine h2.congr fun t => ?_
  show posAt (around hWin z) γ t + z - y₀ = _
  ring

theorem flat_late (hF : Lib.N28_2Fin.Fine (around hWin z) γ) (hy : y ∈ Ioo (y₀ - r) (y₀ + r))
    (hl : Ray.lands hWin z γ (realPt y)) : ∀ᶠ t in late (Alive (around hWin z) γ),
      t ∈ Alive (around hWin z) γ ∧ posAt (around hWin z) γ t - (y₀ - z) ∈ halfDisk r := by
  have hb : ((y - y₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  filter_upwards [(flat_tendsto (y₀ := y₀) hl).eventually (Metric.isOpen_ball.mem_nhds hb),
    Lib.N25_6Fin.late_mem (Lib.N25_6Fin.endTime_alive (V := around hWin z) (γ := γ) 0)] with t h1 h2
  refine ⟨h2.1, ?_, h1⟩
  have h3 : 0 < (posAt (around hWin z) γ t + z).im := Lib.N25_1Fin.mem_around.1 (hF.walks.pos_mem h2.1)
  show 0 < (posAt (around hWin z) γ t - (y₀ - z)).im
  simpa using h3

/-- The landing at `y` is a landing in the collar around `y₀`. -/
theorem flat_lands (hF : Lib.N28_2Fin.Fine (around hWin z) γ) (hr : 0 < r) (hrz : r ≤ z.im)
    (hg : (flatCollar k θ b z y₀ r).good p (around hWin z) (fun w => b.mean (w + z) + θ * chi k))
    (hy : y ∈ Ioo (y₀ - r) (y₀ + r)) (hl : Ray.lands hWin z γ (realPt y)) :
    ∃ j, (flatCollar k θ b z y₀ r).lands (around hWin z) p γ j (y - y₀) := by
  have hz : 0 < z.im := hr.trans_le hrz
  have hx : y - y₀ ∈ Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine Lib.N25_6Fin.exists_lands hF.walks hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.1.2.2.1
    (ψ := fun w => w - (y₀ - z)) (by fun_prop) hx
    ((flat_late hF hy hl).mono fun t ht => ⟨ht.2, sub_add_cancel _ _⟩) (flat_tendsto hl)
    ⟨pt ((y : ℂ) - z), ?_, ?_⟩
  · have ht : Tendsto (fun t => pt (posAt (around hWin z) γ t)) (late (Alive (around hWin z) γ))
        (𝓝 (pt ((y : ℂ) - z))) := by
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      have h1 := (flat_tendsto (y₀ := y₀) hl).add_const ((y₀ : ℂ) - z)
      rw [show ((y - y₀ : ℝ) : ℂ) + ((y₀ : ℂ) - z) = y - z by push_cast; ring] at h1
      exact h1.congr fun t => sub_add_cancel _ _
    have hNB : (late (Alive (around hWin z) γ)).NeBot :=
      Lib.N43_2Fin.neBot_late ⟨_, Lib.N25_6Fin.endTime_alive 0⟩ (Lib.N28_2Fin.isOpen_alive hF.walks)
    rw [(Lib.N4_1.isOpen_onSphere _).frontier_eq]
    refine ⟨mem_closure_of_tendsto ht ((flat_late hF hy hl).mono fun t h =>
      ⟨_, hF.walks.pos_mem h.1, rfl⟩), ?_⟩
    rintro ⟨w, hw, he⟩
    have hw' : 0 < (w + z).im := Lib.N25_1Fin.mem_around.1 hw
    rw [OnePoint.coe_injective he] at hw'
    simp at hw'
  · refine Lib.N25_6Fin.lands_of_tendsto ?_
    rw [Lib.N25_6Fin.around_zero]
    refine (OnePoint.continuous_coe.tendsto _).comp ?_
    have h1 := (flat_tendsto (y₀ := y₀) hl).add_const ((y₀ : ℂ) - z)
    rw [show ((y - y₀ : ℝ) : ℂ) + ((y₀ : ℂ) - z) = y - z by push_cast; ring] at h1
    refine h1.congr fun t => ?_
    rw [sub_add_cancel, add_zero]

/-- The terminal index in the collar is the index of the ray plus the deck. -/
theorem flat_index (hF : Lib.N28_2Fin.Fine (around hWin z) γ) (hy : y ∈ Ioo (y₀ - r) (y₀ + r))
    (hl : Ray.lands hWin z γ (realPt y)) (n : ℤ) :
    ((flatCollar k θ b z y₀ r).arm (around hWin z) p γ j).terminalIndex (y - y₀) (n + j) ↔
      (Passage.ray hWin z γ k θ).terminalIndex y n := by
  set V := around hWin z
  set W := flatCollar k θ b z y₀ r
  have hlate := flat_late hF hy hl
  have hpos : ∀ t ∈ Alive V γ, (Passage.ray hWin z γ k θ).pos t = posAt V γ t + z := fun t ht => by
    show Complex.exp (deck 0 (Ray.logPath V γ t)) + z = _
    rw [Lib.N29_1.exp_deck, hF.walks.exp_logPath ht (hF.ne_zero ht)]
  have hq : ∀ t, t ∈ Alive V γ ∧ posAt V γ t - (y₀ - z) ∈ halfDisk r →
      (W.arm V p γ j).pos t = posAt V γ t - (y₀ - z) := fun t ht => by
    rw [arm_pos hF ht.1]; exact flat_inv ht.2
  have harg : ∀ t ∈ Alive V γ, ∀ u ∈ Alive V γ,
      (W.arm V p γ j).arg t u = (Passage.ray hWin z γ k θ).arg t u + j * fullTurn := fun t ht u hu => by
    rw [arm_arg hF ht hu]
    show _ - (0 : ℝ) + _ = _
    rw [sub_zero]; rfl
  have hI : (Passage.ray hWin z γ k θ).I = Alive V γ := rfl
  have h1 : Tendsto (W.arm V p γ j).pos (late (Alive V γ)) (𝓝 ((y - y₀ : ℝ) : ℂ)) :=
    (flat_tendsto hl).congr' (hlate.mono fun t ht => (hq t ht).symm)
  have h2 : Tendsto (Passage.ray hWin z γ k θ).pos (late (Alive V γ)) (𝓝 (y : ℂ)) := by
    have h3 := (flat_tendsto (y₀ := y₀) hl).add_const (y₀ : ℂ)
    rw [show ((y - y₀ : ℝ) : ℂ) + (y₀ : ℂ) = y by push_cast; ring] at h3
    refine h3.congr' (hlate.mono fun t ht => ?_)
    rw [hpos t ht.1]; ring
  unfold Passage.terminalIndex
  rw [arm_I, hI, and_iff_right h1, and_iff_right h2]
  refine Filter.eventually_congr (hlate.mono fun u hu => ?_)
  rw [hq u hu, hpos u hu.1]
  have hH : posAt V γ u + z ∈ H := by
    have h3 : 0 < (posAt V γ u - (y₀ - z)).im := hu.2.1
    show 0 < (posAt V γ u + z).im
    simpa using h3
  rw [and_iff_right hu.2.1, and_iff_right hH]
  have e : ((y - y₀ : ℝ) : ℂ) - (posAt V γ u - (y₀ - z)) = y - (posAt V γ u + z) := by
    push_cast; ring
  rw [e]
  have h4 : (W.arm V p γ j).arg u =ᶠ[late (Alive V γ)]
      fun t => (Passage.ray hWin z γ k θ).arg u t + j * fullTurn :=
    hlate.mono fun t ht => harg u hu.1 t ht.1
  rw [tendsto_congr' h4]
  have e2 : ((y : ℂ) - (posAt V γ u + z)).arg + ((n + j : ℤ) : ℝ) * fullTurn =
      ((y : ℂ) - (posAt V γ u + z)).arg + n * fullTurn + j * fullTurn := by push_cast; ring
  rw [e2]
  constructor
  · intro h
    simpa using h.add_const (-(j * fullTurn))
  · exact fun h => h.add_const _

/-- The wall gaps of the ray and of its arm are the same. -/
theorem flat_gap (hk : flowing k) (hF : Lib.N28_2Fin.Fine (around hWin z) γ)
    (hy : y ∈ Ioo (y₀ - r) (y₀ + r)) (hv : b.value y = b.value y₀)
    (hl : Ray.lands hWin z γ (realPt y)) (e : Side) (d : ℝ) :
    ((flatCollar k θ b z y₀ r).arm (around hWin z) (.flow k 0 0) γ j).wallGap k (y - y₀)
        (b.value y₀ + θ * chi k) e d ↔
      (Passage.ray hWin z γ k θ).wallGap k y (b.value y) e d := by
  have hR := Lib.N26_1Fin.flow_r k hk
  have ho : (Passage.ray hWin z γ k θ).offset = -θ * chi k := by
    show -θ * chi k - ((0 : ℤ) : ℝ) * _ = _
    simp
  unfold Passage.wallGap
  rw [arm_offset, ho, hR, hv]
  constructor
  · rintro ⟨n, h1, h2⟩
    refine ⟨n - j, (flat_index hF hy hl _).1 (by rwa [sub_add_cancel]), ?_⟩
    rw [h2]; push_cast; ring
  · rintro ⟨n, h1, h2⟩
    refine ⟨n + j, (flat_index hF hy hl n).2 h1, ?_⟩
    rw [h2]; push_cast; ring

/-- Rational centres and radii are enough. -/
theorem exists_rat_collar {J : Finset ℝ} (hy : y ∉ J) {s : ℝ} (hs : 0 < s) :
    ∃ q : ℚ × ℚ, 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ s ∧ y ∈ Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2) ∧
      Disjoint (Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2)) (J : Set ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 J.finite_toSet.isClosed.isOpen_compl y hy
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < min s (ε / 2) from lt_min hs (half_pos hε))
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show y - r < y + r by linarith)
  have h1 := hr.trans_le (min_le_left _ _)
  have h2 := hr.trans_le (min_le_right _ _)
  refine ⟨(c, r), hr0, h1.le, ⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
  refine Set.disjoint_left.2 fun w hw => hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  simp only [mem_Ioo] at hw
  constructor <;> linarith [hw.1, hw.2]

/-- **Interior start, the range.** A ray which ends at a point `y` of the real line inside a
segment of constant data has, on each side, a height difference to the segment, and it lies in
`(-πχ, 2λ - πχ)`. -/
theorem wall_range_interior {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → Ray.lands hWin z (γ ω) (realPt y) →
      let A := Passage.ray hWin z (γ ω) k θ
      ∀ e : Side, (∃ d, A.wallGap k y (b.value y) e d) ∧
        ∀ d, A.wallGap k y (b.value y) e d →
          e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) := by
  have hz : 0 < z.im := hγ.1
  have hm : AEMeasurable γ P := hγ.2.1
  have hN : ∀ᵐ ω ∂P, Lib.N27_1Fin.Nice (around hWin z) (γ ω) := by
    have hU : ¬ (Background.proper hWin b.mean).U = ⊤ := Lib.N25_6Fin.hWin_ne_top
    obtain ⟨-, -, hL⟩ := hγ
    dsimp only at hL
    rw [ite_eq_right hU] at hL
    have h1 := (Lib.N27_6Fin.max_std (Lib.N25_6.ordinary_seed_good hk) hk.2 (flat_proper (k := k) θ hb hz)).2.2
    have h2 : P.map (fun x => (γ x, moveField (around hWin z) z (θ * chi k) (h x))) =
        maximal (.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * chi k) := hL.2
    have h2' : AEMeasurable (fun x => (γ x, moveField (around hWin z) z (θ * chi k) (h x))) P := hL.1
    have h3 : P.map γ = (maximal (.flow k 0 0) (around hWin z)
        (fun w => b.mean (w + z) + θ * chi k)).map Prod.fst := by
      rw [← h2]
      exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h2').symm
    rw [← h3] at h1
    exact ae_of_ae_map hm h1
  have hR : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂P, 0 < (q.2 : ℝ) → (q.2 : ℝ) ≤ z.im →
      Disjoint (Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2)) (b.changes : Set ℝ) →
      ∃ ν : Measure (Fld (around hWin z)),
        (flatCollar k θ b z q.1 q.2).landingRule (.flow k 0 0) (γ ω) ν := by
    intro q
    by_cases hc : 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ z.im ∧
        Disjoint (Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2)) (b.changes : Set ℝ)
    · obtain ⟨-, K, -, hK⟩ := wall_rule_interior P k θ z hk b hb h γ hγ q.1 q.2 hc.1 hc.2.1 hc.2.2
      exact (ae_of_ae_map hm hK).mono fun ω hω _ _ _ => ⟨_, hω⟩
    · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [hN, ae_all_iff.2 hR] with ω hn hω y hy hl A e
  obtain ⟨q, hq0, hqz, hyq, hd⟩ := exists_rat_collar hy hz
  obtain ⟨ν, hν⟩ := hω q hq0 hqz hd
  obtain ⟨j, hj⟩ := flat_lands (p := .flow k 0 0) hn.fine hq0 hqz (flat_good (θ := θ) hk hb hq0 hqz hd) hyq hl
  have hv := value_eq_of_disjoint hb hd hyq
  obtain ⟨⟨d, h1⟩, -, h2⟩ := hν j _ hj e
  exact ⟨⟨d, (flat_gap hk hn.fine hyq hv hl e d).1 h1⟩,
    fun d hd' => (h2 d ((flat_gap hk hn.fine hyq hv hl e d).2 hd')).1⟩

end Range

section Line
open InteractingSLE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ}
  {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}

/-- An exclusion on every interval of constant data right of the start holds at all points at
once. -/
theorem ae_off_right (hb : IsPiecewiseConstantBoundaryData b J) {x : ℝ} {G : ℝ → Prop}
    {R : Ω → ℝ≥0 → Prop}
    (H : ∀ a a' v : ℝ, (∀ y ∈ Ioo a a', y ∉ J → b y = v) → x ≤ a → G v →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R ω t → ∀ y ∈ Ioo a a', η ω t ≠ (y : ℂ)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R ω t → ∀ y : ℝ, y ∉ J → x < y → G (b y) → η ω t ≠ (y : ℂ) := by
  have hq : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂P, (∀ z ∈ Ioo (q.1 : ℝ) q.2, z ∉ J) → x ≤ q.1 →
      G (b ((q.1 + q.2 : ℝ) / 2)) → ∀ t : ℝ≥0, R ω t → ∀ y ∈ Ioo (q.1 : ℝ) q.2, η ω t ≠ (y : ℂ) := by
    intro q
    by_cases hc : (∀ z ∈ Ioo (q.1 : ℝ) q.2, z ∉ J) ∧ x ≤ q.1 ∧ G (b ((q.1 + q.2 : ℝ) / 2))
    · refine (H q.1 q.2 _ (fun y hy _ => ?_) hc.2.1 hc.2.2).mono fun ω hω _ _ _ => hω
      have hlt : (q.1 : ℝ) < q.2 := hy.1.trans hy.2
      exact Sec4.eq_of_mem_Ioo_of_isPiecewiseConstant hb (fun z hz h => hc.1 z h hz)
        ⟨by linarith, by linarith⟩ hy
    · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [ae_all_iff.2 hq] with ω hω t ht y hyJ hxy hG
  obtain ⟨q₁, q₂, hy, hJ, hR, -⟩ := Supp8.exists_rat_Ioo_avoid J hyJ hxy.ne
  have hmid : ((q₁ + q₂ : ℝ) / 2) ∈ Ioo (q₁ : ℝ) q₂ :=
    ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  rw [Sec4.eq_of_mem_Ioo_of_isPiecewiseConstant hb (fun z hzJ hz => hJ z hz hzJ) hmid hy] at hG
  exact hω (q₁, q₂) hJ (hR hxy) hG t ht y hy

/-- The rule right of the start, for a line from `0`. -/
theorem right_rule_zero [IsProbabilityMeasure P] (hk : flowing k)
    (hb : IsPiecewiseConstantBoundaryData b J) (hη : IsFlowLine k b J 0 θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (y : ℝ), 0 < t → (t : ℝ≥0∞) ≤ ζ ω → y ∉ J → 0 < y → η ω t = y →
      -lam k - π * chi k < b y + θ * chi k ∧ b y + θ * chi k < lam k - π * chi k ∧
      (b y + θ * chi k ≤ -lam k ↔ (t : ℝ≥0∞) = ζ ω) := by
  have hh : IsGFFWithBoundaryData P h b J := by
    obtain ⟨h', F, W, VL, VR, B, h1, h2, -⟩ := id hη
    exact Theorem14.GW2aPiece.isGFFWithBoundaryData_of_isFlowLineDriver hk.1 hb
      ⟨h', F, VL, VR, B, h1, h2⟩
  have hl := Sec4.sleLambda_pos hk.1
  have hup := Supp8.GB7aFlowStatement.ae_forall Supp8.gb7aFlowStatement hk.1 hk.2 hb hh hη
  have hlow := ae_off_right (P := P) (η := η) hb (x := 0) (R := fun ω t => (t : ℝ≥0∞) ≤ ζ ω)
    (G := fun v => Sec4.cumWeightRight k (v + θ * QuantumZipper.chiC k) ≤ k / 2 - 4)
    fun a a' v hv hxa hG => Lib.N27_3K6.ae_flow_avoid_low hk.1 hk.2 hb hv hη hxa hG
  have hthr := ae_off_right (P := P) (η := η) hb (x := 0) (R := fun ω t => (t : ℝ≥0∞) < ζ ω)
    (G := fun v => Sec4.cumWeightRight k (v + θ * QuantumZipper.chiC k) ≤ -2)
    fun a a' v hv hxa hG =>
      (RLC.thresholdVisitStatement k hk.1 hk.2 b J hb 0 θ a a' v hv P h hh η ζ hη).1 hxa hG
  filter_upwards [hup, hlow, hthr, Restart.FCPlumb.ae_original_terminal_bad_incident hk.1 hb hη]
    with ω h1 h2 h3 h4 t y ht htζ hy hy0 he
  have e1 := Sec4.sleLambda_sub_pi_mul_chiC hk.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    refine h2 t htζ y hy hy0 ?_ he
    rw [Sec4.cumWeightRight, sub_le_iff_le_add, div_le_iff₀ hl]
    have := not_lt.1 hc
    simp only [lam, chi] at this
    linarith
  · by_contra hc
    exact (h1 t htζ y hy).1 hy0 ((Sec4.le_cumWeightRight_iff hk.1).2 (not_lt.1 hc)) he
  · intro hle
    by_contra hne
    refine h3 t (lt_of_le_of_ne htζ hne) y hy hy0 (not_lt.1 fun hc => ?_) he
    exact absurd ((Restart.FCPlumb.cumWeightRight_gt_iff hk.1).1 hc) (not_lt.2 hle)
  · intro hT
    obtain ⟨-, h5 | h5⟩ := h4 t ht hT
    · rw [he, Complex.ofReal_re] at h5
      linarith [h5.1]
    · rw [he, Complex.ofReal_re, Exist.StagedLaw.rightLim_eq_of_notMem hb hy] at h5
      exact h5.2

/-- The rule right of the start. -/
theorem right_rule [IsProbabilityMeasure P] (hk : flowing k)
    (hb : IsPiecewiseConstantBoundaryData b J) {x : ℝ} (hη : IsFlowLine k b J x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (y : ℝ), 0 < t → (t : ℝ≥0∞) ≤ ζ ω → y ∉ J → x < y → η ω t = y →
      -lam k - π * chi k < b y + θ * chi k ∧ b y + θ * chi k < lam k - π * chi k ∧
      (b y + θ * chi k ≤ -lam k ↔ (t : ℝ≥0∞) = ζ ω) := by
  have hb' : IsPiecewiseConstantBoundaryData (fun y => b (y + x)) (J.image (· - x)) := by
    intro y hy
    have h1 : y + x ∉ J := fun h => hy (Finset.mem_image.2 ⟨y + x, h, by simp⟩)
    exact ((continuous_id.add continuous_const).tendsto y).eventually (hb (y + x) h1)
  filter_upwards [right_rule_zero hk hb' (Supp9.IsFlowLine.recenter hη)] with ω h1 t y ht htζ hy hxy he
  have h2 := h1 t (y - x) ht htζ (fun h => ?_) (sub_pos.2 hxy) (by rw [he]; push_cast; ring)
  · simpa only [sub_add_cancel] using h2
  · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 h
    exact hy (by rwa [← sub_left_injective hzx])

end Line

/-- **Start on the real line.** A line from `x` which is at a point `y ≠ x` of the real line, inside
a segment of constant data, at a time `t` up to the end `ζ` of its life: the height difference on
the side of infinity lies in `(-πχ, 2λ - πχ)`, and the line stops there exactly if it is not
positive. For `x < y` it is `λ + b(y) + θχ`, for `y < x` it is `λ - b(y) - θχ`. -/
theorem wall_rule_boundary {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (y : ℝ), 0 < t → (t : ℝ≥0∞) ≤ ζ ω → y ∉ b.changes → η ω t = y →
      ∀ e : Side, 0 < e.sign * (x - y) →
        let Δ := lam k - e.sign * (b.value y + θ * chi k)
        Δ ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) ∧ (Δ ≤ 0 ↔ (t : ℝ≥0∞) = ζ ω) := by
  filter_upwards [right_rule hk hb hη,
    right_rule hk (InteractingSLE.Sec7.FlowReflect.isPiecewiseConstantBoundaryData_reflData hb)
      (InteractingSLE.Sec7.FlowReflect.IsFlowLine.reflect hb hη)] with ω h1 h2 t y ht htζ hy he e hside
  cases e
  · have hxy : x < y := by simp only [Side.sign] at hside; linarith
    obtain ⟨a1, a2, a3⟩ := h1 t y ht htζ hy hxy he
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Side.sign]; linarith
    · simp only [Side.sign]; linarith
    · rw [← a3]; simp only [Side.sign]
      constructor <;> intro h <;> linarith
  · have hxy : y < x := by simp only [Side.sign] at hside; linarith
    obtain ⟨a1, a2, a3⟩ := h2 t (-y) ht htζ
      (fun h => hy (by simpa using InteractingSLE.Sec7.FlowReflect.mem_reflJumps.1 h)) (neg_lt_neg hxy)
      (by simp [InteractingSLE.LP.reflectC, he])
    simp only [InteractingSLE.Sec7.FlowReflect.reflData, neg_neg] at a1 a2 a3
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Side.sign]; linarith
    · simp only [Side.sign]; linarith
    · rw [← a3]; simp only [Side.sign]
      constructor <;> intro h <;> linarith

end IGBlueprint.PrintedIV
