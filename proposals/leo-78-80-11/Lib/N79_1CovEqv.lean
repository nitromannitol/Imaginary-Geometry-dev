import IGBlueprint.Lib.N79_1PosStaEqv
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# The corner at the exit of a pocket: two half-plane fields far from the origin

`ext_equiv`: if the boundary data of two half-plane fields agree off `[-M, M]`, the laws of the two fields on `{‖z‖ > R}`, for `R > M`, have the
same null sets. By the inversion `z ↦ -1/z` this is the comparison at a flat boundary, `N79_1Edge.equivalent_halfBall`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Edge (halfBall)

/-- The part of the half-plane off the ball of radius `R`. -/
def offW (R : ℝ) : Window := ⟨{z : ℂ | R < ‖z‖} ∩ IGBlueprint.H, (isOpen_lt continuous_const continuous_norm).inter QuantumZipper.isOpen_H⟩

theorem offW_le (R : ℝ) : offW R ≤ hWin := fun _ hz => hz.2

/-- The inversion. -/
def neginv (z : ℂ) : ℂ := -z⁻¹

theorem neginv_im {z : ℂ} (hz : 0 < z.im) : 0 < (neginv z).im := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  have : 0 < Complex.normSq z := Complex.normSq_pos.2 h0
  unfold neginv
  rw [Complex.neg_im, Complex.inv_im]
  rw [neg_div, neg_neg]; positivity

theorem neginv_neginv (z : ℂ) : neginv (neginv z) = z := by unfold neginv; rw [inv_neg, inv_inv, neg_neg]

theorem ne_of_im {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz

theorem neginv_diff {S : Set ℂ} (hS : ∀ z ∈ S, 0 < z.im) : DifferentiableOn ℂ neginv S := fun z hz =>
  ((differentiableAt_inv (ne_of_im (hS z hz))).neg).differentiableWithinAt

theorem neginv_inj (S : Set ℂ) : InjOn neginv S := fun z _ w _ h => by rw [← neginv_neginv z, h, neginv_neginv]

theorem neginv_norm (z : ℂ) : ‖neginv z‖ = ‖z‖⁻¹ := by unfold neginv; rw [norm_neg, norm_inv]

variable {a b : Steps} {M R : ℝ}

/-- The two laws read in the inverted half disc. -/
theorem inv_equiv (ha : a.valid) (hb : b.valid) (hM : 0 < M) (hMR : M < R) (hab : ∀ x : ℝ, M < |x| → a.value x = b.value x) :
    Equivalent (a.law.map (coordField (halfBall 0 R⁻¹) neginv (fun _ => 0) 0)) ((gffLaw hWin fun z => b.mean (neginv z)).map (restrictField (halfBall 0 R⁻¹))) := by
  have hR := hM.trans hMR
  obtain ⟨hA, ⟨B, hB⟩, hAl⟩ := N25_6Fin.mean_spec ha
  obtain ⟨hA', ⟨B', hB'⟩, hAl'⟩ := N25_6Fin.mean_spec hb
  have hin : ∀ z ∈ points (halfBall 0 M⁻¹), 0 < z.im := fun z hz => hz.2
  have hF : (insert 0 ((fun y : ℝ => -y⁻¹) '' (a.changes ∪ b.changes : Set ℝ))).Finite :=
    ((a.changes.finite_toSet.union b.changes.finite_toSet).image _).insert 0
  refine N79_1Edge.equivalent_halfBall (x := 0) (ρ := M⁻¹) (ε := R⁻¹) (σ := 0) (U := hWin) (m := a.mean) (a := fun _ => 0) (f := neginv)
    (by positivity) ((inv_lt_inv₀ hR hM).2 hMR) hF N6_4Fin.greenian_hWin hA (neginv_diff hin) (neginv_inj _) (fun z hz => neginv_im (hin z hz))
    (fun z _ => InnerProductSpace.harmonicAt_const _) ?_ ?_ ?_ ?_
  · intro z hz
    exact N4_1.harmonicAt_comp (hA' _ (neginv_im hz)) ((analyticAt_inv (ne_of_im hz)).neg)
  · -- the boundary goes to the boundary
    intro t _ K hK hKc
    have h1 : IsCompact (neginv '' K) := hKc.image_of_continuousOn (neginv_diff fun z hz => hK hz).continuousOn
    have h2 : (t:ℂ) ∉ neginv '' K := by
      rintro ⟨z, hz, h⟩
      have := neginv_im (hK hz)
      rw [h, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.isClosed.isOpen_compl.mem_nhds h2)] with z hz hzK
    exact hz ⟨_, hzK, neginv_neginv z⟩
  · refine ⟨B + B', fun z hz => ?_⟩
    rw [zero_mul, sub_zero]
    exact (abs_sub _ _).trans (add_le_add (hB _ (neginv_im (hin z hz))) (hB' _ (neginv_im (hin z hz))))
  · intro t ht htF
    rw [mem_insert_iff, not_or] at htF
    obtain ⟨ht0, htF⟩ := htF
    rw [sub_zero] at ht
    have hx : M < |-t⁻¹| := by
      rw [abs_neg, abs_inv]
      exact (lt_inv_comm₀ hM (abs_pos.2 ht0)).2 ht
    have hx1 : -t⁻¹ ∉ (a.changes : Set ℝ) := fun h => htF ⟨_, Or.inl h, by simp⟩
    have hx2 : -t⁻¹ ∉ (b.changes : Set ℝ) := fun h => htF ⟨_, Or.inr h, by simp⟩
    have hl : Tendsto neginv (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝[IGBlueprint.H] ((-t⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using neginv_im hz⟩
      have h1 : ContinuousAt neginv (t:ℂ) := (continuousAt_inv₀ (Complex.ofReal_ne_zero.2 ht0)).neg
      have h2 : neginv (t:ℂ) = ((-t⁻¹ : ℝ) : ℂ) := by unfold neginv; push_cast; rfl
      rw [← h2]
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := ((hAl _ hx1).comp hl).sub ((hAl' _ hx2).comp hl)
    rw [hab _ hx, sub_self] at h3
    simpa using h3

/-- **Two half-plane fields far from the origin.** -/
theorem ext_equiv (ha : a.valid) (hb : b.valid) (hM : 0 < M) (hMR : M < R) (hab : ∀ x : ℝ, M < |x| → a.value x = b.value x) :
    Equivalent (a.law.map (restrictField (offW R))) (b.law.map (restrictField (offW R))) := by
  have hR := hM.trans hMR
  have h1 := inv_equiv ha hb hM hMR hab
  have h2 := inv_equiv hb hb hM hMR fun _ _ => rfl
  have h3 := N25_2.equivalent_trans h1 (N25_2.equivalent_symm h2)
  have hin : ∀ z ∈ points (halfBall 0 R⁻¹), 0 < z.im := fun z hz => hz.2
  have hin' : ∀ z ∈ points (offW R), 0 < z.im := fun z hz => hz.2
  have hm : MapsTo neginv (points (offW R)) (points (halfBall 0 R⁻¹)) := fun z hz => by
    refine ⟨?_, neginv_im hz.2⟩
    show neginv z ∈ ball (((0:ℝ):ℂ)) R⁻¹
    rw [Complex.ofReal_zero, mem_ball_zero_iff, neginv_norm]
    exact (inv_lt_inv₀ (hR.trans hz.1) hR).2 hz.1
  have hz0 : ∀ S : Set ℂ, ContinuousOn (fun z => -(0:ℝ) * (fun _ : ℂ => (0:ℝ)) z) S := fun S => continuousOn_const
  have hf : Measurable (coordField (U := hWin) (halfBall 0 R⁻¹) neginv (fun _ => 0) 0) :=
    N25_6.measurable_pullAdd_window (neginv_diff hin) (neginv_inj _) (fun z hz => neginv_im (hin z hz)) (hz0 _)
  have hg : Measurable (coordField (U := halfBall 0 R⁻¹) (offW R) neginv (fun _ => 0) 0) :=
    N25_6.measurable_pullAdd_window (neginv_diff hin') (neginv_inj _) hm (hz0 _)
  have he : (fun h : HField => coordField (offW R) neginv (fun _ => 0) 0 (coordField (halfBall 0 R⁻¹) neginv (fun _ => 0) 0 h)) = restrictField (offW R) := by
    funext h
    rw [N14_1.coordField_comp_on (U := hWin) (j := id) (c := fun _ => 0) 0 (neginv_diff hin) (neginv_inj _) (fun z hz => neginv_im (hin z hz)) continuousOn_const (neginv_diff hin')
      (neginv_inj _) hm continuousOn_const (fun z _ => neginv_neginv z) (fun z _ => add_zero _) h, ← N21_2.pullAdd_id_restrict (offW_le R)]
    unfold coordField
    congr 1
    funext z
    simp
  have key : ∀ μ : Measure HField, (μ.map (coordField (halfBall 0 R⁻¹) neginv (fun _ => 0) 0)).map (coordField (offW R) neginv (fun _ => 0) 0) =
      μ.map (restrictField (offW R)) := fun μ => by
    rw [Measure.map_map hg hf]; exact congrArg (fun f => μ.map f) he
  rw [← key, ← key]
  exact ⟨h3.1.map hg, h3.2.map hg⟩

end IGBlueprint.Lib.N79_1Cov
