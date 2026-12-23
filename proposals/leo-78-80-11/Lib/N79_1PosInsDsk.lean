import IGBlueprint.Lib.N79_1RayMemberFlow
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N48_2FinCrv
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N50_2FinEjn
import IGBlueprint.Lib.N43_2FinAsm

/-!
# `InsideStep`: disc rays and the pieces of dense rays

`discRay`: the ray of `AnnularCut.localRay`, for a field on any window `X`. `disc_code`: it is the stopped ray `codeO` of the field.
`piece_disc`: a piece of a ray of the window which has stayed in the disc is a piece of the disc ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.CurveMeas

local notation "𝕀" => unitInterval

/-- The chosen version of the ray from `z` in the disc of radius `δ` about `c`, for a field on the window `X`. -/
def discRay (q : ℝ) (c z : ℂ) (δ η ε : ℝ) {X : Window} (h : Fld X) : Curve :=
  (Classical.epsilon (N79_1Angle.Reads q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
    (moveField (around (win (ball c η)) z) z 0 (restrictField (win (ball c η)) h))).map (translate z)

theorem reads_epsilon {q : ℝ} (hq : flowing q) {c z : ℂ} {δ η ε : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) :
    N79_1Angle.Reads q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z
      (Classical.epsilon (N79_1Angle.Reads q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)) := by
  obtain ⟨F, hF, -, hF'⟩ := N79_1.ray_member q hq c z hz h1 h2
  exact Classical.epsilon_spec (p := N79_1Angle.Reads q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z) ⟨F, hF, hF'⟩

/-- **The disc ray is the stopped ray of the field.** -/
theorem disc_code {q : ℝ} (hq : flowing q) {X : Window} (hX : LQGMetric.ZBAdmissible X) {m : ℂ → ℝ} (hm : Harmonic (points X) m)
    {c z : ℂ} {δ η ε : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (hs : ball c ε ⊆ points X) :
    ∀ᵐ h ∂gffLaw X m, discRay q c z δ η ε h =
      codeO (.flow q 0 0) z 0 (win (ball c δ)) (win (ball c η)) (restrictField (win (ball c η)) h) := by
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hδ : 0 < δ := pos_of_mem_ball hz
  have hη : 0 < η := hδ.trans h1
  have hU : properData (around (win (ball c ε)) z) (fun _ => 0) := by
    rw [N79_1.around_disc]; exact N79_1.disc_properData (ball_subset_ball (h1.trans h2).le hz0)
  have hVe : exitWindow (around (win (ball c δ)) z) (around (win (ball c ε)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_exitWindow hz0 (h1.trans h2)
  have hOe : exitWindow (around (win (ball c η)) z) (around (win (ball c ε)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_exitWindow (ball_subset_ball h1.le hz0) h2
  have hVO : insideCompactly (around (win (ball c δ)) z) (around (win (ball c η)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_compactly _ hδ h1
  have hp := flow_good hq
  have hF := version_of N43_2Fin.frozen28_3 hq
  have h3 := gr_exit hp hF hU hVe hOe hVO ((exitLaws_of N22_1Fin.n22_1_of hp hU).pres _ hVe)
  have hR := reads_epsilon hq hz h1 h2
  have hsub : win (ball c η) ≤ X := by
    change points _ ⊆ points _
    rw [N79_1.points_disc]; exact (ball_subset_ball h2.le).trans hs
  -- the two readings agree for the law of the data
  have hle : around (win (ball c η)) z ≤ around (win (ball c ε)) z := fun w hw => hOe.2.2.2 (subset_closure hw)
  have h4 : ∀ᵐ T ∂N79_1Angle.dataLaw q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z,
      Classical.epsilon (N79_1Angle.Reads q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z) T =
        gr (.flow q 0 0) (around (win (ball c δ)) z) (around (win (ball c η)) z) (reduceField (Seed.flow q 0 0).r T) := by
    have hdm : Measurable fun x : ExitPair (around (win (ball c ε)) z) => restrictField (around (win (ball c η)) z) x.2 :=
      (N25_2.measurable_restrictField hle).comp measurable_snd
    refine (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun hR.1
      ((measurable_gr hp hVe.1 hVO hF).comp (fun _ hs => hs)))).2 ?_
    filter_upwards [hR.2, h3] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨g1, g2⟩ := N79_1Angle.moved_ac hq 0 hX hm hz h1 h2 (φ := fun w => w) (β := fun _ => 0) differentiableOn_id
    (injOn_id _) hs (fun _ _ => InnerProductSpace.harmonicAt_const 0)
  filter_upwards [ae_of_ae_map g1 (g2.ae_le h4)] with h hh
  rw [N27_3Fin.pullAdd_self hsub] at hh
  unfold discRay codeO
  rw [hh]

theorem reads_finish {U W : Window} {z : ℂ} {γ : Ray} {c : Curve} (h : Reads U z γ W c) : ∃ w, c.finish = pt w ∧ w ∉ points W := by
  obtain ⟨T, -, -, h1, h2, rfl⟩ := h
  refine ⟨_, ?_, h1⟩
  have h3 := h2.at_ti le_rfl
  have h4 : Trk.ti T T = 1 := by unfold Trk.ti; rw [sub_self, Real.exp_zero]
  rw [h4] at h3
  show (Curve.ofRaw h2.raw).finish = _
  rw [N4_3Rep.finish_ofRaw, ← h3]
  unfold ex
  rw [projIcc_right]
  rfl

/-- Two levels of a ray, and the stopped ray, are prefixes of one level. -/
theorem one_level {U W : Window} {z : ℂ} {γ : Ray} {p : Seed} (hr : Rg p (around U z) γ) {c : Curve} (h : Reads U z γ W c) (n : ℕ) :
    ∃ D : Curve, (Ray.geometry U z γ n).Prefix D ∧ c.Prefix D := by
  obtain ⟨T, ⟨n', hn'⟩, -, -, h2, rfl⟩ := h
  obtain ⟨a1, a2⟩ := trk_level hr z (n := n) le_rfl
  obtain ⟨b1, b2⟩ := trk_level hr z (n := n') le_rfl
  have e1 : Ray.geometry U z γ n = a1.crv := a2
  rcases le_total (Ray.endTime (around U z) γ n) (Ray.endTime (around U z) γ n') with hl | hl
  · exact ⟨b1.crv, e1 ▸ b1.pre hl, b1.pre hn'⟩
  · exact ⟨a1.crv, e1 ▸ a1.pre le_rfl, a1.pre (hn'.trans hl)⟩

/-- **A piece of a ray of the window, before the exit from `W`, is a piece of the ray stopped at the exit.** -/
theorem piece_disc {U W : Window} {z : ℂ} {γ : Ray} {p : Seed} (hr : Rg p (around U z) γ) {c : Curve} (h : Reads U z γ W c) {n : ℕ}
    {q q' : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ q') (h2 : q' ≤ 1) (hin : (Ray.geometry U z γ n).run '' Icc 0 q' ⊆ onSphere W) :
    ((Ray.geometry U z γ n).part q q').subarc c := by
  obtain ⟨D, ⟨s, hs, e1⟩, ⟨t, ht, e2⟩⟩ := one_level hr h n
  have mq : q ∈ 𝕀 := ⟨h0, h1.trans h2⟩
  have mq' : q' ∈ 𝕀 := ⟨h0.trans h1, h2⟩
  have hle : s * q' ≤ t := by
    by_contra hlt
    rw [not_le] at hlt
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with h3 | h3
      · rw [← h3, zero_mul] at hlt; exact absurd ht.1 (not_le.2 hlt)
      · exact h3
    obtain ⟨w, hw, hw'⟩ := reads_finish h
    have h3 : (Ray.geometry U z γ n).run (t / s) = pt w := by
      rw [← e1, N17_1Fin.part_run _ hs ⟨div_nonneg ht.1 hs0.le, (div_le_one hs0).2 (hlt.le.trans (mul_le_of_le_one_right hs0.le h2))⟩,
        mul_div_cancel₀ _ hs0.ne', ← hw, ← e2]
      show _ = (D.part 0 t).run 1
      rw [N17_1Fin.part_run _ ht ⟨zero_le_one, le_rfl⟩, mul_one]
    obtain ⟨w', h4, h5⟩ := hin ⟨t / s, ⟨div_nonneg ht.1 hs0.le, (div_le_iff₀ hs0).2 (by linarith [mul_comm s q'])⟩, h3⟩
    exact hw' (OnePoint.coe_injective h5 ▸ h4)
  have e3 : (Ray.geometry U z γ n).part q q' = D.part (s * q) (s * q') := by
    rw [← e1, N50_2Fin.TailE.part_part D hs mq mq']
  have hqq : s * q ≤ s * q' := mul_le_mul_of_nonneg_left h1 hs.1
  rw [e3]
  rcases ht.1.eq_or_lt with h3 | h3
  · have h4 : s * q' = 0 := le_antisymm (h3 ▸ hle) (mul_nonneg hs.1 mq'.1)
    have h5 : s * q = 0 := le_antisymm (h4 ▸ hqq) (mul_nonneg hs.1 mq.1)
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← e2, N50_2Fin.TailE.part_part D ht ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, mul_zero, h4, h5]
  · have m1 : s * q / t ∈ 𝕀 := ⟨div_nonneg (mul_nonneg hs.1 mq.1) h3.le, (div_le_one h3).2 (hqq.trans hle)⟩
    have m2 : s * q' / t ∈ 𝕀 := ⟨div_nonneg (mul_nonneg hs.1 mq'.1) h3.le, (div_le_one h3).2 hle⟩
    refine ⟨s * q / t, m1, s * q' / t, ⟨div_le_div_of_nonneg_right hqq h3.le, m2.2⟩, ?_⟩
    rw [← e2, N50_2Fin.TailE.part_part D ht m1 m2, mul_div_cancel₀ _ h3.ne', mul_div_cancel₀ _ h3.ne']

end IGBlueprint.Lib.N79_1Pos
