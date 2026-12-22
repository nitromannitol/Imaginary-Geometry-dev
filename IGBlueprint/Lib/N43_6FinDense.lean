import IGBlueprint.Lib.N43_6FinDefs
import IGBlueprint.Lib.N27_1FinDsE
import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.Lib.N25_6FinRay

/-!
# Node 43.6: landings of a dense list from the steps

`denseStep_of`: `DenseStep` from `TrialStep`, `CodesStep` and `SeeStep`. The seeds which go to the middle of the interval see
the wall at the scale of their height. The chances of a landing at these scales, given the field, have an infinite sum
(`N27_1Fin.ae_sum_top`), and a chance which is not zero is a landing, because the ray is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Q8 (psi psi_diff psi_inj)
open IGBlueprint.Lib.N27_1Fin (Sees)
open IGBlueprint.Lib.N22_1Fin (rayCode)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_encR decR_encR)

theorem restrict_self (h : HField) : restrictField hWin h = h := N25_2.fld_ext fun φ => by
  rw [N2_3R.restrictField_apply le_rfl]
  exact congrArg h (N2_3.asTest_self φ)

theorem real_not_mem (x : ℝ) : (x : ℂ) ∉ points hWin := fun h => lt_irrefl (0 : ℝ) (by simpa using (show 0 < (x : ℂ).im from h))

/-- The shift is a chart of the half-plane at a real point. -/
theorem shift_chart (x₀ : ℝ) {r : ℝ} (hr : 0 < r) : bankChart (points hWin) r fun v => v + (x₀ : ℂ) := by
  refine ⟨hr, (differentiable_id.add_const _).differentiableOn, (add_left_injective _).injOn, fun v hv => ?_, fun x _ L hL hc => ?_⟩
  · show 0 < (v + (x₀ : ℂ)).im
    have h1 : 0 < v.im := hv.1
    simpa using h1
  · have h1 : (x : ℂ) + (x₀ : ℂ) ∉ L := fun h => real_not_mem (x + x₀) (by have := hL h; push_cast; exact this)
    have h2 : Tendsto (fun w : ℂ => w + (x₀ : ℂ)) (𝓝[halfDisk r] (x : ℂ)) (𝓝 ((x : ℂ) + x₀)) :=
      ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    exact h2.eventually (hc.isClosed.isOpen_compl.mem_nhds h1)

theorem argOf_one : ArgOf 0 (1 : ℂ) := by
  refine ⟨one_ne_zero, ?_⟩
  simp [cis]

/-- **Landings of a dense list, from the steps.** -/
theorem denseStep_of (hT : TrialStep) (hC : CodesStep) (hS : SeeStep) : DenseStep := by
  intro k θ b d ρ p q z hk hb hρ hpq hdis hval hz
  have hp := PlaneTurn.flow_good hk
  obtain ⟨hHG, hHt, -, -⟩ := N43_1Fin.half_greenian
  have hbm := N25_6Fin.mean_spec hb
  have hPl : IsProbabilityMeasure b.law := N43_2Fin.isProb_law hk hb
  set x₀ : ℝ := (p + q) / 2 with hx₀
  set r : ℝ := (q - p) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hsub : ∀ x : ℝ, |x - x₀| < r → x ∈ Ioo p q := fun x hx => by
    have := abs_lt.1 hx
    rw [hx₀, hr] at this
    constructor <;> linarith [this.1, this.2]
  -- the seeds
  obtain ⟨y, hy, hyl⟩ := mem_closure_iff_seq_limit.1 (show (x₀ : ℂ) ∈ closure (range z) from
    closure_minimal hz.2 isClosed_closure (by
      rw [show closure (points hWin) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp))
  choose i hi using hy
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  let w : ℕ → ℂ := fun n => z (i n) - x₀
  have hw : ∀ n, w n ∈ H := fun n => by
    show 0 < (z (i n) - (x₀ : ℂ)).im
    have h1 : 0 < (z (i n)).im := hzH _
    simpa using h1
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h1 := hyl.sub_const (x₀ : ℂ)
    rw [sub_self] at h1
    exact h1.congr fun n => by rw [← hi n]
  -- the model event
  obtain ⟨S, hSa, hSL, hSp⟩ := hT k ρ d hk hρ
  have hpt : points (hCap 2) = halfDisk 2 := N27_1Q3.points_hCap _
  have hI2 : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  have hA : hCap 2 ≤ hWin := fun v hv => (hpt ▸ hv : v ∈ halfDisk 2).1
  have hAb : Bornology.IsBounded (points (hCap 2)) := by
    rw [hpt]; exact isBounded_ball.subset inter_subset_right
  obtain ⟨G, hG, hG1, hGp, hread⟩ := N27_1Q11.exists_reader hk hp (wallH k d ρ) hA (hpt ▸ hI2)
    (hpt ▸ N27_1Fin.cap_sc) hAb hSa fun g hg => (hSL g hg).1
  have hpos : ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => wallH k d ρ) ≠ 0 := (hSp.trans_le hGp).ne'
  -- the boundary values in the chart
  have hτ : Lift (halfDisk r) (fun v => v + (x₀ : ℂ)) fun _ => 0 := by
    refine ⟨continuousOn_const, fun v _ => ?_⟩
    rw [deriv_add_const, deriv_id'']; exact argOf_one
  have hbd : ∀ x ∈ Ioo (-r) r, Tendsto (fun v : ℂ => b.mean (v + x₀) - chi k * (0 - θ)) (𝓝[halfDisk r] (x : ℂ))
      (𝓝 (wallH k d ρ)) := by
    intro x hx
    have hxI : x + x₀ ∈ Ioo p q := hsub _ (by rw [add_sub_cancel_right]; exact abs_lt.2 hx)
    have h1 := hbm.2.2 (x + x₀) (disjoint_left.1 hdis hxI)
    have h2 : Tendsto (fun v : ℂ => v + (x₀ : ℂ)) (𝓝[halfDisk r] (x : ℂ)) (𝓝[H] ((x + x₀ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((continuous_id.add (continuous_const (y := (x₀ : ℂ)))).tendsto (x : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := halfDisk r))
        push_cast; exact this
      · filter_upwards [self_mem_nhdsWithin] with v hv using (shift_chart x₀ hr0).2.2.2.1 hv
    have h3 := (h1.comp h2).sub_const (chi k * (0 - θ))
    rw [show b.value (x + x₀) - chi k * (0 - θ) = wallH k d ρ by rw [← hval _ hxI]; ring] at h3
    exact h3
  obtain ⟨hsum, hlate⟩ := N27_1Fin.ae_sum_top (μ := b.law) (le_refl hWin) hHG.2 hbm.1
    (by rw [show (restrictField hWin : HField → HField) = id from funext restrict_self, Measure.map_id]; rfl)
    (shift_chart x₀ hr0) hτ (σ := chi k) (θ := θ) hbd hA hAb hG hG1 hpos hw hw0
  have hsmall : ∀ᶠ n in atTop, |(w n).re| + 2 * (w n).im < r := by
    have h1 : Tendsto (fun n => |(w n).re| + 2 * (w n).im) atTop (𝓝 0) := by
      have h2 := (((Complex.continuous_re.tendsto 0).comp hw0).abs).add
        (((Complex.continuous_im.tendsto 0).comp hw0).const_mul 2)
      simpa using h2
    exact h1.eventually_lt_const hr0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlate.and hsmall)
  -- the ray of a seed as a kernel
  let F : ℕ → HField → Ray := fun n => halfRay k θ b (z (i n))
  have hF : ∀ n, Measurable (F n) := fun n => (N43_2Fin.version hk hb (hzH _)).1
  let κ : ℕ → Kernel HField RayStd := fun n => Kernel.deterministic (fun u => encR (F n u)) (measurable_encR.comp (hF n))
  have hκ : ∀ n u, κ n u = Measure.dirac (encR (F n u)) := fun n u => Kernel.deterministic_apply _ u
  have hcod := fun n => hC k θ b (z (i n)) hp hk hb (hzH _)
  have hMS : MeasurableSingletonClass RayStd := inferInstance
  have main : ∀ n ≥ N, ∀ᵐ u ∂b.law,
      G (coordField (hCap 2) (fun v => psi (w n) v + x₀) (fun _ => 0 - θ) (chi k) u) ≤
        κ n u {s | ∃ g ∈ S, Sees k hWin (z (i n)) θ (hCap 2) (fun v => psi (w n) v + x₀) (fun _ => 0) g (decR s)} := by
    intro n hn
    obtain ⟨⟨hm1, hac⟩, -⟩ := hN n hn
    have hm2 : MapsTo (psi (w n)) (points (hCap 2)) (halfDisk r) := hm1.mono_right fun v hv =>
      ⟨hv.1, ball_subset_ball (by linarith) hv.2⟩
    have hz1 : psi (w n) Complex.I + x₀ = z (i n) := by rw [N27_1Fin.psi_I]; exact sub_add_cancel _ _
    have him : 0 < (w n).im := hw n
    have hlift : Lift (points (hCap 2)) (fun v => psi (w n) v + (x₀ : ℂ)) fun _ => 0 := by
      refine ⟨continuousOn_const, fun v _ => ?_⟩
      have h1 : HasDerivAt (fun v => psi (w n) v + (x₀ : ℂ)) ((w n).im : ℂ) v := by
        have := (((hasDerivAt_id v).const_mul ((w n).im : ℂ)).add_const ((w n).re : ℂ)).add_const (x₀ : ℂ)
        rw [mul_one] at this
        exact this
      rw [h1.deriv]; exact N27_1Fin.argOf_zero_of_pos him
    refine hread hHG.2 hHt (z := z (i n)) (θ := θ) (f := fun v => psi (w n) v + (x₀ : ℂ)) (α := fun _ => 0)
      ((psi_diff _ _).add_const _) (fun a ha c hc h => psi_inj (hw n) _ ha hc (add_right_cancel h))
      (fun v hv => (shift_chart x₀ hr0).2.2.2.1 (hm2 hv)) hz1 hlift (μ := b.law) (K := κ n) ?_ ?_ hac
    · filter_upwards [hcod n] with u hu
      rw [hκ, ae_dirac_eq]
      show Fine _ (decR (encR (F n u)))
      rw [decR_encR hu.2.1]; exact hu.1
    · intro a c h0 hc hab hcl
      filter_upwards [hcod n] with u hu
      rw [hκ, Measure.map_dirac]
      show Measure.dirac (rayCode (Ray.stop _ _ (decR (encR (F n u))))) = _
      rw [decR_encR hu.2.1]
      exact hu.2.2 a c h0 hc hab fun v hv => by
        obtain ⟨v', hv', he⟩ := hcl v hv
        rw [← he]; exact (shift_chart x₀ hr0).2.2.2.1 (hm2 hv')
  have main' := ae_all_iff.2 fun n => main (n + N) (by omega)
  filter_upwards [hsum, main', ae_all_iff.2 hcod] with u h1 h2 h3
  have h4 := (N27_1Fin.tsum_top_shift (fun n => hG1 _) N).2 h1
  obtain ⟨n, hn⟩ : ∃ n, G (coordField (hCap 2) (fun v => psi (w (n + N)) v + x₀) (fun _ => 0 - θ) (chi k) u) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [ENNReal.tsum_eq_zero.2 hcon] at h4
    exact ENNReal.zero_ne_top h4
  have h5 : κ (n + N) u _ ≠ 0 := fun h => hn (le_zero_iff.1 (h ▸ h2 n))
  rw [hκ, Measure.dirac_apply] at h5
  obtain ⟨g, hg, hsee⟩ := mem_of_indicator_ne_zero h5
  rw [decR_encR (h3 _).2.1] at hsee
  obtain ⟨x, hx, hl⟩ := hS k θ d x₀ (w (n + N)) (z (i (n + N))) g (F (n + N) u) hk (hw _) (hzH _) (hSL g hg).1 (hSL g hg).2
    (h3 _).1 hsee
  exact ⟨i (n + N), x, hsub x (hx.trans_lt (hN _ (by omega)).2), hl⟩

end IGBlueprint.Lib.N43_6Fin
