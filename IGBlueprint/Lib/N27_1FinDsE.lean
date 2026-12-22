import IGBlueprint.Lib.N27_1FinDsD
import IGBlueprint.Lib.N27_1Q11
import IGBlueprint.Lib.N27_1Q12
import IGBlueprint.Lib.N27_1Q13

/-!
# Node 27.1: the helpers near an isolated visit have an infinite sum of chances

`trials_top` is the trial lemma for one receiver. The receiver is a plane ray `e` up to the live time `q`
(`Reads`), the field given its past has a zero boundary law in the remaining domain `W`, with the bank values
`± lam k` of piece Q14, and the seeds `z' n` approach an isolated visit from the side `d`. If the ray from
`z' n` has the conditional law `κ n u` given the field `u`, then for almost every field the chances of the
trials, one for each seed, have an infinite sum. Nothing is assumed on the seed of the receiver or on the way
in which the law of the field given the past was found.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Q8 (psi psi_diff psi_inj psi_maps psi_im)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine)
open IGBlueprint.Lib.N22_1Fin (rayCode)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

theorem psi_I (w : ℂ) : psi w Complex.I = w := by
  unfold psi; rw [add_comm]; exact Complex.re_add_im w

/-- The seeds in the coordinate of the chart. -/
theorem exists_seats {r : ℝ} (hr : 0 < r) {φ : ℂ → ℂ} (hi : InjOn φ (halfDisk r)) {ζ : ℕ → ℂ}
    (h : ∀ ρ > 0, ∀ᶠ n in atTop, ζ n ∈ φ '' halfDisk ρ) :
    ∃ w : ℕ → ℂ, (∀ n, w n ∈ H) ∧ Tendsto w atTop (𝓝 0) ∧ ∀ᶠ n in atTop, w n ∈ halfDisk r ∧ φ (w n) = ζ n := by
  classical
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  let w : ℕ → ℂ := fun n => if hn : ζ n ∈ φ '' halfDisk r then hn.choose else Complex.I
  have hw : ∀ n, ζ n ∈ φ '' halfDisk r → w n ∈ halfDisk r ∧ φ (w n) = ζ n := fun n hn => by
    have : w n = hn.choose := dite_eq_left hn
    rw [this]; exact hn.choose_spec
  refine ⟨w, fun n => ?_, ?_, (h r hr).mono hw⟩
  · by_cases hn : ζ n ∈ φ '' halfDisk r
    · exact (hw n hn).1.1
    · have : w n = Complex.I := dite_eq_right hn
      rw [this]; exact hI
  · refine Metric.tendsto_nhds.2 fun ρ hρ => ?_
    filter_upwards [h r hr, h (min ρ r) (lt_min hρ hr)] with n h1 ⟨v, hv, hve⟩
    have h2 := hw n h1
    have h3 : v = w n := hi ⟨hv.1, ball_subset_ball (min_le_right _ _) hv.2⟩ h2.1 (hve.trans h2.2.symm)
    rw [← h3, dist_zero_right]
    exact (mem_ball_zero_iff.1 hv.2).trans_le (min_le_left _ _)

theorem cap_sc : IsSimplyConnected (halfDisk 2) := by
  have h1 : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hI : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  have : ContractibleSpace (halfDisk 2) := h1.contractibleSpace ⟨_, hI⟩
  exact (inferInstance : SimplyConnectedSpace (halfDisk 2))

variable {U : Window} {z : ℂ} {k θ : ℝ} {γ : Ray} {e : PlaneRay} {q s : ℝ} {d : Side}

/-- **The trial lemma for one receiver.** -/
theorem trials_top (hk : flowing k) (hp : (Seed.flow k 0 0).good) (hU : LQGMetric.ZBAdmissible U) (hUt : U ≠ ⊤)
    (hR : Reads U z γ e q) (he : N29_7Fin.Fine e) (hsq : s < q)
    (hs : (Passage.ray U z γ k θ).isolatedIn ((Passage.ray U z γ k θ).I ∩ Iic q) s) {z' : ℕ → ℂ}
    (happ : (Passage.ray U z γ k θ).approaching s d z') {W : Window} {m : ℂ → ℝ}
    (hW : points W = points U \ (Passage.ray U z γ k θ).earlier q) (hWz : LQGMetric.ZBAdmissible W)
    (hm : Harmonic (points W) m) (hbank : BankValue k z θ (Passage.ray U z γ k θ) W m e q)
    {μ : Measure (Fld U)} [IsProbabilityMeasure μ] (hμ : μ.map (restrictField W) = gffLaw W m)
    {κ : ℕ → Kernel (Fld U) RayStd} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, ∀ᵐ u ∂μ, (∀ᵐ c ∂κ n u, Fine (around U (z' n)) (decR c)) ∧
      ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
        (∀ w ∈ closure (points (cw b)), w + z' n ∈ points U) →
        (κ n u).map (fun c => rayCode (Ray.stop (around U (z' n)) (cw a) (decR c))) =
          rayKer hp (cw a) (cw b) (moveField (cw b) (z' n) (θ * chi k) u))
    {O : Set ℂ} (hO : IsOpen O) (hOU : closure O ⊆ points U) (hsO : (Passage.ray U z γ k θ).pos s ∈ O) :
    ∀ᵐ u ∂μ, ∑' n, κ n u {c | Fine (around U (z' n)) (decR c) ∧ ∀ γ₁, Reads U z γ₁ e q →
      (Passage.ray U z γ₁ k θ).trial (Passage.ray U (z' n) (decR c) k θ) k d q O} = ⊤ := by
  obtain ⟨hz', f, hf, hside⟩ := happ
  obtain ⟨r, φ, A, T, hB, hbc, hL, hval, hφO, hiso⟩ :=
    exists_chart hR he hsq hs hf hW hbank hO (subset_closure.trans hOU) hsO d
  obtain ⟨S, hS, hSL, hSp⟩ := N27_1Q12.exists_landing hk d
  have hpt : points (hCap 2) = halfDisk 2 := N27_1Q3.points_hCap _
  have hI2 : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  have hA : hCap 2 ≤ hWin := fun v hv => (hpt ▸ hv : v ∈ halfDisk 2).1
  have hAb : Bornology.IsBounded (points (hCap 2)) := by
    rw [hpt]; exact isBounded_ball.subset inter_subset_right
  obtain ⟨G, hG, hG1, hGp, hread⟩ := N27_1Q11.exists_reader hk hp (d.sign * lam k) hA (hpt ▸ hI2)
    (hpt ▸ cap_sc) hAb hS fun g hg => (hSL g hg).1
  have hpos : ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => d.sign * lam k) ≠ 0 :=
    (hSp.trans_le hGp).ne'
  -- the seats of the seeds
  have hzs : Tendsto (fun n => z' n - z) atTop (𝓝 (e.η s)) := by
    have := hz'.sub_const z
    rwa [hR.pos he hsq.le, add_sub_cancel_right] at this
  obtain ⟨w, hw, hw0, hwζ⟩ := exists_seats hbc.1 (φ := φ) (hB.inj.mono half_shd) (ζ := fun n => z' n - z)
    fun ρ hρ => by
      filter_upwards [hzs.eventually (hB.near ρ hρ), hside] with n h1 h2
      refine h1 ?_
      show d.sign * (f.F (z' n - z + z)).im < 0
      rwa [sub_add_cancel]
  have hWU : W ≤ U := fun v hv => by
    have h1 : v ∈ points W := hv
    rw [hW] at h1; exact h1.1
  obtain ⟨hsum, hlate⟩ := ae_sum_top hWU hWz hm hμ hbc hL (σ := chi k) (θ := θ) hval hA hAb hG hG1 hpos hw hw0
  -- the size of the late charts
  have hsmall : ∀ᶠ n in atTop, |(w n).re| + 2 * (w n).im < r := by
    have h1 : Tendsto (fun n => |(w n).re| + 2 * (w n).im) atTop (𝓝 0) := by
      have h2 := (((Complex.continuous_re.tendsto 0).comp hw0).abs).add
        (((Complex.continuous_im.tendsto 0).comp hw0).const_mul 2)
      simpa using h2
    exact h1.eventually_lt_const hbc.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlate.and hsmall).and hwζ)
  have hr2 : r / 2 ≤ r := by linarith [hbc.1]
  have main : ∀ n ≥ N, ∀ᵐ u ∂μ,
      G (coordField (hCap 2) (fun v => φ (psi (w n) v) + z) (fun v => A (psi (w n) v) (psi (w n) v) - θ) (chi k) u) ≤
        κ n u {c | Fine (around U (z' n)) (decR c) ∧ ∀ γ₁, Reads U z γ₁ e q →
          (Passage.ray U z γ₁ k θ).trial (Passage.ray U (z' n) (decR c) k θ) k d q O} := by
    intro n hn
    obtain ⟨⟨⟨hm1, hac⟩, hsm⟩, hwr, hwz⟩ := hN n hn
    have hm2 : MapsTo (psi (w n)) (points (hCap 2)) (halfDisk r) := hm1.mono_right (half_sub hr2)
    have hz1 : φ (psi (w n) Complex.I) + z = z' n := by rw [psi_I, hwz, sub_add_cancel]
    have him : 0 < (w n).im := hw n
    have hdp : ∀ v, HasDerivAt (psi (w n)) ((w n).im : ℂ) v := fun v => by
      have := ((hasDerivAt_id v).const_mul ((w n).im : ℂ)).add_const ((w n).re : ℂ)
      rw [mul_one] at this
      exact this
    have hlift : Lift (points (hCap 2)) (fun v => φ (psi (w n) v) + z) (fun v => A (psi (w n) v) (psi (w n) v)) := by
      refine ⟨hL.1.comp (psi_diff _ _).continuousOn hm2, fun v hv => ?_⟩
      have h1 := hL.2 _ (hm2 hv)
      have h2 : HasDerivAt (fun w => φ w + z) (deriv (fun w => φ w + z) (psi (w n) v)) (psi (w n) v) :=
        ((hbc.2.1.differentiableAt ((N27_1Q3.isOpen_hd r).mem_nhds (hm2 hv)))).hasDerivAt
      have h3 := (h2.comp v (hdp v)).deriv
      show ArgOf _ (deriv ((fun w => φ w + z) ∘ psi (w n)) v)
      rw [h3, mul_comm]
      exact N27_1Q13.argOf_pos_mul him h1
    have h1 := hread hU hUt (z := z' n) (θ := θ) (f := fun v => φ (psi (w n) v) + z)
      (α := fun v => A (psi (w n) v) (psi (w n) v)) (hbc.2.1.comp (psi_diff _ _) hm2)
      (hbc.2.2.1.comp (psi_inj (hw n) _) hm2) (fun v hv => hWU (hbc.2.2.2.1 (hm2 hv))) hz1 hlift (μ := μ) (K := κ n)
      ((hκ n).mono fun u hu => hu.1) (fun a b h0 hc hab hcl => (hκ n).mono fun u hu => hu.2 a b h0 hc hab
        fun v hv => by
          obtain ⟨v', hv', he'⟩ := hcl v hv
          rw [← he']; exact hWU (hbc.2.2.2.1 (hm2 hv'))) hac
    filter_upwards [h1, hκ n] with u hu hu'
    refine hu.trans (measure_mono_ae ?_)
    filter_upwards [hu'.1] with c hc ⟨g, hg, hsee⟩
    refine ⟨hc, fun γ₁ hγ₁ => ?_⟩
    have hsub : Ioo (-(|(w n).re| + 2 * (w n).im)) (|(w n).re| + 2 * (w n).im) ⊆ Ioo (-r) r :=
      Ioo_subset_Ioo (by linarith) hsm.le
    exact N27_1Q13.trial_of_landing hk hγ₁.fine hc (hSL g hg).1 he hγ₁.live hγ₁.log hf.1 hB him hsm
      (fun x hx => hiso x (hsub hx)) hO hOU (fun v hv => hφO v (half_shd (half_sub hsm.le hv)))
      (fun x hx => hφO _ (real_shd (hsub hx))) (hSL g hg).2 hsee
  have main' := ae_all_iff.2 fun n => main (n + N) (by omega)
  filter_upwards [hsum, main'] with u h1 h2
  refine top_le_iff.1 ?_
  rw [← (tsum_top_shift (fun n => hG1 _) N).2 h1]
  refine (ENNReal.tsum_le_tsum fun n => h2 n).trans ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) fun n =>
    κ n u {c | Fine (around U (z' n)) (decR c) ∧ ∀ γ₁, Reads U z γ₁ e q →
      (Passage.ray U z γ₁ k θ).trial (Passage.ray U (z' n) (decR c) k θ) k d q O}

end IGBlueprint.Lib.N27_1Fin
