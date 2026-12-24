import IGBlueprint.Lib.N79_1ForTx2
import IGBlueprint.Lib.N79_1ForPlr
import IGBlueprint.Lib.N79_1RulPstWay

/-!
# Node 79.1: from rays of the plane to rays of the disc, along a path with its own clock

`clauseAlong_of`: the join, for any chart `f` of the punctured disc, any plane line `η` and any clock `T`. The second line has the clock of `Carries`; the first
line is the case `T r = 1 + r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N79_1ChartClause
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N79_1ForP (FollowsR rLine half_of_near ofFun_on)

/-- **A window of the real clock is a window of the clock of the path.** -/
theorem exists_window {T : ℝ≥0 → ℝ} (hc : ContinuousOn T (Ioi 0)) (hm : StrictMonoOn T (Ioi 0)) {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (hd : 0 < d) :
    ∃ e > 0, ∀ a b : ℝ, a < T t → T t < b → T t - e < a → b < T t + e →
      ∃ a' b' : ℝ, 0 < a' ∧ a' < t ∧ (t : ℝ) < b' ∧ t - d < a' ∧ b' < t + d ∧
        ∀ g : ℝ → Sph, ContinuousOn g (Icc a b) →
          Curve.ofFun (fun u => g (T (a' + (b' - a') * u).toNNReal)) = Curve.ofFun fun u => g (a + (b - a) * u) := by
  have ht' : (0 : ℝ) < t := ht
  set d' : ℝ := min (d / 2) (t / 2) with hd'
  have hd0 : 0 < d' := lt_min (half_pos hd) (half_pos ht')
  have h1 : d' ≤ d / 2 := min_le_left _ _
  have h2 : d' ≤ t / 2 := min_le_right _ _
  set Tr : ℝ → ℝ := fun x => T x.toNNReal with hTr
  have hTc : ContinuousOn Tr (Ioi 0) := hc.comp continuous_real_toNNReal.continuousOn fun x hx => Real.toNNReal_pos.2 hx
  have hTm : StrictMonoOn Tr (Ioi 0) := fun x hx y hy hxy => hm (Real.toNNReal_pos.2 hx) (Real.toNNReal_pos.2 hy) ((Real.toNNReal_lt_toNNReal_iff hy).2 hxy)
  have hTt : Tr t = T t := by simp only [hTr, Real.toNNReal_coe]
  have p1 : (0 : ℝ) < t - d' := by linarith
  have p2 : (0 : ℝ) < t + d' := by linarith
  have l1 : Tr (t - d') < T t := hTt ▸ hTm p1 ht' (by linarith)
  have l2 : T t < Tr (t + d') := hTt ▸ hTm ht' p2 (by linarith)
  refine ⟨min (T t - Tr (t - d')) (Tr (t + d') - T t), lt_min (sub_pos.2 l1) (sub_pos.2 l2), fun a b ha hb hae hbe => ?_⟩
  have m1 := min_le_left (T t - Tr (t - d')) (Tr (t + d') - T t)
  have m2 := min_le_right (T t - Tr (t - d')) (Tr (t + d') - T t)
  obtain ⟨a', ha', ea⟩ := intermediate_value_Icc (show (t : ℝ) - d' ≤ t by linarith) (hTc.mono fun x hx => p1.trans_le hx.1)
    (show a ∈ Icc (Tr (t - d')) (Tr t) from ⟨by linarith, by rw [hTt]; exact ha.le⟩)
  obtain ⟨b', hb', eb⟩ := intermediate_value_Icc (show (t : ℝ) ≤ t + d' by linarith) (hTc.mono fun x hx => ht'.trans_le hx.1)
    (show b ∈ Icc (Tr t) (Tr (t + d')) from ⟨by rw [hTt]; exact hb.le, by linarith⟩)
  have a1 : a' < t := lt_of_le_of_ne ha'.2 fun h => by rw [h, hTt] at ea; exact ha.ne' ea
  have b1 : (t : ℝ) < b' := lt_of_le_of_ne hb'.1 fun h => by rw [← h, hTt] at eb; exact hb.ne eb
  have a0 : 0 < a' := p1.trans_le ha'.1
  refine ⟨a', b', a0, a1, b1, by linarith [ha'.1], by linarith [hb'.2], fun g hg => ?_⟩
  have hab : 0 < b - a := by linarith
  have hab' : 0 < b' - a' := by linarith
  set σ : ℝ → ℝ := fun u => (Tr (a' + (b' - a') * u) - a) / (b - a) with hσ
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, a' + (b' - a') * u ∈ Ioi (0 : ℝ) := fun u hu => by
    have := mul_nonneg hab'.le hu.1
    exact mem_Ioi.2 (by linarith)
  have key := N79_1RulPst.ofFun_time (G := fun u => g (a + (b - a) * u)) (hg.comp (by fun_prop) fun u hu => by
      constructor <;> nlinarith [hu.1, hu.2]) (σ := σ)
    (((hTc.comp (by fun_prop) hin).sub continuousOn_const).div_const _)
    (fun x hx y hy hxy => by
      refine div_le_div_of_nonneg_right (sub_le_sub_right (hTm.monotoneOn (hin x hx) (hin y hy) ?_) _) hab.le
      nlinarith)
    (by simp only [hσ, mul_zero, add_zero, ea, sub_self, zero_div]) (by
      simp only [hσ, mul_one, add_sub_cancel, eb]; exact div_self hab.ne')
  rw [← key]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  show g (Tr _) = g (a + (b - a) * ((Tr _ - a) / (b - a)))
  rw [mul_div_cancel₀ _ hab.ne', add_sub_cancel]

/-- **The join.** -/
theorem clauseAlong_of {q s : ℝ} {W : Angle} (hA : AllGen W) {f : ℂ → ℂ} (hfi : InjOn f (D \ {0})) {η : ℝ → ℂ} (hη : Continuous η)
    {T : ℝ≥0 → ℝ} (hTc : ContinuousOn T (Ioi 0)) (hTm : StrictMonoOn T (Ioi 0))
    (hl : ∀ r : ℝ≥0, 0 < r → radialTip W r ∈ D \ {0} → f (radialTip W r) = η (T r)) {R : ℕ} (hR : 0 < R) {U : Set ℂ} (hUo : IsOpen U)
    (hU : U ⊆ D \ {0}) {ℓ1 : ℂ → ℂ} (hd1 : ContinuousOn ℓ1 U) (e1 : ∀ u ∈ U, Complex.exp (ℓ1 u) = u / (f u / (R : ℂ))) (w : ℕ → ℂ)
    {t : ℝ≥0} (ht : 0 < t) (htU : radialTip W t ∈ U) {x₀ : ℂ} (hx₀ : x₀ = f (radialTip W t) / (R : ℂ)) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hB : ball x₀ ρ0 ⊆ (fun u => f u / (R : ℂ)) '' U) (hBD : ball x₀ ρ0 ⊆ D \ {0}) {φ' ψ : DiskField}
    (hψ : ∀ (c : ℂ) (ρ : ℝ), ball c ρ ⊆ ball x₀ ρ0 →
      pullAdd (win (ball c ρ)) id (fun ζ => s * argAt ((radialCoverTip W t).re - (ℓ1 (radialTip W t)).im) ζ) φ' = restrictField (win (ball c ρ)) ψ)
    (hfol : FollowsR q (ball x₀ ρ0) (fun n => w n / (R : ℂ)) (rLine η R) ψ (T t)) :
    ClauseAlong q s ((fun u => f u / (R : ℂ)) '' (D \ {0} ∩ U)) (fun n => if seedPts f w n ∈ U then f (seedPts f w n) / (R : ℂ) else 0)
      (fun r => f (radialTip W r) / (R : ℂ)) (fun r => (radialCoverTip W r).re - (ℓ1 (radialTip W r)).im) φ' t := by
  have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hUU : D \ {0} ∩ U = U := inter_eq_right.2 hU
  set θ : ℝ≥0 → ℝ := fun r => (radialCoverTip W r).re - (ℓ1 (radialTip W r)).im with hθ
  have e0 : RadSew.shiftW W 0 = W := N23_1Fin.shiftW_zero W
  have htip : Continuous (radialTip W) := e0 ▸ hA.tip 0
  have hnear : ∀ᶠ r in 𝓝 t, radialTip W r ∈ U ∧ 0 < r :=
    Filter.Eventually.and (htip.continuousAt.preimage_mem_nhds (hUo.mem_nhds htU)) (Ioi_mem_nhds ht)
  have hline : ∀ r : ℝ≥0, radialTip W r ∈ U → 0 < r → f (radialTip W r) / (R : ℂ) = rLine η R (T r) := fun r hr hr0 => by
    rw [hl r hr0 (hU hr)]; rfl
  have hpol : ∃ ρ : ℝ, 0 < ρ ∧ x₀ = ρ * Complex.exp (θ t * Complex.I) := by
    have hg : diskGenerated W t := e0 ▸ hA.gen 0 t
    have hc := N23_1.radialCoverTip_exp hA.cont hg
    have he := e1 _ htU
    have hu0 : radialTip W t ≠ 0 := (hU htU).2
    have hG : x₀ = radialTip W t * Complex.exp (-(ℓ1 (radialTip W t))) := by
      have hG0 : f (radialTip W t) / (R : ℂ) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at he
        exact Complex.exp_ne_zero _ he
      rw [Complex.exp_neg, he, hx₀]
      field_simp
    refine ⟨Real.exp (-(radialCoverTip W t).im - (ℓ1 (radialTip W t)).re), Real.exp_pos _, ?_⟩
    rw [hG]
    conv_lhs => arg 1; rw [← hc]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [hθ, Complex.mul_re, Complex.mul_im] <;> ring
  have hθc : ContinuousAt θ t := by
    have hc : ContinuousAt (fun r => (radialCoverTip W r).re) t := Complex.continuous_re.continuousAt.comp (continuous_coverTip hA).continuousAt
    have h1 : ContinuousAt (fun r => (ℓ1 (radialTip W r)).im) t :=
      Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (g := ℓ1) (hd1.continuousAt (hUo.mem_nhds htU)) htip.continuousAt)
    exact hc.sub h1
  intro N hN e he
  rw [hUU]
  change N ∈ 𝓝 (f (radialTip W t) / (R : ℂ)) at hN
  rw [← hx₀] at hN
  obtain ⟨ρv, hρv, hv⟩ := hpol
  have hx₀' : x₀ = rLine η R (T t) := hx₀.trans (hline t htU ht)
  -- a short time interval
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (hnear.and (Metric.tendsto_nhds.1 hθc.tendsto _ (lt_min (half_pos he) (show (0 : ℝ) < 1 / 4 by norm_num))))
  obtain ⟨e', he', hwin⟩ := exists_window hTc hTm ht (lt_min he hd)
  obtain ⟨n, c, δ, η', ε, a, b, hc, hδη, hηε, hcsub, hZ, hat, htb, hae, hbe, hsa⟩ :=
    hfol (N ∩ ball x₀ (ρv / 2)) (by rw [← hx₀']; exact inter_mem hN (ball_mem_nhds _ (half_pos hρv))) e' he'
  obtain ⟨a', b', ha0, hat', htb', hae', hbe', hcur⟩ := hwin a b hat htb hae hbe
  have hme : min e d ≤ e := min_le_left _ _
  have hmd : min e d ≤ d := min_le_right _ _
  have htime : ∀ r : ℝ, a' ≤ r → r ≤ b' → dist (r.toNNReal) t < d := by
    intro r har hrb
    have hr0 : 0 ≤ r := ha0.le.trans har
    rw [NNReal.dist_eq, Real.coe_toNNReal r hr0, abs_lt]
    constructor <;> linarith
  have haθ := (hball (htime a' le_rfl (hat'.trans htb').le)).2
  rw [Real.dist_eq] at haθ
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show θ t - min (e / 2) (1 / 4) < θ t + min (e / 2) (1 / 4) by
    have : 0 < min (e / 2) (1 / 4 : ℝ) := lt_min (half_pos he) (by norm_num)
    linarith)
  have hβt : |(β : ℝ) - θ t| < min (e / 2) (1 / 4) := by
    rw [abs_lt]; constructor <;> linarith
  have hmin1 : min (e / 2) (1 / 4 : ℝ) ≤ e / 2 := min_le_left _ _
  have hmin2 : min (e / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hβa : |(β : ℝ) - θ a'.toNNReal| < e := by
    have := abs_sub_le (β : ℝ) (θ t) (θ a'.toNNReal)
    rw [abs_sub_comm (θ t)] at this
    linarith
  have hhalf : ∀ ζ ∈ ball c (ε : ℝ), ∀ β' : ℝ, |β' - θ t| < 1 / 2 → 0 < (ζ * Complex.exp (-(β' : ℂ) * Complex.I)).re := by
    intro ζ hζ β' hβ'
    have h := (hcsub hζ).1.2
    rw [mem_ball, dist_eq_norm] at h
    exact half_of_near hρv hv h hβ'
  have hηsub : ball c (η' : ℝ) ⊆ ball c ε := ball_subset_ball (by exact_mod_cast hηε.le)
  have hηΩ : ball c (η' : ℝ) ⊆ ball x₀ ρ0 := hηsub.trans fun ζ h => (hcsub h).2
  have hδε : ball c (δ : ℝ) ⊆ ball c ε := ball_subset_ball (by exact_mod_cast (hδη.trans hηε).le)
  have hpts : (if seedPts f w n ∈ U then f (seedPts f w n) / (R : ℂ) else 0) = w n / (R : ℂ) := by
    obtain ⟨u, hu, huw⟩ := hB (hcsub (hδε hZ)).2
    have hfu : f u = w n := (div_left_inj' hR0).1 huw
    have himg : w n ∈ f '' (D \ {0}) := ⟨u, hU hu, hfu⟩
    have hinv : seedPts f w n = u := by
      unfold seedPts
      rw [if_pos himg, ← hfu]
      exact hfi.leftInvOn_invFunOn (hU hu)
    rw [hinv, if_pos hu, hfu]
  have hcurve : (Curve.ofFun fun u => pt (f (radialTip W (a' + (b' - a') * u).toNNReal) / (R : ℂ))) =
      Curve.ofFun fun u => pt (rLine η R (a + (b - a) * u)) := by
    rw [← hcur (fun x => pt (rLine η R x)) (OnePoint.continuous_coe.comp (hη.div_const _)).continuousOn]
    refine ofFun_on fun u h01 => ?_
    have hab : 0 ≤ b' - a' := by linarith
    have has : a' ≤ a' + (b' - a') * u := le_add_of_nonneg_right (mul_nonneg hab h01.1)
    have hsb : a' + (b' - a') * u ≤ b' := by
      have := mul_le_mul_of_nonneg_left h01.2 hab
      linarith
    have h := (hball (htime _ has hsb)).1
    exact congrArg pt (hline _ h.1 h.2)
  have hrayeq : ray q s β (win (ball c δ)) (win (ball c η')) (win (ball c ε)) (w n / (R : ℂ)) φ' =
      ray q 0 0 (win (ball c δ)) (win (ball c η')) (win (ball c ε)) (w n / (R : ℂ)) ψ := by
    have hsubD : points (win (ball c (η' : ℝ))) ⊆ points dWin := by
      rw [N79_1.points_disc]
      intro ζ h
      exact (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).interior_eq.symm.subset (hBD (hηΩ h)).1
    have hfield : pullAdd (win (ball c (η' : ℝ))) id (fun ζ => s * argAt β ζ) φ' =
        pullAdd (win (ball c (η' : ℝ))) id (fun ζ => 0 * argAt 0 ζ) ψ := by
      have hr : pullAdd (win (ball c (η' : ℝ))) id (fun ζ => 0 * argAt 0 ζ) ψ = restrictField (win (ball c (η' : ℝ))) ψ :=
        N27_5.pullAdd_id_gen (U := dWin) hsubD (fun ζ => 0 * argAt 0 ζ) (fun _ => zero_mul _) ψ
      rw [hr, ← hψ c η' hηΩ]
      refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun ζ h => ?_) φ'
      rw [N79_1.points_disc] at h
      change s * argAt β ζ = s * argAt (θ t) ζ
      rw [N79_1ForP.argAt_eq (hhalf ζ (hηsub h) β (by linarith)) (hhalf ζ (hηsub h) (θ t) (by simp)) (by linarith)]
    unfold ray
    rw [hfield]
  refine ⟨n, c, δ, η', ε, β, a', b', hc, hδη, hηε, fun ζ h => ⟨(hcsub h).1.1, hB (hcsub h).2⟩, ?_, ha0, hat', htb',
    by linarith, by linarith, hβa, fun ζ h => hhalf ζ h β (by linarith), ?_⟩
  · simp only [hpts]; exact hZ
  · simp only [hpts]; rw [hcurve, hrayeq]; exact hsa

end IGBlueprint.Lib.N79_1For
