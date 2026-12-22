import IGBlueprint.Lib.N27_3_MeanDefs
import IGBlueprint.Lib.N27_3ArmOwn
import IGBlueprint.Lib.N27_3MeanChart
import IGBlueprint.Lib.N27_1_WallDisk
import IGBlueprint.Lib.N25_6ArbitraryAimedPhase
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N27_5BankValue

/-!
Every flank point lies under one of the listed nests: a countable choice of opening, nest, stage
and half disk satisfying `MeanGood`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N21_3 (jCoord_mem)
open IGBlueprint.Lib.N25_6 (exteriorPhase)
open IGBlueprint.Lib.N30_2Around (points_around)

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The angle of the derivative of the wall coordinate, from the angle of the flank phase. -/
theorem mean_theta {b : PlaneRay} {s : ℝ} (hrec : reciprocalDisk (b.trace s) s (b.inv s))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f H) (hfm : MapsTo f H (b.exterior s))
    {δ θ : ℂ → ℝ} (hδc : ContinuousOn δ H) (hδ : ∀ w ∈ H, ArgOf (δ w) (b.jCoord s (f w)))
    (hlift : Lift H f (fun w => exteriorPhase b s (f w) - 2 * δ w + θ w))
    (hj : ∀ w ∈ H, DifferentiableAt ℂ (b.jCoord s) (f w))
    (hg : ∀ w ∈ H, deriv (b.jCoord s ∘ f) w ≠ 0) :
    ContinuousOn θ H ∧ ∀ w ∈ H, ArgOf (θ w) (deriv (b.jCoord s ∘ f) w) := by
  constructor
  · have h1 : ContinuousOn (fun w => exteriorPhase b s (f w)) H :=
      (IGBlueprint.Lib.N25_6.continuousOn_exteriorPhase hrec).comp hfd.continuousOn hfm
    refine ((hlift.1.sub h1).add (hδc.const_mul 2)).congr fun w _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · intro w hw
    have hfd' : DifferentiableAt ℂ f w := hfd.differentiableAt (isOpen_halfPlane.mem_nhds hw)
    have hder : deriv (b.jCoord s ∘ f) w = deriv (b.jCoord s) (f w) * deriv f w :=
      deriv_comp w (hj w hw) hfd'
    set J := b.jCoord s (f w) with hJ
    set J' := deriv (b.jCoord s) (f w) with hJ'
    set F' := deriv f w with hF'
    have h0 : deriv (b.jCoord s ∘ f) w ≠ 0 := hg w hw
    have hJ'0 : J' ≠ 0 := fun h => h0 (by rw [hder, h, zero_mul])
    have h1 := IGBlueprint.Lib.N25_6.exteriorPhase_arg hrec (hfm hw)
    have h2 := hδ w hw
    have h3 := hlift.2 w hw
    rw [← hJ, ← hJ'] at h1
    rw [← hJ] at h2
    rw [← hF'] at h3
    set P := exteriorPhase b s (f w) with hP
    have hJ0 : J ≠ 0 := h2.1
    have hF0 : F' ≠ 0 := h3.1
    refine ⟨h0, ?_⟩
    rw [hder]
    have e : cis (θ w) = cis (P - 2 * δ w + θ w) * (cis P)⁻¹ * (cis (δ w)) ^ 2 := by
      unfold cis
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have u1 : cis (P - 2 * δ w + θ w) = F' / (‖F'‖ : ℂ) := by
      rw [eq_div_iff (by exact_mod_cast (norm_ne_zero_iff.2 hF0)), mul_comm]
      exact h3.2.symm
    have u2 : cis P = J ^ 2 / J' / (‖J ^ 2 / J'‖ : ℂ) := by
      rw [eq_div_iff (by exact_mod_cast (norm_ne_zero_iff.2 h1.1)), mul_comm]
      exact h1.2.symm
    have u3 : cis (δ w) = J / (‖J‖ : ℂ) := by
      rw [eq_div_iff (by exact_mod_cast (norm_ne_zero_iff.2 hJ0)), mul_comm]
      exact h2.2.symm
    rw [e, u1, u2, u3, norm_mul, norm_div, norm_pow]
    have n1 : (‖J‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hJ0)
    have n2 : (‖J'‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hJ'0)
    have n3 : (‖F'‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hF0)
    push_cast
    field_simp

theorem mean_point (hk : flowing k) (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ)
    (F : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℂ) (A : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℝ)
    (hch : ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ (i : Fin 2) (n : ℚ × ℚ) (r₀ x₀ : ℝ), 0 < (n.2 : ℝ) → ∀ ρ' : ℝ,
          LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) ρ' →
          let b := γ x i (c i).2
          let o : Opening := ⟨b.lifted (Seed.flow k 0 0).ρ ((c i).1), ⟨n.1, n.2⟩, r₀, x₀⟩
          ∀ (r : ℝ) (q : ℂ → ℂ), 0 < r → CollarMap q r →
            EqOn q (o.inv ∘ b.jCoord ((c i).1) ∘
              fun w => K.m (R x, (spot sw i : ℂ) + w) - z i) H →
            EqOn (F i n (R x)) (invFunOn q H) (q '' H) ∧
            Lift (q '' H) (F i n (R x)) (A i n (R x)) ∧
            Tendsto (A i n (R x)) (𝓝[q '' H] 0) (𝓝 0)) :
    ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ i, ∀ t ∈ Ioo (-(ρ' i)) (ρ' i),
            ∃ n : ℚ × ℚ, ∃ N ∈ listedNests, ∃ m : ℕ, ∃ r₀ x₀ x1 r1 : ℚ,
              MeanGood k d z γ c R K F A i (j i) (ρ' i) n N m r₀ x₀ x1 r1 x t := by
  filter_upwards [hch, arm_rays d P z θ h γ hF] with x hx hrays hreg htime hR hTip hOrd ρ' hfl
    i t ht
  obtain ⟨hflank, -⟩ := hfl i
  have hflank' := hflank
  obtain ⟨hρ0, -, hfd, hfi, hfm, hflim, o₀, ho₀, hv₀, -, hrec, hjlim, δ, θf, hδc, hδ, hδ0, hθ0,
    hlift, -, hmeanlim⟩ := hflank'
  have htρ : |t| < ρ' i := abs_lt.2 ht
  have hX0 : (γ x i (c i).2).X ((c i).1 : ℝ) ∈ Ioo 0 (2 * π) :=
    (hrays i (c i).2).2 (c i).1 (htime i)
  set f : ℂ → ℂ := fun w => K.m (R x, (spot sw i : ℂ) + w) - z i with hfdef
  set g : ℂ → ℂ := (γ x i (c i).2).jCoord ((c i).1 : ℝ) ∘ f with hgdef
  obtain ⟨hgd, hgi, hg0, hgm⟩ := IGBlueprint.Lib.N27_1.WallDisk hrec hfd hfi hfm
  rw [← hgdef] at hgd hgi hg0 hgm
  have hglim : ∀ t : ℝ, |t| < ρ' i → Tendsto (fun w => ‖g w‖) (𝓝[H] (t : ℂ)) (𝓝 1) := by
    intro u hu
    obtain ⟨p, hp, hp'⟩ := hflim u (abs_lt.1 hu)
    refine IGBlueprint.Lib.N25_6.reciprocal_norm_limit (e := γ x i (c i).2) (s := ((c i).1 : ℝ))
      hrec (f := f) (y := pt p) (mem_image_of_mem pt hp) ?_
      ((OnePoint.continuous_coe.tendsto p).comp hp')
    filter_upwards [self_mem_nhdsWithin] with w hw using hfm hw
  have hgc : Tendsto g (𝓝[H] (0 : ℂ)) (𝓝 (cis (-((γ x i (c i).2).U ((c i).1 : ℝ))))) := by
    have h1 := hjlim
    rw [ho₀] at h1
    exact h1
  have hjd : ∀ w ∈ H, DifferentiableAt ℂ ((γ x i (c i).2).jCoord ((c i).1 : ℝ)) (f w) :=
    fun w hw => (IGBlueprint.Lib.N21_3.hasDerivAt_jCoord hrec (hfm hw)).differentiableAt
  have hgder : ∀ w ∈ H, deriv g w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_halfPlane hgd hgi hw
  obtain ⟨hθc, hθ⟩ := mean_theta hrec hfd hfm hδc hδ hlift hjd hgder
  rw [← hgdef] at hθ
  obtain ⟨G, Δ, hGd, hEq, hlow, hGi, hder, hΔ0, hΔm, -, hGΔ, hwind, hphase⟩ :=
    flank_data hρ0 hgd hgi hgm hg0 hglim hgc hδc hθc hδ hθ hδ0 hθ0
  set U : ℝ := (γ x i (c i).2).U ((c i).1 : ℝ) with hUdef
  set X : ℝ := (γ x i (c i).2).X ((c i).1 : ℝ) with hXdef
  have h0m : (0 : ℝ) ∈ Ioo (-(ρ' i)) (ρ' i) := ⟨neg_lt_zero.2 hρ0, hρ0⟩
  have h0abs : |(0 : ℝ)| < ρ' i := by rwa [abs_zero]
  have hG00 : G 0 = cis (-U) := by
    have h1 := hGΔ 0 h0abs
    rw [hΔ0] at h1
    simpa using h1
  have hρs : -2 < (Seed.flow k 0 0).ρ := by
    simp only [Seed.flow, mul_zero, zero_div, add_zero]
    linarith [hk.2]
  have hmarkfree : (Seed.flow k 0 0).ρ ≠ 0 → ∀ u : ℝ, |u| < ρ' i → G u ≠ cis (-(U + X)) := by
    intro hρne
    have hsr : (Seed.flow k 0 0).r = fullTurn * chi (Seed.flow k 0 0).q := by
      have hP := (div_eq_iff (IGBlueprint.Lib.N4_3.lam_pos hk.1).ne').1
        (IGBlueprint.Lib.N4_3.period_div_lam hk.1)
      unfold Seed.flow Seed.r
      simp only [mul_zero, zero_div, add_zero]
      change (2 - k + 2) * lam k = fullTurn * chi k
      rw [show 2 - k + 2 = 4 - k by ring, ← hP]
      rfl
    refine mean_mark_free (p := Seed.flow k 0 0) (U := U) (X := X) (l0 := -lam k) (l1 := lam k)
      ⟨hk.1, hρs⟩ hsr hρne hX0 hρ0 hΔ0 hΔm hwind hGΔ ?_
    intro u hu hu0 hub
    have huabs : |u| < ρ' i := abs_lt.2 hu
    haveI := neBot_nhdsWithin_H u
    have h1 := hmeanlim u hu hu0
    have hGnorm : ‖G u‖ = 1 := by rw [hGΔ u huabs, norm_cis']
    have hub0 : (u : ℂ) ∈ ball (0 : ℂ) (ρ' i) := by
      rwa [mem_ball_zero_iff, Complex.norm_real]
    have hGa : G u ≠ cis (-U) := by
      intro he
      have h2 := hGi (x₁ := (u : ℂ)) ⟨hub0, (Complex.ofReal_im u).ge⟩ (x₂ := 0)
        ⟨mem_ball_self hρ0, le_refl (0 : ℝ)⟩ (he.trans hG00.symm)
      exact hu0 (by exact_mod_cast h2)
    have hcont : ContinuousAt
        (((γ x i (c i).2).lifted (Seed.flow k 0 0).ρ ((c i).1 : ℝ)).harmonic
          (Seed.flow k 0 0).q (Seed.flow k 0 0).C) (G u) := by
      refine IGBlueprint.Lib.N27_5.harmonic_continuousAt _ _ _ hGnorm.le hGa fun l => ?_
      have hl : l = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 l.isLt)
      subst hl
      exact hub
    have hgG : Tendsto g (𝓝[H] (u : ℂ)) (𝓝 (G u)) := by
      have h2 : ContinuousAt G u :=
        (hGd.differentiableAt (isOpen_ball.mem_nhds hub0)).continuousAt
      refine (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hub0)] with w hw hwb using hEq ⟨hwb, hw⟩
    have h3 := (hcont.tendsto.comp hgG).add ((hphase u huabs).const_mul (chi k))
    have h4 : Tendsto (fun w => (γ x i (c i).2).mean (Seed.flow k 0 0) ((c i).1 : ℝ) (f w) -
        chi k * (exteriorPhase (γ x i (c i).2) ((c i).1 : ℝ) (f w) - 2 * δ w + θf w))
        (𝓝[H] (u : ℂ)) (𝓝 ((((γ x i (c i).2).lifted (Seed.flow k 0 0).ρ
          ((c i).1 : ℝ)).harmonic (Seed.flow k 0 0).q (Seed.flow k 0 0).C) (G u)
          + chi k * (Δ u - π / 2))) := by
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hm : (γ x i (c i).2).mean (Seed.flow k 0 0) ((c i).1 : ℝ) (f w) =
          (γ x i (c i).2).extMean (Seed.flow k 0 0) ((c i).1 : ℝ) (f w) := by
        unfold PlaneRay.mean
        rw [if_pos (hfm hw)]
      rw [hm]
      unfold PlaneRay.extMean
      rw [IGBlueprint.Lib.N25_6.flow_chartTerm_eq k hk.1]
      simp only [Function.comp_apply, hgdef]
      ring
    exact tendsto_nhds_unique h4 h1
  obtain ⟨r, htr, hrρ⟩ : ∃ r : ℝ, |t| < r ∧ r < ρ' i :=
    ⟨(|t| + ρ' i) / 2, by linarith, by linarith⟩
  have hr : 0 < r := (abs_nonneg t).trans_lt htr
  have hmem : ∀ u : ℝ, |u| ≤ r → u ∈ Ioo (-(ρ' i)) (ρ' i) := fun u hu =>
    abs_lt.1 (hu.trans_lt hrρ)
  have hrm : r ∈ Ioo (-(ρ' i)) (ρ' i) := hmem r (abs_of_pos hr).le
  have hnrm : -r ∈ Ioo (-(ρ' i)) (ρ' i) := hmem (-r) (by rw [abs_neg, abs_of_pos hr])
  have hft : fullTurn = 2 * π := rfl
  have hΔr : -U < Δ r := hΔ0 ▸ hΔm h0m hrm hr
  have hΔnr : Δ (-r) < -U := hΔ0 ▸ hΔm hnrm h0m (neg_lt_zero.2 hr)
  have hw1 : Δ r - Δ (-r) < 2 * π := hwind _ hnrm _ hrm
  have hlo : 0 ≤ Δ r + U := by linarith
  have hhi : 2 * π + (Δ (-r) + U) ≤ fullTurn := by rw [hft]; linarith
  have hlh : Δ r + U < 2 * π + (Δ (-r) + U) := by linarith
  obtain ⟨n, r₀, x₀, hn⟩ := mean_opening (U := U) (X := X) (κ := (Seed.flow k 0 0).ρ)
    hX0 hlo hhi hlh
  obtain ⟨o, hodef⟩ : ∃ o : Opening, o = ⟨(γ x i (c i).2).lifted (Seed.flow k 0 0).ρ
      ((c i).1 : ℝ), ⟨n.1, n.2⟩, (r₀ : ℝ), (x₀ : ℝ)⟩ := ⟨_, rfl⟩
  have hn' : 0 < o.z.im ∧ o.unforced ∧ (o.a.legal → o.valid) ∧
      ∃ y ∈ Ioo (Δ r + U) (2 * π + (Δ (-r) + U)), y ≠ fullTurn - X ∧
        o.poleImage = cis (y - U) := by rw [hodef]; exact hn
  obtain ⟨hz, hou, hovf, y, hy, -, hop⟩ := hn'
  have hoa : o.a = (γ x i (c i).2).lifted (Seed.flow k 0 0).ρ ((c i).1 : ℝ) := by rw [hodef]
  have hov : o.valid := hovf (by rw [hoa, ← ho₀]; exact hv₀.1)
  have hpr : ∀ u : ℝ, |u| < r → G u ≠ o.poleImage := by
    intro u hu he
    have huρ : |u| < ρ' i := hu.trans hrρ
    have hum : u ∈ Ioo (-(ρ' i)) (ρ' i) := abs_lt.1 huρ
    obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
    have h1 := hΔm hum hrm hu2
    have h2 := hΔm hnrm hum hu1
    have hcis : cis (Δ u + U) = cis y := by
      have h3 : cis (Δ u) = cis (y - U) := by rw [← hGΔ u huρ, he, hop]
      obtain ⟨m, hm⟩ := cis_eq_cis.1 h3
      exact cis_eq_cis.2 ⟨m, by rw [hm]; ring⟩
    rcases lt_or_ge u 0 with hneg | hpos
    · have h3 : Δ u < -U := hΔ0 ▸ hΔm hum h0m hneg
      have hcis' : cis (Δ u + U) = cis (y - 2 * π) := by
        rw [hcis]
        exact cis_eq_cis.2 ⟨1, by push_cast; ring⟩
      have := cis_inj_of_mem hcis' (by linarith [hy.1]) (by linarith [hy.2])
      linarith [hy.2]
    · have h3 : -U ≤ Δ u := by
        rcases hpos.eq_or_lt with h | h
        · rw [← h, hΔ0]
        · exact (hΔ0 ▸ hΔm h0m hum h).le
      have := cis_inj_of_mem hcis (by linarith [hy.1]) (by linarith [hy.2])
      linarith [hy.1]
  have hGn : ∀ u : ℝ, |u| < ρ' i → ‖G u‖ = 1 := fun u hu => by rw [hGΔ u hu, norm_cis']
  have hG0 : G 0 = cis o.a.w := by
    rw [hG00, hoa]
    rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun w => o.inv (if w ∈ H then g w else G w) := ⟨_, rfl⟩
  obtain ⟨hq, hfq, hqG⟩ := mean_collar o hz hr hrρ hgd hgi hgm hGd hEq hlow hGi hder hGn hG0
    hpr hφ
  have hqf : ∀ u ∈ H, φ u = o.inv ((γ x i (c i).2).jCoord ((c i).1 : ℝ)
      (K.m (R x, (spot sw i : ℂ) + u) - z i)) := by
    intro u hu
    rw [hφ]
    simp only [if_pos hu]
    rfl
  have hn2 : 0 < (n.2 : ℝ) := by
    rw [hodef] at hz
    exact hz
  obtain ⟨hF', hA, hA0⟩ := hx hreg htime hR hTip hOrd i n (r₀ : ℝ) (x₀ : ℝ) hn2 (ρ' i) hflank r
    φ hr hq (by rw [← hodef]; exact fun u hu => hqf u hu)
  have hFq : ∀ u ∈ H, F i n (R x) (φ u) = u := by
    intro u hu
    rw [hF' ⟨u, hu, rfl⟩]
    exact (hq.inj.mono subset_union_left).leftInvOn_invFunOn hu
  obtain ⟨N, hNm, x1, r1, hNsub, hr1, hMid, hqt⟩ := mean_nest hq htr
  have hN : N.valid := valid_of_listed hNm
  have hzq : o.z ∉ closure (points N.outer.inside) := by
    intro hc
    obtain ⟨u, hu, hzu⟩ := hNsub hc
    rcases hu with hu | ⟨s, hs', rfl⟩
    · have h1 := hfq u hu
      rw [hzu] at h1
      have h2 : o.f o.z = 0 := by simp [Opening.f]
      rw [h2] at h1
      exact hg0 u hu h1.symm
    · have h1 := (hq.real s hs').1
      rw [hzu] at h1
      exact hz.ne' h1
  have husable : o.usable N := ⟨hov, hN, hzq⟩
  have hmatch : (Seed.flow k 0 0).ρ = 0 ∨ baseLaunch.matchesOn N k o.model := by
    by_cases hρne : (Seed.flow k 0 0).ρ = 0
    · exact Or.inl hρne
    refine Or.inr (arm_matches k hN o
      (IGBlueprint.Lib.N27_1.OpeningWord.word_ready_lifted o hov hz hρs hoa).1 fun jj hjj => ?_)
    have hcl : ((o.location jj : ℝ) : ℂ) ∈ closure (points N.outer.inside) :=
      arm_flat_closure hN.2.2.1 (Ioo_subset_Icc_self hjj)
    obtain ⟨u, hu, hue⟩ := hNsub hcl
    rcases hu with hu | ⟨s, hs', rfl⟩
    · have h1 : 0 < (φ u).im := hq.mapsH hu
      rw [hue, Complex.ofReal_im] at h1
      exact lt_irrefl 0 h1
    have hsr : |s| < r := abs_lt.2 hs'
    have hvp : cis (o.a.v jj) ≠ o.poleImage := hov.2.2.2.1 jj
    have hinvim : (o.inv (cis (o.a.v jj))).im = 0 :=
      opening_inv_real o hz (norm_cis' _) hvp
    have hloc : ((o.location jj : ℝ) : ℂ) = o.inv (cis (o.a.v jj)) :=
      Complex.ext (by rw [Complex.ofReal_re]; rfl) (by rw [Complex.ofReal_im, hinvim])
    have h1 := congrArg o.f hue
    rw [hqG s hsr, hloc, IGBlueprint.Lib.N27_1.OpeningLift.f_inv o hz (hpr s hsr),
      IGBlueprint.Lib.N27_1.OpeningLift.f_inv o hz hvp] at h1
    have hv : o.a.v jj = -(U + X) := by
      clear h1 hue hloc hinvim hvp hcl hjj
      revert jj
      rw [hoa]
      intro jj
      have hl : jj = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 jj.isLt)
      subst hl
      rfl
    rw [hv] at h1
    exact hmarkfree hρne s (hsr.trans hrρ) h1
  have hmaps : ∀ u ∈ H, K.m (R x, (spot sw i : ℂ) + u) ∈ points U' := by
    intro u hu
    have h1 : (spot sw i : ℂ) + u ∈ H := by
      change 0 < ((spot sw i : ℂ) + u).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add]
      exact hu
    have h2 := (K.chart (R x)).2.1.mapsTo h1
    have h3 : reportDomain z c U' a ρ (R x) ⊆ points U' := by
      unfold reportDomain
      split_ifs
      · exact (connectedComponentIn_subset _ _).trans sdiff_subset
      · exact ha
    exact h3 h2
  have hUV' : points V ⊆ points d.U := hV
  set Q : Set ℂ := (fun v => v - z i) '' closure (points U') with hQdef
  have hQc : IsCompact Q := hU'.1.image (continuous_id.sub continuous_const)
  have hQU : Q ⊆ points (around d.U (z i)) := by
    rintro v ⟨w, hw, rfl⟩
    by_cases htop : d.U = ⊤
    · have : around d.U (z i) = ⊤ := by simp [around, htop]
      rw [this]
      trivial
    · rw [points_around htop]
      change w - z i + z i ∈ points d.U
      rw [sub_add_cancel]
      exact hUV' (hUV hw)
  have he : Ray.live (around d.U (z i)) (γ x i) ((c i).1 : ℝ) := ⟨(c i).2, htime i⟩
  obtain ⟨m, -, hsm, -, hQm, hη, hUa, hXa⟩ :=
    arm_stage d.U (z i) (γ x i) (hreg i) ((c i).1) ((c i).1) (c i).2 (htime i) he hQc hQU
  have hflank_b := arm_flank_congr hη.symm hUa.symm hXa.symm hflank
  obtain ⟨-, hinv, hjc, -, hlif, -⟩ := arm_ray_congr hη.symm hUa.symm hXa.symm
  have hlimr : ∀ u ∈ Ioo (-r) r, ∃ p, Tendsto f (𝓝[H] (u : ℂ)) (𝓝 p) := by
    intro u hu
    obtain ⟨p, -, hp'⟩ := hflim u (hmem u (abs_lt.2 hu).le)
    exact ⟨p, hp'⟩
  have hQmap : MapsTo (localCoord ((γ x i m).inv ((c i).1 : ℝ)) ∘ o.f)
      (closure (points N.outer.inside)) (points (exhauster (around d.U (z i)) m)) := by
    intro w hw
    refine hQm ?_
    obtain ⟨u, hu, rfl⟩ := hNsub hw
    have h1 := arm_image _ _ hrec f hfm o hz hq le_rfl hqf hlimr
      (S := (fun v => v - z i) '' points U') (fun u hu => ⟨_, hmaps u hu, rfl⟩) u hu
    have h2 : closure ((fun v => v - z i) '' points U') = Q :=
      ((Homeomorph.subRight (z i)).image_closure (points U')).symm
    rw [h2] at h1
    change localCoord ((γ x i m).inv ((c i).1 : ℝ)) (o.f (φ u)) ∈ Q
    rw [← hinv]
    exact h1
  have ho : (⟨(γ x i m).lifted (Seed.flow k 0 0).ρ ((c i).1 : ℝ), ⟨n.1, n.2⟩, (r₀ : ℝ),
      (x₀ : ℝ)⟩ : Opening) = o := by rw [hodef, hlif]
  refine ⟨n, N, hNm, m, r₀, x₀, x1, r1, ?_⟩
  unfold MeanGood
  simp only []
  rw [ho]
  refine ⟨hsm, husable, hou, hmatch, hQmap, hflank_b, φ, r, hq, ?_, hNsub, hFq, hA, hA0, hr1,
    hMid, hrρ.le, abs_lt.1 htr, hqt⟩
  intro u hu
  rw [← hjc]
  exact hqf u hu

end IGBlueprint.Lib.N27_3
