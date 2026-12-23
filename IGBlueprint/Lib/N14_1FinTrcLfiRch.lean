import IGBlueprint.Lib.N14_1FinTrcLfiTip

/-!
# Completions of a left record, part 4: the tip can be reached

**`reach_tip`**, see part 3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ} {G : EndBox} {U : Region} {R : Curve} {f : ℝ → Sph} {S : ℝ}

/-- The record as a set of the plane with one tip. -/
theorem wall_arc (hR : Wall a G R) :
    N59_2Fin.TipArc (value '' R.trace) (value R.start) (fun t => value (R.run (1 - t))) ∅ := by
  have m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ I := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have np : ∀ t ∈ I, R.run t ≠ pole := fun t ht h => hR.fin (h ▸ ⟨t, ht, rfl⟩)
  refine ⟨isCompact_empty, ?_, fun s hs t ht e => ?_, ?_, ?_, fun _ _ => notMem_empty _⟩
  · exact value_cont.comp ((N17_2Window.continuous_run R).comp (by fun_prop)).continuousOn fun t ht => np _ (m t ht)
  · have h1 : R.run (1 - s) = R.run (1 - t) := by
      rw [← N17_2Chart.pt_value (np _ (m s hs)), ← N17_2Chart.pt_value (np _ (m t ht))]; exact congrArg pt e
    have := hR.tip.simple (m s hs) (m t ht) h1
    linarith
  · show value (R.run (1 - 1)) = value (R.run 0)
    rw [sub_self]
  · rw [empty_union]
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨1 - t, m t ht, by beta_reduce; rw [sub_sub_cancel]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨_, m t ht, rfl⟩, rfl⟩

theorem mem_wall (hR : Wall a G R) {z : ℂ} : z ∈ value '' R.trace ↔ pt z ∈ R.trace := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [N17_2Chart.pt_value (fun h => hR.fin (h ▸ hp))]
  · exact fun h => ⟨_, h, rfl⟩

theorem frame_near {t e : ℝ} (ht : |t| ≤ 1 / 2) (h0 : 0 ≤ e) (h1 : e ≤ 1) : (⟨-e, t⟩ : ℂ) ∈ EndBox.frame :=
  ⟨⟨by show -4 ≤ -e; linarith, by show -e ≤ 5; linarith⟩, by show |t| ≤ 4; linarith⟩

/-- **The points to the left of the tip can be reached.** -/
theorem reach_tip (hB : Bx a θ G) (hU : Room a θ U) (hR : Wall a G R) (hf : Pth G U R f S) {t : ℝ} (ht : |t| ≤ 1 / 2)
    (hs : R.start = G.F ⟨0, t⟩) : ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo 0 ε₀,
      value (G.F ⟨-ε, t⟩) ∈ connectedComponentIn (Dom a θ G U R) (Complex.exp ⟨-(4 * a), Real.pi / 2⟩) := by
  have ha := hB.a1
  have hθ := hB.th
  have hθ' := hB.th'
  have hp := Real.pi_pos
  obtain ⟨tO, tH⟩ := tip_opn hB hR hf
  have tp : R.start ≠ pole := fun h => hR.fin (h ▸ ⟨0, I0, rfl⟩)
  set a₀ := value R.start with ha₀
  have pa : pt a₀ = R.start := N17_2Chart.pt_value tp
  -- a small disk around the tip
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (((opn_open hB hU).inter half_open).preimage pt_cont) a₀
    (show pt a₀ ∈ Opn a θ G U ∩ half by rw [pa]; exact ⟨tO, tH⟩)
  obtain ⟨δ', hδ', hle, hconn⟩ := (wall_arc hR).local_conn hδ
  have hbO : ball a₀ δ \ value '' R.trace ⊆ Dom a θ G U R := fun z hz =>
    ⟨(hb hz.1).1, (hb hz.1).2, fun h => hz.2 ((mem_wall hR).2 h)⟩
  -- the old exterior part above the lowest level
  obtain ⟨s₀, h0, h1, ⟨ζ₀, r0, e0⟩, hlow⟩ := last_low hB hR hf
  have hsec : ∀ s ∈ Icc s₀ S, ∃ ζ : ℂ, 3 * θ / 2 < ζ.im ∧ ζ.im ≤ Real.pi ∧ f s = logPoint ζ := fun s hs' => by
    obtain ⟨m1, m2, -, -⟩ := hf.mem s ⟨h0.trans hs'.1, hs'.2⟩
    exact sec_half hθ (hU.ang _ m1 m2 (hlow s hs')) m2
  have hnp : ∀ s ∈ Icc s₀ S, f s ≠ pole := fun s hs' h => by
    obtain ⟨ζ, -, -, e⟩ := hsec s hs'; exact log_ne.2 (e.symm.trans h)
  have gc : ContinuousOn (fun s => value (f s)) (Icc s₀ S) := value_cont.comp hf.cont.continuousOn hnp
  obtain ⟨u₁, hu, hub⟩ : ∃ u₁ ∈ Ioo s₀ S, value (f u₁) ∈ ball a₀ (δ' / 2) := by
    have h2 : Tendsto (fun s => value (f s)) (𝓝[Icc s₀ S] S) (𝓝 a₀) := by
      have := gc S ⟨h1.le, le_rfl⟩
      rwa [ContinuousWithinAt, hf.tip] at this
    have h3 := h2.eventually (ball_mem_nhds a₀ (half_pos hδ'))
    have h4 : ∀ᶠ s in 𝓝[Ioo s₀ S] S, value (f s) ∈ ball a₀ (δ' / 2) := h3.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have : (𝓝[Ioo s₀ S] S).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo h1.ne]; exact ⟨h1.le, le_rfl⟩)
    obtain ⟨s, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨s, h6, h5⟩
  have hJ : Icc s₀ u₁ ⊆ Icc s₀ S := Icc_subset_Icc le_rfl hu.2.le
  have hK : IsCompact ((fun s => value (f s)) '' Icc s₀ u₁) := isCompact_Icc.image_of_continuousOn (gc.mono hJ)
  set V : Set ℂ := pt ⁻¹' (Opn a θ G U ∩ R.traceᶜ) with hV
  have hVo : IsOpen V := ((opn_open hB hU).inter (trace_closed R).isOpen_compl).preimage pt_cont
  have hKV : (fun s => value (f s)) '' Icc s₀ u₁ ⊆ V := by
    rintro _ ⟨s, hs', rfl⟩
    have hsS := hJ hs'
    show pt (value (f s)) ∈ Opn a θ G U ∩ R.traceᶜ
    rw [N17_2Chart.pt_value (hnp s hsS)]
    obtain ⟨m1, m2, m3, m4⟩ := hf.mem s ⟨h0.trans hsS.1, hsS.2⟩
    refine ⟨⟨m1, ?_, hU.ang _ m1 m2 (hlow s hsS), m3, m4⟩, hf.off s ⟨h0.trans hsS.1, hs'.2.trans_lt hu.2⟩⟩
    exact N10_9Fin.Ts.not_low_high (by linarith) (hlow s hsS)
  obtain ⟨ρ, hρ, hth⟩ := hK.exists_thickening_subset_open hVo hKV
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨s₀, ⟨le_rfl, hu.1.le⟩, rfl⟩)
  -- a small rotation
  obtain ⟨κ, k0, k1, k2, k3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < θ ∧ M * κ < ρ ∧ M * κ < δ' / 2 := by
    refine ⟨min (θ / 2) (min (ρ / (2 * (M + 1))) (δ' / 2 / (2 * (M + 1)))), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_, ?_⟩
    · have h2 := (min_le_right (θ / 2) _).trans (min_le_left (ρ / (2 * (M + 1))) (δ' / 2 / (2 * (M + 1))))
      refine (mul_le_mul_of_nonneg_left h2 hM0).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    · have h2 := (min_le_right (θ / 2) _).trans (min_le_right (ρ / (2 * (M + 1))) (δ' / 2 / (2 * (M + 1))))
      refine (mul_le_mul_of_nonneg_left h2 hM0).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  set g : ℝ → ℂ := fun s => value (f s) * Complex.exp (Complex.I * ((-κ : ℝ) : ℂ)) with hg
  have gd : ∀ s ∈ Icc s₀ u₁, dist (g s) (value (f s)) ≤ M * κ := fun s hs' => by
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -κ)
    rw [norm_neg, Real.norm_of_nonneg k0.le] at h2
    rw [dist_eq_norm, show g s - value (f s) = value (f s) * (Complex.exp (Complex.I * ((-κ : ℝ) : ℂ)) - 1) by simp only [hg]; ring,
      norm_mul]
    exact mul_le_mul (hM _ ⟨s, hs', rfl⟩) h2 (norm_nonneg _) hM0
  have gl : ∀ s, ∀ ζ : ℂ, f s = logPoint ζ → g s = Complex.exp ⟨ζ.re, ζ.im - κ⟩ := fun s ζ e => by
    simp only [hg]
    rw [e]
    show Complex.exp ζ * _ = _
    rw [← Complex.exp_add]; congr 1
    apply Complex.ext <;> simp; ring
  have gO : ∀ s ∈ Icc s₀ u₁, g s ∈ Dom a θ G U R := fun s hs' => by
    have h2 : g s ∈ V := hth (mem_thickening_iff.2 ⟨_, ⟨s, hs', rfl⟩, (gd s hs').trans_lt k2⟩)
    obtain ⟨ζ, z1, z2, e⟩ := hsec s (hJ hs')
    refine ⟨h2.1, ?_, h2.2⟩
    rw [gl s ζ e]
    exact half_log.2 ⟨⟨ζ.re, ζ.im - κ⟩, by show 0 < ζ.im - κ; linarith, by show ζ.im - κ < _; linarith, rfl⟩
  have ms : s₀ ∈ Icc s₀ u₁ := ⟨le_rfl, hu.1.le⟩
  have mu : u₁ ∈ Icc s₀ u₁ := ⟨hu.1.le, le_rfl⟩
  have D1 : g u₁ ∈ connectedComponentIn (Dom a θ G U R) (g s₀) := by
    have h2 : IsPreconnected (g '' Icc s₀ u₁) := isPreconnected_Icc.image _ ((gc.mono hJ).mul continuousOn_const)
    exact h2.subset_connectedComponentIn ⟨s₀, ms, rfl⟩ (by rintro _ ⟨s, hs', rfl⟩; exact gO s hs') ⟨u₁, mu, rfl⟩
  -- the straight way down
  have D2 : g s₀ ∈ connectedComponentIn (Dom a θ G U R) (Complex.exp ⟨-(4 * a), Real.pi / 2⟩) := by
    obtain ⟨ζ, z1, z2, e⟩ := hsec s₀ ⟨le_rfl, h1.le⟩
    have zr : ζ.re = -(17 * a / 16) := by
      have : level (f s₀) = ζ.re := by rw [e, N10_7Fin.level_logPoint]
      rw [← this, e0, N10_7Fin.level_logPoint, r0]
    have hgs := gO s₀ ms
    have hsc : 3 * θ / 2 < ζ.im - κ := by
      obtain ⟨-, -, ⟨ξ, ⟨x1, x2⟩, x3⟩, -⟩ := hgs.1
      rw [gl s₀ ζ e] at x3
      have x3 : Complex.exp ξ = Complex.exp ⟨ζ.re, ζ.im - κ⟩ := OnePoint.coe_injective x3
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 x3
      have h2 := congrArg Complex.im hm
      simp at h2
      have h3 : m = 0 := by
        have h4 : |(m : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> nlinarith
        have h5 : |m| < 1 := by exact_mod_cast h4
        exact Int.abs_lt_one_iff.1 h5
      rw [h3] at h2; simp at h2; linarith
    set P : ℝ → ℂ := fun r => Complex.exp ⟨-(4 * a) + r * (ζ.re + 4 * a), Real.pi / 2 + r * (ζ.im - κ - Real.pi / 2)⟩ with hP
    have Pc : Continuous P := by
      refine Complex.continuous_exp.comp ?_
      have : (fun r : ℝ => (⟨-(4 * a) + r * (ζ.re + 4 * a), Real.pi / 2 + r * (ζ.im - κ - Real.pi / 2)⟩ : ℂ)) = fun r : ℝ =>
          ((-(4 * a) + r * (ζ.re + 4 * a) : ℝ) : ℂ) + ((Real.pi / 2 + r * (ζ.im - κ - Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        funext r; apply Complex.ext <;> simp
      rw [this]; fun_prop
    have P0 : P 0 = Complex.exp ⟨-(4 * a), Real.pi / 2⟩ := by simp only [hP]; congr 1; apply Complex.ext <;> simp
    have P1 : P 1 = g s₀ := by rw [gl s₀ ζ e]; simp only [hP]; congr 1; apply Complex.ext <;> simp
    have PO : ∀ r ∈ Icc (0 : ℝ) 1, P r ∈ Dom a θ G U R := fun r hr => by
      rcases hr.2.eq_or_lt with h2 | h2
      · rw [h2, P1]; exact hgs
      have q1 : -(4 * a) + r * (ζ.re + 4 * a) < -(17 * a / 16) := by rw [zr]; nlinarith
      have q2 : -(4 * a) ≤ -(4 * a) + r * (ζ.re + 4 * a) := by rw [zr]; nlinarith [hr.1]
      have q3 : 3 * θ / 2 < Real.pi / 2 + r * (ζ.im - κ - Real.pi / 2) := by nlinarith [hr.1]
      have q4 : Real.pi / 2 + r * (ζ.im - κ - Real.pi / 2) < Real.pi := by nlinarith [hr.1]
      have lw : ∀ b : ℝ, -(17 * a / 16) ≤ b → low b (pt (P r)) := fun b hb => (low_log b _).2 (lt_of_lt_of_le q1 hb)
      have na : pt (P r) ∉ G.area := fun h => N14_1FinTrc.low_high (by linarith) (lw _ le_rfl) (hB.high h)
      refine ⟨⟨hU.low _ (lw _ le_rfl), (high_log _ _).2 (lt_of_lt_of_le (by linarith) q2), sec_of q3 q4,
        fun h => na (area_of_w _ (Or.inl h)), fun h => na (area_of_w _ (Or.inr h))⟩, half_log.2 ⟨_, by show 0 < Real.pi / 2 + _; linarith, q4, rfl⟩,
        fun h => hR.lev _ h (lw _ (by linarith))⟩
    have h2 : IsPreconnected (P '' Icc 0 1) := isPreconnected_Icc.image _ Pc.continuousOn
    rw [← P0, ← P1]
    exact h2.subset_connectedComponentIn ⟨0, I0, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact PO r hr) ⟨1, I1, rfl⟩
  -- near the tip
  have hgb : g u₁ ∈ ball a₀ δ' \ value '' R.trace := by
    refine ⟨?_, fun h => (gO u₁ mu).2.2 ((mem_wall hR).1 h)⟩
    have h2 := gd u₁ mu
    rw [mem_ball] at hub ⊢
    linarith [dist_triangle (g u₁) (value (f u₁)) a₀]
  have hFc : Tendsto (fun e : ℝ => value (G.F ⟨-e, t⟩)) (𝓝[Icc 0 1] 0) (𝓝 a₀) := by
    have c1 : ContinuousOn (fun e : ℝ => G.F ⟨-e, t⟩) (Icc 0 1) := by
      refine hB.valid.1.comp ?_ fun e he => frame_near ht he.1 he.2
      have : (fun e : ℝ => (⟨-e, t⟩ : ℂ)) = fun e : ℝ => ((-e : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        funext e; apply Complex.ext <;> simp
      rw [this]; exact (by fun_prop : Continuous fun e : ℝ => ((-e : ℝ) : ℂ) + (t : ℂ) * Complex.I).continuousOn
    have c2 : ContinuousOn (fun e : ℝ => value (G.F ⟨-e, t⟩)) (Icc 0 1) := value_cont.comp c1 fun e he h => by
      obtain ⟨ζ, -, -, h3⟩ := half_log.1 (hB.valid.2.2 ⟨_, frame_near ht he.1 he.2, rfl⟩)
      exact log_ne.2 (h3.symm.trans h)
    have := c2 0 I0
    rwa [ContinuousWithinAt, neg_zero, ← hs] at this
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hFc.eventually (ball_mem_nhds a₀ hδ'))
  refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun ε hε => ?_⟩
  have e1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
  have h3 : value (G.F ⟨-ε, t⟩) ∈ ball a₀ δ' := h2 ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_left _ _), hε.1.le, e1⟩
  have hfr := frame_near ht hε.1.le e1
  have h4 : value (G.F ⟨-ε, t⟩) ∉ value '' R.trace := fun h => by
    obtain ⟨ζ, -, -, h5⟩ := half_log.1 (hB.valid.2.2 ⟨_, hfr, rfl⟩)
    have h6 := (mem_wall hR).1 h
    rw [N17_2Chart.pt_value (h5 ▸ log_ne.2)] at h6
    have h7 := box_off hB hR hfr (by show -ε ≤ 0; linarith [hε.1]) (by show |t| ≤ 2; linarith) h6
    rw [hs] at h7
    have h8 := congrArg Complex.re (hB.valid.2.1 hfr (by simpa using frame_near ht le_rfl zero_le_one) h7)
    have h8 : -ε = 0 := h8
    linarith [hε.1]
  have D3 := connectedComponentIn_mono (g u₁) hbO (hconn _ hgb _ ⟨h3, h4⟩)
  rwa [← connectedComponentIn_eq D1, ← connectedComponentIn_eq D2] at D3

end IGBlueprint.Lib.N14_1FinTrcLfi
