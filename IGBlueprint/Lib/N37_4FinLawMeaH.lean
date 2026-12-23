import IGBlueprint.Lib.N37_4FinLawMeaG
import IGBlueprint.Lib.N37_4FinFld
import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N15_5FinWeight

/-!
# Node 37.4: the heights on the two banks of a face

`bank_heights`: the field of a view along the banks of a face has the heights of the two weights. `bankMean`: this holds almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)

variable {v : SlitView} {U C : Window} {a : Ray} {d : SlitFace} {p : Seed} {φ : ℝ} {L L' : ℂ → ℂ} {α α' : ℂ → ℝ}

/-- Two pairs of branches for one view change the field by a constant. -/
theorem shift_const (h : v.lifts L α) (h' : v.lifts L' α') : ∃ c : ℝ, ∀ z ∈ H, viewShift p φ L' α' z = viewShift p φ L α z + c := by
  have hc := N29_7Fin.convex_H.isPreconnected
  have hI : I ∈ H := by show 0 < I.im; simp
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const hc h'.2.2.1 h.2.2.1 h'.2.2.2 h.2.2.2
  have h1 : ∀ z ∈ H, L' z - L z = L' I - L I := fun z hz =>
    N29_5Fin.const_of_exp_one hc (h'.1.continuousOn.sub h.1.continuousOn) (fun w hw => by
      show cexp (L' w - L w) = 1
      rw [Complex.exp_sub, h'.2.1 w hw, h.2.1 w hw, div_self]
      rw [← h.2.1 w hw]; exact Complex.exp_ne_zero _) hz hI
  refine ⟨-p.A * (L' I - L I).im - p.b * (L' I - L I).re - p.σ * (j * (2 * π)), fun z hz => ?_⟩
  have h2 : L' z = L z + (L' I - L I) := by rw [← h1 z hz]; ring
  unfold viewShift
  rw [h2, hj z hz, Complex.add_im, Complex.add_re]
  ring

/-- **The heights on the banks of one face.** -/
theorem bank_heights (hp : p.good) (hk : flowing p.q) (r : Rays U a) {θ : Fin 2 → ℝ} (h0 : 0 < (θ 1 - θ 0) * p.σ)
    (h1 : (θ 1 - θ 0) * p.σ < p.r) (hd : d.valid p U a) (hv : v.followsBanks d U a) {M : Fld d.C} (hH : HarmonicDist M (points d.C))
    (hM : MateVals p U a (points d.C) fun z => hvalue M z + θ 0 * p.σ) :
    ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p (θ 1) (wl p θ) (wr p θ) L α M := by
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  have hIo := hv.1.2.1
  have hI0 := hv.1.2.2.2.1
  have hrt : -lam p.q + (θ 1 - θ 0) * p.σ = lam p.q * (1 + wr p θ) := by unfold wr; field_simp; ring
  have hlt : lam p.q - p.r + (θ 1 - θ 0) * p.σ = -lam p.q * (1 + wl p θ) := by unfold wl; field_simp; ring
  -- the branches at a stage
  have near : ∀ x₁ ∈ v.I, ∀ x₂ ∈ v.I, x₁ < 0 → 0 < x₂ → ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), v.lifts L α ∧
      (∀ x ∈ Ioo 0 x₂, Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p (θ 1) L α z) (𝓝[H] (x : ℂ)) (𝓝 (lam p.q * (1 + wr p θ)))) ∧
      (∀ x ∈ Ioo x₁ 0, Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p (θ 1) L α z) (𝓝[H] (x : ℂ)) (𝓝 (-lam p.q * (1 + wl p θ)))) ∧
      ∃ K, ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |hvalue M (localCoord v.f z) + viewShift p (θ 1) L α z| ≤ K := by
    intro x₁ hx₁ x₂ hx₂ h₁ h₂
    obtain ⟨A, hA, bA, hAo, hAb⟩ := arm_of hv .right hx₂ (show 0 < (1 : ℝ) * x₂ by linarith)
    obtain ⟨B, hB, bB, hBo, hBb⟩ := arm_of hv .left hx₁ (show 0 < (-1 : ℝ) * x₁ by linarith)
    obtain ⟨q, e, s₀, t₀, hAq, hBq, S, ho⟩ := r.stage hd hA bA hB bB
    have := stage_limits hp r hv ho S hx₁ hx₂ h₁ h₂ hA hAo hAq hAb hB hBo hBq hBb hM (θ 1)
    rwa [hrt, hlt] at this
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hIo 0 hI0
  have hball : ∀ x : ℝ, |x| < ε → x ∈ v.I := fun x hx => hεI (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hx)
  have he1 : -(ε / 2) ∈ v.I := hball _ (by rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  have he2 : ε / 2 ∈ v.I := hball _ (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  obtain ⟨L, α, hL, hR0, hL0, K, hK⟩ := near _ he1 _ he2 (by linarith) (by linarith)
  set F : ℂ → ℝ := fun z => hvalue M (localCoord v.f z) + viewShift p (θ 1) L α z with hF
  -- the values on the whole interval
  have hR : ∀ x ∈ v.I, 0 < x → Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (lam p.q * (1 + wr p θ))) := by
    intro x hx hx0
    obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hIo x hx
    have hy : x + δ / 2 ∈ v.I := hδI (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    obtain ⟨L', α', hL', hR', -, -⟩ := near _ he1 _ hy (by linarith) (by linarith)
    obtain ⟨c, hc⟩ := shift_const (p := p) (φ := θ 1) hL hL'
    set y := min (ε / 2) x / 2 with hydef
    have hy0 : 0 < y := half_pos (lt_min (half_pos hε) hx0)
    have hy1 : y < ε / 2 := (half_lt_self (lt_min (half_pos hε) hx0)).trans_le (min_le_left _ _)
    have hy2 : y < x + δ / 2 := ((half_lt_self (lt_min (half_pos hε) hx0)).trans_le (min_le_right _ _)).trans (by linarith)
    have := Lfa.neBot_real y
    have h2 : ∀ x' : ℝ, Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p (θ 1) L' α' z) (𝓝[H] (x' : ℂ)) (𝓝 (lam p.q * (1 + wr p θ))) →
        Tendsto F (𝓝[H] (x' : ℂ)) (𝓝 (lam p.q * (1 + wr p θ) - c)) := fun x' h => by
      refine (h.sub_const c).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hc z hz, hF]; ring
    have h3 := tendsto_nhds_unique (hR0 y ⟨hy0, hy1⟩) (h2 y (hR' y ⟨hy0, hy2⟩))
    have h4 := h2 x (hR' x ⟨hx0, by linarith⟩)
    rwa [← h3] at h4
  have hLf : ∀ x ∈ v.I, x < 0 → Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (-lam p.q * (1 + wl p θ))) := by
    intro x hx hx0
    obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hIo x hx
    have hy : x - δ / 2 ∈ v.I := hδI (by rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    obtain ⟨L', α', hL', hR', hLL', -⟩ := near _ hy _ he2 (by linarith) (by linarith)
    obtain ⟨c, hc⟩ := shift_const (p := p) (φ := θ 1) hL hL'
    have hy1 : ε / 4 ∈ Ioo 0 (ε / 2) := ⟨by linarith, by linarith⟩
    have := Lfa.neBot_real (ε / 4)
    have h2 : ∀ x' b : ℝ, Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p (θ 1) L' α' z) (𝓝[H] (x' : ℂ)) (𝓝 b) →
        Tendsto F (𝓝[H] (x' : ℂ)) (𝓝 (b - c)) := fun x' b h => by
      refine (h.sub_const c).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hc z hz, hF]; ring
    have h3 := tendsto_nhds_unique (hR0 _ hy1) (h2 _ _ (hR' _ hy1))
    have hc0 : c = 0 := by linarith
    have h4 := h2 x _ (hLL' x ⟨by linarith, hx0⟩)
    rwa [hc0, sub_zero] at h4
  refine ⟨L, α, hL, ?_⟩
  obtain ⟨f1, -, f2⟩ := field_rep (p := p) (φ := θ 1) hv.1 hL (N30_2Fin.HD.mono hH hv.1.1)
  set u := hvalue (viewField v p (θ 1) L α M) with hu
  set w : Word := Word.adjacent (wl p θ) (wr p θ) with hw
  obtain ⟨m1, ⟨Cm, m2⟩, m3⟩ := N4_1.mean_spec' p.q w
  have hG : Harmonic H (u - w.mean p.q) := f1.sub m1
  have hGz : ∀ x ∈ v.I, x ≠ 0 → Tendsto (u - w.mean p.q) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx hx0
    have h2 := m3 x (fun h => hx0 (N15_5Fin.adjacent_marks _ _ h))
    rw [hw, N15_5Fin.heights_adjacent _ _ _ hx0, ← hw] at h2
    have h3 : Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (if x < 0 then -lam p.q * (1 + wl p θ) else lam p.q * (1 + wr p θ))) := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · rw [ite_eq_left h]; exact hLf x hx h
      · rw [ite_eq_right (not_lt.2 h.le)]; exact hR x hx h
    have h4 := h3.sub h2
    rw [sub_self] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Pi.sub_apply, f2 z hz]
  have hsh : ∀ (x : ℝ) {z : ℂ}, z ∈ H → z + x ∈ H := fun x z hz => by
    show 0 < (z + x).im
    simpa using (show 0 < z.im from hz)
  have hGs : ∀ x ρ : ℝ, Harmonic (halfDisk ρ) fun z => (u - w.mean p.q) (z + x) := fun x ρ z hz =>
    N4_1.harmonicAt_comp (f := fun z : ℂ => z + x) (hG _ (hsh x hz.1)) (by fun_prop)
  have hts : ∀ x y : ℝ, Tendsto (fun z : ℂ => z + x) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := fun x y => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsh x hz⟩
    push_cast
    exact ((by fun_prop : Continuous fun z : ℂ => z + x).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds
  refine ⟨hk, hIo, hv.1.2.2.1, hI0, ?_, ?_, f1, fun x hx => ?_⟩
  · show -2 < wl p θ
    have : 0 < (p.r - (θ 1 - θ 0) * p.σ) / lam p.q := div_pos (by linarith) hlam
    unfold wl; linarith
  · show -2 < wr p θ
    have : 0 < (θ 1 - θ 0) * p.σ / lam p.q := div_pos h0 hlam
    unfold wr; linarith
  show ∃ ρ > 0, oddAcross ρ fun z => (u - w.mean p.q) (z + x)
  by_cases hx0 : x = 0
  · subst hx0
    -- the opening is a removable point
    have h2 : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |(u - w.mean p.q) z| ≤ K + Cm := by
      filter_upwards [hK, self_mem_nhdsWithin] with z hz hzH
      rw [Pi.sub_apply, f2 z hzH]
      exact (abs_sub _ _).trans (add_le_add hz (m2 z hzH))
    obtain ⟨ρ', hρ', hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set ρ := min ρ' ε with hρ
    have hρ0 : 0 < ρ := lt_min hρ' hε
    refine ⟨ρ, hρ0, (N26_2.removable_access ρ hρ0 _ (hGs 0 ρ) (fun s hs => ⟨|K + Cm| + 1, by positivity, fun z hz => ?_⟩) 0 ⟨by linarith, hρ0⟩
      fun y hy hy0 => ?_).2⟩
    · have hzb : z + ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ' ∩ H := by
        refine ⟨?_, hsh 0 hz.1⟩
        have := hz.2
        rw [Complex.ofReal_zero, add_zero]
        exact ball_subset_ball (hs.2.le.trans (min_le_left _ _)) this
      have h3 := hb hzb
      have h4 : |(u - w.mean p.q) (z + ((0 : ℝ) : ℂ))| ≤ K + Cm := h3
      have h5 : (0 : ℝ) ≤ max 0 (-Real.log z.im) := le_max_left _ _
      have h6 := le_abs_self (K + Cm)
      have h7 := abs_nonneg (K + Cm)
      nlinarith
    · have hyI : y ∈ v.I := hball y ((abs_lt.2 hy).trans_le (min_le_right _ _))
      have := (hGz (y + 0) (by rwa [add_zero]) (by rwa [add_zero])).comp (hts 0 y)
      exact this
  · obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 (hIo.sdiff (isClosed_singleton (x := (0 : ℝ)))) x ⟨hx, hx0⟩
    refine ⟨δ / 2, half_pos hδ, N30_4Fin.odd_of_tendsto (hGs x δ) (fun y hy => ?_) ⟨half_pos hδ, half_lt_self hδ⟩⟩
    have h2 : y + x ∈ v.I \ {0} := hδI (by rw [mem_ball, Real.dist_eq, add_sub_cancel_right]; exact abs_lt.2 hy)
    exact (hGz (y + x) h2.1 h2.2).comp (hts x y)

/-- **`BankMean`.** The field of the view along the banks of a face has the heights of the two weights. -/
theorem bankMean : BankMean := by
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q _ hd K hK
  obtain ⟨hp, hk, -, -, h01, h1, -⟩ := id hd
  have hθ : (can U p θ).θ = θ := rfl
  rw [hθ] at h01 h1
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hk.2
  have hw := (lt_div_iff₀ hσ).1 h1
  filter_upwards [ae_rays (can U p θ) m Q hd, ae_of_ae_map measurable_fst.aemeasurable (mateVals (can U p θ) m Q hd K hK)] with z r h2 d hdv _ M hM v hv
  have h0 : 0 ≤ θ 0 := by have := hd.2.2.2.1; exact this
  exact bank_heights hp hk r (mul_pos (sub_pos.2 h01) hσ) (by nlinarith) hdv hv hM.1 (h2 d.C hdv.1 M hM)

end IGBlueprint.Lib.N37_4Fin
