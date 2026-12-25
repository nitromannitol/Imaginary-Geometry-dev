import IGBlueprint.Lib.PrintedR4AOffDefs
import IGBlueprint.S29Off

/-! # The line from the point zero and the flow path: the facts which do not use turn bounds

The ray has a lift and its time parameter can be taken to be `(0, ∞)`; the lift is injective and starts at
minus infinity; and if the ray leaves every compact set of the domain, then the flow path cannot leave a lift of
the ray after running along it. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)
open IGBlueprint.Lib.N29_1 (ProperLine)

namespace IGBlueprint.R4AOff

/-- An open nonempty set of times which is closed downwards is a monotone image of `(0, ∞)`. -/
theorem supply_exists_clock (A : Set ℝ) (hne : A.Nonempty) (hop : IsOpen A) (hlow : ∀ t ∈ A, Iic t ⊆ A) :
    ∃ c : ℝ → ℝ, ContinuousOn c (Ioi 0) ∧ StrictMonoOn c (Ioi 0) ∧ c '' Ioi 0 = A := by
  by_cases hb : BddAbove A
  · obtain ⟨M, hM⟩ : ∃ M, M = sSup A := ⟨_, rfl⟩
    have hMA : M ∉ A := by
      intro h
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop _ h
      have h1 : M + ε / 2 ∈ A := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have h2 := le_csSup hb h1
      rw [← hM] at h2
      linarith
    have hIio : A = Iio M := by
      ext t
      constructor
      · intro ht
        exact lt_of_le_of_ne (le_of_le_of_eq (le_csSup hb ht) hM.symm) fun h => hMA (by rw [← h]; exact ht)
      · intro ht
        rw [mem_Iio, hM] at ht
        obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne ht
        exact hlow s hs hts.le
    refine ⟨fun t => M - 1 / t, ?_, ?_, ?_⟩
    · exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt ht)
    · intro a ha b _ hab
      have := one_div_lt_one_div_of_lt (show (0:ℝ) < a from ha) hab
      show M - 1 / a < M - 1 / b
      linarith
    · rw [hIio]
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have : (0:ℝ) < 1 / t := one_div_pos.2 ht
        show M - 1 / t < M
        linarith
      · intro hy
        refine ⟨1 / (M - y), mem_Ioi.2 (one_div_pos.2 (sub_pos.2 hy)), ?_⟩
        show M - 1 / (1 / (M - y)) = y
        rw [one_div_one_div]
        ring
  · have huniv : A = univ := by
      refine eq_univ_of_forall fun t => ?_
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.1 hb t
      exact hlow s hs hts.le
    refine ⟨Real.log, Real.continuousOn_log.mono fun t ht => ne_of_gt ht, Real.strictMonoOn_log, ?_⟩
    rw [huniv]
    exact eq_univ_of_forall fun y => ⟨Real.exp y, Real.exp_pos y, Real.log_exp y⟩

/-- An isomorphism of two half lines, as a continuous function on the line. -/
theorem supply_iso_ext {T T' : ℝ} (e : Iic T ≃o Iic T') :
    ∃ E : ℝ → ℝ, Continuous E ∧ StrictMonoOn E (Iic T) ∧ Tendsto E atBot atBot ∧
      ∀ r : Iic T, E r = e r := by
  set E : ℝ → ℝ := fun r => ((e ⟨min r T, mem_Iic.2 (min_le_right _ _)⟩ : Iic T') : ℝ) with hE
  have hEr : ∀ r : Iic T, E r = e r := fun r => by
    have h1 : (⟨min (r:ℝ) T, mem_Iic.2 (min_le_right _ _)⟩ : Iic T) = r := Subtype.ext (min_eq_left r.2)
    show ((e ⟨min (r:ℝ) T, mem_Iic.2 (min_le_right _ _)⟩ : Iic T') : ℝ) = e r
    rw [h1]
  refine ⟨E, ?_, ?_, ?_, hEr⟩
  · exact continuous_subtype_val.comp (e.continuous.comp
      ((continuous_id.min continuous_const).subtype_mk fun _ => mem_Iic.2 (min_le_right _ _)))
  · intro a ha b hb hab
    rw [hEr ⟨a, ha⟩, hEr ⟨b, hb⟩]
    exact e.strictMono (show (⟨a, ha⟩ : Iic T) < ⟨b, hb⟩ from hab)
  · refine tendsto_atBot.2 fun M => ?_
    set y : Iic T' := ⟨min M T', mem_Iic.2 (min_le_right _ _)⟩ with hy
    filter_upwards [eventually_le_atBot ((e.symm y : Iic T) : ℝ)] with r hr
    have h1 : (⟨min r T, mem_Iic.2 (min_le_right _ _)⟩ : Iic T) ≤ e.symm y := Subtype.coe_le_coe.1 (le_trans (min_le_left _ _) hr)
    have h2 := e.monotone h1
    rw [e.apply_symm_apply] at h2
    exact le_trans h2 (min_le_left _ _)

/-- A continuous integer valued function on a preconnected set is constant. -/
theorem supply_int_const {J : Set ℝ} (hJ : IsPreconnected J) (m : ℝ → ℝ) (hm : ContinuousOn m J)
    (hi : ∀ s ∈ J, ∃ n : ℤ, m s = n) : ∀ a ∈ J, ∀ b ∈ J, m a = m b := by
  have key : ∀ a ∈ J, ∀ b ∈ J, ¬ m a < m b := by
    intro a ha b hb hab
    obtain ⟨p, hp⟩ := hi a ha
    obtain ⟨q, hq⟩ := hi b hb
    have h1 : p < q := by
      rw [hp, hq] at hab
      exact_mod_cast hab
    have h2 : (p:ℝ) + 1 ≤ q := by exact_mod_cast h1
    have h3 : (p:ℝ) + 1 / 2 ∈ Icc (m a) (m b) := by
      rw [hp, hq]
      constructor <;> linarith
    obtain ⟨s, hs, hms⟩ := hJ.intermediate_value ha hb hm h3
    obtain ⟨n, hn⟩ := hi s hs
    rw [hn] at hms
    have h4 : (2 * n : ℤ) = 2 * p + 1 := by
      have : (2 * (n:ℝ)) = 2 * p + 1 := by linarith
      exact_mod_cast this
    omega
  intro a ha b hb
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- **The transfer.** Up to a time later than `c s₀` the lift of the ray is a line of the grid of a plane
field, after a monotone change of time; the plane field agrees with the field near the compact set `K`. -/
theorem supply_transfer {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
    {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {φ θ : ℝ} {w : ℂ}
    {U : Window} {h : Fld U} {γ : Ray}
    (hN : Near p Φ θ (Pln hk hG F φ w Φ S θ) h γ) (hrg : Rg p (around U 0) γ)
    (hfi : Fine (around U 0) γ) {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hKU : K ⊆ points U) (h0 : (0 : ℂ) ∈ K)
    (V : ℝ → ℂ) (c : ℝ → ℝ) (hV : ContinuousOn V (Ioi 0)) (hc : ContinuousOn c (Ioi 0))
    (hcm : StrictMonoOn c (Ioi 0))
    (hgV : ∀ s : ℝ, 0 < s → (Passage.fromRay U 0 γ p θ).pos (c s) = Complex.exp (V s))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (ht : c s₀ ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U 0) γ) :
    ∃ cc H, ∃ (τ T : ℝ) (E : ℝ → ℝ), K ⊆ points (cw cc) ∧ insideCompactly (cw cc) U ∧
      Pln hk hG F φ w Φ S θ H ∧ fieldCongr p.r (restrictField (cw cc) h) (restrictField (cw cc) H) ∧
      τ ∈ Hts p (θ * p.σ) (φ * p.σ) ∧ c s₀ < T ∧ Continuous E ∧ StrictMonoOn E (Iic T) ∧
      Tendsto E atBot atBot ∧
      (∀ r ≤ T, Complex.exp (pl p S H τ (E r)) = (Passage.fromRay U 0 γ p θ).pos r) ∧
      (∀ s : ℝ, 0 < s → c s < T → pl p S H τ (E (c s)) = V s) := by
  obtain ⟨cc, H, h1, h2, hH, hf, T, T', htT, e, he⟩ :=
    near_iso hN hrg hfi hK hKc hKU h0 ht
  obtain ⟨E, E1, E2, E3, E4⟩ := supply_iso_ext e
  have hτ : θ * p.σ ∈ Hts p (θ * p.σ) (φ * p.σ) := mem_hts₀ _ _
  have hline := hH.grid.line _ hτ
  have hexp : ∀ r ≤ T, Complex.exp (pl p S H (θ * p.σ) (E r)) = (Passage.fromRay U 0 γ p θ).pos r := by
    intro r hr
    have h3 := he ⟨r, hr⟩
    rw [← hH.path] at h3
    rw [show E r = e ⟨r, hr⟩ from E4 ⟨r, hr⟩]
    exact h3
  set J : Set ℝ := {s | 0 < s ∧ c s < T} with hJ
  have hJc : IsPreconnected J := by
    refine (ordConnected_iff.2 fun a ha b hb _ z hz => ?_).isPreconnected
    have hz0 : 0 < z := lt_of_lt_of_le ha.1 hz.1
    exact ⟨hz0, lt_of_le_of_lt (hcm.monotoneOn hz0 hb.1 hz.2) hb.2⟩
  have hD : ∀ s ∈ J, ∃ n : ℤ,
      pl p S H (θ * p.σ) (E (c s)) - V s = n * (2 * (π:ℂ) * Complex.I) := by
    intro s hs
    have h3 : Complex.exp (pl p S H (θ * p.σ) (E (c s))) = Complex.exp (V s) := by
      rw [hexp _ hs.2.le, hgV s hs.1]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    exact ⟨n, by rw [hn]; ring⟩
  set m : ℝ → ℝ := fun s => (pl p S H (θ * p.σ) (E (c s)) - V s).im / (2 * π) with hm
  have hmn : ∀ s (n : ℤ), pl p S H (θ * p.σ) (E (c s)) - V s = n * (2 * (π:ℂ) * Complex.I) → m s = n := by
    intro s n hn
    have h4 : ((n:ℂ) * (2 * (π:ℂ) * Complex.I)).im = n * (2 * π) := by simp
    show (pl p S H (θ * p.σ) (E (c s)) - V s).im / (2 * π) = n
    rw [hn, h4, mul_div_assoc, div_self (by positivity), mul_one]
  have hmc : ContinuousOn m J := by
    have h5 : ContinuousOn (fun s => pl p S H (θ * p.σ) (E (c s))) J :=
      (hline.cont.comp E1).comp_continuousOn (hc.mono fun s hs => hs.1)
    exact (Complex.continuous_im.comp_continuousOn (h5.sub (hV.mono fun s hs => hs.1))).div_const _
  have hs₀J : s₀ ∈ J := ⟨hs₀, htT⟩
  obtain ⟨k, hk0⟩ := hD s₀ hs₀J
  have hconst : ∀ s ∈ J, pl p S H (θ * p.σ) (E (c s)) - V s = k * (2 * (π:ℂ) * Complex.I) := by
    intro s hs
    obtain ⟨n, hn⟩ := hD s hs
    have h6 := supply_int_const hJc m hmc (fun t ht => by
      obtain ⟨q, hq⟩ := hD t ht
      exact ⟨q, hmn t q hq⟩) s hs s₀ hs₀J
    rw [hmn s n hn, hmn s₀ k hk0] at h6
    have h7 : n = k := by exact_mod_cast h6
    rw [hn, h7]
  have hτ' : θ * p.σ + ((-k : ℤ) : ℝ) * p.r ∈ Hts p (θ * p.σ) (φ * p.σ) := hH.grid.mem _ hτ (-k)
  have hsh : ∀ s, pl p S H (θ * p.σ + ((-k : ℤ) : ℝ) * p.r) s = deck (-k) (pl p S H (θ * p.σ) s) :=
    fun s => hH.grid.shift _ hτ (-k) s
  refine ⟨cc, H, θ * p.σ + ((-k : ℤ) : ℝ) * p.r, T, E, h1, h2, hH, hf, hτ', htT, E1, E2, E3, ?_, ?_⟩
  · intro r hr
    rw [hsh, IGBlueprint.Lib.N29_1.exp_deck]
    exact hexp r hr
  · intro s hs hsT
    have h8 := hconst s ⟨hs, hsT⟩
    rw [hsh]
    unfold IGBlueprint.deck fullTurn
    push_cast
    linear_combination h8

theorem ray_lift_and_no_leaving (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : (0:ℂ) ∈ points b.U) (hw : Complex.exp u ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (θ : ℝ) (γ : Ω → Ray) (hh : HasLawOn P h b.law) (hs : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let g := Passage.fromRay b.U 0 (γ x) p θ
      let a := offGraph b p u v (h x)
      (∃ (V : ℝ → ℂ) (c : ℝ → ℝ), ContinuousOn V (Ioi 0) ∧ ContinuousOn c (Ioi 0) ∧ StrictMonoOn c (Ioi 0) ∧
        c '' Ioi 0 = g.I ∧ ∀ t : ℝ, 0 < t → g.pos (c t) = Complex.exp (V t)) ∧
      (Continuous a.u ∧ (∀ t : ℝ, 0 < t → a.passage.localArc t) ∧ range a.pos ⊆ points b.U) ∧
      ∀ (V : ℝ → ℂ) (c : ℝ → ℝ), ContinuousOn V (Ioi 0) → ContinuousOn c (Ioi 0) → StrictMonoOn c (Ioi 0) →
        c '' Ioi 0 = g.I → (∀ t : ℝ, 0 < t → g.pos (c t) = Complex.exp (V t)) →
        InjOn V (Ioi 0) ∧ (∀ t : ℝ, 0 < t → g.localArc (c t)) ∧ (∀ t : ℝ, 0 < t → Complex.exp (V t) ∈ points b.U) ∧
        Tendsto (fun t => (V t).re) (𝓝[>] (0:ℝ)) atBot ∧
        ((∀ K : Set ℂ, IsCompact K → K ⊆ points b.U → ∃ t : ℝ, 0 < t ∧ Complex.exp (V t) ∉ K) →
          ∀ (j : ℤ) (t₁ t₂ r : ℝ), 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ r →
            (∀ t ∈ Icc t₁ t₂, a.u t ∈ liftSet V j) → a.u r ∈ liftSet V j) := by
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have h29 : IGBlueprint.Lib.N29_11Fin.Frozen29_2 := IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  obtain ⟨Φ, hΦ⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hS using fun α => exists_smp hp hk hΦ α
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ := v / (sd p.q).σ with hφ
  have h1 := part_one h273 h27 h28 hp hk hb v hw
  have hfl : ∀ᵐ h ∂b.law, Continuous (offGraph b p u v h).u ∧
      range (offGraph b p u v h).pos ⊆ points b.U ∧
      (∀ t : ℝ, 0 < t → (offGraph b p u v h).passage.localArc t) ∧
      ∀ t > 0, Fl hf hG F φ (Complex.exp u) p h (offGraph b p u v h).u t := by
    filter_upwards [h1.2, ae_gh h273 h27 h28 hp hf hb hG hF φ (Complex.exp u)] with h h2 h3
    exact ⟨h2.1.1.1, h2.1.1.2.2.1.trans sdiff_subset, h2.1.1.2.2.2.1,
      fun t ht => fl_of_cont (div_mul_cancel₀ v hσ) h3 h2.1 ht⟩
  have h2 : ∀ᵐ x ∂P, Continuous (offGraph b p u v (h x)).u ∧
      range (offGraph b p u v (h x)).pos ⊆ points b.U ∧
      (∀ t : ℝ, 0 < t → (offGraph b p u v (h x)).passage.localArc t) ∧
      ∀ t > 0, Fl hf hG F φ (Complex.exp u) p (h x) (offGraph b p u v (h x)).u t := by
    have h3 := hfl
    rw [← hh.2] at h3
    exact ae_of_ae_map hh.1 h3
  filter_upwards [h2, ae_rg_one hp hb hs,
    ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hs,
    ae_carry hp hk hΦ hb (ae_pln h273 h27 h28 h29 hp hf hG hF hΦ hS φ θ (Complex.exp u)) hh hs]
    with x ⟨a1, a3, a4, a2⟩ a5 a6 a7
  intro g a
  have hpos : ∀ t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x),
      g.pos t = IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ x) t := fun t ht => by
    have := a6.pos_eq (p := p) (θ := θ) (j := 0) ht
    rw [add_zero] at this
    exact this
  have hlow : ∀ t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x),
      Iic t ⊆ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x) := fun t ht => low_alive ht
  have hgU : ∀ t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x), g.pos t ∈ points b.U := by
    intro t ht
    rw [hpos t ht]
    have h3 := a6.walks.pos_mem ht
    rwa [mem_around, add_zero] at h3
  refine ⟨?_, ⟨a1, a4, a3⟩, ?_⟩
  · obtain ⟨c, hc1, hc2, hc3⟩ := supply_exists_clock (IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x))
      ⟨_, IGBlueprint.Lib.N25_6Fin.endTime_alive 0⟩ (isOpen_alive a6.walks) hlow
    have hct : ∀ t : ℝ, 0 < t → c t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x) :=
      fun t ht => hc3 ▸ mem_image_of_mem c ht
    refine ⟨fun t => Ray.logPath (around b.U 0) (γ x) (c t), c, ?_, hc1, hc2, hc3, ?_⟩
    · intro t ht
      exact ContinuousAt.comp_continuousWithinAt
        (a6.walks.continuousAt_logPath (hct t ht) (a6.ne_zero (hct t ht))) (hc1 t ht)
    · intro t _
      show Complex.exp (deck 0 (Ray.logPath (around b.U 0) (γ x) (c t))) + 0 = _
      rw [add_zero, IGBlueprint.Lib.N29_1.exp_deck]
  · intro V c hV hc hcm hI hgV
    have hct : ∀ t : ℝ, 0 < t → c t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x) := by
      intro t ht
      show c t ∈ g.I
      rw [← hI]
      exact mem_image_of_mem c ht
    have himg : ∀ t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ x), ∃ s : ℝ, 0 < s ∧ c s = t := by
      intro t ht
      have h3 : t ∈ g.I := ht
      rw [← hI] at h3
      exact h3
    have tr0 := fun (s₀ : ℝ) (hs₀ : 0 < s₀) =>
      supply_transfer a7 a5 a6 isCompact_singleton isConnected_singleton (singleton_subset_iff.2 h₀)
        (mem_singleton (0:ℂ)) V c hV hc hcm hgV hs₀ (hct s₀ hs₀)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s₁ h1' s₂ h2' he
      have h1p : (0:ℝ) < s₁ := h1'
      have h2p : (0:ℝ) < s₂ := h2'
      have hmx : (0:ℝ) < max s₁ s₂ := lt_max_of_lt_left h1p
      obtain ⟨-, H, τ, T, E, -, -, hH, -, hτ, htT, -, E2, -, -, htr⟩ := tr0 _ hmx
      have hl1 : c s₁ < T := lt_of_le_of_lt (hcm.monotoneOn h1p hmx (le_max_left _ _)) htT
      have hl2 : c s₂ < T := lt_of_le_of_lt (hcm.monotoneOn h2p hmx (le_max_right _ _)) htT
      have h3 : pl p S H τ (E (c s₁)) = pl p S H τ (E (c s₂)) := by
        rw [htr s₁ h1p hl1, htr s₂ h2p hl2, he]
      have h4 := (hH.grid.line _ hτ).inj h3
      have h5 := E2.injOn (mem_Iic.2 hl1.le) (mem_Iic.2 hl2.le) h4
      exact hcm.injOn h1p h2p h5
    · intro t ht
      exact (a6.isPath (p := p) (θ := θ) (j := 0)).arc (c t) (hct t ht)
    · intro t ht
      rw [← hgV t ht]
      exact hgU _ (hct t ht)
    · have hc0 : Tendsto c (𝓝[>] (0:ℝ)) atBot := by
        refine tendsto_atBot.2 fun M => ?_
        obtain ⟨s, hs0, hcs⟩ := himg (min M (c 1)) (hlow _ (hct 1 one_pos) (mem_Iic.2 (min_le_right _ _)))
        filter_upwards [Ioo_mem_nhdsGT hs0] with t ht
        have h3 := hcm ht.1 hs0 ht.2
        have h4 := min_le_left M (c 1)
        linarith
      obtain ⟨-, H, τ, T, E, -, -, hH, -, hτ, -, -, -, E3, -, htr⟩ := tr0 1 one_pos
      have h3 := ((hH.grid.line _ hτ).lo.comp E3).comp hc0
      refine h3.congr' ?_
      filter_upwards [hc0.eventually (eventually_lt_atBot T), self_mem_nhdsWithin] with t ht ht0
      show (pl p S H τ (E (c t))).re = (V t).re
      rw [htr t ht0 ht]
    · intro hK j t₁ t₂ r ht1 h12 h2r hsub
      -- a piece of the time interval on which the path runs in a compact piece of the lift
      obtain ⟨n, u₁, u₂, hu1, hu12, hu2, hall⟩ : ∃ (n : ℕ) (u₁ u₂ : ℝ), 0 < u₁ ∧ u₁ < u₂ ∧ u₂ ≤ r ∧
          ∀ t ∈ Icc u₁ u₂, ∃ s ∈ Icc (1 / ((n:ℝ) + 1)) ((n:ℝ) + 1),
            V s + (j : ℂ) * (2 * (π:ℂ) * Complex.I) = a.u t := by
        set m₁ := (t₁ + t₂) / 2 with hm1
        have hm10 : 0 < m₁ := by rw [hm1]; linarith
        have hm12 : m₁ < t₂ := by rw [hm1]; linarith
        have hm11 : t₁ ≤ m₁ := by rw [hm1]; linarith
        set Fn : ℕ → Set ℝ := fun n => a.u ⁻¹' ((fun s => V s + (j : ℂ) * (2 * (π:ℂ) * Complex.I)) ''
          Icc (1 / ((n:ℝ) + 1)) ((n:ℝ) + 1)) with hFn
        have hcl : ∀ n, IsClosed (Fn n ∪ (Iic m₁ ∪ Ici t₂)) := by
          intro n
          refine IsClosed.union ?_ (isClosed_Iic.union isClosed_Ici)
          refine IsClosed.preimage a1 (IsCompact.isClosed (isCompact_Icc.image_of_continuousOn ?_))
          refine (hV.mono fun s hs => ?_).add continuousOn_const
          exact lt_of_lt_of_le (by positivity) hs.1
        have huniv : ⋃ n, (Fn n ∪ (Iic m₁ ∪ Ici t₂)) = univ := by
          refine eq_univ_of_forall fun t => mem_iUnion.2 ?_
          by_cases hta : t ≤ m₁
          · exact ⟨0, Or.inr (Or.inl hta)⟩
          by_cases htb : t₂ ≤ t
          · exact ⟨0, Or.inr (Or.inr htb)⟩
          obtain ⟨s, hs0, hse⟩ := hsub t ⟨le_trans hm11 (le_of_lt (not_le.1 hta)), le_of_lt (not_le.1 htb)⟩
          have hsp : (0:ℝ) < s := hs0
          obtain ⟨n, hn⟩ := exists_nat_ge (max s (1 / s))
          have hn1 : s ≤ (n:ℝ) + 1 := by linarith [le_max_left s (1 / s)]
          have hn2 : 1 / ((n:ℝ) + 1) ≤ s := by
            have h3 : 1 / s ≤ (n:ℝ) + 1 := by linarith [le_max_right s (1 / s)]
            rw [div_le_iff₀ hsp] at h3
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact ⟨n, Or.inl ⟨s, ⟨hn2, hn1⟩, hse⟩⟩
        have hd := dense_iUnion_interior_of_closed hcl huniv
        obtain ⟨z, hz1, hz2⟩ := hd.inter_open_nonempty (Ioo m₁ t₂) isOpen_Ioo (nonempty_Ioo.2 hm12)
        obtain ⟨n, hn⟩ := mem_iUnion.1 hz2
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
          (isOpen_Ioo.inter (isOpen_interior (s := Fn n ∪ (Iic m₁ ∪ Ici t₂)))) z ⟨hz1, hn⟩
        have hin : ∀ t ∈ Icc (z - ε / 2) (z + ε / 2), t ∈ Ioo m₁ t₂ ∧ t ∈ Fn n := by
          intro t ht
          have h3 : t ∈ Metric.ball z ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2]
          obtain ⟨h4, h5⟩ := hball h3
          refine ⟨h4, ?_⟩
          rcases interior_subset h5 with h6 | h6 | h6
          · exact h6
          · exact absurd h4.1 (not_lt.2 h6)
          · exact absurd h4.2 (not_lt.2 h6)
        have hl := hin (z - ε / 2) ⟨le_rfl, by linarith⟩
        have hr := hin (z + ε / 2) ⟨by linarith, le_rfl⟩
        refine ⟨n, z - ε / 2, z + ε / 2, lt_trans hm10 hl.1.1, by linarith,
          le_trans hr.1.2.le h2r, fun t ht => ?_⟩
        exact (hin t ht).2
      have hn0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
      have hr0 : 0 < r := lt_of_lt_of_le (lt_trans hu1 hu12) hu2
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = r + 1 := ⟨_, rfl⟩
      have hX0 : 0 < X := by rw [hX]; linarith
      have hapc : Continuous a.pos := Complex.continuous_exp.comp a1
      have hK0U : a.pos '' Icc 0 X ⊆ points b.U := (image_subset_range _ _).trans a3
      -- the ray up to the time `c (n + 1)`, with the point zero, is compact
      obtain ⟨-, H₁, τ₁, T₁, E₁, -, -, hH₁, -, hτ₁, htT₁, E11, -, E13, hgex, -⟩ := tr0 _ hn0
      set G : ℝ → ℂ := fun y => Complex.exp (pl p S H₁ τ₁ (E₁ (c ((n:ℝ) + 1) - ‖y‖ ^ 2))) with hGdef
      have hFlim : Tendsto (fun ρ => Complex.exp (pl p S H₁ τ₁ (E₁ ρ))) atBot (𝓝 0) := by
        have h3 : Tendsto (fun ρ => pl p S H₁ τ₁ (E₁ ρ)) atBot (comap Complex.re atBot) :=
          tendsto_comap_iff.2 ((hH₁.grid.line _ hτ₁).lo.comp E13)
        exact (Complex.tendsto_exp_comap_re_atBot.comp h3)
      have hGlim : Tendsto G (cocompact ℝ) (𝓝 0) := by
        have h3 : Tendsto (fun y : ℝ => ‖y‖ ^ 2) (cocompact ℝ) atTop :=
          (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
        have h4 : Tendsto (fun y : ℝ => c ((n:ℝ) + 1) - ‖y‖ ^ 2) (cocompact ℝ) atBot := by
          simp only [sub_eq_add_neg]
          exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp h3)
        exact hFlim.comp h4
      have hGc : Continuous G := Complex.continuous_exp.comp ((hH₁.grid.line _ hτ₁).cont.comp
        (E11.comp (continuous_const.sub (continuous_norm.pow 2))))
      have hK1c : IsCompact (insert (0:ℂ) (range G)) := hGlim.isCompact_insert_range_of_cocompact hGc
      have hK1U : insert (0:ℂ) (range G) ⊆ points b.U := by
        refine insert_subset h₀ ?_
        rintro _ ⟨y, rfl⟩
        have h3 : c ((n:ℝ) + 1) - ‖y‖ ^ 2 ≤ c ((n:ℝ) + 1) := sub_le_self _ (sq_nonneg _)
        show Complex.exp _ ∈ points b.U
        rw [hgex _ (le_trans h3 htT₁.le)]
        exact hgU _ (hlow _ (hct _ hn0) h3)
      -- a time of the ray outside the path and the ray so far
      obtain ⟨s', hs', hout⟩ := hK (a.pos '' Icc 0 X ∪ insert (0:ℂ) (range G))
        ((isCompact_Icc.image hapc).union hK1c) (union_subset hK0U hK1U)
      have hlate : c ((n:ℝ) + 1) < c s' := by
        by_contra hle
        have hle' : c s' ≤ c ((n:ℝ) + 1) := not_lt.1 hle
        refine hout (Or.inr (mem_insert_of_mem _ ⟨Real.sqrt (c ((n:ℝ) + 1) - c s'), ?_⟩))
        have h3 : ‖Real.sqrt (c ((n:ℝ) + 1) - c s')‖ ^ 2 = c ((n:ℝ) + 1) - c s' := by
          rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 hle')]
        show Complex.exp (pl p S H₁ τ₁ (E₁ (c ((n:ℝ) + 1) - _))) = _
        rw [h3, sub_sub_cancel, hgex _ (le_trans hle' htT₁.le), hgV s' hs']
      -- one plane field for the ray up to that time and for the path up to `X`
      have hpconn : IsPathConnected (points b.U) := (b.U.isOpen.isConnected_iff_isPathConnected).1 hb.2.1
      obtain ⟨ζ, hζ⟩ := hpconn.joinedIn 0 h₀ (a.pos 0) (a3 ⟨0, rfl⟩)
      set K : Set ℂ := range ζ ∪ a.pos '' Icc 0 X with hKdef
      have hKcpt : IsCompact K := (isCompact_range ζ.continuous).union (isCompact_Icc.image hapc)
      have hKc : IsConnected K := by
        refine ⟨⟨0, Or.inl ⟨0, ζ.source⟩⟩, IsPreconnected.union (a.pos 0) ⟨1, ζ.target⟩
          ⟨0, ⟨le_rfl, hX0.le⟩, rfl⟩ (isPreconnected_range ζ.continuous)
          ((isPreconnected_Icc).image _ hapc.continuousOn)⟩
      have hKU : K ⊆ points b.U := union_subset (by rintro _ ⟨q, rfl⟩; exact hζ q) hK0U
      obtain ⟨cc, H, τ, T, E, hKcc, hin, hH, hfc, hτ, htT, E1, E2, E3, -, htr⟩ :=
        supply_transfer a7 a5 a6 hKcpt hKc hKU (Or.inl ⟨0, ζ.source⟩) V c hV hc hcm hgV hs' (hct s' hs')
      obtain ⟨j', hj'⟩ := Fl.plane hX0 (subset_closure.trans hin.2) hfc a2
        fun t ht => hKcc (Or.inr ⟨t, ht, rfl⟩)
      set b' : ℝ → ℂ := fun ρ => a.u (IGBlueprint.Lib.N29_12Fin.stretch X ρ) with hb'
      have hbc : Continuous b' := a1.comp (stretch_cont X)
      have hτj : τ + (j:ℝ) * p.r ∈ Hts p (θ * p.σ) (φ * p.σ) := hH.grid.mem _ hτ j
      have hline := hH.grid.line _ hτj
      have hkey : ∀ s : ℝ, 0 < s → c s < T →
          pl p S H (τ + (j:ℝ) * p.r) (E (c s)) = V s + (j : ℂ) * (2 * (π:ℂ) * Complex.I) := by
        intro s hs0 hsT
        rw [hH.grid.shift _ hτ j, htr s hs0 hsT]
        unfold IGBlueprint.deck fullTurn
        push_cast
        ring
      have hsn : ∀ s ∈ Icc (1 / ((n:ℝ) + 1)) ((n:ℝ) + 1),
          0 < s ∧ c s ≤ c ((n:ℝ) + 1) ∧ c s < c s' ∧ c s < T := by
        intro s hsI
        have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsI.1
        have h3 : c s ≤ c ((n:ℝ) + 1) := hcm.monotoneOn hs0 hn0 hsI.2
        exact ⟨hs0, h3, lt_of_le_of_lt h3 hlate, lt_trans (lt_of_le_of_lt h3 hlate) htT⟩
      have hstm := stretch_mono hX0
      obtain ⟨ρa, hρa⟩ := exists_stretch hX0 (t := u₁) ⟨hu1, by rw [hX]; linarith⟩
      obtain ⟨ρb, hρb⟩ := exists_stretch hX0 (t := u₂) ⟨lt_trans hu1 hu12, by rw [hX]; linarith⟩
      obtain ⟨ρ₁, hρ₁⟩ := exists_stretch hX0 (t := r) ⟨hr0, by rw [hX]; linarith⟩
      have hab : ρa < ρb := hstm.lt_iff_lt.1 (by rw [hρa, hρb]; exact hu12)
      have hmemI : ∀ ρ ∈ Icc ρa ρb, IGBlueprint.Lib.N29_12Fin.stretch X ρ ∈ Icc u₁ u₂ := fun ρ hρ =>
        ⟨hρa ▸ hstm.monotone hρ.1, hρb ▸ hstm.monotone hρ.2⟩
      have hrange : b' '' Icc ρa ρb ⊆ range (pl p S H (τ + (j:ℝ) * p.r)) := by
        rintro _ ⟨ρ, hρ, rfl⟩
        obtain ⟨s, hsI, hse⟩ := hall _ (hmemI ρ hρ)
        obtain ⟨hs0, -, -, hsT⟩ := hsn s hsI
        exact ⟨E (c s), (hkey s hs0 hsT).trans hse⟩
      obtain ⟨ρ₀, hρ₀, s₀, hc0, hco⟩ := IGBlueprint.Lib.N29_11Fin.exists_run hline hbc (z := 0)
        (fun t => by rw [prj_zero]; exact (hj' t).locArc) hab hrange
      rw [prj_zero, prj_zero] at hco
      have hcon := fun s ρ (he : pl p S H (τ + (j:ℝ) * p.r) s = b' ρ) =>
        hH.con hp hj' _ hτj s ρ he
      have hmult : ∃ m : ℤ, τ + (j:ℝ) * p.r - (φ * p.σ + j' * p.r) = m * period p.q := by
        by_contra hm
        have hnr := (hcon s₀ ρ₀ hc0).2 hm
        rcases hco with h3 | h3
        · exact hnr.out h3
        · exact hnr.rev h3
      have hcr := fun s ρ (he : pl p S H (τ + (j:ℝ) * p.r) s = b' ρ) => (hcon s ρ he).1 hmult
      have hco' := hco.resolve_right (hcr s₀ ρ₀ hc0).norev
      have hstay := IGBlueprint.Lib.N29_12Fin.mem_of_co hline hbc hcr hc0 hco'
      -- the time of the path as a time of the line
      set σ' : ℝ → ℝ := fun ρ => Function.invFun (pl p S H (τ + (j:ℝ) * p.r)) (b' ρ) with hσ'
      have hσc : ContinuousOn σ' (Ici ρ₀) :=
        (IGBlueprint.Lib.N29_1.continuousOn_time hline).comp hbc.continuousOn fun ρ hρ => hstay ρ hρ
      have hσe : ∀ ρ, ρ₀ ≤ ρ → pl p S H (τ + (j:ℝ) * p.r) (σ' ρ) = b' ρ := fun ρ hρ =>
        Function.invFun_eq (hstay ρ hρ)
      have hρ01 : ρ₀ ≤ ρ₁ := le_trans hρ₀.2 (hstm.le_iff_le.1 (by rw [hρb, hρ₁]; exact hu2))
      have hσ0 : σ' ρ₀ < E (c s') := by
        obtain ⟨s, hsI, hse⟩ := hall _ (hmemI ρ₀ hρ₀)
        obtain ⟨hs0, -, hss, hsT⟩ := hsn s hsI
        have h3 : σ' ρ₀ = E (c s) :=
          hline.inj ((hσe ρ₀ le_rfl).trans ((hkey s hs0 hsT).trans hse).symm)
        rw [h3]
        exact E2 (mem_Iic.2 hsT.le) (mem_Iic.2 htT.le) hss
      have hσ1 : σ' ρ₁ < E (c s') := by
        by_contra hle
        obtain ⟨ρ', hρ', he'⟩ := intermediate_value_Icc hρ01 (hσc.mono Icc_subset_Ici_self)
          ⟨hσ0.le, not_lt.1 hle⟩
        have h3 : b' ρ' = V s' + (j : ℂ) * (2 * (π:ℂ) * Complex.I) := by
          rw [← hσe ρ' hρ'.1, he', hkey s' hs' htT]
        have h4 : a.pos (IGBlueprint.Lib.N29_12Fin.stretch X ρ') = Complex.exp (V s') := by
          show Complex.exp (b' ρ') = _
          rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        exact hout (Or.inl ⟨IGBlueprint.Lib.N29_12Fin.stretch X ρ', ⟨(stretch_mem hX0 ρ').1.le, (stretch_mem hX0 ρ').2.le⟩, h4⟩)
      obtain ⟨r₀, hr1, hr2⟩ := ((E3.eventually (eventually_le_atBot (σ' ρ₁))).and
        (eventually_le_atBot (c s'))).exists
      obtain ⟨r', hr', hEr⟩ := intermediate_value_Icc hr2 E1.continuousOn ⟨hr1, hσ1.le⟩
      have hr's : r' < c s' := lt_of_le_of_ne hr'.2 fun he => by
        rw [he] at hEr
        exact absurd hEr hσ1.ne'
      obtain ⟨s'', hs'', hcs⟩ := himg r' (hlow _ (hct s' hs') hr's.le)
      refine ⟨s'', hs'', ?_⟩
      show V s'' + (j : ℂ) * (2 * (π:ℂ) * Complex.I) = a.u r
      have h3 := hkey s'' hs'' (by rw [hcs]; exact lt_trans hr's htT)
      rw [hcs, hEr, hσe ρ₁ hρ01] at h3
      rw [← h3]
      show a.u (IGBlueprint.Lib.N29_12Fin.stretch X ρ₁) = a.u r
      rw [hρ₁]

end IGBlueprint.R4AOff
