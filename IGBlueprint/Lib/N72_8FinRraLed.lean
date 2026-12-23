import IGBlueprint.Lib.N72_8FinRraDefs
import IGBlueprint.Lib.N72_8FinRidWin

/-!
# Node 72.8, `RayRid`: from a gate line to a led passage, and from a led passage to a ride

`led_of_lead`: a passage which is led by a good gate line through a gate chart is led by its strand. `rides_of_led`: a simple curve with the germ of a led passage over the
half-plane rides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rra

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample fromRoot)
open IGBlueprint.Lib.N27_5Fin (Lead)
open IGBlueprint.Lib.N28_4Fin (Germ Germ.trans)
open IGBlueprint.Lib.N72_8Fin.Goi (Rides lift_turn)

variable {k : ℝ} {C : Set Sample}

/-- **A passage led by a good gate line is led by its strand.** -/
theorem led_of_lead {O : Window} {h : Fld O} {g : GatePair} {H' : HField} {G : GateChart} {a : Passage} {τ : ℝ → ℝ} {s₀ s₁ s : ℝ} {m : ℤ}
    (hL : H' ∈ LineGood C k g) (hG : G.good O) (hf : coordField G.cap G.map G.arg (chi k) h = restrictField G.cap H')
    (L : Lead k G a (g.first k H') τ s₀ s₁ m) (hs : s ∈ Ioo s₀ s₁) : Led C k h a s := by
  obtain ⟨X, κ, hX, R⟩ := hL
  obtain ⟨c1, -, c2, c3, c4, c5, -, -⟩ := hG
  have hu := L.mem (Ioo_subset_Ioc_self hs)
  have hu' : τ s ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hu
  have hp : ∀ r ∈ Ioc s₀ s₁, X.η (κ (τ r)) + g.x ∈ points G.cap ∧ G.map (X.η (κ (τ r)) + g.x) = a.pos r := fun r hr => by
    have h1 := R.pos _ (L.maps' (Ioc_subset_Icc_self hr))
    exact ⟨h1 ▸ L.cap r hr, h1 ▸ L.pos r hr⟩
  have hκ0 : 0 < κ (τ s) := by
    have := R.mono ⟨le_rfl, one_pos⟩ hu' hu.1
    rwa [R.zero] at this
  have hT : Continuous fun z : ℂ => z + (g.x : ℂ) := by fun_prop
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (G.cap.isOpen.preimage hT) _ (hp s (Ioo_subset_Ioc_self hs)).1
  have hB : MapsTo (fun z : ℂ => z + (g.x : ℂ)) (ball (X.η (κ (τ s))) ρ) (points G.cap) := fun z hz => hball hz
  have hiT : InjOn (fun z : ℂ => z + (g.x : ℂ)) (ball (X.η (κ (τ s))) ρ) := fun z _ w _ hzw => add_right_cancel hzw
  have hdT : DifferentiableOn ℂ (fun z : ℂ => z + (g.x : ℂ)) (ball (X.η (κ (τ s))) ρ) := by fun_prop
  have hup : ball (X.η (κ (τ s))) ρ ⊆ H := fun z hz => by
    have h1 : 0 < (z + (g.x : ℂ)).im := c1 (hB hz)
    show 0 < z.im
    simpa using h1
  have hd := c2.comp hdT hB
  have hi := c3.comp hiT hB
  have hm := c4.comp hB
  have hlift : Lift (ball (X.η (κ (τ s))) ρ) (G.map ∘ fun z : ℂ => z + (g.x : ℂ)) fun z => G.arg (z + g.x) := by
    refine ⟨c5.1.comp hT.continuousOn hB, fun z hz => ?_⟩
    have e : deriv (G.map ∘ fun z : ℂ => z + (g.x : ℂ)) z = deriv G.map (z + g.x) := deriv_comp_add_const G.map (g.x : ℂ) z
    rw [e]; exact c5.2 _ (hB hz)
  refine ⟨_, X, _, G.map ∘ fun z : ℂ => z + (g.x : ℂ), fun z => G.arg (z + g.x) + 2 * π * m, κ (τ s), ρ, hX, hκ0, R.lt _ hu', hρ, hup, hd, hi, hm,
    lift_turn hlift m, ?_, ?_⟩
  · have hle : win (ball (X.η (κ (τ s))) ρ) ≤ hWin := by
      show points (win (ball (X.η (κ (τ s))) ρ)) ⊆ points hWin
      rw [points_disc]; exact hup
    have hW : MapsTo (fun z : ℂ => z + (g.x : ℂ)) (points hWin) (points hWin) := fun z hz => by
      have h1 : 0 < z.im := hz
      show 0 < (z + (g.x : ℂ)).im
      simpa using h1
    have hcap : G.cap ≤ hWin := fun z hz => c1 hz
    rw [← points_disc] at hB hiT hdT hd hi hm hlift
    have hoff : a.offset + m * period k = -g.α * chi k := L.off
    have e1 : restrictField (win (ball (X.η (κ (τ s))) ρ)) (fromRoot k g.x g.α H') =
        pullAdd (win (ball (X.η (κ (τ s))) ρ)) (fun z : ℂ => z + (g.x : ℂ)) (fun _ => g.α * chi k) (restrictField G.cap H') := by
      rw [N25_6Fin.pullAdd_restr hdT hiT hB hcap continuousOn_const]
      exact N21_2.restrictField_pullAdd (U := hWin) hle (by fun_prop) (fun z _ w _ hzw => add_right_cancel hzw) hW continuousOn_const H'
    rw [e1, ← hf]
    unfold coordField
    have hc5 : ContinuousOn (fun z : ℂ => -chi k * G.arg z) (points G.cap) := continuousOn_const.mul c5.1
    rw [N4_6FieldCompose.pullAdd_comp c2 c3 c4 hc5 hdT hiT hB continuousOn_const]
    have hc : ContinuousOn (fun z : ℂ => -chi k * (G.arg (z + g.x) + 2 * π * m)) (points (win (ball (X.η (κ (τ s))) ρ))) :=
      continuousOn_const.mul (hlift.1.add continuousOn_const)
    have h2 := N21_2Fin.pullAdd_shift hd hi hm hc 0 a.offset (g' := fun z => -chi k * G.arg (z + g.x) + g.α * chi k) (fun z _ => by
      dsimp only
      have : period k = 2 * π * chi k := rfl
      rw [this] at hoff
      linear_combination hoff) h
    rw [N25_2Pin.shift_zero, zero_sub] at h2
    exact h2
  · set ε := min (s - s₀) (s₁ - s) / 2 with hε
    have hε0 : 0 < min (s - s₀) (s₁ - s) := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hI : Icc (s - ε) (s + ε) ⊆ Ioc s₀ s₁ := fun r hr => by
      have := min_le_left (s - s₀) (s₁ - s)
      have := min_le_right (s - s₀) (s₁ - s)
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hI' : Icc (s - ε) (s + ε) ⊆ Icc s₀ s₁ := hI.trans Ioc_subset_Icc_self
    refine ⟨ε, half_pos hε0, fun r => (κ (τ r) : ℝ), rfl, ?_, fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
    · exact NNReal.continuous_coe.comp_continuousOn (R.cont.comp (L.cont.mono hI') fun r hr => L.maps' (hI' hr))
    · exact NNReal.coe_lt_coe.2 (R.mono (L.maps' (hI' hr)) (L.maps' (hI' hr')) (L.mono (hI' hr) (hI' hr') hrr))
    · show G.map (X.η (κ (τ r) : ℝ).toNNReal + g.x) = a.pos r
      rw [Real.toNNReal_coe]; exact (hp r (hI hr)).2

/-- A point of the sphere whose value is in the half-plane. -/
theorem eq_pt_of_value {p : Sph} {z : ℂ} (hz : z ∈ H) (h : value p = z) : p = pt z := by
  induction p using OnePoint.rec with
  | infty =>
    exfalso
    have h0 : value (OnePoint.infty : Sph) = 0 := rfl
    rw [h0] at h
    have : 0 < z.im := hz
    rw [← h] at this
    simp at this
  | coe w =>
    have h0 : value (w : Sph) = w := rfl
    rw [← h, h0]; rfl

/-- **A simple curve with the germ of a led passage rides.** -/
theorem rides_of_led {h : HField} {a : Passage} {A : Curve} {θ t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hθ : a.offset = -θ * chi k)
    (hA : Germ (fun r => value (A.run r)) a.pos t s) (H : Led C k h a s) : Rides C k θ h A t := by
  obtain ⟨v, X, h', φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H
  obtain ⟨ε₁, hε₁, σ, e1, e2, e3, e4⟩ := N29_11Fin.Germ.symm (Germ.trans hA h11)
  have hs₀ : (s₀ : ℝ).toNNReal = s₀ := Real.toNNReal_coe
  have hηc : Continuous fun s : ℝ => X.η s.toNNReal := h1.reg.cont.comp continuous_real_toNNReal
  have k1 : ∀ᶠ r : ℝ in 𝓝 (s₀ : ℝ), 0 < r ∧ ENNReal.ofReal r < X.life ∧ X.η r.toNNReal ∈ ball (X.η s₀) ρ ∧ σ r ∈ Ioo (0 : ℝ) 1 := by
    refine (lt_mem_nhds (NNReal.coe_pos.2 h2)).and (((ENNReal.continuous_ofReal.tendsto (s₀ : ℝ)).eventually (Iio_mem_nhds ?_)).and
      ((hηc.continuousAt.eventually ?_).and ((e2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually ?_)))
    · rw [ENNReal.ofReal_coe_nnreal]; exact h3
    · show ∀ᶠ y in 𝓝 (X.η (s₀ : ℝ).toNNReal), y ∈ ball (X.η s₀) ρ
      rw [hs₀]; exact ball_mem_nhds _ h4
    · rw [e1]; exact Ioo_mem_nhds ht.1 ht.2
  obtain ⟨δ, hδ, k2⟩ := Metric.eventually_nhds_iff_ball.1 k1
  set ε := min ε₁ (δ / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (half_pos hδ)
  have hI : Icc ((s₀ : ℝ) - ε) (s₀ + ε) ⊆ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁) :=
    Icc_subset_Icc (by linarith [min_le_left ε₁ (δ / 2)]) (by linarith [min_le_left ε₁ (δ / 2)])
  have k3 : ∀ r ∈ Icc ((s₀ : ℝ) - ε) (s₀ + ε), 0 < r ∧ ENNReal.ofReal r < X.life ∧ X.η r.toNNReal ∈ ball (X.η s₀) ρ ∧ σ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    k2 r (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1, min_le_right ε₁ (δ / 2)], by linarith [hr.2, min_le_right ε₁ (δ / 2)]⟩)
  refine ⟨v, X, h', φ, α, s₀, ρ, ε, σ,
    { ready := h1.ready, reg := h1.reg, rad := h4, eps := hε0, low := by linarith [(k3 _ ⟨le_rfl, by linarith⟩).1], high := (k3 _ ⟨by linarith, le_rfl⟩).2.1
      good := ?_
      up := by rw [hs₀]; exact h5
      diff := by rw [hs₀]; exact h6
      inj := by rw [hs₀]; exact h7
      maps := by rw [hs₀]; exact h8
      lift := by rw [hs₀]; exact h9
      fld := by rw [hs₀, h10, hθ]; congr 1; ring
      cont := e2.mono hI
      mono := e3.mono hI
      mem := fun r hr => (k3 r hr).2.2.2
      at_ := e1
      run := fun r hr => ⟨by rw [hs₀]; exact (k3 r hr).2.2.1, eq_pt_of_value (h8 (k3 r hr).2.2.1) (e4 r (hI hr))⟩ }⟩
  filter_upwards [h1.ae] with r hr hr'
  obtain ⟨a1, a2, -, -⟩ := k3 r (Ioo_subset_Icc_self hr')
  exact hr (Real.toNNReal_pos.2 a1) a2

end IGBlueprint.Lib.N72_8Fin.Rra
