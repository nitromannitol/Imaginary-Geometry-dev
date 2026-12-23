import IGBlueprint.Lib.N79_1FedPtcTxt
import IGBlueprint.Lib.N79_1FedPtdLin
import IGBlueprint.Lib.N79_1FedPdsFar

/-!
# Node 79.1, part O1c: the rule at one real point, and the path in the door

The proofs of `N79_1FedPtdLin`, with the rule asked only at the contact and for roots on the side of the tip.
`rule_of_side`: two lines of one field with roots on one side of the real point `x` go on together from `x`, by the second case of `stay_good`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtc

open IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPte
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **The rule for two lines at a real point which is on one side of both roots.** -/
theorem rule_of_side {q : ℝ} (hq : flowing q) (v : ℝ) (n : ℤ) (c ε y c' ε' y' : ℚ) (h1 : 0 < ε) (h2 : 0 < ε') (h3 : |(c' : ℝ) - c| + ε' ≤ ε) (h4 : |(y : ℝ) - c| < ε)
    (h5 : |(y' : ℝ) - c'| < ε') (h6 : ((N79_1FedPsd.flat (v - n * (2 * π * chi q))).word q (-(y : ℝ)) 0).ready) (h7 : ((N79_1FedPsd.flat v).word q (-(y' : ℝ)) 0).ready) :
    ∀ᵐ h ∂(N79_1FedPsd.flat v).law, ∀ x : ℝ, 0 < (x + y) * (x + y') →
      GoesOnAt (flatLine q v c' ε' y' (restrictField (halfDisc c' ε') (restrictField (halfDisc c ε) h)))
        (flatLine q (v - n * (2 * π * chi q)) c ε y (shift (restrictField (halfDisc c ε) h) (-(n * (2 * π * chi q))))).trace x :=
  (N79_1FedPds.stay_good q hq v n c ε y c' ε' y' h1 h2 h3 h4 h5 h6 h7).mono fun _ H x hx σ₁ σ₂ a1 a2 a3 a4 a5 => H σ₁ σ₂ a1 a2 a3 ⟨x, a4, .inr hx⟩ a5

theorem along_step_at {E : ℝ → Sph} (hc : ContinuousOn E (Icc 0 1)) (hi : InjOn E (Icc 0 1)) {L' : Curve} (h : (Curve.ofFun E).subarc L') {Z : Set Sph}
    {x : ℝ} (hZ : GoesOnAt L' Z x) {u₁ u₀ : ℝ} (h1 : 0 ≤ u₁) (h2 : u₁ < u₀) (h3 : u₀ < 1) (hre : E u₀ = pt x) (hb : ∀ u ∈ Icc u₁ u₀, E u ∈ Z) :
    ∃ u₂, u₀ < u₂ ∧ u₂ ≤ 1 ∧ ∀ u ∈ Icc u₀ u₂, E u ∈ Z := by
  obtain ⟨P, hP, Q, hQ, e⟩ := h
  have hrc : Continuous L'.run := N17_2Window.continuous_run L'
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s => L'.run (P + (Q - P) * s)) (hrc.comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := N27_5.run_param hc hi
  set ψ : ℝ → ℝ := fun s => φ (projIcc 0 1 zero_le_one (κ s)) with hψ
  have hψc : ContinuousOn ψ (Icc 0 1) :=
    (continuous_subtype_val.comp (φ.continuous.comp continuous_projIcc)).comp_continuousOn hκ.cont
  have hψm : MonotoneOn ψ (Icc 0 1) := fun a ha b hb hab => φ.monotone (monotone_projIcc _ (hκ.mono ha hb hab))
  have hψI : ∀ s, ψ s ∈ Icc (0:ℝ) 1 := fun s => (φ _).2
  have h0 : ψ 0 = 0 := by
    show ((φ (projIcc 0 1 zero_le_one (κ 0)) : unitInterval) : ℝ) = 0
    rw [hκ.zero, projIcc_left]; exact congrArg Subtype.val φ.map_bot
  have h1' : ψ 1 = 1 := by
    show ((φ (projIcc 0 1 zero_le_one (κ 1)) : unitInterval) : ℝ) = 1
    rw [hκ.one, projIcc_right]; exact congrArg Subtype.val φ.map_top
  have hrun : ∀ s ∈ Icc (0:ℝ) 1, L'.run (P + (Q - P) * s) = E (ψ s) := fun s hs => by
    have a1 : (Curve.ofFun fun s => L'.run (P + (Q - P) * s)).run (κ s) = L'.run (P + (Q - P) * s) := hκ.run s hs
    have a2 : (Curve.ofFun fun s => L'.run (P + (Q - P) * s)) = Curve.ofFun E := e
    have a3 := hφ (projIcc 0 1 zero_le_one (κ s))
    rw [a2] at a1
    rw [← a1, ← a3, projIcc_of_mem _ (hκ.maps hs)]
  have hPQ : P < Q := by
    refine hQ.1.lt_of_ne fun h => ?_
    have b0 := hrun 0 ⟨le_rfl, zero_le_one⟩
    have b1 := hrun 1 ⟨zero_le_one, le_rfl⟩
    rw [← h, sub_self, zero_mul] at b0 b1
    have := hi (hψI 0) (hψI 1) (b0.symm.trans b1)
    rw [h0, h1'] at this
    exact zero_ne_one this
  have hd : 0 < Q - P := by linarith
  -- the last parameter of the time `u₀`
  set S : Set ℝ := {s ∈ Icc (0:ℝ) 1 | ψ s = u₀} with hS
  have hSc : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun s hs => hs.1)
    exact hψc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := u₀))
  obtain ⟨s', hs', es'⟩ : u₀ ∈ ψ '' Icc 0 1 := intermediate_value_Icc zero_le_one hψc (by rw [h0, h1']; exact ⟨(h1.trans h2.le), h3.le⟩)
  obtain ⟨s₂, hs₂, hmax⟩ := hSc.exists_isGreatest ⟨s', hs', es'⟩
  obtain ⟨s₁, hs₁, es₁⟩ : u₁ ∈ ψ '' Icc 0 1 := intermediate_value_Icc zero_le_one hψc (by rw [h0, h1']; exact ⟨h1, (h2.trans h3).le⟩)
  have h12 : s₁ < s₂ := by
    by_contra hn
    have := hψm hs₂.1 hs₁ (not_lt.1 hn)
    rw [hs₂.2, es₁] at this
    linarith
  have hs21 : s₂ < 1 := hs₂.1.2.lt_of_ne fun h => by
    have := hs₂.2; rw [h, h1'] at this; linarith
  obtain ⟨σ₃, hσ1, hσ2, hσ3⟩ := hZ (P + (Q - P) * s₁) (P + (Q - P) * s₂) (by have := mul_nonneg hd.le hs₁.1; linarith [hP.1])
    (by nlinarith) (by nlinarith [hQ.2]) (by rw [hrun s₂ hs₂.1, hs₂.2]; exact hre) fun σ hσ => by
      have g1 : (σ - P) / (Q - P) ∈ Icc s₁ s₂ := ⟨by rw [le_div_iff₀ hd]; linarith [hσ.1], by rw [div_le_iff₀ hd]; linarith [hσ.2]⟩
      have g2 : (σ - P) / (Q - P) ∈ Icc (0:ℝ) 1 := ⟨hs₁.1.trans g1.1, g1.2.trans hs₂.1.2⟩
      have g3 := hrun _ g2
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel] at g3
      rw [g3]
      refine hb _ ⟨?_, ?_⟩
      · rw [← es₁]; exact hψm hs₁ g2 g1.1
      · rw [← hs₂.2]; exact hψm g2 hs₂.1 g1.2
  set s₃ : ℝ := min 1 ((σ₃ - P) / (Q - P)) with hs₃
  have h23 : s₂ < s₃ := lt_min hs21 (by rw [lt_div_iff₀ hd]; linarith)
  have hs3 : s₃ ∈ Icc (0:ℝ) 1 := ⟨hs₂.1.1.trans h23.le, min_le_left _ _⟩
  refine ⟨ψ s₃, ?_, (hψI _).2, fun u hu => ?_⟩
  · have g1 := hψm hs₂.1 hs3 h23.le
    rw [hs₂.2] at g1
    exact g1.lt_of_ne fun h => absurd (hmax ⟨hs3, h.symm⟩) (not_le.2 h23)
  · obtain ⟨s, hs, es⟩ := intermediate_value_Icc h23.le (hψc.mono (Icc_subset_Icc hs₂.1.1 hs3.2)) (by rw [hs₂.2]; exact hu)
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs₂.1.1.trans hs.1, hs.2.trans hs3.2⟩
    rw [← es, ← hrun s hsI]
    refine hσ3 _ ⟨by nlinarith [hs.1], ?_⟩
    have g2 := hs.2.trans (min_le_right _ _)
    rw [le_div_iff₀ hd] at g2
    linarith

variable {q val : ℝ} {c ε : ℚ} {f : ℂ → ℂ} {G : Fld (halfDisc c ε)} {T : ℝ≥0 → ℂ} {r : Radial} {s : ℝ≥0} {d : Door} {A : Curve} {θ : ℝ → ℝ≥0} {t ξ η : ℝ} {D : ℝ → ℂ}

/-- **The path goes on in the door** along each set along which the lines of `RunsAt` go on. -/
theorem stay_doorS {G : Fld (halfDisc d.c d.ε)} (hθ : Continuous θ) (hθm : StrictMonoOn θ (Icc 0 1)) (hR : Ride s d A θ t ξ η D)
    (hd : 0 < d.ε) (hi : InjOn f (ball ((-(d.c : ℝ) : ℝ) : ℂ) (2 * (d.ε : ℝ)))) (hTi : Function.Injective T) (hT : ∀ v ∈ Icc (t - η) (t + η), T (θ v - s) = f (D v))
    {w₀ : ℝ} (hrun : RunsAtS q val d.c d.ε f G T (θ t - s) w₀ ξ) {Z : Set Sph}
    (hZ : ∀ c' ε' y : ℚ, 0 < ε' → |(c' : ℝ) - d.c| + ε' ≤ d.ε → |(y : ℝ) - c'| < ε' → ((N79_1FedPsd.flat val).word q (-(y : ℝ)) 0).ready →
      0 < ((f ξ).re - w₀) * (ξ + y) → GoesOnAt (flatLine q val c' ε' y (restrictField (halfDisc c' ε') G)) Z ξ)
    {u : ℝ} (hut : u < t) (hb : ∀ v ∈ Icc u t, v ∈ Icc (t - η) (t + η) → pt (D v) ∈ Z) : ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, v ∈ Icc (t - η) (t + η) ∧ pt (D v) ∈ Z := by
  obtain ⟨c', ε', y, k1, k2, k3, k4, k5, t₁, t₂, D', l0, l1, l2, m1, m2, m3⟩ := hrun
  have hε : (0:ℝ) < d.ε := by exact_mod_cast hd
  have h12 : t₁ < t₂ := l1.trans l2
  have hd12 : 0 < t₂ - t₁ := by linarith
  set φ : ℝ → ℝ := fun v => ((θ v - s : ℝ≥0) : ℝ) with hφ
  have hφc : Continuous φ := NNReal.continuous_coe.comp (hθ.sub continuous_const)
  have htm : t ∈ Icc (t - η) (t + η) := ⟨by linarith [hR.pos], by linarith [hR.pos]⟩
  have hφm : StrictMonoOn φ (Icc (t - η) (t + η)) := fun a ha b hb hab => by
    refine NNReal.coe_lt_coe.2 (tsub_lt_tsub_right_of_le (hR.late a ha).le ?_)
    exact hθm ⟨(hR.sub ha).1.le, (hR.sub ha).2.le⟩ ⟨(hR.sub hb).1.le, (hR.sub hb).2.le⟩ hab
  have hball : ∀ {ζ : ℂ} {δ : ℝ}, ‖ζ + ((c' : ℚ) : ℝ)‖ < δ → |(c' : ℝ) - d.c| + δ ≤ d.ε → ζ ∈ ball ((-(d.c : ℝ) : ℝ) : ℂ) (2 * (d.ε : ℝ)) := fun {ζ δ} h h' => by
    refine disc_real ?_
    have e1 : ζ + ((d.c : ℝ) : ℂ) = (ζ + ((c' : ℝ) : ℂ)) - (((c' : ℝ) - d.c : ℝ) : ℂ) := by push_cast; ring
    have e2 := norm_sub_le (ζ + ((c' : ℝ) : ℂ)) (((c' : ℝ) - d.c : ℝ) : ℂ)
    rw [← e1, Complex.norm_real, Real.norm_eq_abs] at e2
    linarith
  -- the two curves agree
  have hDD : ∀ v ∈ Icc (t - η) (t + η), φ v ∈ Icc t₁ t₂ → D' (φ v) = D v := fun v hv hv' => by
    obtain ⟨-, n2, n3⟩ := m2 _ hv'
    refine hi (hball n2 k2) (disc_real (core_low hd (hR.mem v hv)).2) ?_
    rw [← n3, ← hT v hv]
    exact congrArg T (Real.toNNReal_coe (r := θ v - s))
  set E : ℝ → Sph := fun u => pt (D' (t₁ + (t₂ - t₁) * u)) with hE
  have haff : ∀ u ∈ Icc (0:ℝ) 1, t₁ + (t₂ - t₁) * u ∈ Icc t₁ t₂ := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hEc : ContinuousOn E (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (m1.comp (by fun_prop) haff)
  have hEi : InjOn E (Icc 0 1) := fun a ha b hb' h => by
    have e0 : D' (t₁ + (t₂ - t₁) * a) = D' (t₁ + (t₂ - t₁) * b) := OnePoint.coe_injective h
    have e1 := (m2 _ (haff a ha)).2.2.trans ((congrArg f e0).trans (m2 _ (haff b hb')).2.2.symm)
    have e2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) (hTi e1)
    simp only [Real.coe_toNNReal _ (l0.trans (haff a ha).1), Real.coe_toNNReal _ (l0.trans (haff b hb').1)] at e2
    exact mul_left_cancel₀ hd12.ne' (add_left_cancel e2)
  have hEval : ∀ v ∈ Icc (t - η) (t + η), φ v ∈ Icc t₁ t₂ → E ((φ v - t₁) / (t₂ - t₁)) = pt (D v) := fun v hv hv' => by
    show pt (D' (t₁ + (t₂ - t₁) * ((φ v - t₁) / (t₂ - t₁)))) = _
    rw [mul_div_cancel₀ _ hd12.ne', add_sub_cancel, hDD v hv hv']
  -- a time shortly before the contact
  have hev : ∀ᶠ v in 𝓝 t, φ v ∈ Ioo t₁ t₂ ∧ v ∈ Ioo (t - η) (t + η) :=
    (hφc.continuousAt.eventually_mem (Ioo_mem_nhds l1 l2)).and (Ioo_mem_nhds (by linarith [hR.pos]) (by linarith [hR.pos]))
  obtain ⟨u', hu1, hu2, hu3⟩ : ∃ u', u < u' ∧ u' < t ∧ ∀ v ∈ Icc u' t, φ v ∈ Ioo t₁ t₂ ∧ v ∈ Ioo (t - η) (t + η) := by
    obtain ⟨l, m, hlm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
    obtain ⟨u', a1, a2⟩ := exists_between (max_lt hut hlm.1)
    exact ⟨u', (le_max_left _ _).trans_lt a1, a2, fun v hv => hsub ⟨((le_max_right _ _).trans_lt a1).trans_le hv.1, hv.2.trans_lt hlm.2⟩⟩
  have hu'm := (hu3 u' ⟨le_rfl, hu2.le⟩)
  have hlt := hφm ⟨hu'm.2.1.le, hu'm.2.2.le⟩ htm hu2
  obtain ⟨u₂, n1, n2, n3⟩ := along_step_at hEc hEi m3 (hZ c' ε' y k1 k2 k3 k4 k5) (u₁ := (φ u' - t₁) / (t₂ - t₁)) (u₀ := (φ t - t₁) / (t₂ - t₁))
    (div_nonneg (by linarith [hu'm.1.1]) hd12.le) (div_lt_div_of_pos_right (by linarith) hd12) (by rw [div_lt_one hd12]; linarith [l2])
    (by rw [hEval t htm ⟨l1.le, l2.le⟩, hR.root]) fun z hz => by
      obtain ⟨v, hv, ev⟩ := intermediate_value_Icc hu2.le hφc.continuousOn (show t₁ + (t₂ - t₁) * z ∈ Icc (φ u') (φ t) from by
        have a1 := hz.1; have a2 := hz.2
        rw [div_le_iff₀ hd12] at a1
        rw [le_div_iff₀ hd12] at a2
        exact ⟨by linarith, by linarith⟩)
      have g1 := hu3 v hv
      have g2 : v ∈ Icc (t - η) (t + η) := ⟨g1.2.1.le, g1.2.2.le⟩
      show pt (D' (t₁ + (t₂ - t₁) * z)) ∈ Z
      rw [← ev, hDD v g2 ⟨g1.1.1.le, g1.1.2.le⟩]
      exact hb v ⟨hu1.le.trans hv.1, hv.2⟩ g2
  have hev2 : ∀ᶠ v in 𝓝 t, φ v < t₁ + (t₂ - t₁) * u₂ := by
    refine hφc.continuousAt.eventually_lt_const ?_
    rw [div_lt_iff₀ hd12] at n1; linarith
  obtain ⟨l, m, hlm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hev.and hev2)
  obtain ⟨w, w1, w2⟩ := exists_between hlm.2
  have hw := hsub ⟨hlm.1.trans w1, w2⟩
  refine ⟨w, w1, (hR.sub ⟨hw.1.2.1.le, hw.1.2.2.le⟩).2, fun v hv => ?_⟩
  obtain ⟨g1, g2⟩ := hsub ⟨hlm.1.trans_le hv.1, hv.2.trans_lt w2⟩
  have g3 : v ∈ Icc (t - η) (t + η) := ⟨g1.2.1.le, g1.2.2.le⟩
  refine ⟨g3, ?_⟩
  rw [← hEval v g3 ⟨g1.1.1.le, g1.1.2.le⟩]
  refine n3 _ ⟨div_le_div_of_nonneg_right ?_ hd12.le, ?_⟩
  · linarith [hφm.monotoneOn htm g3 hv.1]
  · rw [div_le_iff₀ hd12]; have : φ v < t₁ + (t₂ - t₁) * u₂ := g2
    linarith

end IGBlueprint.Lib.N79_1FedPtc
