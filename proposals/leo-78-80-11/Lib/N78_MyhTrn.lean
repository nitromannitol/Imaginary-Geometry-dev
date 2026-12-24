import IGBlueprint.Lib.N79_1RulPstValTrn
import IGBlueprint.Lib.N78_MueCmp

/-!
# Node 78.1, `MoveSideStep`: the turn of a path in the half plane

The lemmas of `N79_1RulPstValTrn` and `N79_1RulPstDtnSec` for a path which is injective up to a time only (a run of finite life).
`exists_sec`: the argument `S` of the secants, principal from the start on. `tip_turn`: a univalent map `F` of the half plane near the identity, off the path, whose
boundary values at `y`, `y'` are the points at the times `s < u`: the argument of its divided difference is `S s u - arg (y' - y)`.
`turn_zero`: an argument of the divided differences of `ψ` which is 0 on the real line has diagonal 0 there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N79_1RulPstVal

variable {η : ℝ≥0 → ℂ} {t t' : ℝ≥0} {S : ℝ≥0 → ℝ≥0 → ℝ}

/-- A path of the closed half plane from 0, simple before `t'`. -/
structure Pth (η : ℝ≥0 → ℂ) (t' : ℝ≥0) : Prop where
  cont : Continuous η
  zero : η 0 = 0
  im : ∀ s, 0 ≤ (η s).im
  inj : InjOn η (Iio t')

/-- `S` is the argument of the secants before the time `t'`, principal from the start on. -/
def PSec (η : ℝ≥0 → ℂ) (t' : ℝ≥0) (S : ℝ≥0 → ℝ≥0 → ℝ) : Prop :=
  ContinuousOn (Function.uncurry S) {q | q.1 < q.2 ∧ q.2 < t'} ∧ (∀ s u : ℝ≥0, s < u → u < t' → ArgOf (S s u) (η u - η s)) ∧
    ∀ u : ℝ≥0, 0 < u → u < t' → S 0 u = (η u).arg

/-- The path with a straight line below the start. -/
def long (η : ℝ≥0 → ℂ) (r : ℝ) : ℂ := η r.toNNReal + (min r 0 : ℝ) * Complex.I

theorem long_nn (s : ℝ≥0) : long η s = η s := by
  unfold long; rw [Real.toNNReal_coe, min_eq_right (NNReal.coe_nonneg s)]; simp

theorem long_inj (P : Pth η t') (h' : 0 < t') : InjOn (long η) (Iio (t' : ℝ)) := by
  have neg : ∀ r : ℝ, r < 0 → (long η r).im = r := fun r h => by
    unfold long; rw [Real.toNNReal_of_nonpos h.le, P.zero, min_eq_left h.le]; simp
  have pos : ∀ r : ℝ, 0 ≤ r → long η r = η r.toNNReal := fun r h => by unfold long; rw [min_eq_right h]; simp
  have pim : ∀ r : ℝ, 0 ≤ r → 0 ≤ (long η r).im := fun r h => by rw [pos r h]; exact P.im _
  intro r hr r' hr' h
  rcases lt_or_ge r 0 with a | a <;> rcases lt_or_ge r' 0 with b | b
  · rw [← neg r a, ← neg r' b, h]
  · have h1 := pim r' b
    rw [← h, neg r a] at h1; exact absurd h1 (not_le.2 a)
  · have h1 := pim r a
    rw [h, neg r' b] at h1; exact absurd h1 (not_le.2 b)
  · rw [pos r a, pos r' b] at h
    have hc : ∀ x : ℝ, x < t' → x.toNNReal ∈ Iio t' := fun x hx => NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal']; exact max_lt hx (NNReal.coe_pos.2 h'))
    exact (Real.toNNReal_eq_toNNReal_iff a b).1 (P.inj (hc r hr) (hc r' hr') h)

/-- **The argument of the secants of the path.** -/
theorem exists_sec (P : Pth η t') (h' : 0 < t') : ∃ S, PSec η t' S := by
  set C : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.2 < t'} with hC
  have hCo : IsOpen C := (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hCc : Convex ℝ C := by
    intro a ha b hb x y hx hy hxy
    have ha1 : a.1 < a.2 := ha.1
    have ha2 : a.2 < t' := ha.2
    have hb1 : b.1 < b.2 := hb.1
    have hb2 : b.2 < t' := hb.2
    have hy' : y = 1 - x := by linarith
    refine ⟨?_, ?_⟩
    · show x * a.1 + y * b.1 < x * a.2 + y * b.2
      rcases hx.eq_or_lt with h | h
      · have : 0 < y := by linarith
        nlinarith
      · nlinarith
    · show x * a.2 + y * b.2 < t'
      rcases hx.eq_or_lt with h | h
      · have h1 : y = 1 := by linarith
        rw [← h, h1]; linarith
      · subst hy'; nlinarith
  have hL : Continuous (long η) :=
    (P.cont.comp continuous_real_toNNReal).add ((Complex.continuous_ofReal.comp (continuous_id.min continuous_const)).mul continuous_const)
  have hi := long_inj P h'
  obtain ⟨a₀, ha0, ha1⟩ := exists_between (NNReal.coe_pos.2 h')
  obtain ⟨θ, h1, h2⟩ := exists_arg_convex hCc hCo ⟨(0, a₀), ha0, ha1⟩ (f := fun q => long η q.2 - long η q.1)
    ((hL.comp continuous_snd).sub (hL.comp continuous_fst)).continuousOn fun q hq h => hq.1.ne' (hi hq.2 (hq.1.trans hq.2) (sub_eq_zero.1 h))
  have e0 : long η 0 = 0 := by have := long_nn (η := η) 0; rw [NNReal.coe_zero] at this; rw [this, P.zero]
  have en : ∀ u : ℝ, 0 < u → u < t' → 0 ≤ (long η u).im ∧ long η u ≠ 0 := fun u h3 h4 => by
    refine ⟨?_, fun h5 => h3.ne' (hi h4 (h3.trans h4) (h5.trans e0.symm))⟩
    have h3' : long η u = η u.toNNReal := by rw [← long_nn (η := η), Real.coe_toNNReal u h3.le]
    rw [h3']; exact P.im _
  obtain ⟨j, hj⟩ := arg_const (S := Ioo (0 : ℝ) t') isPreconnected_Ioo (x := fun u => θ (0, u)) (y := fun u => (long η u).arg)
    (h1.comp (by fun_prop) fun u hu => hu)
    (contOn_arg.comp hL.continuousOn fun u hu => en u hu.1 hu.2)
    (z := fun u => long η u) (fun u hu => by
      have h3 := h2 (0, u) hu
      simp only [e0, sub_zero] at h3; exact h3)
    fun u hu => argOf_principal (en u hu.1 hu.2).2
  refine ⟨fun s u => θ (s, u) - j * (2 * π), ?_, fun s u hsu hu => ?_, fun u hu hu' => ?_⟩
  · have h3 : ContinuousOn (fun q : ℝ≥0 × ℝ≥0 => θ ((q.1 : ℝ), (q.2 : ℝ))) {q | q.1 < q.2 ∧ q.2 < t'} :=
      h1.comp (by fun_prop) fun q hq => ⟨NNReal.coe_lt_coe.2 hq.1, NNReal.coe_lt_coe.2 hq.2⟩
    exact h3.sub continuousOn_const
  · have h3 := N27_3Fin.argOf_add_turn (h2 ((s : ℝ), (u : ℝ)) ⟨NNReal.coe_lt_coe.2 hsu, NNReal.coe_lt_coe.2 hu⟩) (-j)
    simp only [long_nn] at h3
    convert h3 using 1
    unfold fullTurn; push_cast; ring
  · have h3 := hj u ⟨NNReal.coe_pos.2 hu, NNReal.coe_lt_coe.2 hu'⟩
    simp only [long_nn] at h3
    show θ (((0 : ℝ≥0) : ℝ), (u : ℝ)) - j * (2 * π) = _
    rw [NNReal.coe_zero, h3]; ring

/-- **The turn of a map onto the outside of the path.** -/
theorem tip_turn {F : ℂ → ℂ} (P : Pth η t') (hF : NearId F) (hm : MapsTo F H H) (hav' : ∀ r ≤ t, ∀ z ∈ H, F z ≠ η r) (ht : t < t') (hS : PSec η t' S)
    {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg F Λ) {y y' : ℝ} {s u : ℝ≥0} (hsu : s < u) (hut : u ≤ t) (hy : F y = η s) (hy' : F y' = η u) :
    Λ ((y : ℂ), (y' : ℂ)) = S s u - ((y' : ℂ) - y).arg := by
  have hu0 : 0 < u := lt_of_le_of_lt zero_le hsu
  have hst : s ≤ t := hsu.le.trans hut
  have hut' : u < t' := hut.trans_lt ht
  have hs0 : (0 : ℝ) ≤ s := s.2
  -- the vertical line above `y'`
  set c : ℝ → ℂ := fun τ => (y' : ℂ) + (max τ 0 : ℝ) * Complex.I with hc
  have hci : ∀ τ, (c τ).im = max τ 0 := fun τ => by simp [hc]
  have hcc : Continuous c := by fun_prop
  have hc0 : c 0 = y' := by simp [hc]
  have hcH : ∀ τ, 0 < τ → c τ ∈ H := fun τ h => by
    show 0 < (c τ).im
    rw [hci]; exact lt_max_of_lt_left h
  have hFcc : Continuous fun τ => F (c τ) := hF.cont.comp_continuous hcc fun τ => by show 0 ≤ (c τ).im; rw [hci]; exact le_max_right _ _
  have him : ∀ τ, 0 ≤ (F (c τ)).im := fun τ => by
    rcases lt_or_ge 0 τ with h | h
    · exact le_of_lt (show 0 < (F (c τ)).im from hm (hcH τ h))
    · have : c τ = y' := by simp [hc, max_eq_right h]
      rw [this, hy']; exact P.im _
  have hav : ∀ r ∈ Icc (0 : ℝ) s, ∀ z ∈ H, F z ≠ η r.toNNReal := fun r hr z hz =>
    hav' _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hst) z hz
  have hne : ∀ r ∈ Icc (0 : ℝ) s, ∀ τ, F (c τ) - η r.toNNReal ≠ 0 := fun r hr τ h => by
    rcases lt_or_ge 0 τ with h1 | h1
    · exact hav r hr _ (hcH τ h1) (sub_eq_zero.1 h)
    · have h2 : c τ = y' := by simp [hc, max_eq_right h1]
      rw [h2, hy'] at h
      have h3 := P.inj hut' (((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hst).trans_lt ht) (sub_eq_zero.1 h)
      have h4 : u ≤ s := by rw [h3]; exact Real.toNNReal_le_iff_le_coe.2 hr.2
      exact absurd hsu (not_lt.2 h4)
  have hpr : ∀ r : ℝ, ((projIcc (0 : ℝ) s hs0 r : Icc (0 : ℝ) s) : ℝ) ∈ Icc (0 : ℝ) s := fun r => (projIcc _ _ _ r).2
  obtain ⟨θ, h1, h2⟩ := exists_arg_convex (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)) isOpen_univ ⟨0, mem_univ _⟩
    (f := fun q => F (c q.2) - η ((projIcc (0 : ℝ) s hs0 q.1 : Icc (0 : ℝ) s) : ℝ).toNNReal)
    ((hFcc.comp continuous_snd).sub (P.cont.comp (continuous_real_toNNReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))))).continuousOn
    fun q _ => hne _ (hpr _) _
  have hθc : Continuous θ := continuousOn_univ.1 h1
  have hθ : ∀ r ∈ Icc (0 : ℝ) s, ∀ τ, ArgOf (θ (r, τ)) (F (c τ) - η r.toNNReal) := fun r hr τ => by
    have h3 := h2 (r, τ) (mem_univ _)
    rwa [projIcc_of_mem hs0 hr] at h3
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, hs0⟩
  have ms : (s : ℝ) ∈ Icc (0 : ℝ) s := ⟨hs0, le_rfl⟩
  have e0 : η (0 : ℝ).toNNReal = 0 := by rw [Real.toNNReal_zero, P.zero]
  -- the side of the start
  obtain ⟨j, hj⟩ := arg_const (S := (univ : Set ℝ)) isPreconnected_univ (x := fun τ => θ (0, τ)) (y := fun τ => (F (c τ)).arg)
    (hθc.comp (by fun_prop)).continuousOn
    (contOn_arg.comp hFcc.continuousOn fun τ _ => ⟨him τ, by have := hne 0 m0 τ; rwa [e0, sub_zero] at this⟩)
    (z := fun τ => F (c τ)) (fun τ _ => by have := hθ 0 m0 τ; rwa [e0, sub_zero] at this)
    fun τ _ => argOf_principal (by have := hne 0 m0 τ; rwa [e0, sub_zero] at this)
  -- the side of `y'`
  obtain ⟨i, hi'⟩ := arg_const (S := Icc (0 : ℝ) s) isPreconnected_Icc (x := fun r => θ (r, 0)) (y := fun r => S r.toNNReal u)
    (hθc.comp (by fun_prop)).continuousOn
    (hS.1.comp (f := fun r : ℝ => (r.toNNReal, u)) (by fun_prop) fun r hr => ⟨(Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt hsu, hut'⟩)
    (z := fun r => η u - η r.toNNReal) (fun r hr => by have := hθ r hr 0; rwa [hc0, hy'] at this)
    fun r hr => hS.2.1 _ _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt hsu) hut'
  have key : θ (s, 0) - j * (2 * π) = S s u := by
    have a1 := hi' 0 m0
    have a2 := hj 0 (mem_univ _)
    have a3 := hi' s ms
    simp only [Real.toNNReal_zero, Real.toNNReal_coe, hc0, hy'] at a1 a2 a3
    rw [hS.2.2 u hu0 hut'] at a1
    linarith
  -- the formula above the real line
  have up : ∀ τ : ℝ, 0 < τ → Λ ((y : ℂ), c τ) = θ (s, τ) - j * (2 * π) - (c τ - y).arg := fun τ hτ => by
    refine sec_tip hF hΛ (η := fun r => η r.toNNReal) hs0 (P.cont.comp continuous_real_toNNReal).continuousOn (by simp only [e0]; rfl)
      (fun z hz => hm hz) hav (W := y) (by simp only [Real.toNNReal_coe]; exact hy) (hcH τ hτ) (R := fun r => θ (r, τ) - j * (2 * π))
      ((hθc.comp (by fun_prop)).sub continuous_const).continuousOn (fun r hr => ?_) ?_
    · have h3 := N27_3Fin.argOf_add_turn (hθ r hr τ) (-j)
      convert h3 using 1
      unfold fullTurn; push_cast; ring
    · have a2 := hj τ (mem_univ _)
      simp only [e0, sub_zero] at a2 ⊢
      rw [a2]; ring
  have hyy : y' ≠ y := fun h => by
    rw [h, hy] at hy'; exact hsu.ne (P.inj (hsu.trans hut') hut' hy')
  have hT : Tendsto (fun τ => ((y : ℂ), c τ)) (𝓝[>] (0 : ℝ)) (𝓝[Tq (F)] ((y : ℂ), (y' : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun τ => ((y : ℂ), c τ)) (𝓝 (0 : ℝ)) (𝓝 ((y : ℂ), c 0)) := (continuous_const.prodMk hcc).tendsto _
      rw [hc0] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      refine Or.inr ⟨by simp, le_of_lt (hcH τ hτ), fun h3 => ?_⟩
      have h3 : F y = F (c τ) := h3
      have h4 := hav s ms _ (hcH τ hτ)
      rw [← h3, Real.toNNReal_coe] at h4
      exact h4 hy
  have l1 : Tendsto (fun τ => Λ ((y : ℂ), c τ)) (𝓝[>] (0 : ℝ)) (𝓝 (Λ ((y : ℂ), (y' : ℂ)))) := by
    refine (hΛ.cont _ (Or.inr ⟨by simp, by simp, ?_⟩)).tendsto.comp hT
    show F y ≠ F y'
    rw [hy, hy']; exact fun h => hsu.ne (P.inj (hsu.trans hut') hut' h)
  have l2 : Tendsto (fun τ => θ (s, τ) - j * (2 * π) - (c τ - y).arg) (𝓝[>] (0 : ℝ)) (𝓝 (θ (s, 0) - j * (2 * π) - (c 0 - y).arg)) := by
    have h3 : Continuous fun τ => θ (s, τ) - j * (2 * π) := (hθc.comp (by fun_prop)).sub continuous_const
    have h4 : Continuous fun τ => (c τ - y).arg := contOn_arg.comp_continuous (hcc.sub continuous_const) fun τ => by
      refine ⟨by rw [Complex.sub_im, hci, Complex.ofReal_im, sub_zero]; exact le_max_right _ _, fun h => hyy ?_⟩
      have h5 := congrArg Complex.re h
      simp [hc] at h5
      linarith
    exact ((h3.sub h4).tendsto _).mono_left nhdsWithin_le_nhds
  have l3 := tendsto_nhds_unique (l1.congr' (by filter_upwards [self_mem_nhdsWithin] with τ hτ using up τ hτ)) l2
  rw [l3, key, hc0]

open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Rai in
/-- **An argument which is 0 on the real line.** -/
theorem turn_zero {r : ℝ} (hr : 0 < r) {ψ : ℂ → ℂ} (hψc : ContinuousOn ψ (closure (halfDisk r))) (hψd : DifferentiableOn ℂ ψ (halfDisk r))
    (hψi : InjOn ψ (halfDisk r)) (hψm : MapsTo ψ (halfDisk r) H) {σ : ℝ → ℝ} (hσ : ∀ x ∈ Icc (-r) r, ψ (x : ℝ) = (σ x : ℂ))
    (hσm : StrictMonoOn σ (Icc (-r) r)) {U : ℂ → ℂ → ℝ} (hU : PairLift (closure (halfDisk r)) ψ U) {a : ℂ → ℝ}
    (ha : ∀ z ∈ halfDisk r, Tendsto (U z) (𝓝[≠] z) (𝓝 (a z))) (h : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → U (x : ℝ) (y : ℝ) = 0) :
    Tendsto a (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have hS : PairLift (closure H) (fun z : ℂ => z) (fun _ _ => 0) := by
    refine ⟨continuousOn_const, fun z _ w _ hne => ⟨?_, rfl⟩⟩
    rw [div_self (sub_ne_zero.2 hne.symm)]
    exact ⟨one_ne_zero, by simp [cis]⟩
  have := N78_Mue.turn_change hr hψc hψd hψi hψm hσ hσm (F := fun z => z) (fun _ _ => rfl) hU hS ha (b := fun _ => 0) (fun _ _ => tendsto_const_nhds) h
  simpa using this

end IGBlueprint.Lib.N78_Myh
