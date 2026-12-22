import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N28_2P2bInlay
import IGBlueprint.Lib.N27_5FinTerm
import IGBlueprint.Lib.N27_5FinConF

/-!
# Node 28.2, piece P3, step 3: the additive terms

`exists_tip`: an inlay in the half-plane without the pole of the opening is a tip chart. `branch_f`, `branch_df`: the
branches of the arguments in the window term. `term_const`: the term of the interior test, read through an inlay `G`, is
the additive term of the sheet for the chart `χ = phys K o ∘ G` with an arbitrary branch, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N24_3Fin (F ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (phys aC phiL Lg zet zet_re zet_im turnArg Logs CapChart FlatAt hat_up S0)
open IGBlueprint.Lib.N25_6Fin (tm fx)
open IGBlueprint.Lib.N4_1Chain (clos)

variable {K V : Set ℂ} {o : Opening} {N N' : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ} {c : ℂ}

/-- An inlay off the pole of the opening is a tip chart. -/
theorem exists_tip (hK : Hull K) (hz : 0 < o.z.im) (hN : N.valid) (hV : V ⊆ Hp o) (hG : Inlay N V c G β) :
    ∃ k₀ δ, Tip K o G k₀ δ := by
  have hm : MapsTo G H (Hp o) := fun w hw => hV (connectedComponentIn_subset _ _ (hG.bij.mapsTo hw))
  have hmH : MapsTo G H H := fun w hw => (hm hw).1
  have h0 : (0 : ℝ) ∈ Ioo N.outer.l N.outer.r := ⟨hN.2.2.1.1, hN.2.2.1.2.1⟩
  obtain ⟨δ, hP⟩ := N28_2P2b.flat_piece hN hG.holo hmH hG.cont hG.inj hG.real h0
  obtain ⟨k₀, hk, he⟩ := N27_1Fin.exists_flat_ext (φ := G) (x := 0) hP.pos (hG.holo.mono inter_subset_left)
    (hG.bij.injOn.mono inter_subset_left) (fun z hz' => hmH hz'.1) fun t ht => by
      have h1 : (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ ∩ {z | 0 ≤ z.im} := ⟨ht, by simp⟩
      have h2 : Tendsto G (𝓝[ball ((0 : ℝ) : ℂ) δ ∩ H] (t : ℂ)) (𝓝 (G t)) :=
        (hP.cont _ h1).tendsto.mono_left (nhdsWithin_mono _ fun w hw => ⟨hw.1, (le_of_lt (show (0 : ℝ) < w.im from hw.2) : (0 : ℝ) ≤ w.im)⟩)
      have h3 := (Complex.continuous_im.tendsto _).comp h2
      rw [hP.real _ ht (Complex.ofReal_im t)] at h3
      exact h3
  have hmem : (0 : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := by rw [Complex.ofReal_zero]; exact mem_ball_self hP.pos
  have hkc : ContinuousAt k₀ 0 := (hk.diff.differentiableAt (isOpen_ball.mem_nhds hmem)).continuousAt
  have hNe : (𝓝[ball ((0 : ℝ) : ℂ) δ ∩ H] (0 : ℂ)).NeBot := by
    have h1 := N28_2P2b.neBot_real 0
    rw [Complex.ofReal_zero] at h1
    rwa [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hmem))]
  have hk0 : k₀ 0 = 0 := by
    have h2 : Tendsto G (𝓝[ball ((0 : ℝ) : ℂ) δ ∩ H] (0 : ℂ)) (𝓝 (G 0)) :=
      (hP.cont 0 ⟨hmem, by simp⟩).tendsto.mono_left (nhdsWithin_mono _ fun w hw => ⟨hw.1, (le_of_lt (show (0 : ℝ) < w.im from hw.2) : (0 : ℝ) ≤ w.im)⟩)
    have h3 : Tendsto k₀ (𝓝[ball ((0 : ℝ) : ℂ) δ ∩ H] (0 : ℂ)) (𝓝 (G 0)) :=
      h2.congr' (eventually_mem_nhdsWithin.mono fun w hw => (he ⟨hw.2, hw.1⟩).symm)
    rw [hG.zero] at h3
    exact tendsto_nhds_unique (hkc.tendsto.mono_left nhdsWithin_le_nhds) h3
  have h4 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖k₀ u‖ < o.z.im := by
    have h5 := hkc.norm
    have h6 : ‖k₀ 0‖ < o.z.im := by rw [hk0, norm_zero]; exact hz
    exact h5.eventually_lt_const h6
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have hs : ball ((0 : ℝ) : ℂ) (min ε δ) ⊆ ball ((0 : ℝ) : ℂ) δ := ball_subset_ball (min_le_right _ _)
  refine ⟨k₀, min ε δ, hK, hz, ⟨lt_min hε hP.pos, hG.holo, hG.bij.injOn, hmH, hk.mono hs, hk0, fun w hw => ?_⟩,
    fun u hu h => ?_, fun u hu => hεs u (ball_subset_ball (min_le_left _ _) hu)⟩
  · refine (he ⟨hw.1, hs ?_⟩).symm
    rw [Complex.ofReal_zero]; exact hw.2
  · have h5 := N24_3Fin.mem_punc.1 (f_punc hz (hm hu))
    exact h5.2 h

/-- The branch of the argument of the opening. -/
theorem branch_f (hu : o.usable N) : ContinuousOn (Opening.sameBranch N o.f o.a.w) (closure (points N.outer.inside)) ∧
    ∀ z ∈ closure (points N.outer.inside), ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z) := by
  obtain ⟨l, hl, h0, hw⟩ := N25_6Fin.exists_branch hu
  obtain ⟨h1, -⟩ := N25_6Fin.conj_branch hu hl h0 hw
  have hO := hu.2.1.2.2.1
  have hsub := N25_6Fin.clos_sub_dbl hO
  have hs := Classical.epsilon_spec (p := fun l' : ℂ → ℝ => ContinuousOn l' (closure (points N.outer.inside)) ∧
    l' 0 = o.a.w ∧ ∀ z ∈ closure (points N.outer.inside), ArgOf (l' z) (o.f z))
    ⟨fun w => o.a.w + (l w).im - (star (l (star w))).im, by
      rw [← N25_6Fin.clos_eq_closure]
      exact (continuousOn_const.add (Complex.continuous_im.comp_continuousOn (hl.mono hsub))).sub
        (Complex.continuous_im.comp_continuousOn (h1.mono hsub)), by simp [h0], fun v hv => by
      rw [← N25_6Fin.clos_eq_closure] at hv
      have := N25_6Fin.argOf_exp (o.a.w * Complex.I + l v - star (l (star v)))
      rw [show star (l (star v)) = (starRingEnd ℂ) (l ((starRingEnd ℂ) v)) from rfl,
        ← N25_6Fin.f_eq_exp hu hl h0 hw (hsub hv) (N25_6Fin.clos_im hO hv)] at this
      simpa using this⟩
  exact ⟨hs.1, hs.2.2⟩

/-- The branch of the argument of the derivative of the opening. -/
theorem branch_df (hu : o.usable N) :
    ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)) (closure (points N.outer.inside)) ∧
    ∀ z ∈ closure (points N.outer.inside), ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z) := by
  obtain ⟨l, hl, h0, hw⟩ := N25_6Fin.exists_branch hu
  obtain ⟨h1, -⟩ := N25_6Fin.conj_branch hu hl h0 hw
  have hO := hu.2.1.2.2.1
  have hsub := N25_6Fin.clos_sub_dbl hO
  have hs := Classical.epsilon_spec (p := fun l' : ℂ → ℝ => ContinuousOn l' (closure (points N.outer.inside)) ∧
    l' 0 = o.a.w + π / 2 ∧ ∀ z ∈ closure (points N.outer.inside), ArgOf (l' z) (deriv o.f z))
    ⟨fun w => o.a.w + π / 2 - 2 * (star (l (star w))).im, by
      rw [← N25_6Fin.clos_eq_closure]
      exact continuousOn_const.sub (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn (h1.mono hsub))), by simp [h0], fun v hv => by
      rw [← N25_6Fin.clos_eq_closure] at hv
      have := N25_6Fin.argOf_exp ((Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + π / 2) * Complex.I -
        2 * star (l (star v)))
      rw [show star (l (star v)) = (starRingEnd ℂ) (l ((starRingEnd ℂ) v)) from rfl,
        ← N25_6Fin.deriv_f_eq_exp hu hl h0 hw (hsub hv) (N25_6Fin.clos_im hO hv)] at this
      have e : ((Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + π / 2) * Complex.I -
          2 * (starRingEnd ℂ) (l ((starRingEnd ℂ) v))).im =
          o.a.w + π / 2 - 2 * ((starRingEnd ℂ) (l ((starRingEnd ℂ) v))).im := by
        have : (o.a.w + π / 2 : ℂ) = ((o.a.w + π / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; simp
      rwa [e] at this⟩
  exact ⟨hs.1, hs.2.2⟩

/-- Two continuous arguments differ by a constant. -/
theorem arg_const {S : Set ℂ} (hS : IsPreconnected S) {a b : ℂ → ℝ} {g : ℂ → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (ha' : ∀ z ∈ S, ArgOf (a z) (g z)) (hb' : ∀ z ∈ S, ArgOf (b z) (g z)) :
    ∃ c : ℝ, ∀ z ∈ S, a z = b z + c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨0, fun z hz => hz.elim⟩
  refine ⟨a w - b w, fun z hz => ?_⟩
  have h1 := N29_1.connected_turn_constant hS (ha.sub hb)
    (fun x hx => N27_1Fin.argOf_diff (ha' x hx) (hb' x hx)) hz hw
  have h1 : a z - b z = a w - b w := h1
  linarith

theorem middle_conn (hN : N.valid) : IsPreconnected (points N.middle.inside) := by
  have h1 : IsPreconnected (onSphere N.middle.inside) := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hN.2.1
    obtain ⟨x, -, hx⟩ := h
    rw [hx]; exact isPreconnected_connectedComponentIn
  have h2 : onSphere N.middle.inside = ((↑) : ℂ → Sph) '' points N.middle.inside := rfl
  rw [h2] at h1
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {l : Sheet} {O : Window}

/-- **The additive terms agree up to a constant.** -/
theorem term_const (hg : e.geometricTo T) (hτ : τ ≤ T) (hp : p.good) (ho : o.a = e.lifted p.ρ τ)
    (hu : o.usable N') (hN : N.valid) (hV : V ⊆ Hp o) (hG : Inlay N V c G β)
    (hmid : MapsTo G (points N.middle.inside) (points N'.middle.inside))
    (hχ : EqOn (fun z => phys (e.trace τ) o (G z)) χ H) (hα : Lift H χ α) (hl : l.over O) (hl0 : l.z = 0)
    (hO : MapsTo χ H (points O)) :
    ∃ κ : ℝ, ∀ z ∈ points N.middle.inside, tm p e τ o N' (G z) + -chi p.q * β z =
      l.insertion p (χ z) + -chi p.q * α z + κ := by
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hu.1).z_pos
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hMc := middle_conn hN
  obtain ⟨k₀, δ, C⟩ := exists_tip (hull_trace hg hτ) hz hN hV hG
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := C.logs
  have hS : H ⊆ S0 δ := subset_union_left
  have hχc : ContinuousOn χ H := (C.phys_diff.continuousOn).congr fun z hz => (hχ hz).symm
  obtain ⟨n₁, n₂, h1, h2⟩ := N27_5FinHR.turns C L hχ hα (Λ := fun z => l.log (χ z))
    (hl.1.continuousOn.comp hχc hO) fun u hu => by rw [hl.2 _ (hO hu), hl0, sub_zero]
  have hGc : ContinuousOn G (points N.middle.inside) := (hG.holo.mono hM).continuousOn
  have hMO : MapsTo G (points N.middle.inside) (closure (points N'.outer.inside)) := fun z hz =>
    subset_closure (N4_1.middle_subset_outer hu.2.1 (hmid hz))
  obtain ⟨a1, a2⟩ := branch_f hu
  obtain ⟨b1, b2⟩ := branch_df hu
  obtain ⟨c₁, hc₁⟩ := arg_const hMc (a1.comp hGc hMO)
    (Complex.continuous_im.comp_continuousOn (L.d1.continuousOn.mono (hM.trans hS))) (g := fun z => o.f (G z))
    (fun z hz => a2 _ (hMO hz)) fun z hz => N27_1Fin.argOf_im (by rw [L.e1 z (hS (hM hz)), hat_up (hM hz)])
  obtain ⟨c₂, hc₂⟩ := arg_const hMc (b1.comp hGc hMO)
    (Complex.continuous_im.comp_continuousOn (L.d2.continuousOn.mono (hM.trans hS))) (g := fun z => deriv o.f (G z))
    (fun z hz => b2 _ (hMO hz)) fun z hz => N27_1Fin.argOf_im (by rw [L.e2 z (hS (hM hz)), hat_up (hM hz)])
  obtain ⟨c₃, hc₃⟩ := arg_const hMc (hG.lift.1.mono hM)
    (Complex.continuous_im.comp_continuousOn (L.d3.continuousOn.mono (hM.trans hS))) (g := deriv G)
    (fun z hz => hG.lift.2 z (hM hz)) fun z hz => N27_1Fin.argOf_im (by
      rw [L.e3 z (hS (hM hz))]
      exact (eventuallyEq_of_mem (N28_2FinPer.isOpen_H.mem_nhds (hM hz)) fun w hw => hat_up hw).deriv_eq)
  refine ⟨(2 * p.σ + p.A) * c₁ - chi p.q * c₂ - chi p.q * c₃ - chi p.q * (n₁ * fullTurn) - p.A * (n₂ * fullTurn),
    fun z hzM => ?_⟩
  have hzH := hM hzM
  have d1 := hc₁ z hzM
  have d2 := hc₂ z hzM
  have d3 := hc₃ z hzM
  simp only [Function.comp_apply] at d1 d2 d3
  have d4 := h1 z hzH
  have d5 := h2 z hzH
  have d6 : (phiL (e.trace τ) ℓ₁ z).im = (l.log (χ z)).im + n₂ * fullTurn := by
    rw [d5]; simp [fullTurn]
  have d7 : (phiL (e.trace τ) ℓ₁ z).re = (l.log (χ z)).re := by rw [d5]; simp
  have hn : Real.log ‖o.f (G z)‖ = (ℓ₁ z).re := by
    have h3 := L.e1 z (hS hzH)
    rw [hat_up hzH] at h3
    rw [← h3, Complex.norm_exp, Real.log_exp]
  have e1 : fx e τ o (G z) = phys (e.trace τ) o (G z) := inv_eq hg hτ _
  unfold tm Opening.windowTerm
  rw [d1, d2, d3, hn, e1, C.phys_zet L hzH, N27_5Fin.chartTerm_all hg hτ hp (C.zet_mem L hzH), ho,
    N27_5Fin.strength_lifted]
  unfold phiL at d6 d7
  unfold aC turnArg at d4
  rw [zet_re] at d4 ⊢
  rw [zet_im, d6, d7]
  unfold Sheet.insertion
  have hσ : p.σ = chi p.q := rfl
  rw [hσ]
  linear_combination -chi p.q * d4

end IGBlueprint.Lib.N28_2P3
