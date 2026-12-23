import IGBlueprint.Lib.N72_3FinRooNea

/-!
# Node 72.3, `RootStep`: `nearStep`

`no_return`: if the disk path does not come back to its root up to a time at which it has met both sides, it never comes back: a flow which goes back to the root
would start on one side of it and overtake the flow of a visited point of this side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_zero radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp coverStep coverInv_step coverStep_im coverStep_self continuousOn_backre)

variable {W : Angle}

/-- The backward image of a real point whose value is real. -/
theorem back_real (hA : AllGen W) {s : ℝ≥0} {y b : ℝ} (h : radialCoverInv W s y = b) {u : ℝ≥0} (hu : u ≤ s) :
    coverStep W u s y = ((coverStep W u s y).re : ℂ) ∧ radialCoverInv W u ((coverStep W u s y).re : ℂ) = b := by
  have h1 : radialCoverInv W u (coverStep W u s y) = b := by rw [← coverInv_step hA hu (by simp), h]
  have h2 := N28_2P10.real_of_value hA (coverStep_im hA (by simp)) h1
  have h3 : coverStep W u s y = ((coverStep W u s y).re : ℂ) := Complex.ext (by simp) (by simpa using h2)
  exact ⟨h3, by rw [← h3]; exact h1⟩

/-- Two backward flows with different values do not meet. -/
theorem back_order (hA : AllGen W) {s : ℝ≥0} {y y' b b' : ℝ} (h : radialCoverInv W s y = b) (h' : radialCoverInv W s y' = b') (hb : b < b') : y < y' := by
  by_contra! hy
  let g : ℝ → ℝ := fun u => (coverStep W u.toNNReal s y).re - (coverStep W u.toNNReal s y').re
  have hg : ContinuousOn g (Icc 0 (s : ℝ)) := (continuousOn_backre hA s y le_rfl).sub (continuousOn_backre hA s y' le_rfl)
  have e0 : ∀ {x c : ℝ}, radialCoverInv W s x = c → (coverStep W 0 s x).re = c := fun {x c} hx => by
    have := (back_real hA hx (u := 0) bot_le).2
    have h1 : ∀ x : ℝ, radialCoverInv W 0 (x : ℂ) = x := fun x => by
      have := coverStep_self hA 0 (z := (x : ℂ)) (by simp)
      unfold coverStep at this
      rwa [N23_1Fin.shiftW_zero, tsub_zero] at this
    rw [h1] at this
    exact_mod_cast this
  have es : ∀ x : ℝ, (coverStep W s s x).re = x := fun x => by rw [coverStep_self hA s (by simp)]; simp
  have g0 : g 0 < 0 := by
    show (coverStep W (0 : ℝ).toNNReal s y).re - (coverStep W (0 : ℝ).toNNReal s y').re < 0
    rw [Real.toNNReal_zero, e0 h, e0 h']; linarith
  have g1 : 0 ≤ g s := by
    show 0 ≤ (coverStep W (s : ℝ).toNNReal s y).re - (coverStep W (s : ℝ).toNNReal s y').re
    rw [Real.toNNReal_coe, es, es]; linarith
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc s.2 hg ⟨g0.le, g1⟩
  have hus : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hu.2
  have h1 := (back_real hA h hus).2
  have h2 := (back_real hA h' hus).2
  rw [show (coverStep W u.toNNReal s y).re = (coverStep W u.toNNReal s y').re from sub_eq_zero.1 hu0, h2] at h1
  exact hb.ne' (by exact_mod_cast h1)

/-- **No return to the root.** -/
theorem no_return (hA : AllGen W) {T s₁ s₂ : ℝ≥0} (hT : ∀ t, 0 < t → t ≤ T → radialTip W t ≠ cis (W 0)) (h1 : 0 < s₁) (h1T : s₁ ≤ T) (h2 : 0 < s₂)
    (h2T : s₂ ≤ T) {x₁ x₂ : ℝ} (hx1 : x₁ < 0) (hx2 : 0 < x₂) (e1 : radialCoverTip W s₁ = W 0 + x₁) (e2 : radialCoverTip W s₂ = W 0 + x₂) {t : ℝ≥0}
    (ht : 0 < t) : radialTip W t ≠ cis (W 0) := by
  rcases le_or_gt t T with htT | htT
  · exact hT t ht htT
  intro he
  have hcl : cis (W 0) ∈ closure (radialDomain W T) := by
    rw [← he]
    exact closure_mono (N20_2.radialDomain_anti htT.le) (N20_2.radialTip_mem_closure (hA.gen0 t))
  obtain ⟨y, hy⟩ := N28_2P10.exists_access hA hcl
  let g : ℝ → ℝ := fun u => (coverStep W u.toNNReal T y).re - W u.toNNReal
  have hgc : ContinuousOn g (Icc 0 (T : ℝ)) := (continuousOn_backre hA T y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  have hne : ∀ u ∈ Ioc (0 : ℝ) T, g u ≠ 0 := fun u hu h0 => by
    have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h3 := (back_real hA hy huT).2
    rw [show (coverStep W u.toNNReal T y).re = W u.toNNReal from sub_eq_zero.1 h0] at h3
    change radialCoverTip W u.toNNReal = _ at h3
    refine hT _ (Real.toNNReal_pos.2 hu.1) huT ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), h3, cis_eq_exp]
  have hsame : ∀ u ∈ Ioc (0 : ℝ) T, ∀ v ∈ Ioc (0 : ℝ) T, g u < 0 → 0 < g v → False := fun u hu v hv hu0 hv0 => by
    obtain ⟨x, hx, hx0⟩ := (isPreconnected_Ioc (a := (0 : ℝ)) (b := T)).intermediate_value hu hv (hgc.mono Ioc_subset_Icc_self) ⟨hu0.le, hv0.le⟩
    exact hne x hx hx0
  have m1 : (s₁ : ℝ) ∈ Ioc (0 : ℝ) T := ⟨h1, h1T⟩
  have m2 : (s₂ : ℝ) ∈ Ioc (0 : ℝ) T := ⟨h2, h2T⟩
  have p1 : g s₁ > 0 := by
    have h3 : radialCoverInv W s₁ (W s₁) = ((W 0 + x₁ : ℝ) : ℂ) := by push_cast; exact e1
    have h4 := back_order hA h3 (back_real hA hy h1T).2 (by linarith)
    show 0 < (coverStep W (s₁ : ℝ).toNNReal T y).re - W (s₁ : ℝ).toNNReal
    rw [Real.toNNReal_coe]; linarith
  have p2 : g s₂ < 0 := by
    have h3 : radialCoverInv W s₂ (W s₂) = ((W 0 + x₂ : ℝ) : ℂ) := by push_cast; exact e2
    have h4 := back_order hA (back_real hA hy h2T).2 h3 (by linarith)
    show (coverStep W (s₂ : ℝ).toNNReal T y).re - W (s₂ : ℝ).toNNReal < 0
    rw [Real.toNNReal_coe]; linarith
  exact hsame _ m2 _ m1 p2 p1

/-! ### The reflection -/

theorem cover_neg (hA : AllGen W) (t : ℝ≥0) : radialCoverTip (fun s => -W s) t = -conj (radialCoverTip W t) := by
  have hA' : AllGen fun s => -W s := N66_2Fin.allGen_neg hA
  have hp : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : ∀ t, ∃ n : ℤ, (radialCoverTip (fun s => -W s) t + conj (radialCoverTip W t)) / (2 * π) = n := fun t => by
    have h1 : Complex.exp (Complex.I * radialCoverTip (fun s => -W s) t) = Complex.exp (-(Complex.I * conj (radialCoverTip W t))) := by
      rw [radialCoverTip_exp hA'.cont (hA'.gen0 t), N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t), ← radialCoverTip_exp hA.cont (hA.gen0 t), ← Complex.exp_conj,
        map_mul, Complex.conj_I, neg_mul]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    rw [div_eq_iff hp]
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hn
  choose n hn using h2
  have hc : Continuous fun t => (radialCoverTip (fun s => -W s) t + conj (radialCoverTip W t)) / (2 * π) :=
    ((continuous_coverTip hA').add (Complex.continuous_conj.comp (continuous_coverTip hA))).div_const _
  have h3 : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun t => ((n t : ℤ) : ℝ)) = fun t => ((radialCoverTip (fun s => -W s) t + conj (radialCoverTip W t)) / (2 * π)).re := by
      funext t; rw [hn t]; simp
    show Continuous fun t => ((n t : ℤ) : ℝ)
    rw [this]; exact Complex.continuous_re.comp hc
  have h4 : n t = n 0 := PreconnectedSpace.constant inferInstance h3
  have h5 := hn 0
  have h6 := hn t
  rw [radialCoverTip_zero hA'.cont (hA'.gen0 0), radialCoverTip_zero hA.cont (hA.gen0 0), Complex.conj_ofReal] at h5
  have h7 : ((n 0 : ℤ) : ℂ) = 0 := by rw [← h5]; push_cast; simp
  rw [h4, h7, div_eq_zero_iff] at h6
  rcases h6 with h6 | h6
  · linear_combination h6
  · exact absurd h6 hp

/-- **Near the root**, force at the gap zero. -/
theorem sm_zero {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) : ∀ᵐ r ∂OneRadial K c μ w 0, Sm 1 fun t => -r.W t := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  refine N56_1Fin.ae_reflect_gap (p := fun W _ => Sm 1 W) hK0 hc ⟨le_rfl, by positivity⟩ ?_
  rw [sub_zero]
  exact sm_full hK h1 h2

/-- The path in turns at a circle point. -/
theorem cv_of {r : Radial} {t : ℝ≥0} {y : ℝ} (h : radialCoverTip r.W t = r.W 0 + y) : cv r t = ((y / fullTurn : ℝ) : ℂ) := by
  unfold cv; rw [h]; push_cast; ring

/-- **Step 2.** -/
theorem nearStep : NearStep := by
  intro K c μ w hK h1 h2
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have hx : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  filter_upwards [sm_zero hK h1 h2, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hc hx,
    (N20_1.n20_1_from_planeLaw K c μ hK0 hc (N20_0.exists_planeLaw hK0 hc)).1 w 0 hx] with r ⟨T, hT, a1, a2, a3⟩ hA hl
  have hA' : AllGen fun s => -r.W s := N66_2Fin.allGen_neg hA
  have hcov : ∀ {t : ℝ≥0} {y : ℝ}, radialCoverTip (fun s => -r.W s) t = ((-r.W 0 : ℝ) : ℂ) + y ↔ radialCoverTip r.W t = r.W 0 + ((-y : ℝ) : ℂ) := fun {t y} => by
    rw [cover_neg hA]
    constructor
    · intro h
      have := congrArg (fun z => -conj z) h
      simp only [map_neg, Complex.conj_conj, neg_neg, map_add, Complex.conj_ofReal] at this
      rw [this]; push_cast; ring
    · intro h
      rw [h]; simp only [map_add, Complex.conj_ofReal]; push_cast; ring
  have hneg : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ ∃ x : ℝ, x < 0 ∧ radialCoverTip r.W t = r.W 0 + x := fun ε hε => by
    obtain ⟨t, h3, h4, y, hy, h5⟩ := a2 ε hε
    exact ⟨t, h3, h4, -y, by linarith, hcov.1 h5⟩
  have hpos : ∀ ε > 0, ¬ {x : ℝ | 0 < x ∧ ∃ t, 0 < t ∧ t < ε ∧ cv r t = x}.Countable := fun ε hε hcnt => by
    refine a3 ε hε ((hcnt.image fun x => -(x * fullTurn)).mono ?_)
    rintro y ⟨hy, t, h3, h4, h5⟩
    refine ⟨-y / fullTurn, ⟨div_pos (by linarith) hft, t, h3, h4, cv_of (hcov.1 h5)⟩, ?_⟩
    simp only; rw [div_mul_cancel₀ _ hft.ne', neg_neg]
  refine ⟨hA, hl.1, fun t ht => ?_, fun ε hε => ?_, hpos⟩
  · obtain ⟨s₁, b1, b2, x₁, b3, b4⟩ := hneg T hT
    obtain ⟨x, hx0, s₂, b5, b6, b7⟩ : ∃ x : ℝ, 0 < x ∧ ∃ t, 0 < t ∧ t < T ∧ cv r t = x := by
      by_contra! hno
      refine hpos T hT (countable_empty.mono fun x hx => ?_)
      obtain ⟨hx, t, h3, h4, h5⟩ := hx
      exact (hno x hx t h3 h4 h5).elim
    refine no_return hA (fun t ht htT he => a1 t ht htT ?_) b1 b2.le b5 b6.le b3 (mul_pos hx0 hft) b4 ?_ ht
    · rw [N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t), he, N20_2.cis_neg_eq_conj]
    · have hf : (fullTurn : ℂ) ≠ 0 := by exact_mod_cast hft.ne'
      unfold cv at b7
      rw [div_eq_iff hf] at b7
      push_cast; linear_combination b7
  · obtain ⟨t, h3, h4, x, hx, h5⟩ := hneg ε hε
    refine ⟨t, h3, h4, ?_, ?_⟩
    · rw [cv_of h5, Complex.ofReal_im]
    · rw [cv_of h5, Complex.ofReal_re]; exact div_neg_of_neg_of_pos hx hft

end IGBlueprint.Lib.N72_3Fin.Roo
