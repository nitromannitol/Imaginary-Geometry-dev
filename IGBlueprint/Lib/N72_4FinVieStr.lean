import IGBlueprint.Lib.N27_4FinScene
import IGBlueprint.Lib.N72_4FinUseClk
import IGBlueprint.Lib.N52_1FinBlind

/-!
# Node 72.4, the wall seen as a chord: the clocks of a scene

`rim_clock`: the negative line of a pocket on the right is the first line after the first contact, read backwards. `strand_clock`: the second line after the first
contact is the path of the strand, with a continuous increasing change of time. `strand_thin`: the strand is off the real line at some time of each interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Scene bank_inj rim_neg reg_bar)
open IGBlueprint.Lib.N52_1Fin (ball_inter_half)
open QuantumZipper (Hbar)

/-- The inverse of a strictly increasing map onto a half-line. -/
theorem exists_back {ρ : ℝ≥0 → ℝ≥0} {t₀ : ℝ≥0} (hm : StrictMono ρ) (h0 : ρ 0 = t₀) (ho : ∀ t ≥ t₀, ∃ s, ρ s = t) :
    ∃ Q : ℝ≥0 → ℝ≥0, (∀ t ≥ t₀, ρ (Q t) = t) ∧ ContinuousOn Q (Ici t₀) ∧ StrictMonoOn Q (Ici t₀) ∧ Q t₀ = 0 := by
  have h1 : ∀ s, ρ s ∈ Ici t₀ := fun s => by rw [← h0]; exact hm.monotone bot_le
  let g : ℝ≥0 → Ici t₀ := fun s => ⟨ρ s, h1 s⟩
  have hg : StrictMono g := fun _ _ h => hm h
  have hs : Function.Surjective g := fun t => by
    obtain ⟨s, hs⟩ := ho t t.2; exact ⟨s, Subtype.ext hs⟩
  let I := hg.orderIsoOfSurjective g hs
  have hI : ∀ t : Ici t₀, ρ (I.symm t) = t := fun t => congrArg Subtype.val (I.apply_symm_apply t)
  classical
  have e : ∀ t (ht : t ∈ Ici t₀), (if h : t ∈ Ici t₀ then I.symm ⟨t, h⟩ else 0) = I.symm ⟨t, ht⟩ := fun t ht => dite_eq_left ht
  refine ⟨fun t => if h : t ∈ Ici t₀ then I.symm ⟨t, h⟩ else 0, fun t ht => ?_, ?_, fun s hs t ht hst => ?_, ?_⟩
  · simp only [e t ht]; exact hI ⟨t, ht⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine I.symm.continuous.congr fun t => ?_
    exact (e t t.2).symm
  · simp only [e s hs, e t ht]; exact I.symm.strictMono hst
  · simp only [e t₀ self_mem_Ici]
    exact hm.injective (by rw [hI, h0])

variable {Γ Δ : ℝ≥0 → ℂ} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ} {s₀ t₀ : ℝ≥0} {w : Word} {a : Stage} {ρ : ℝ≥0 → ℝ≥0}

/-- **The negative line of the pocket.** -/
theorem rim_clock (h : Scene .right Γ Δ xb W α s₀ t₀ w a ρ) : ∃ X : ℝ≥0 → ℝ, StrictAntiOn X (Ici s₀) ∧ ContinuousOn X (Ici s₀) ∧ X s₀ = 0 ∧
    ∀ s ≥ s₀, W (X s) = Γ s := by
  obtain ⟨V, hV0, hV⟩ := h.wedge.clock
  have h0 : V.symm 0 = 0 := V.injective (by rw [V.apply_symm_apply, hV0])
  refine ⟨fun s => V.symm (-(s - s₀ : ℝ)), fun s _ t _ hst => V.symm.strictMono ?_, ?_, ?_, fun s hs => ?_⟩
  · have : (s : ℝ) < t := hst
    show -(t - s₀ : ℝ) < -(s - s₀ : ℝ); linarith
  · exact (V.symm.continuous.comp (by fun_prop)).continuousOn
  · show V.symm _ = 0
    rw [sub_self, neg_zero, h0]
  · have h1 := hV (V.symm (-(s - s₀ : ℝ)))
    rw [V.apply_symm_apply, rim_neg s hs] at h1
    rw [← h1]
    simp [Side.sign]

/-- **The clock of the strand.** -/
theorem strand_clock (h : Scene .right Γ Δ xb W α s₀ t₀ w a ρ) : ∃ κ : ℝ≥0 → ℝ, StrictMonoOn κ (Ici t₀) ∧ ContinuousOn κ (Ici t₀) ∧ κ t₀ = 0 ∧
    ∀ t ≥ t₀, κ t ∈ Ico (0:ℝ) 1 ∧ ∃ z ∈ Hbar, W z = Δ t ∧ a.path.run (κ t) = pt z := by
  obtain ⟨Q, q1, q2, q3, q4⟩ := exists_back h.mono h.start h.onto
  obtain ⟨θ, hθ⟩ := Use.exists_th h.reg h.life
  have hc : Continuous θ := by
    let g : ℝ≥0 → Ico (0:ℝ) 1 := fun s => ⟨θ s, hθ.mem s⟩
    have hg : StrictMono g := fun _ _ h => hθ.mono h
    have hs : Function.Surjective g := fun t => by
      obtain ⟨s, hs⟩ := hθ.surj t t.2; exact ⟨s, Subtype.ext hs⟩
    exact continuous_subtype_val.comp (hg.orderIsoOfSurjective g hs).continuous
  refine ⟨fun t => θ (Q t), fun s hs t ht hst => hθ.mono (q3 hs ht hst), hc.comp_continuousOn q2, by show θ (Q t₀) = 0; rw [q4, hθ.zero], fun t ht => ⟨hθ.mem _, a.η (Q t), reg_bar h.reg h.life _, ?_, hθ.run _⟩⟩
  rw [h.read, q1 t ht]

theorem strand_thin (h : Scene .right Γ Δ xb W α s₀ t₀ w a ρ) {t₁ t₂ : ℝ≥0} (h1 : t₀ ≤ t₁) (h12 : t₁ < t₂) : ∃ t ∈ Icc t₁ t₂, ∃ z ∈ H, W z = Δ t := by
  by_contra hn
  push Not at hn
  obtain ⟨Q, q1, q2, q3, -⟩ := exists_back h.mono h.start h.onto
  have h2 : t₀ ≤ t₂ := h1.trans h12.le
  have hQ : Q t₁ < Q t₂ := q3 h1 h2 h12
  have hre : ∀ r ∈ Icc (Q t₁) (Q t₂), a.η r = ((a.η r).re : ℂ) := fun r hr => by
    refine ball_inter_half (reg_bar h.reg h.life r) fun hz => ?_
    refine hn (ρ r) ⟨?_, ?_⟩ _ hz (h.read r)
    · rw [← q1 t₁ h1]; exact h.mono.monotone hr.1
    · rw [← q1 t₂ h2]; exact h.mono.monotone hr.2
  have hinj : Function.Injective a.η := fun r r' e => h.mono.injective (h.Δi (by rw [← h.read, ← h.read, e]))
  obtain ⟨θ, hθ⟩ := Use.exists_th h.reg h.life
  have hc : ContinuousOn (fun r => (a.η r).re) (Icc (Q t₁) (Q t₂)) := (Complex.continuous_re.comp hθ.cont).continuousOn
  have hne : (a.η (Q t₁)).re ≠ (a.η (Q t₂)).re := fun e => hQ.ne (hinj (by
    rw [hre _ (left_mem_Icc.2 hQ.le), hre _ (right_mem_Icc.2 hQ.le), e]))
  -- a rational value strictly between the values at the ends
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) ∈ Ioo (min (a.η (Q t₁)).re (a.η (Q t₂)).re) (max (a.η (Q t₁)).re (a.η (Q t₂)).re) := by
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn (min_lt_max.2 hne); exact ⟨q, h3, h4⟩
  obtain ⟨r, hr, e⟩ : ∃ r ∈ Icc (Q t₁) (Q t₂), (a.η r).re = q := by
    have := intermediate_value_uIcc (a := Q t₁) (b := Q t₂) (f := fun r => (a.η r).re) (by rwa [uIcc_of_le hQ.le])
    obtain ⟨r, hr, e⟩ := this (Ioo_subset_Icc_self hq)
    exact ⟨r, by rwa [uIcc_of_le hQ.le] at hr, e⟩
  rcases eq_or_lt_of_le hr.1 with h3 | h3
  · rw [← h3] at e
    rcases min_choice (a.η (Q t₁)).re (a.η (Q t₂)).re with h4 | h4 <;> rcases max_choice (a.η (Q t₁)).re (a.η (Q t₂)).re with h5 | h5 <;>
      rw [h4, h5] at hq <;> first | exact absurd (hq.1.trans hq.2) (lt_irrefl _) | exact absurd e hq.1.ne | exact absurd e hq.2.ne'
  · exact h.thin r (bot_le.trans_lt h3) q (by rw [hre r hr, e])

end IGBlueprint.Lib.N72_4Fin.Mg
