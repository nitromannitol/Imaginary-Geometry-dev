import IGBlueprint.Lib.N14_1FinTrcChnArcSet

/-!
# The frame for one side from its set `D`, and the right side

`arcD_of`: `ArcD s` from a closed set `D` which is off the crossing of the chord and holds the walls and the curves of the other test. `arcD_right`: the right side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ σ : ℝ} {G : EndBox} {Γ γ : Curve} {e : End}

/-- The box of the crossing of the chord. -/
def outE (s : Side) (θ : ℝ) (G : EndBox) : EndBox := match s with
  | .left => G
  | .right => rayBox θ

theorem core_frame {z : ℂ} (h : z ∈ EndBox.frame ∧ |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2) : z ∈ EndBox.frame := h.1

theorem core_compact {E : EndBox} (hE : E.valid) : IsCompact (core E) := by
  have h1 : IsClosed {z : ℂ | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} :=
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter (isClosed_Icc.preimage Complex.continuous_re)
  exact (N11_3Fin.frame_compact.inter_right h1).image_of_continuousOn (hE.1.mono fun _ h => h.1)

theorem core_area {E : EndBox} : core E ⊆ E.area := image_mono fun _ h => h.1

/-- The crossing of the right test, in logarithmic coordinates. -/
theorem core_ray (h0 : 0 < θ) {p : Sph} (hp : p ∈ core (rayBox θ)) :
    ∃ ζ : ℂ, p = logPoint ζ ∧ 0 ≤ ζ.re ∧ ζ.re ≤ θ / 16 ∧ 63 * θ / 64 ≤ ζ.im ∧ ζ.im ≤ 65 * θ / 64 := by
  obtain ⟨z, ⟨-, h1, h2⟩, rfl⟩ := hp
  obtain ⟨i1, i2⟩ := abs_le.1 h1
  have e1 : (((θ / 32 : ℝ) : ℂ) * z + ((θ : ℝ) : ℂ) * Complex.I).re = θ / 32 * z.re := by simp
  have e2 : (((θ / 32 : ℝ) : ℂ) * z + ((θ : ℝ) : ℂ) * Complex.I).im = θ / 32 * z.im + θ := by simp
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact mul_nonneg (by linarith) h2.1
  · rw [e1]; nlinarith [h2.2]
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

/-- **The plane part from the set `D`.** `D` may depend on the model and on the box, not on `σ`. -/
theorem arcD_of {s : Side} (D : ∀ (a θ : ℝ) (_ : EndBox) (_ : Curve), Set Sph)
    (h : ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < π / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
      IsClosed (D a θ G (turn e γ)) ∧ Disjoint (core (outE s θ G)) (D a θ G (turn e γ)) ∧ (∀ p, p ∉ half → p ∈ D a θ G (turn e γ)) ∧
        ∀ σ, 0 < σ → ∀ p, p ∈ (inT s a θ (turn e γ) G σ).U ∨ p ∈ core (inT s a θ (turn e γ) G σ).E ∨ p ∈ (inT s a θ (turn e γ) G σ).R →
          p ∈ Nr σ (D a θ G (turn e γ))) : ArcD s := by
  refine ⟨1, le_rfl, fun a ha θ h0 h1 e γ hγ G hf => ?_⟩
  obtain ⟨cD, dD, wD, hD⟩ := h a θ ha h0 h1 e γ hγ G hf
  have hπ := Real.pi_lt_four
  obtain ⟨ε, -, hcor⟩ := N14_1FinTrcCor.corridors a θ ha h0 h1 e γ hγ G hf
  obtain ⟨σ', β, hσ', hβ⟩ := hcor 1 ⟨by norm_num, by norm_num⟩ (5 * θ / 256) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨κ, y₁, y₀, hκ, hs, hκβ⟩ := corr_crs hβ s
  have vE : (outE s θ G).valid := by
    cases s
    · exact hf.valid
    · exact (rayT_ok a h0 h1).box
  obtain ⟨σ₀, E, β', u, v, s0, tu, tv, hfr⟩ := frm_of (a := a) hκ hs (S0_closed (a := a) (θ := θ) (Γ := turn e γ) hf.valid)
    (S1_closed (a := a) (θ := θ) (Γ := turn e γ) hf.valid) cD (core_compact vE) (S_dis ha h0 h1 hγ hf) dD
    (fun r hr => by obtain ⟨r', hr', e'⟩ := hκβ r hr; rw [e']; exact corr_off ha h0 h1 hγ hf hσ' hβ r' hr')
    (fun p hp => .inl fun h2 => high_low_false (by linarith) hp h2) wD
  refine ⟨σ₀, E, β', u, v, s0, tu, tv, fun σ i0 i1 => ?_⟩
  have near : ∀ C : Set Sph, Nr σ C ⊆ Nr σ₀ C := fun _ => Nr.mono i1 subset_rfl
  have hX := fun p hp => near _ (hD σ i0 p hp)
  cases s
  · exact hfr _ _ rfl ((rext_sub ha).trans (Nr.self s0)) ((lextS_sub i0).trans (near _)) ((lrec_sub ha i0).trans (near _)) hX
  · exact hfr _ _ rfl ((lextS_sub i0).trans (near _)) ((rext_sub ha).trans (Nr.self s0)) ((rrec_sub ha).trans (Nr.self s0)) hX

/-- **The plane part of the arcs, right side.** -/
theorem arcD_right : ArcD .right := by
  refine arcD_of (fun a _ G Γ => halfᶜ ∪ ({p | ¬ high (-(17 * a / 16)) p} ∪ ({p | ¬ low (17 * a / 16) p} ∪ (Γ.trace ∪ G.area)))) ?_
  intro a θ ha h0 h1 e γ hγ G hf
  have hπ := Real.pi_lt_four
  have hA := arm_turn hγ.toModel e
  have g := geo ha hγ hf
  refine ⟨?_, disjoint_left.2 fun p hp hn => ?_, fun p hp => .inl hp, fun σ i0 p hp => ?_⟩
  · exact N17_2Far.isOpen_half.isClosed_compl.union ((N10_9Fin.isClosed_not_high _).union ((N10_9Fin.isClosed_not_low _).union
      ((trace_closed _).union (N11_3Fin.frame_compact.image_of_continuousOn hf.valid.1).isClosed)))
  · have hh := (rayT_ok a h0 h1).box.2.2 (core_area hp)
    obtain ⟨ζ, rfl, i1, i2, i3, i4⟩ := core_ray h0 hp
    rcases hn with h2 | h2 | h2 | h2 | h2
    · exact h2 hh
    · exact h2 (N10_9Fin.high_log.2 (by linarith))
    · exact h2 (N10_9Fin.low_log.2 (by linarith))
    · exact hA.clear ζ (by linarith) (by linarith) h2
    · exact hf.off ζ (by linarith) (by linarith) h2
  · rcases hp with ((h2 | ⟨q, hq, hd⟩) | h2) | h2 | (h2 | ⟨q, hq, hd⟩ | h2)
    · exact Nr.self i0 (.inr (.inl fun h3 => high_low_false le_rfl h3 h2))
    · exact ⟨q, .inr (.inr (.inr (.inl (g.sub0 hq)))), hd⟩
    · exact Nr.self i0 (.inr (.inr (.inr (.inr (tipZone_area G h2)))))
    · exact Nr.self i0 (.inr (.inr (.inr (.inr (core_area h2)))))
    · exact Nr.self i0 (.inr (.inr (.inl fun h3 => high_low_false (by linarith) h2 h3)))
    · exact ⟨q, .inr (.inr (.inr (.inl (g.sub1 hq)))), hd⟩
    · exact Nr.self i0 (.inr (.inr (.inr (.inr (topZone_area G h2)))))

/-- **The chain of cuts, right side.** -/
theorem chainS_right : ChainS .right := chainS_of_dat arcD_right

end IGBlueprint.Lib.N14_1FinTrc
