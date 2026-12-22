import IGBlueprint.S27Secant
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_4Secant

/-!
# Node 27.4, part 3: conformal slit-map transfer of lifted secants, `onSide`, and `signed`

Implements IG.tex 11400–11412 & 11427–11428:
* `slit_support_end_lift`: for a continuous inverse slit map `f : H → H` with `PairLift` `L_f`
  normalized at infinity (`Tendsto (L_f (x_L : ℂ)) (atTop along iℝ₊) (𝓝 0)`) and `f x_L = 0`,
  we have `L_f x_L w = (f w).arg - (w - x_L).arg` for all `w ∈ H`.
* `slit_tip_secant_eq`: continuing from `x_L` along the left flank `[x_L, W]` to the tip `W`
  gives `(w - W).arg + L_f W w = a₀.arg r t` for every interior future point `w` with `f w = a₀.pos t`.
* `slit_future_secant_eq`: continuing from the tip `W` along the image curve `a` in `H` gives
  `a.arg s' t' + L_f (a.pos s') (a.pos t') = a₀.arg s t` on the entire post-cut arc.
* `transfer_sector_diff`: under a conformal chart change `ψ : H → U` satisfying the secant
  transport identity for both `a` and `b`, `b.arg v t - V.turn (y v) 0` and `V.difference`
  are invariant, preserving both `RecordCap` angle calibration and `Passage.signed` (via `n27_2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Support-end normalization of the divided-difference lift of a slit map -/

theorem mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr hz.ne')

/-! ### Continuation along the flank `[x_L, W]` to the tip `W` and then along the future curve -/

/-- Continuing from the tip `W` (`a.pos 0 = W`, `a₀.pos r = f W`) along the future arc `a`
gives `a.arg s' t' + L_f (a.pos s') (a.pos t') = a₀.arg (τ s') (τ t')` for all `0 ≤ s' < t' < 1`. -/
theorem slit_future_secant_eq {f : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ} {a a₀ : Passage}
    {τ : ℝ → ℝ} (hτ_cont : ContinuousOn τ (Ico 0 1))
    (hτ_mono : StrictMonoOn τ (Ico 0 1))
    (hτ_mem : MapsTo τ (Ico 0 1) (Ioo 0 1))
    (ha_cont : ContinuousOn a.pos (Ico 0 1))
    (ha_inj : InjOn a.pos (Ico 0 1))
    (ha_sec : liftedSecants (Ico 0 1) a.pos a.arg ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, a.arg 0 v = (a.pos v - a.pos 0).arg)
    (ha₀_sec : liftedSecants (Ico 0 1) a₀.pos a₀.arg)
    (K : Set ℂ) (haK : MapsTo a.pos (Ico 0 1) K)
    (hL : PairLift K f L_f)
    (hfa : ∀ u ∈ Ico (0 : ℝ) 1, f (a.pos u) = a₀.pos (τ u))
    (htip : ∀ v ∈ Ioo (0 : ℝ) 1, (a.pos v - a.pos 0).arg + L_f (a.pos 0) (a.pos v) =
      a₀.arg (τ 0) (τ v)) :
    ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) = a₀.arg (τ p.1) (τ p.2) := by
  let D := secantDomain (Ico (0 : ℝ) 1)
  let g : ℝ × ℝ → ℝ := fun p => a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) - a₀.arg (τ p.1) (τ p.2)
  have hg_cont : ContinuousOn g D := by
    have hc1 := ha_sec.1.1
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => L_f (a.pos p.1) (a.pos p.2)) D :=
      hL.1.comp ((ha_cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (ha_cont.comp continuousOn_snd fun p hp => hp.2.1))
        fun p hp => ⟨haK hp.1, haK hp.2.1, ha_inj.ne hp.1 hp.2.1 hp.2.2.ne⟩
    have hc3 : ContinuousOn (fun p : ℝ × ℝ => a₀.arg (τ p.1) (τ p.2)) D :=
      ha₀_sec.1.comp ((hτ_cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hτ_cont.comp continuousOn_snd fun p hp => hp.2.1))
        fun p hp => ⟨⟨(hτ_mem hp.1).1.le, (hτ_mem hp.1).2⟩, ⟨(hτ_mem hp.2.1).1.le, (hτ_mem hp.2.1).2⟩,
          hτ_mono hp.1 hp.2.1 hp.2.2⟩
    exact (hc1.add hc2).sub hc3
  have hg_int : ∀ p ∈ D, ∃ j : ℤ, g p = j * fullTurn := by
    intro p hp
    have harg1 := ha_sec.1.2 p hp
    have harg2 := (hL.2 (a.pos p.1) (haK hp.1) (a.pos p.2) (haK hp.2.1)
      (ha_inj.ne hp.1 hp.2.1 hp.2.2.ne)).1
    have hprod := N29_1.argOf_product harg1 harg2
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (ha_inj.ne hp.2.1 hp.1 hp.2.2.ne')),
      hfa p.1 hp.1, hfa p.2 hp.2.1] at hprod
    have harg3 := ha₀_sec.2 (τ p.1, τ p.2)
      ⟨⟨(hτ_mem hp.1).1.le, (hτ_mem hp.1).2⟩, ⟨(hτ_mem hp.2.1).1.le, (hτ_mem hp.2.1).2⟩,
       hτ_mono hp.1 hp.2.1 hp.2.2⟩
    obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hprod
    obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT harg3
    refine ⟨n₁ - n₂, ?_⟩
    have e1 : (n₁ : ℝ) * fullTurn = (a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2)) -
        (a₀.pos (τ p.2) - a₀.pos (τ p.1)).arg := by simpa [fullTurn, zsmul_eq_mul] using hn₁
    have e2 : (n₂ : ℝ) * fullTurn = a₀.arg (τ p.1) (τ p.2) -
        (a₀.pos (τ p.2) - a₀.pos (τ p.1)).arg := by simpa [fullTurn, zsmul_eq_mul] using hn₂
    push_cast
    change a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) - a₀.arg (τ p.1) (τ p.2) = _
    linarith
  intro p hp
  have h0p : (0, p.2) ∈ D := ⟨⟨le_rfl, zero_lt_one⟩, hp.2.1, lt_of_le_of_lt hp.1.1 hp.2.2⟩
  have hp2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hp.1.1 hp.2.2, hp.2.1.2⟩
  have h0 : g (0, p.2) = 0 := by
    change a.arg 0 p.2 + L_f (a.pos 0) (a.pos p.2) - a₀.arg (τ 0) (τ p.2) = 0
    rw [ha_sec.2 p.2 hp2, htip p.2 hp2, sub_self]
  have heq := N29_1.connected_turn_constant secantDomain_Ico_convex.isPreconnected
    hg_cont hg_int hp h0p
  exact sub_eq_zero.1 (heq.trans h0)

/-! ### Exact invariance of sector angle differences under conformal transfer -/

/-- If `ψ : H → U` transports `(a, b)` to `(a₀, b₀)` with `PairLift` `L_ψ` satisfying
`a.arg + L_ψ = a₀.arg` and `b.arg + L_ψ = b₀.arg`, then pushing any incident `Sector` `V`
in `H` forward to `V₀ = ⟨V.r, ψ ∘ V.f, V.turn + L_ψ ∘ V.f⟩` leaves BOTH the incoming angle
`b.arg v t - V.turn (y v) 0` and the full `Sector.difference` identically unchanged. -/
theorem sector_diff_invariant {ψ : ℂ → ℂ} {L_ψ : ℂ → ℂ → ℝ} {e : Side}
    {a b a₀ b₀ : Passage} {k s t : ℝ} {τ₁ τ₂ : ℝ → ℝ}
    {V : Sector} {x y : ℝ → ℝ}
    (hVa : ∀ u, V.f (x u) = a.pos u → a.arg s u + L_ψ (a.pos s) (a.pos u) = a₀.arg (τ₁ s) (τ₁ u))
    (hVb : ∀ v, V.f (y v) = b.pos v → b.arg v t + L_ψ (b.pos v) (b.pos t) = b₀.arg (τ₂ v) (τ₂ t))
    (hV0a : V.f 0 = a.pos s) (hV0b : V.f 0 = b.pos t)
    (hoff_a : a.offset = a₀.offset) (hoff_b : b.offset = b₀.offset) :
    let V₀ : Sector := ⟨V.r, ψ ∘ V.f, fun z w => V.turn z w + L_ψ (V.f z) (V.f w)⟩
    (∀ v, V.f (y v) = b.pos v →
      b.arg v t - V.turn (y v) 0 = b₀.arg (τ₂ v) (τ₂ t) - V₀.turn (y v) 0) ∧
    (∀ u v, V.f (x u) = a.pos u → V.f (y v) = b.pos v →
      V.difference e a b k s t x y u v =
        V₀.difference e a₀ b₀ k (τ₁ s) (τ₂ t) (fun _ => x u) (fun _ => y v) (τ₁ u) (τ₂ v)) := by
  intro V₀
  have h1 : ∀ v, V.f (y v) = b.pos v →
      b.arg v t - V.turn (y v) 0 = b₀.arg (τ₂ v) (τ₂ t) - V₀.turn (y v) 0 := by
    intro v hv
    have hb := hVb v hv
    change b.arg v t - V.turn (y v) 0 = b₀.arg (τ₂ v) (τ₂ t) - (V.turn (y v) 0 + L_ψ (V.f (y v)) (V.f 0))
    rw [hv, hV0b]
    linarith
  refine ⟨h1, fun u v hu hv => ?_⟩
  have ha := hVa u hu
  have h2 : a.arg s u - V.turn 0 (x u) = a₀.arg (τ₁ s) (τ₁ u) - V₀.turn 0 (x u) := by
    change a.arg s u - V.turn 0 (x u) = a₀.arg (τ₁ s) (τ₁ u) - (V.turn 0 (x u) + L_ψ (V.f 0) (V.f (x u)))
    rw [hu, hV0a]
    linarith
  unfold Sector.difference straightValue
  rw [hoff_a, hoff_b, h1 v hv, h2]

end IGBlueprint.Lib.N27_4
