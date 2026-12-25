import IGBlueprint.Lib.PrintedR4AOffSample
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinFine
/-! # `LineTurnsFinitely` from the bound on the outer turns of the line -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.R4AOff

/-- The argument of a flow line from an interior point of the half plane, round its start, is bounded away from the
start: for every line of the canonical maximal law. -/
def OuterTurnsAll : Prop :=
  ∀ (k α β : ℝ) (z : ℂ) (st : Steps), flowing k → -chi k < α → 0 < z.im → st.valid →
    ∀ᵐ y ∂maximal (Seed.flow k α β) (around hWin z)
        (fun w => st.mean (w + z) + (-α * ((w + z) - conj z).arg + β * Real.log ‖(w + z) - conj z‖)),
      ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ t, Ray.live (around hWin z) y.1 t →
        δ ≤ ‖Complex.exp (Ray.logPath (around hWin z) y.1 t)‖ → |(Ray.logPath (around hWin z) y.1 t).im| ≤ M

/-- The bound on the argument of the lift, for every sample of the ray from zero. -/
theorem ray_turns_bounded (hO : OuterTurnsAll) (k α β : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid) (γ : Fld (around hWin z) → Ray)
    (hs : RaySample (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))) (.flow k α β)
      (Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law 0 0 id γ) :
    ∀ᵐ x ∂(Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law,
      ∀ (V : ℝ → ℂ) (c : ℝ → ℝ), ContinuousOn V (Ioi 0) → ContinuousOn c (Ioi 0) → StrictMonoOn c (Ioi 0) →
        c '' Ioi 0 = (Passage.fromRay (around hWin z) 0 (γ x) (.flow k α β) 0).I →
        (∀ t : ℝ, 0 < t →
          (Passage.fromRay (around hWin z) 0 (γ x) (.flow k α β) 0).pos (c t) = Complex.exp (V t)) →
        ∀ δ : ℝ, 0 < δ → δ < z.im → ∃ A B : ℝ,
          ∀ t : ℝ, 0 < t → Real.log δ ≤ (V t).re → (V t).im ∈ Icc A B := by
  let m := mirrorMean b α β z
  let W := around hWin z
  let moved : Background := .proper W (fun w => m (w + z))
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU : properData (around hWin z) (fun w => (Background.proper hWin m).m (w + z) + 0) :=
    IGBlueprint.Lib.N25_1.properData_around hbg hconn
      IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits (Seed.flow k α β) := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have hp : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have hfine := IGBlueprint.Lib.N28_2Fin.ae_fine (@IGBlueprint.n22_1) (@IGBlueprint.n23_1) hp hk.2 hfit hs
  have hQ : ∀ᵐ x ∂moved.law, ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ t, Ray.live W (γ x) t →
      δ ≤ ‖Complex.exp (Ray.logPath W (γ x) t)‖ → |(Ray.logPath W (γ x) t).im| ≤ M := by
    obtain ⟨-, -, hs'⟩ := hs
    have hlaw : HasLawOn moved.law
        (fun x => (γ x, moveField (around W 0) 0 (0 * (Seed.flow k α β).σ) (id x)))
        (maximal (Seed.flow k α β) (around W 0)
          (fun w => m (w + 0 + z) + 0 * (Seed.flow k α β).σ)) := (ite_eq_right hU.2.2.2.1 ▸ hs' :)
    have e : (fun w => m (w + 0 + z) + 0 * (Seed.flow k α β).σ) = fun w => m (w + z) := by
      funext w; simp
    rw [e, IGBlueprint.Lib.N25_6Fin.around_zero] at hlaw
    have h := hO k α β z b hk hα hz hb
    change ∀ᵐ y ∂maximal (Seed.flow k α β) W (fun w => m (w + z)), _ at h
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  filter_upwards [hfine, hQ] with x hfine hQ
  intro V c hV hc _ hI hpos δ hδ _
  have hW : around W 0 = W := IGBlueprint.Lib.N25_6Fin.around_zero W
  change IGBlueprint.Lib.N28_2Fin.Fine (around W 0) (γ x) at hfine
  rw [hW] at hfine
  have hI' : c '' Ioi 0 = {t | Ray.live W (γ x) t} := by
    rw [hI]
    show {t | Ray.live (around W 0) (γ x) t} = _
    rw [hW]
  have halive : ∀ t ∈ Ioi (0 : ℝ), Ray.live W (γ x) (c t) := fun t ht => by
    have : c t ∈ c '' Ioi 0 := mem_image_of_mem c ht
    rwa [hI'] at this
  have hexp : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (Ray.logPath W (γ x) (c t)) = Complex.exp (V t) := by
    intro t ht
    have h1 : Complex.exp (deck 0 (Ray.logPath (around W 0) (γ x) (c t))) + 0 = Complex.exp (V t) := hpos t ht
    rw [hW, add_zero] at h1
    simpa [IGBlueprint.deck] using h1
  have hcont : ContinuousOn (fun t => Ray.logPath W (γ x) (c t)) (Ioi 0) := fun t ht =>
    ((hfine.walks.continuousAt_logPath (halive t ht) (hfine.ne_zero (halive t ht))).continuousWithinAt
      (s := univ)).comp (hc t ht) (mapsTo_univ _ _)
  have hint : ∀ t ∈ Ioi (0 : ℝ), ∃ n : ℤ,
      V t - Ray.logPath W (γ x) (c t) = n * (2 * Real.pi * Complex.I) := by
    intro t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp t ht).symm
    exact ⟨n, by rw [hn]; ring⟩
  have hconst : ∀ t ∈ Ioi (0 : ℝ),
      (V t - Ray.logPath W (γ x) (c t)).im = (V 1 - Ray.logPath W (γ x) (c 1)).im := by
    intro t ht
    refine IGBlueprint.Lib.N29_1.connected_turn_constant (isPreconnected_Ioi (a := (0 : ℝ)))
      (d := fun t => (V t - Ray.logPath W (γ x) (c t)).im)
      (Complex.continuous_im.comp_continuousOn (hV.sub hcont)) (fun u hu => ?_) ht (mem_Ioi.2 one_pos)
    obtain ⟨n, hn⟩ := hint u hu
    exact ⟨n, by simp [hn, fullTurn]⟩
  obtain ⟨M, hM⟩ := hQ δ hδ
  refine ⟨(V 1 - Ray.logPath W (γ x) (c 1)).im - M, (V 1 - Ray.logPath W (γ x) (c 1)).im + M,
    fun t ht hre => ?_⟩
  have hnorm : δ ≤ ‖Complex.exp (Ray.logPath W (γ x) (c t))‖ := by
    rw [hexp t ht, Complex.norm_exp]
    exact (Real.log_le_iff_le_exp hδ).1 hre
  have h1 := abs_le.1 (hM (c t) (halive t ht) hnorm)
  have h2 := hconst t ht
  rw [Complex.sub_im] at h2
  constructor <;> linarith [h1.1, h1.2]

/-- `LineTurnsFinitely` from the bound on the outer turns and `FiniteStrands`. -/
theorem lineTurnsFinitely_of_outerTurns (hO : OuterTurnsAll) (k α β θ : ℝ) (z u : ℂ) (hk : flowing k)
    (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (hu : Complex.exp u ∈ points (around hWin z)) (hF : FiniteStrands k α β θ z u b) :
    LineTurnsFinitely k α β θ z u b :=
  lineTurnsFinitely_of_ray_bound k α β θ z u hk hα hz b hb hu
    (fun γ hs => ray_turns_bounded hO k α β z hk hα hz b hb γ hs) hF

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.ray_turns_bounded
#print axioms IGBlueprint.R4AOff.lineTurnsFinitely_of_outerTurns
