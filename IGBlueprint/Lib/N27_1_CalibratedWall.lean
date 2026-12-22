import IGBlueprint.Lib.N27_1_PrincipalAngle
import IGBlueprint.Lib.N27_1_ExteriorPairs
import IGBlueprint.Lib.N27_1_ExteriorFar
import IGBlueprint.Lib.N27_1_TubePairs
import IGBlueprint.Lib.N27_1_ChartCarry
import IGBlueprint.Lib.N27_1_ChartDiagonal
import IGBlueprint.Lib.N27_1_LaunchReading
import IGBlueprint.Lib.N27_1_DecodedAngles

/-! 27.1: the calibrated wall angles from the charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem CalibratedWall {k : ℝ} {e : Side} {y : Ray × Fld (around hWin Complex.I)}
    {x x' : ℝ} {c : ℝ → ℂ} {s : ℝ}
    {b : Passage} (hb : b = Passage.logLine (around hWin Complex.I) y.1 (.flow k 0 0) 0 0)
    (hs : s ∈ b.I) (hdown : ∀ t ∈ b.I, Iic t ⊆ b.I)
    (hl : liftedSecants b.I b.pos b.arg)
    (hcs : c s = 0) (hcc : ContinuousOn c (b.I ∩ Ici s))
    (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    (hn : ∀ t ∈ b.I, ∀ᶠ r in atBot, b.arg r t = (b.pos t - b.pos r).arg)
    (hpast : ContinuousOn b.pos (Iic s))
    (hlo : Tendsto (Complex.re ∘ b.pos) atBot atBot)
    (hSide : x' ∈ e.ray)
    (hc : Tendsto c (late b.I) (𝓝 (x' : ℂ)))
    (hh : ∀ᶠ r in late b.I, (b.project Complex.I).pos r ∈ IGBlueprint.H)
    {ψ : ℂ → ℂ}
    (hpc : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    (hd : DifferentiableOn ℂ ψ {w : ℂ | 0 < w.re})
    (hi : InjOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    (hd0 : ∀ w : ℂ, 0 < w.re → deriv ψ w ≠ 0)
    (hbase : ψ 0 = b.pos s)
    (havoid : ∀ r ≤ s, ∀ w : ℂ, 0 < w.re → ψ w ≠ b.pos r)
    (hInf : Tendsto (fun r : ℝ => (ψ r).re) atTop atTop)
    (hder : ∀ᶠ r : ℝ in atTop, 0 < (deriv ψ r).re)
    (hm : ∃ a : ℝ, 0 < a ∧ StrictMonoOn (fun r : ℝ => (ψ r).re) (Ici a))
    {α : ℂ → ℝ} (hα : Lift {w : ℂ | 0 < w.re} ψ α)
    (hα0 : Tendsto (fun r : ℝ => α r) atTop (𝓝 0))
    {q : ℂ → ℂ} {O : Set ℂ}
    (ho : IsOpen O) (hsub : (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ⊆ O)
    (hqd : DifferentiableOn ℂ q O) (hqi : InjOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (hne : ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), deriv q z ≠ 0)
    (h0 : q 0 = 0)
    (hqm : MapsTo q (insert (x' : ℂ) IGBlueprint.H) {w : ℂ | 0 < w.re})
    {β : ℂ → ℝ} (hβ : Lift (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) q β) (hβ0 : β 0 = -(π / 2))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = ψ (q (c r)))
    (hx : Complex.exp (ψ (q x')) + Complex.I = (x : ℂ))
    (hwind : β x' + α (q x') + (ψ (q x')).im = (e.select (-1 : ℤ) 1 : ℤ) * fullTurn) :
    ∃ Δ : ℝ → ℝ,
      Tendsto (Passage.ray hWin Complex.I y.1 k 0).pos
        (late (Passage.ray hWin Complex.I y.1 k 0).I) (𝓝 (x : ℂ)) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        (Passage.ray hWin Complex.I y.1 k 0).pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H) ∧
      Tendsto Δ (late (Passage.ray hWin Complex.I y.1 k 0).I)
        (𝓝 ((e.select (-1 : ℤ) 1 : ℤ) * fullTurn)) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I, ∃ n : ℤ,
        ((x : ℂ) - (Passage.ray hWin Complex.I y.1 k 0).pos u).arg =
          ((x' : ℂ) - c u).arg + Δ u + n * fullTurn) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        Tendsto ((Passage.ray hWin Complex.I y.1 k 0).arg u)
          (late (Passage.ray hWin Complex.I y.1 k 0).I)
          (𝓝 (((x' : ℂ) - c u).arg + Δ u + (e.select (1 : ℤ) 0 : ℤ) * fullTurn))) := by
  have hx' : x' ≠ 0 := by
    intro e0
    rw [e0] at hSide
    simp [Side.ray] at hSide
  obtain ⟨M, hM⟩ := PastBound hpast hlo
  have hsmall : ∀ᶠ r : ℝ in atTop, |α r| < π := by
    have h := hα0.abs
    rw [abs_zero] at h
    exact h.eventually (gt_mem_nhds Real.pi_pos)
  obtain ⟨a, ha, hmono⟩ := hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.and hder)
  set a' := max a N with ha'
  have ha'0 : 0 < a' := ha.trans_le (le_max_left _ _)
  have hmap0 : MapsTo (fun r : ℝ => (r : ℂ)) (Icc 0 a') (insert (0 : ℂ) {w : ℂ | 0 < w.re}) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact Or.inl (by simp [← h])
    · exact Or.inr (by simpa using h)
  have hcont : ContinuousOn (fun r : ℝ => (ψ r).re) (Icc 0 a') :=
    Complex.continuous_re.comp_continuousOn
      (hpc.comp Complex.continuous_ofReal.continuousOn hmap0)
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  obtain ⟨R, hR, hRB, hpos⟩ := ExteriorFar hpc hInf hder
    ⟨a', ha'0, hmono.mono (Ici_subset_Ici.2 (le_max_left _ _))⟩ (max M B0)
  have haR' : a' < R := by
    by_contra h
    have h1 : (ψ R).re ≤ B0 := hB0 ⟨R, ⟨hR.le, not_lt.1 h⟩, rfl⟩
    exact absurd ((le_max_right _ _).trans_lt hRB) (not_lt.2 h1)
  have hNR := hN R ((le_max_right _ _).trans haR'.le)
  have hRD : (R : ℂ) ∈ {w : ℂ | 0 < w.re} := by simpa using hR
  obtain ⟨A, hA, hA0, hAR⟩ := ExteriorPairs hpc hd hi hd0 hR hpos
  have haR : A ((R : ℂ), (R : ℂ)) = α R := by
    rw [hAR]
    exact (PrincipalAngle (hα.2 _ hRD) hNR.2 hNR.1).symm
  have hmap : ∀ z ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H), z ≠ 0 → 0 < (q z).re := by
    rintro z (rfl | hz) h
    · exact absurd rfl h
    · exact hqm hz
  have hl0 : ArgOf (-(π / 2)) (deriv q 0) := by
    have h := hβ.2 0 (Or.inl rfl)
    rwa [hβ0] at h
  obtain ⟨B, hB, hB00, hBa⟩ := TubePairs ho hsub hqd hqi hne h0 hl0 hmap
  have hqc : ContinuousOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) :=
    hqd.continuousOn.mono hsub
  have hCC := ChartCarry hx' hqc h0 hqi hqm hpc hA hB (V := fun z => ψ (q z))
    (fun _ _ => rfl) (T := fun p => B p + A (q p.1, q p.2)) (fun _ _ => rfl)
  have hCD := ChartDiagonal hx' hqc h0 hqi hqm hpc hA hB hα hβ hR haR (by rw [hB00, hβ0])
  set Δ : ℝ → ℝ := fun r => B (c r, (x' : ℂ)) + A (q (c r), q x') + expTurn (b.pos r) (ψ (q x'))
    with hΔ
  have hlaunch : ∀ t ∈ b.I ∩ Ioi s, b.arg s t = (c t).arg + (B (0, c t) + A (q 0, q (c t))) := by
    intro t ht
    exact LaunchReading hs hdown hl hn hpast hlo hx' hqc h0 hqi hqm hpc hA hB hBa hbase havoid hR
      (fun r hr => (hM r hr).trans_lt ((le_max_left _ _).trans_lt hRB)) hA0 ht.1 ht.2
      (hcH t ht) (he t ⟨ht.1, mem_Ici.2 (le_of_lt (mem_Ioi.1 ht.2))⟩)
  refine ⟨Δ, DecodedAngles (V := fun z => ψ (q z)) (T := fun p => B p + A (q p.1, q p.2)) hb hs
    hdown hl hcs hcc hcH hCC.1 he hCC.2 hlaunch hSide hc hh hx ?_ (fun _ => rfl)⟩
  show B ((x' : ℂ), (x' : ℂ)) + A (q x', q x') + (ψ (q x')).im = _
  rw [hCD]
  exact hwind

end IGBlueprint.Lib.N27_1
