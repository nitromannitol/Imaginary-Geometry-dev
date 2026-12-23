import IGBlueprint.Lib.N56_3FinDefs
import IGBlueprint.Lib.N52_1FinLawDim
import IGBlueprint.Lib.N52_1FinLawSide

/-!
# Node 56.3, step 4: a chart at a contact, read in a cell

`RimCell.faces`: a chart of the side of `a` at a contact in a cell, moved to the gate lines of the cell, maps a small half disc
into the side of the first gate line on which the second one lies. The real points of the chart which lie on `b` are the ones
which are sent to contacts of the gate lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {D : ℝ≥0∞} {a b : ℝ → ℂ} {s t δ : ℝ} {c d : ℝ → ℂ} {C : Set (ℝ × ℝ)} {V : Set ℂ} {φ : ℂ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}
  {τ σ : ℝ → ℝ}

/-- A strictly increasing function takes the values near `τ r` near `r`. -/
theorem surj_near {τ : ℝ → ℝ} {s₀ s₁ r η : ℝ} (hc : ContinuousOn τ (Icc s₀ s₁)) (hm : StrictMonoOn τ (Icc s₀ s₁))
    (hr : r ∈ Ioo s₀ s₁) (hη : 0 < η) : ∃ ε > 0, ∀ u, |u - τ r| < ε → ∃ q ∈ Ioo s₀ s₁, |q - r| < η ∧ τ q = u := by
  have m0 : max s₀ (r - η / 2) < r := max_lt hr.1 (by linarith)
  have m1 : r < min s₁ (r + η / 2) := lt_min hr.2 (by linarith)
  have msub : Icc (max s₀ (r - η / 2)) (min s₁ (r + η / 2)) ⊆ Icc s₀ s₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  obtain ⟨ε, hε, h1⟩ := mono_surj (hc.mono msub) (hm.mono msub) ⟨m0, m1⟩
  refine ⟨ε, hε, fun u hu => ?_⟩
  obtain ⟨q, hq, he⟩ := h1 u hu
  have h2 := le_max_right s₀ (r - η / 2)
  have h3 := min_le_right s₁ (r + η / 2)
  exact ⟨q, ⟨(le_max_left _ _).trans_lt hq.1, hq.2.trans_le (min_le_left _ _)⟩,
    abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩, he⟩

/-- **The chart in the cell.** -/
theorem RimCell.faces (K : RimCell D a b s t δ c d C V φ s₀ s₁ t₀ t₁ τ σ) (ha : ProperLine a) (hb : ProperLine b)
    {S S' : Set ℂ} (hS : SidePair a S S') (hbS : ∀ u, b u ∉ S') {r r' : ℝ} (hr : r ∈ Ioo s₀ s₁) (hr' : r' ∈ Ioo t₀ t₁)
    (hab : a r = b r') {f : ℂ → ℂ} {x δx : ℝ} (hδx : 0 < δx) (f1 : DifferentiableOn ℂ f (H ∩ ball (x : ℂ) δx))
    (f2 : ContinuousOn f (Hc ∩ ball (x : ℂ) δx)) (f3 : InjOn f (Hc ∩ ball (x : ℂ) δx))
    (f4 : ∀ y : ℝ, |y - x| < δx → f y ∈ range a) (f5 : MapsTo f (H ∩ ball (x : ℂ) δx) S) (hx : f x = a r) :
    ∃ δ₂ > 0, ∀ δ₁, 0 < δ₁ → δ₁ < δ₂ → ∀ ε > 0, ∀ ρ₀ > 0, ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∃ M q,
      Faces c d (τ r, σ r') δ₁ ε M q x ρ ∧ q x = c (τ r) ∧
        (∀ y : ℝ, |y - x| < ρ → ∀ u, b u = f y → y ∈ seen C c (τ r, σ r') δ₁ q x ρ) ∧
          ∀ y ∈ seen C c (τ r, σ r') δ₁ q x ρ, ∃ u ∈ Ioo t₀ t₁, b u = f y := by
  -- the inverse of the chart of the cell, read in the logarithmic plane
  set G := (QuantumZipper.CA.univalentOPH K.op K.hol K.inj).symm with hG
  have hGl : ∀ v ∈ V, G (φ v) = v := fun v hv => QuantumZipper.CA.univalentOPH_symm_apply_apply K.op K.hol K.inj hv
  have hφV : IsOpen (φ '' V) := (QuantumZipper.CA.univalentOPH K.op K.hol K.inj).open_target
  have hGr : ∀ y ∈ φ '' V, φ (G y) = y := by rintro _ ⟨v, hv, rfl⟩; rw [hGl v hv]
  let Ψ : ℂ → ℂ := fun w => G (Complex.exp w)
  set P : Set ℂ := Complex.exp ⁻¹' (φ '' V) with hP
  have hPo : IsOpen P := hφV.preimage Complex.continuous_exp
  have hΨd : DifferentiableOn ℂ Ψ P := (QuantumZipper.CA.differentiableOn_univalentOPH_symm K.op K.hol K.inj).comp
    Complex.differentiable_exp.differentiableOn fun w hw => hw
  have hΨa : ∀ u ∈ Ioo s₀ s₁, Ψ (a u) = c (τ u) := fun u hu => by
    have h1 := K.first u (Ioo_subset_Ioc_self hu)
    show G (Complex.exp (a u)) = _; rw [← h1.2, hGl _ h1.1]
  have hΨb : ∀ u ∈ Ioo t₀ t₁, Ψ (b u) = d (σ u) := fun u hu => by
    have h1 := K.second u (Ioo_subset_Ioc_self hu)
    show G (Complex.exp (b u)) = _; rw [← h1.2, hGl _ h1.1]
  have hsP : a r ∈ P := ⟨c (τ r), K.first r (Ioo_subset_Ioc_self hr)⟩
  -- the size of the pieces
  obtain ⟨η₁, hη₁, n1⟩ := Metric.continuousAt_iff.1 (ha.cont.continuousAt (x := r)) 1 one_pos
  obtain ⟨η₂, hη₂, n2⟩ := Metric.continuousAt_iff.1 (hb.cont.continuousAt (x := r')) 1 one_pos
  obtain ⟨ε₁, hε₁, k1⟩ := surj_near K.cτ K.mτ hr hη₁
  obtain ⟨ε₂, hε₂, k2⟩ := surj_near K.cσ K.mσ hr' hη₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun δ₁ hδ₁ hδ₁' ε hε ρ₀ hρ₀ => ?_⟩
  have l1 := hδ₁'.trans_le (min_le_left ε₁ ε₂)
  have l2 := hδ₁'.trans_le (min_le_right ε₁ ε₂)
  -- the half neighbourhood
  have hΨc : ContinuousAt Ψ (a r) := hΨd.continuousOn.continuousAt (hPo.mem_nhds hsP)
  have hO : P ∩ ball (a r) 1 ∩ Ψ ⁻¹' ball (c (τ r)) ε ∈ 𝓝 (a r) :=
    inter_mem (inter_mem (hPo.mem_nhds hsP) (ball_mem_nhds _ one_pos))
      (hΨc.preimage_mem_nhds (by rw [hΨa r hr]; exact ball_mem_nhds _ hε))
  obtain ⟨W, hWO, hWc, O', hO', hWO'⟩ := half_near ha hS r hO
  have hSa : ∀ u, a u ∉ S := fun u hu => by
    have h1 : a u ∈ (range a)ᶜ := by rw [← (hS.props ha).2.2.2]; exact Or.inl hu
    exact h1 ⟨u, rfl⟩
  -- the times near the contact
  have nA : Ioo s₀ s₁ ∩ τ ⁻¹' ball (τ r) δ₁ ∈ 𝓝 r := inter_mem (Ioo_mem_nhds hr.1 hr.2)
    ((K.cτ.continuousAt (Icc_mem_nhds hr.1 hr.2)).preimage_mem_nhds (ball_mem_nhds _ hδ₁))
  have nB : Ioo t₀ t₁ ∩ σ ⁻¹' ball (σ r') δ₁ ∈ 𝓝 r' := inter_mem (Ioo_mem_nhds hr'.1 hr'.2)
    ((K.cσ.continuousAt (Icc_mem_nhds hr'.1 hr'.2)).preimage_mem_nhds (ball_mem_nhds _ hδ₁))
  obtain ⟨Q₁, hQ₁, h1⟩ := line_near ha nA
  obtain ⟨Q₂, hQ₂, h2⟩ := line_near hb nB
  rw [← hab] at hQ₂
  -- the radius
  have hx0 : ((x : ℝ) : ℂ) ∈ Hc ∩ ball (x : ℂ) δx := ⟨by show 0 ≤ (x : ℂ).im; simp, mem_ball_self hδx⟩
  have hU : P ∩ ball (a r) 1 ∩ O' ∩ (Q₁ ∩ Q₂) ∈ 𝓝 (f x) := by
    rw [hx]
    exact inter_mem (inter_mem (inter_mem (hPo.mem_nhds hsP) (ball_mem_nhds _ one_pos)) hO') (inter_mem hQ₁ hQ₂)
  obtain ⟨ρ₁, hρ₁, hnear⟩ := Metric.mem_nhdsWithin_iff.1 (f2 _ hx0 hU)
  set ρ := min ρ₀ (min ρ₁ δx) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ hδx)
  have e1 : ρ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : ρ ≤ δx := (min_le_right _ _).trans (min_le_right _ _)
  have hsm : ∀ z ∈ Hc ∩ ball (x : ℂ) ρ, z ∈ Hc ∩ ball (x : ℂ) δx := fun z hz => ⟨hz.1, ball_subset_ball e2 hz.2⟩
  have hin : ∀ z ∈ Hc ∩ ball (x : ℂ) ρ, f z ∈ P ∩ ball (a r) 1 ∩ O' ∩ (Q₁ ∩ Q₂) := fun z hz =>
    hnear ⟨ball_subset_ball e1 hz.2, hsm z hz⟩
  have hHc : ∀ z ∈ H ∩ ball (x : ℂ) ρ, z ∈ Hc ∩ ball (x : ℂ) ρ := fun z hz => ⟨(show (0 : ℝ) < z.im from hz.1).le, hz.2⟩
  have hre : ∀ y : ℝ, |y - x| < ρ → ((y : ℝ) : ℂ) ∈ Hc ∩ ball (x : ℂ) ρ := fun y hy =>
    ⟨by show 0 ≤ ((y : ℝ) : ℂ).im; simp, by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hy⟩
  have hexp : ∀ z ∈ Hc ∩ ball (x : ℂ) ρ, φ (Ψ (f z)) = Complex.exp (f z) := fun z hz => hGr _ (hin z hz).1.1.1
  -- the diameter
  have hdia : ∀ y : ℝ, |y - x| < ρ → ∃ u ∈ Ioo s₀ s₁, f y = a u ∧ |τ u - τ r| < δ₁ ∧ Ψ (f y) = c (τ u) := fun y hy => by
    obtain ⟨u, hu⟩ := f4 y (hy.trans_le e2)
    have h3 := (hin y (hre y hy)).2.1
    rw [← hu] at h3
    obtain ⟨g1, g2⟩ := h1 u h3
    exact ⟨u, g1, hu.symm, g2, by rw [← hu, hΨa u g1]⟩
  refine ⟨ρ, hρ0, min_le_left _ _, Ψ '' W, Ψ ∘ f, ⟨?_, ?_, ?_, ?_, hρ0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (hWO hw).1.2
  · exact hWc.image Ψ (hΨd.continuousOn.mono fun w hw => (hWO hw).1.1.1)
  · rintro u hu ⟨w, hw, he⟩
    obtain ⟨q, hq, hqr, rfl⟩ := k1 u (lt_trans hu l1)
    have h3 : Complex.exp w = Complex.exp (a q) := by
      rw [← (K.first q (Ioo_subset_Ioc_self hq)).2, ← he]; exact (hGr _ (hWO hw).1.1.1).symm
    exact hSa q (N29_1.exp_injOn_ball (a r) (hWO hw).1.1.2 (n1 hqr) h3 ▸ (hWO hw).2)
  · have h3 : ∀ᶠ u in 𝓝 r', b u ∈ O' ∧ u ∈ Ioo t₀ t₁ ∩ σ ⁻¹' ball (σ r') δ₁ :=
      (hb.cont.continuousAt.eventually_mem (by rwa [← hab])).and nB
    obtain ⟨u, hu, h4, h5, h6⟩ := ((K.off r hr r' hr' hab).and_eventually h3).exists
    have h7 : b u ∈ S := by
      have h8 : b u ∈ S ∪ S' := by rw [(hS.props ha).2.2.2]; exact hu
      exact h8.resolve_right (hbS u)
    exact ⟨σ u, h6, b u, hWO' ⟨h7, h4⟩, hΨb u h5⟩
  · exact hΨd.comp (f1.mono fun z hz => ⟨hz.1, (hsm z (hHc z hz)).2⟩) fun z hz => (hin z (hHc z hz)).1.1.1
  · exact hΨd.continuousOn.comp (f2.mono hsm) fun z hz => (hin z hz).1.1.1
  · intro z hz w hw he
    have hz' := hHc z hz
    have hw' := hHc w hw
    have h3 : Complex.exp (f z) = Complex.exp (f w) := by
      rw [← hexp z hz', ← hexp w hw']; exact congrArg φ he
    exact f3 (hsm z hz') (hsm w hw') (N29_1.exp_injOn_ball (a r) (hin z hz').1.1.2 (hin w hw').1.1.2 h3)
  · intro z hz
    exact ⟨f z, hWO' ⟨f5 ⟨hz.1, (hsm z (hHc z hz)).2⟩, (hin z (hHc z hz)).1.2⟩, rfl⟩
  · intro y hy
    obtain ⟨u, -, -, h4, h5⟩ := hdia y hy
    exact ⟨τ u, h4, h5⟩
  · show Ψ (f x) = _
    rw [hx, hΨa r hr]
  · intro y hy u hu
    obtain ⟨v, hv, h3, h4, h5⟩ := hdia y hy
    have h6 := (hin y (hre y hy)).2.2
    rw [← hu] at h6
    obtain ⟨g1, g2⟩ := h2 u h6
    exact ⟨hy, τ v, ⟨(τ v, σ u), ⟨K.con v hv u g1 (by rw [← h3, hu]), h4, g2⟩, rfl⟩, h5.symm⟩
  · rintro y ⟨hy, _, ⟨v, ⟨hvC, hv1, hv2⟩, rfl⟩, he⟩
    obtain ⟨u, hu, hur, he2⟩ := k2 v.2 (lt_trans hv2 l2)
    refine ⟨u, hu, ?_⟩
    have h3 : Complex.exp (b u) = Complex.exp (f y) := by
      rw [← hexp y (hre y hy), ← (K.second u (Ioo_subset_Ioc_self hu)).2, he2, ← K.eq v hvC, he]; rfl
    have h4 : b u ∈ ball (a r) 1 := by rw [hab]; exact n2 hur
    exact N29_1.exp_injOn_ball (a r) h4 (hin y (hre y hy)).1.1.2 h3

end IGBlueprint.Lib.N56_3Fin
