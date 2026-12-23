import IGBlueprint.Lib.N72_4FinVizInv
import IGBlueprint.Lib.N72_4FinViePul
import IGBlueprint.Lib.N64_7FinBdy

/-!
# Node 72.4, part 6: the chart of the pocket at the contact

`exists_slt`: if the coordinate `W` of the pocket has at `0` the point `φ x`, the negative line close to `0` is the left bank of `φ`, and the pocket has points of the
half disc `φ` near `φ x`, then a half disc at `0` goes by `φ⁻¹ ∘ W` into the half disc at `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Banked bank_inj)
open QuantumZipper (Hbar)

theorem exists_slt {W φ : ℂ → ℂ} {σ : ℝ → ℂ} {x r δ : ℝ} (hB : Banked W σ) (hr : 0 < r) (hδ : 0 < δ)
    (hc : ContinuousOn φ (hbc x r)) (hi : InjOn φ (hbc x r)) (hd : DifferentiableOn ℂ φ (points (hb x r)))
    (h0 : W 0 = φ x) (hrim : ∀ s ∈ Ioo (-δ) 0, ∃ y ∈ Ioo (x-r) x, W ((s:ℝ):ℂ) = φ ((y:ℝ):ℂ))
    (hav : ∀ y ∈ Ioo (x-r) (x+r), ∀ z ∈ H, W z ≠ φ ((y:ℝ):ℂ))
    (hn : ∀ ε > 0, ∃ z ∈ H, ‖z‖ < ε ∧ ∃ w ∈ hbc x ε, W z = φ w) :
    ∃ (ρ : ℝ) (Ψ : ℂ → ℂ), Slt Ψ ρ ∧ Ψ ((0:ℝ):ℂ) = x ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → Ψ z ∈ hbc x r ∧ φ (Ψ z) = W z := by
  set K : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - x‖ ≤ r/2} with hK
  have hKc : IsCompact K := by
    have e : K = closedBall (x:ℂ) (r/2) ∩ {z | 0 ≤ z.im} := by
      ext z; rw [mem_inter_iff, mem_closedBall, dist_eq_norm]; exact and_comm
    rw [e]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKs : K ⊆ hbc x r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hxK : (x:ℂ) ∈ K := ⟨by simp, by rw [sub_self, norm_zero]; positivity⟩
  have hreal : ∀ {w : ℂ}, w ∈ hbc x r → w.im = 0 → w.re ∈ Ioo (x-r) (x+r) := fun {w} hw h => by
    have h1 := hw.2
    rw [real_of_im h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  -- the arc is far from the contact
  set Q : Set ℂ := K ∩ {z | ‖z - x‖ = r/2} with hQ
  have hQc : IsCompact (φ '' Q) := (hKc.inter_right (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)).image_of_continuousOn (hc.mono (inter_subset_left.trans hKs))
  have hxQ : W 0 ∉ φ '' Q := by
    rintro ⟨z, hz, e⟩
    have h1 : z = x := hi (hKs hz.1) (hKs hxK) (e.trans h0)
    have h2 : ‖z - x‖ = r/2 := hz.2
    rw [h1, sub_self, norm_zero] at h2; linarith
  have h0b : (0:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (0:ℂ).im; simp
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hB.cont 0 h0b).eventually (hQc.isClosed.isOpen_compl.mem_nhds hxQ))
  set R := min ρ₁ δ with hR
  have hR0 : 0 < R := lt_min hρ₁ hδ
  have hoff : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → W z ∉ φ '' Q := fun z hz hz' => h1 ⟨by rw [mem_ball_zero_iff]; exact hz'.trans_le (min_le_left _ _), hz⟩
  set I₀ : Set ℂ := {z | 0 < z.im ∧ ‖z - x‖ < r/2} with hI
  have hIo : IsOpen I₀ := (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hIK : I₀ ⊆ K := fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hIh : I₀ ⊆ points (hb x r) := fun z hz => mem_hb.2 ⟨hz.1, by have := hz.2; linarith⟩
  have hKi : ∀ w ∈ K, ∀ z ∈ H, ‖z‖ < R → W z = φ w → w ∈ I₀ := fun w hw z hz hz' e => by
    refine ⟨lt_of_le_of_ne hw.1 fun h => ?_, lt_of_le_of_ne hw.2 fun h => ?_⟩
    · exact hav _ (hreal (hKs hw) h.symm) z hz (by rw [e]; congr 1; exact real_of_im h.symm)
    · exact hoff z (up_bar hz) hz' ⟨w, ⟨hw, h⟩, e.symm⟩
  -- the half disc goes into the half disc
  set D : Set ℂ := H ∩ ball 0 R with hD
  have hDc : IsPreconnected (W '' D) := by
    refine ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _ (hB.cont.mono fun z hz => up_bar hz.1)
  have hin : W '' D ⊆ φ '' I₀ := by
    refine hDc.subset_left_of_subset_union (QuantumZipper.CA.isOpen_image_of_injOn' hIo (hd.mono hIh) (hi.mono (hIK.trans hKs)))
      (hKc.image_of_continuousOn (hc.mono hKs)).isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono hIK)) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases h : W z ∈ φ '' K
      · obtain ⟨w, hw, e⟩ := h
        exact .inl ⟨w, hKi w hw z hz.1 (mem_ball_zero_iff.1 hz.2) e.symm, e⟩
      · exact .inr h
    · obtain ⟨z, hz, h2, w, hw, e⟩ := hn (min R (r/2)) (lt_min hR0 (by positivity))
      have h3 : ‖z‖ < R := h2.trans_le (min_le_left _ _)
      exact ⟨W z, ⟨z, ⟨hz, mem_ball_zero_iff.2 h3⟩, rfl⟩, w, hKi w ⟨hw.1, (hw.2.trans_le (min_le_right _ _)).le⟩ z hz h3 e, e.symm⟩
  have hcl : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → W z ∈ φ '' K := fun z hz hz' => by
    have hzD : z ∈ closure D := by
      have ht : Tendsto (fun e : ℝ => z + e * Complex.I) (𝓝[>] 0) (𝓝 z) := by
        have : Continuous fun e : ℝ => z + e * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, ht.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz'))] with e he h2
      refine ⟨?_, h2⟩
      show 0 < (z + e * Complex.I).im
      have : (0:ℝ) < e := he
      simp; linarith
    have h2 : W z ∈ closure (W '' D) := ((hB.cont z hz).mono fun w hw => up_bar hw.1).mem_closure_image hzD
    exact (hKc.image_of_continuousOn (hc.mono hKs)).isClosed.closure_subset_iff.2 (hin.trans (image_mono hIK)) h2
  -- the chart
  have hiK := hi.mono hKs
  have hsub : {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R/2} ⊆ {z | 0 ≤ z.im ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, by have := hz.2; linarith⟩
  set Ψ : ℂ → ℂ := fun z => Function.invFunOn φ K (W z) with hΨ
  have hm : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → Ψ z ∈ K ∧ φ (Ψ z) = W z := fun z hz hz' =>
    ⟨Function.invFunOn_mem (hcl z hz hz'), Function.invFunOn_eq (hcl z hz hz')⟩
  have hR2 : R/2 < R := by linarith
  have hs : ∀ s ∈ Icc (-(R/2)) 0, 0 ≤ ((s:ℝ):ℂ).im ∧ ‖((s:ℝ):ℂ)‖ < R := fun s hs => ⟨by simp, by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hs.1, hs.2]⟩
  have hx0 : Ψ ((0:ℝ):ℂ) = x := by
    obtain ⟨a, b⟩ := hm _ (hs 0 ⟨by linarith, le_rfl⟩).1 (hs 0 ⟨by linarith, le_rfl⟩).2
    exact hiK a hxK (by rw [b, Complex.ofReal_zero, h0])
  have hneg : ∀ s ∈ Ico (-(R/2)) 0, ∃ y < x, Ψ ((s:ℝ):ℂ) = ((y:ℝ):ℂ) := fun s h => by
    have h2 := hs s ⟨h.1, h.2.le⟩
    obtain ⟨a, b⟩ := hm _ h2.1 h2.2
    obtain ⟨y, hy, e⟩ := hrim s ⟨by linarith [h.1, min_le_right ρ₁ δ], h.2⟩
    refine ⟨y, hy.2, hi (hKs a) ⟨by simp, ?_⟩ (b.trans e)⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  refine ⟨R/2, Ψ, ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩, hx0, fun z hz hz' => ?_⟩
  · exact (N64_7Fin.inv_cont hKc (hc.mono hKs) hiK).comp (hB.cont.mono fun z hz => hz.1) fun z hz => hcl z hz.1 (hsub hz).2
  · intro z hz w hw e
    refine bank_inj hB hz.1 hw.1 ?_
    rw [← (hm z hz.1 (hsub hz).2).2, ← (hm w hw.1 (hsub hw).2).2, e]
  · have h2 : MapsTo W {z : ℂ | 0 < z.im ∧ ‖z‖ < R/2} (φ '' I₀) := fun z hz => hin ⟨z, ⟨hz.1, mem_ball_zero_iff.2 (by have := hz.2; linarith)⟩, rfl⟩
    refine ((QuantumZipper.CA.differentiableOn_univalentOPH_symm hIo (hd.mono hIh) (hi.mono (hIK.trans hKs))).comp
      (hB.hol.mono fun z hz => hz.1) h2).congr fun z hz => ?_
    obtain ⟨w, hw, e⟩ := h2 hz
    have h3 := hm z (le_of_lt hz.1) (by have := hz.2; linarith)
    show Ψ z = (QuantumZipper.CA.univalentOPH _ _ _).symm (W z)
    rw [← e, QuantumZipper.CA.univalentOPH_symm_apply_apply hIo (hd.mono hIh) (hi.mono (hIK.trans hKs)) hw]
    exact hiK h3.1 (hIK hw) (h3.2.trans e.symm)
  · intro z hz hz'
    have h3 := hm z hz.le (by linarith)
    exact (hKi _ h3.1 z hz (by linarith) h3.2.symm).1
  · intro s h
    rcases h.2.lt_or_eq with h2 | h2
    · obtain ⟨y, -, e⟩ := hneg s ⟨h.1, h2⟩; rw [e]; exact Complex.ofReal_im y
    · rw [h2, hx0]; exact Complex.ofReal_im x
  · obtain ⟨y, hy, e⟩ := hneg (-(R/2)) ⟨le_rfl, by linarith⟩
    rw [e, hx0]; simpa using hy
  · have h3 := hm z hz (by linarith)
    exact ⟨hKs h3.1, h3.2⟩

end IGBlueprint.Lib.N72_4Fin.Mg
