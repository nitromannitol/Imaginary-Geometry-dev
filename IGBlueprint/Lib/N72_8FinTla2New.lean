import IGBlueprint.Lib.N72_8FinTla2Cht

/-!
# Node 72.8, `LapStep`: `CapSlit` for the partner
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol CapSlit Matched)

variable {k d : ℝ} {ℋ : Set ℝ} {w₁ w v : Word} {X₁ Y XL : Stage} {h g h' : HField} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r q T₁ t t₁ y₀ R : ℝ} {ν σ : ℝ → ℝ} {τ : Tsn.Tube}

/-- **The stage stands on the right of the path of the partner.** -/
theorem new_slit (hC : CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν) (hτ : τ.Good) (hR : R ∈ Ioo 0 r) (hS : Sits τ Γ R)
    (hf : restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h) (hM : Matched k τ v w₁) (hop : openingWord v = Word.adjacent 0 0) (hcl : Clean k v)
    (hL : Nice k v XL h') (hstay : ∃ ρ ∈ Ioo 0 R, ∀ o ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ Y.path.run o = pt z)
    (hσ : σ 0 = 0) (hF : Fol (bck τ) (τ.ψ '' dom τ) X₁ XL σ (Icc 0 (ν (-R)))) :
    CapSlit k d ℋ v XL h' w Y g (chr τ Γ) (fun z => a z - τ.β (chr τ Γ z)) R q (σ (ν (-R))) t t₁ y₀ (σ ∘ ν) := by
  have hr := hC.rad
  have hRm : -R ∈ Ioo (-r) 0 := ⟨by linarith [hR.2], by linarith [hR.1]⟩
  set T := ν (-R) with hT
  have hTI : T ∈ Ioo 0 T₁ := by rw [← hC.onto]; exact ⟨-R, hRm, rfl⟩
  have hT1 : T < 1 := hTI.2.trans hC.time.2
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hTI.1.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hTI.1.le, le_rfl⟩
  have hcap : ∀ {z}, z ∈ cap R → z ∈ hdk R := fun hz => cap_hdk hz
  have hreal : ∀ {x : ℝ}, x ∈ Ioo (-R) R → (x : ℂ) ∈ hdk R := fun hx => cap_hdk (real_cap hx)
  -- the clock `ν` on the smaller base
  have hνm : ∀ x ∈ Ioc (-R) 0, ν x ∈ Ico 0 T := fun x hx => by
    have hx' : x ∈ Ioc (-r) 0 := ⟨by linarith [hx.1, hR.2], hx.2⟩
    refine ⟨?_, hC.anti ⟨hRm.1, hRm.2.le⟩ hx' hx.1⟩
    rcases hx.2.eq_or_lt with h | h
    · rw [h, hC.start]
    · rw [← hC.start]; exact (hC.anti hx' ⟨by linarith, le_rfl⟩ h).le
  have hνs : ∀ u ∈ Ioo 0 T, ∃ x ∈ Ioo (-R) 0, ν x = u := fun u hu => by
    obtain ⟨x, hx, hxu⟩ : u ∈ ν '' Ioo (-r) 0 := by rw [hC.onto]; exact ⟨hu.1, hu.2.trans hTI.2⟩
    refine ⟨x, ⟨?_, hx.2⟩, hxu⟩
    by_contra hcon
    have h1 := hC.anti.antitoneOn ⟨hx.1, hx.2.le⟩ ⟨hRm.1, hRm.2.le⟩ (not_lt.1 hcon)
    rw [hxu] at h1; exact absurd hu.2 (not_lt.2 h1)
  have hσs : ∀ o ∈ Icc 0 (σ T), ∃ u ∈ Icc 0 T, σ u = o := fun o ho =>
    intermediate_value_Icc hTI.1.le hF.1 (by rw [hσ]; exact ho)
  have hσp : 0 < σ T := by rw [← hσ]; exact hF.2.1 h0T hTT hTI.1
  have hσ' : ∀ u ∈ Ioo 0 T, σ u ∈ Ioo 0 (σ T) := fun u hu => ⟨by rw [← hσ]; exact hF.2.1 h0T ⟨hu.1.le, hu.2.le⟩ hu.1, hF.2.1 ⟨hu.1.le, hu.2.le⟩ hTT hu.2⟩
  have hσo : ∀ o ∈ Ioo 0 (σ T), ∃ x ∈ Ioo (-R) 0, σ (ν x) = o := fun o ho => by
    obtain ⟨u, hu, rfl⟩ := hσs o ⟨ho.1.le, ho.2.le⟩
    obtain ⟨x, hx, rfl⟩ := hνs u ⟨lt_of_le_of_ne hu.1 fun h => by rw [← h, hσ] at ho; exact ho.1.false, lt_of_le_of_ne hu.2 fun h => by rw [h] at ho; exact ho.2.false⟩
    exact ⟨x, hx, rfl⟩
  -- the paths
  have hrun : ∀ x ∈ Ioo (-R) 0, X₁.path.run (ν x) = pt (Γ x) := fun x hx => hC.ahead x ⟨by linarith [hx.1, hR.2], hx.2⟩
  have hah : ∀ x ∈ Ioo (-R) 0, XL.path.run (σ (ν x)) = pt (chr τ Γ x) := fun x hx => by
    obtain ⟨z, -, h1, h2⟩ := hF.2.2.2 (ν x) (Ico_subset_Icc_self (hνm x ⟨hx.1, hx.2.le⟩))
    rw [hrun x hx] at h1
    rw [h2, ← OnePoint.coe_injective h1]; rfl
  have hray : ∀ x ∈ Ioo (-R) 0, x ∈ Ioo (-R) R := fun x hx => ⟨hx.1, hx.2.trans hR.1⟩
  refine ⟨hR.1, hop, hC.low, ⟨isOpen_Ioo, isConnected_Ioo (by linarith [hR.1]), fun x hx => hC.fwd.2.2.1 ⟨by linarith [hx.1, hR.2], hx.2⟩,
      fun x hx => hC.fwd.2.2.2 x ⟨by linarith [hx.1, hR.2], hx.2⟩⟩, ⟨isOpen_Ioo, isConnected_Ioo hR.1, fun x hx => hC.back.2.2.1 ⟨hx.1, hx.2.trans hR.2⟩,
      fun x hx => hC.back.2.2.2 x ⟨hx.1, hx.2.trans hR.2⟩⟩, (chr_cont hC hτ hR hS).mono cap_hdk, (chr_inj hC hR hS).mono cap_hdk, chr_diff hC hτ hR hS,
    fun z hz => hτ.up (chr_maps hC hτ hR hS hz), chr_lift hC hτ hR hS, chr_fld hC hτ hR hS hf, ?_, ⟨hσp, (hF.2.2.1 hTT).2⟩, fun z hz o ho => ?_, fun x hx => ?_,
    ?_, ?_, ?_, ?_, hah, fun o ho y hy => ?_, ⟨hC.stay.1, hC.stay.2.1, hC.stay.2.2.1, hstay⟩, ?_⟩
  · show bck τ (Γ 0) = 0
    rw [hC.zero]; nth_rewrite 1 [← hτ.zero]
    exact bck_psi hτ (Or.inr ⟨0, inn_zero hτ, by simp⟩)
  · -- off the path
    obtain ⟨u, hu, rfl⟩ := hσs o ho
    obtain ⟨z', h0, h1, h2⟩ := hF.2.2.2 u hu
    intro h3
    have h4 : bck τ z' = bck τ (Γ z) := OnePoint.coe_injective (h2.symm.trans h3)
    have h5 : z' = Γ z := by rw [← (psi_bck h0).1, h4, (psi_bck (hS.1 z (half_hdk hz))).1]
    exact hC.off z (half_big hR hz) u ⟨hu.1, hu.2.trans hTI.2.le⟩ (by rw [h1, h5])
  · -- the base behind
    obtain ⟨h1, h2, h3, -⟩ := hC.behind x ⟨hx.1, hx.2.trans hR.2⟩
    have hxR : x ∈ Ioo (-R) R := ⟨by linarith [hx.1, hR.1], hx.2⟩
    obtain ⟨p, hp, h4, h5⟩ := chr_real hτ hS (hreal hxR) h1
    have hp0 : 0 < p := (psi_sign hτ hp.1).1.2 (by rw [h5] at h2; simpa using h2)
    refine ⟨by rw [h4]; simp, by rw [h4]; simpa using hp0, ?_, fun y hy => hcl y hy.1⟩
    have h6 : Tendsto (chr τ Γ) (𝓝[H] (x : ℂ)) (𝓝[H] (p : ℂ)) := by
      have hev : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ halfDisk R := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (show (x : ℂ) ∈ ball (0 : ℂ) R by simpa using (real_cap hxR).2))] with z h1 h2
          using ⟨h1, h2⟩
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun z hz => hτ.up (chr_maps hC hτ hR hS hz)⟩
      rw [← h4]
      exact (chr_cont hC hτ hR hS _ (hreal hxR)).tendsto.mono_left (nhdsWithin_le_iff.2 (hev.mono fun z hz => half_hdk hz))
    simpa using h3.sub ((hτ.real p hp.1).2.comp h6)
  · exact hF.1.comp (hC.clk.mono fun x hx => ⟨by linarith [hx.1, hR.2], hx.2⟩) fun x hx => Ico_subset_Icc_self (hνm x hx)
  · intro x hx x' hx' hlt
    exact hF.2.1 (Ico_subset_Icc_self (hνm x' hx')) (Ico_subset_Icc_self (hνm x hx)) (hC.anti ⟨by linarith [hx.1, hR.2], hx.2⟩ ⟨by linarith [hx'.1, hR.2], hx'.2⟩ hlt)
  · show σ (ν 0) = 0
    rw [hC.start, hσ]
  · refine Subset.antisymm ?_ fun o ho => hσo o ho
    rintro _ ⟨x, hx, rfl⟩
    refine hσ' _ ⟨?_, (hνm x ⟨hx.1, hx.2.le⟩).2⟩
    rw [← hC.start]; exact hC.anti ⟨by linarith [hx.1, hR.2], hx.2.le⟩ ⟨by linarith, le_rfl⟩ hx.2
  · -- the contacts
    obtain ⟨x, hx, rfl⟩ := hσo o ho
    have h1 : chr τ Γ x = (y : ℂ) := OnePoint.coe_injective ((hah x hx).symm.trans hy)
    obtain ⟨h2, h3⟩ := chr_eq hS (hreal (hray x hx))
    rw [h1] at h2 h3
    have hyi := dom_ofReal hτ h3
    have hy0 : y ≠ 0 := fun h => by
      rw [h] at hy
      have h4 := run_zero_of hL ⟨ho.1.le, ho.2.trans (hF.2.2.1 hTT).2⟩ (by rw [hy]; simp [realPt])
      exact ho.1.ne' h4
    have h5 : X₁.path.run (ν x) = realPt (τ.ψ y).re := by rw [hrun x hx, ← h2]; exact congrArg pt (psi_real hτ hyi.1)
    have h6 : ν x ∈ Ioo 0 T₁ := by rw [← hC.onto]; exact ⟨x, ⟨by linarith [hx.1, hR.2], hx.2⟩, rfl⟩
    obtain ⟨δ, hδ, η, hη, h7⟩ := hC.circ _ h6 _ h5
    obtain ⟨s, hs, h8⟩ := hM y (inn_closure hyi)
    have hc : Continuous fun t : ℝ => (τ.ψ t).re := Complex.continuous_re.comp ((tube_cont hτ).1.comp_continuous Complex.continuous_ofReal fun t => by simp)
    have h9 : ∀ᶠ y' in 𝓝 y, y' ∈ Ioo (y - s) (y + s) ∧ y' ≠ 0 ∧ (τ.ψ y').re ∈ Ioo ((τ.ψ y).re - δ) ((τ.ψ y).re + δ) :=
      Filter.Eventually.and (Ioo_mem_nhds (by linarith) (by linarith)) (Filter.Eventually.and (isOpen_ne.mem_nhds hy0)
        (hc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))))
    obtain ⟨δ', hδ', h10⟩ := Metric.eventually_nhds_iff_ball.1 h9
    rw [Real.ball_eq_Ioo] at h10
    refine ⟨δ', hδ', η, hη, fun y' hy' => ?_⟩
    obtain ⟨b1, b2, b3⟩ := h10 y' hy'
    obtain ⟨c1, -, c2⟩ := h8 y' b1 b2
    exact ⟨c1, by rw [c2]; exact (h7 _ b3).2⟩
  · -- the landing
    obtain ⟨hy, hyt, hyim⟩ := hC.land
    obtain ⟨ρ, hρ, h1⟩ := hstay
    obtain ⟨z, -, h2, h3⟩ := h1 t ⟨hC.stay.1.le, hC.stay.2.1.le⟩
    rw [hyt] at h3
    have h4 : (y₀ : ℂ) = z := OnePoint.coe_injective h3
    rw [← h4, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
    have hyR : y₀ ∈ Ioo (-R) 0 := ⟨by linarith [h2.1, hρ.2], hy.2⟩
    obtain ⟨p, -, h5, -⟩ := chr_real hτ hS (hreal (hray y₀ hyR)) hyim
    exact ⟨hyR, hyt, by rw [h5]; simp⟩

end IGBlueprint.Lib.N72_8Fin.Ttl
