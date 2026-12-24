import IGBlueprint.Lib.N66_1FinREnd
import IGBlueprint.Lib.N66_1FinRStrB
import IGBlueprint.Lib.N66_1FinRInfC

/-!
# Node 66.1, `ReadStep`: strands of a bank

`strand_of`: when the walk of the local description at a contact `T` of a bank restarts before `T` and the restarted walk passes `T`, there is a strand on rational times
around `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N59_1Fin (Tested Restart seen seen_iff)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C C₁ : Set Sample} {k e r y₀ T : ℝ} {b : Steps} {ω : HField} {u : ℂ} {J A S : Curve} {σ : Side} {x y p q v₀ q' : ℝ} {χ : ℝ → ℝ}

/-- The image of a bank as a curve of the plane. -/
def img (u : ℂ) (J : Curve) (t : ℝ) : ℂ := value (coverOut u (J.run t))

/-- There is a strand on the times `[i, j]`. -/
def HasStr (C : Set Sample) (k : ℝ) (ω : HField) (u : ℂ) (J : Curve) (i j : ℝ) : Prop :=
  ∃ f θ X w G e r₀ S₀ a₀ s, Strand C k ω (img u J) i j f θ X w G e r₀ S₀ a₀ s

/-- **A strand from a restart before the contact.** -/
theorem strand_of (hC₁ : ∀ p ∈ C₁, ∃ X : Stage, X.path = p.2.1 ∧ Tested k C p.1 X p.2.2) (hJ : ContinuousOn (fun t => coverOut u (J.run t)) (Icc 0 1))
    (h : Trk (coverOut u) J x y A p q χ) (hT : T ∈ Ioo x y) (hA : A.Simple) (h0 : 0 ≤ v₀) (hpv : p ≤ v₀) (hq'q : q' ≤ 1) (ht : χ T ∈ Ioo v₀ q')
    (hoff : coverOut u (J.run T) ∉ S.trace) (hR : Restart C₁ k b (shift ω e) r S A σ v₀ y₀ q') :
    ∃ i j : ℚ, (i : ℝ) < T ∧ T < (j : ℝ) ∧ HasStr C k ω u J i j := by
  obtain ⟨f, θ, w, c, g, F, tip, hmem, hg, hst, hsub, hF, hFc, hFi, hmap, -⟩ := hR
  obtain ⟨X, hXp, hX⟩ := hC₁ _ hmem
  dsimp only at hXp hX
  have hcs : c.Simple := hXp ▸ N59_1Fin.reg_simple hX.reg hX.life
  have hvq : v₀ < q' := ht.1.trans ht.2
  obtain ⟨ζ, hζ⟩ := N59_1Fin.map_param hA h0 hvq hq'q (hFc.mono hsub) hFi hcs hmap
  have hζt : Trk F c 0 1 A v₀ q' ζ := ⟨zero_lt_one, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨h0, hvq.le.trans hq'q⟩, ⟨h0.trans hvq.le, hq'q⟩, hζ.cont, hζ.mono,
    hζ.zero, hζ.one, hζ.run⟩
  obtain ⟨ψ, ψc, ψm, -, ψ1, ψi⟩ := trk_inv hζt
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX.reg hX.life k
  -- the walk in the coordinates of the stage
  have walk : ∀ v ∈ Ico (0 : ℝ) 1, A.run (ζ v) = pt (f (X.η (τ v))) := fun v hv => by
    rw [hζ.run v ⟨hv.1, hv.2.le⟩, ← hXp, hrun v hv]
    exact hF _ (N62_8Fin.reg_im hX.reg (R.lt v hv).le)
  -- the times
  have hTI := Ioo_subset_Icc_self hT
  have hχT : ContinuousAt χ T := h.cont.continuousAt (Icc_mem_nhds hT.1 hT.2)
  have hT01 : T ∈ Ioo (0 : ℝ) 1 := ⟨h.hu.1.trans_lt hT.1, hT.2.trans_le h.hv.2⟩
  have e0 : ∀ᶠ t in 𝓝 T, t ∈ Ioo x y := Ioo_mem_nhds hT.1 hT.2
  have e1 : ∀ᶠ t in 𝓝 T, t ∈ Ioo x y ∧ χ t ∈ Ioo v₀ q' ∧ coverOut u (J.run t) ∉ S.trace :=
    e0.and ((hχT.eventually (Ioo_mem_nhds ht.1 ht.2)).and
      ((hJ.continuousAt (Icc_mem_nhds hT01.1 hT01.2)).eventually ((N4_1.isCompact_trace S).isClosed.isOpen_compl.mem_nhds hoff)))
  obtain ⟨ε, hε, e1⟩ := Metric.eventually_nhds_iff_ball.1 e1
  obtain ⟨i, hi1, hi2⟩ := exists_rat_btwn (show T - ε < T by linarith)
  obtain ⟨j, hj1, hj2⟩ := exists_rat_btwn (show T < T + ε by linarith)
  have hij : ∀ t ∈ Icc (i : ℝ) j, t ∈ Ioo x y ∧ χ t ∈ Ioo v₀ q' ∧ coverOut u (J.run t) ∉ S.trace := fun t ht => e1 t (by
    rw [Real.ball_eq_Ioo]; exact ⟨hi1.trans_le ht.1, ht.2.trans_lt hj2⟩)
  have hxy : Icc (i : ℝ) j ⊆ Icc x y := fun t ht => Ioo_subset_Icc_self (hij t ht).1
  have hvI : ∀ t ∈ Icc (i : ℝ) j, χ t ∈ Icc v₀ q' := fun t ht => Ioo_subset_Icc_self (hij t ht).2.1
  have hψ : ∀ t ∈ Icc (i : ℝ) j, ψ (χ t) ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨(ψi _ (hvI t ht)).1.1, by rw [← ψ1]; exact ψm (hvI t ht) ⟨hvq.le, le_rfl⟩ (hij t ht).2.1.2⟩
  have hbk : ∀ t ∈ Icc (i : ℝ) j, coverOut u (J.run t) = pt (f (X.η (τ (ψ (χ t))))) := fun t ht => by
    rw [← walk _ (hψ t ht), (ψi _ (hvI t ht)).2]; exact (h.run t (hxy ht)).symm
  refine ⟨i, j, hi2, hj1, f, θ, X, w, g, e, r, seen S A v₀, (y₀ : ℂ), fun t => τ (ψ (χ t)), tip.toSlit, hX, hg, ?_, fun t ht t' ht' htt => ?_, fun t ht => R.lt _ (hψ t ht),
    fun t ht => ?_, fun v hv => ?_, fun t ht hs => ?_, fun t ht t' ht' htt => ?_⟩
  · exact R.cont.comp (ψc.comp (h.cont.mono hxy) hvI) hψ
  · exact R.mono (hψ t ht) (hψ t' ht') (ψm (hvI t ht) (hvI t' ht') (h.mono (hxy ht) (hxy ht') htt))
  · show value (coverOut u (J.run t)) = _
    rw [hbk t ht]; rfl
  · have hjj : (j : ℝ) ∈ Icc (i : ℝ) j := ⟨(hi2.trans hj1).le, le_rfl⟩
    obtain ⟨v', hv', rfl⟩ := R.surj v ((ENNReal.coe_le_coe.2 hv).trans_lt (R.lt _ (hψ _ hjj)))
    have h1 : v' ≤ ψ (χ j) := (R.mono.le_iff_le hv' (hψ _ hjj)).1 hv
    have h01 : v' ∈ Icc (0 : ℝ) 1 := ⟨hv'.1, hv'.2.le⟩
    have h2 : ζ v' ≤ χ j := by rw [← (ψi _ (hvI _ hjj)).2]; exact hζ.mono.monotoneOn h01 (ψi _ (hvI _ hjj)).1 h1
    have h3 : v₀ ≤ ζ v' := (hζt.maps h01).1
    obtain ⟨t, ht, h4⟩ := h.surj (r := ζ v') ⟨hpv.trans h3, h2.trans (h.maps (hxy hjj)).2⟩
    refine ⟨t, h.inI ht, ?_⟩
    show value (coverOut u (J.run t)) = _
    rw [← h.run t ht, h4, walk v' hv']; rfl
  · have h1 : pt (img u J t) = coverOut u (J.run t) := by
      show pt (value (coverOut u (J.run t))) = _
      rw [hbk t ht]; rfl
    rcases (seen_iff h0 (hvq.le.trans hq'q)).1 hs with h2 | ⟨v, hv, h2⟩
    · rw [h1] at h2; exact (hij t ht).2.2 h2
    · rw [h1, ← h.run t (hxy ht)] at h2
      have h3 := (hij t ht).2.1
      have h4 := hA ⟨hv.1, hv.2.trans (hvq.le.trans hq'q)⟩ ⟨h0.trans h3.1.le, h3.2.le.trans hq'q⟩ h2
      exact h3.1.not_ge (h4 ▸ hv.2)
  · have h1 : coverOut u (J.run t) = coverOut u (J.run t') := by
      have h2 : value (coverOut u (J.run t)) = value (coverOut u (J.run t')) := htt
      rw [hbk t ht, hbk t' ht'] at h2 ⊢
      exact congrArg pt h2
    rw [← h.run t (hxy ht), ← h.run t' (hxy ht')] at h1
    have h3 := fun t ht => (hij t ht).2.1
    exact h.mono.injOn (hxy ht) (hxy ht') (hA ⟨h0.trans (h3 t ht).1.le, (h3 t ht).2.le.trans hq'q⟩ ⟨h0.trans (h3 t' ht').1.le, (h3 t' ht').2.le.trans hq'q⟩ h1)

end IGBlueprint.Lib.N66_1Fin
