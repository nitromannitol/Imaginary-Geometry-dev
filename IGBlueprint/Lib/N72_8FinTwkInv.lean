import IGBlueprint.Lib.N72_8FinTwkTub
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N62_8FinPrHlp
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 72.8, `WalkStep`: the inverse of a tube chart

`exists_back`: the inverse `φ` of the chart of a tube is continuous up to the line. `match_back`: in `φ` the field of a stage and the field of its partner in the tube agree as in `Match`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Twk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Tsn (Match)

variable {τ : Tsn.Tube}

/-- **The inverse chart.** -/
theorem exists_back (hτ : τ.Good) : ∃ φ : ℂ → ℂ, (∀ z : ℂ, 0 ≤ z.im → φ (τ.ψ z) = z) ∧ ContinuousOn φ (τ.ψ '' {z | 0 ≤ z.im}) := by
  obtain ⟨F, h1, h2, h3, -⟩ := hτ.ext
  have h4 : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half hz
  have hinv : ∀ z : ℂ, 0 ≤ z.im → Function.invFunOn F (closure half) (pt (τ.ψ z)) = pt z := fun z hz => by
    rw [← h3 z hz]; exact h2.leftInvOn_invFunOn (h4 z hz)
  refine ⟨fun w => value (Function.invFunOn F (closure half) (pt w)), fun z hz => by dsimp only; rw [hinv z hz]; rfl, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h5 : ContinuousOn (fun w : ℂ => Function.invFunOn F (closure half) (pt w)) (τ.ψ '' {z | 0 ≤ z.im}) := by
    refine (N66_1Fin.cont_inv isClosed_closure.isCompact h1 h2).comp OnePoint.continuous_coe.continuousOn ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨pt u, h4 u hu, h3 u hu⟩
  have h6 : ContinuousAt value (Function.invFunOn F (closure half) (pt (τ.ψ z))) := by
    rw [hinv z hz]; exact N59_2Fin.continuousAt_value' (OnePoint.coe_ne_infty _)
  exact ContinuousAt.comp_continuousWithinAt (g := value) h6 (h5 _ ⟨z, hz, rfl⟩)

/-- **The stage and its partner agree in the inverse chart.** -/
theorem match_back {k : ℝ} (hτ : τ.Good) {φ : ℂ → ℂ} (h1 : ∀ z : ℂ, 0 ≤ z.im → φ (τ.ψ z) = z) (h2 : ContinuousOn φ (τ.ψ '' {z | 0 ≤ z.im})) {v w : Word} {h h' : HField}
    (hf : restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h) {M : Set ℂ} (hM : IsOpen M) (hMH : M ∩ H ⊆ τ.ψ '' points τ.V)
    (hMr : ∀ x : ℝ, (x : ℂ) ∈ M → ∃ y ∈ τ.J, τ.ψ y = x) (hv : ∀ x : ℝ, (x : ℂ) ∈ M → x ≠ 0 → x ∉ v.marks) (hw : ∀ y ∈ τ.J, y ≠ 0 → y ∉ w.marks) :
    Match k v w h h' φ (fun z => -τ.β (φ z)) (τ.ψ '' points τ.V) (Complex.ofReal ⁻¹' M) := by
  have hVo : IsOpen (points τ.V) := τ.V.isOpen
  have hVP : ∀ z ∈ points τ.V, 0 ≤ z.im := fun z hz => le_of_lt (hτ.up hz)
  obtain ⟨hψc, hψi⟩ := Ttl.tube_cont hτ
  have hd := hτ.diff.mono hτ.up
  have hi : InjOn τ.ψ (points τ.V) := hψi.mono hVP
  set W := τ.ψ '' points τ.V with hW
  have hWo : IsOpen W := N24_3Fin.isOpen_image hVo hd hi
  have hWH : W ⊆ H := by rintro _ ⟨z, hz, rfl⟩; exact hτ.maps (hτ.up hz)
  have hpW : points (win W) = W := hWo.interior_eq
  have hφV : MapsTo φ W (points τ.V) := by rintro _ ⟨z, hz, rfl⟩; rw [h1 z (hVP z hz)]; exact hz
  have hψφ : ∀ u ∈ W, τ.ψ (φ u) = u := by rintro _ ⟨z, hz, rfl⟩; rw [h1 z (hVP z hz)]
  have hsub : W ∪ Complex.ofReal '' (Complex.ofReal ⁻¹' M) ⊆ τ.ψ '' {z | 0 ≤ z.im} := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨z, hVP z hz, rfl⟩
    · obtain ⟨y, -, e⟩ := hMr x hx
      exact ⟨y, by simp, e⟩
  have hφi : InjOn φ (τ.ψ '' {z | 0 ≤ z.im}) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    rw [h1 z hz, h1 z' hz'] at e; rw [e]
  have hφc := h2.mono hsub
  have hder : ∀ z ∈ points τ.V, HasDerivAt φ (deriv τ.ψ z)⁻¹ (τ.ψ z) := fun z hz => by
    have h3 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hVo hd hi hz
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds ⟨z, hz, rfl⟩] with u hu
    obtain ⟨z', hz', rfl⟩ := hu
    rw [h1 z' (hVP z' hz')]; exact (hi.leftInvOn_invFunOn hz').symm
  have hφd : DifferentiableOn ℂ φ W := by
    rintro _ ⟨z, hz, rfl⟩; exact (hder z hz).differentiableAt.differentiableWithinAt
  have hac : ContinuousOn (fun z => -τ.β (φ z)) W := ((hτ.lift.1.mono hτ.up).comp hφd.continuousOn hφV).neg
  refine ⟨hWo, hWH, hφd, hφi.mono hsub, fun u hu => hτ.up (hφV hu), ⟨hac, ?_⟩, ?_, fun x hx => ?_, hφc, fun x hx => ?_, fun x hx h0 => ⟨hv x hx h0, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [(hder z hz).deriv, h1 z (hVP z hz)]
    obtain ⟨a1, a2⟩ := hτ.lift.2 z (hτ.up hz)
    refine ⟨inv_ne_zero a1, ?_⟩
    have h3 : cis (-τ.β z) = (cis (τ.β z))⁻¹ := by unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [norm_inv, h3, Complex.ofReal_inv, ← mul_inv, ← a2]
  · -- the field
    have l2 : τ.V ≤ hWin := fun z hz => hτ.up hz
    have e0 : coordField (win W) φ (fun z => -τ.β (φ z)) (chi k) (coordField τ.V id (fun _ => 0) (chi k) h') = coordField (win W) φ (fun z => -τ.β (φ z)) (chi k) h' := by
      refine N14_1.coordField_comp_on (U := hWin) (chi k) differentiableOn_id (injOn_id _) (fun z hz => l2 hz) continuousOn_const ?_ ?_ ?_ ?_ (fun _ _ => rfl) (fun z _ => zero_add _) h'
      · rw [hpW]; exact hφd
      · rw [hpW]; exact hφi.mono (subset_union_left.trans hsub)
      · rw [hpW]; exact hφV
      · rw [hpW]; exact hac
    rw [N62_8Fin.coord_id l2, hf] at e0
    rw [← e0]
    have e1 : coordField (win W) φ (fun z => -τ.β (φ z)) (chi k) (coordField τ.V τ.ψ τ.β (chi k) h) = coordField (win W) id (fun _ => 0) (chi k) h := by
      refine N14_1.coordField_comp_on (U := hWin) (chi k) hd hi (fun z hz => hτ.maps (hτ.up hz)) (hτ.lift.1.mono hτ.up) ?_ ?_ ?_ ?_ ?_ (fun z _ => add_neg_cancel _) h
      · rw [hpW]; exact hφd
      · rw [hpW]; exact hφi.mono (subset_union_left.trans hsub)
      · rw [hpW]; exact hφV
      · rw [hpW]; exact hac
      · rw [hpW]; exact fun u hu => hψφ u hu
    rw [e1, N62_8Fin.coord_id (fun z hz => hWH (by rw [← hpW]; exact hz))]
  · obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 hM x hx
    refine ⟨r, hr, fun z hz => hMH ⟨h3 hz.2, hz.1⟩, fun t ht => h3 ?_⟩
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · obtain ⟨y, hy, e⟩ := hMr x hx
    have e1 : φ x = (y : ℂ) := by rw [← e]; exact h1 y (by simp)
    have e2 : (τ.ψ y).re = x := by rw [e, Complex.ofReal_re]
    obtain ⟨a1, a2⟩ := psi_neg hτ hy
    rw [e2] at a1 a2
    rw [e1, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, a2.symm, a1.symm⟩
    have h3 : W ∈ 𝓝[H] (x : ℂ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hM.mem_nhds hx)] with z hz hz' using hMH ⟨hz', hz⟩
    have h4 : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [h3] with z hz using hτ.up (hφV hz)⟩
      have h5 := (hφc x (Or.inr ⟨x, hx, rfl⟩)).tendsto
      rw [e1] at h5
      refine h5.mono_left (le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 ?_))
      filter_upwards [h3] with z hz using Or.inl hz
    have h5 := ((hτ.real y hy).2.comp h4).neg
    rwa [neg_zero] at h5
  · obtain ⟨y, hy, e⟩ := hMr x hx
    have e1 : φ x = (y : ℂ) := by rw [← e]; exact h1 y (by simp)
    rw [e1, Complex.ofReal_re]
    refine hw y hy fun h => h0 ?_
    rw [h, Complex.ofReal_zero, hτ.zero] at e
    exact (Complex.ofReal_injective e.symm)

end IGBlueprint.Lib.N72_8Fin.Twk
