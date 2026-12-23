import IGBlueprint.Lib.N53_1FinHBnk
import IGBlueprint.Lib.N40_4FinClb

/-!
# Node 53.1, `HitStep`: a half disk with one side on a wall of a lens

`lens_germ`: a half disk in a lens with its flat side on one wall, off the other wall, is seen in the chart of the lens through a real germ.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls exists_walls mem_clH H_sub)
open IGBlueprint.Lib.N63_3Fin (Gm)

variable {a c : Passage} {l : Lens} {F : ℂ → ℂ} {δ : ℝ}

/-- The closed half disk without its round side. -/
def Hd (δ : ℝ) : Set ℂ := ball 0 δ ∩ {z | 0 ≤ z.im}

/-- A half disk seen in the chart of a lens. -/
structure Seen (l : Lens) (F : ℂ → ℂ) (y₀ : ℝ) (G : ℂ → ℂ) (R : ℝ) : Prop where
  gm : Gm G R
  ne : y₀ ≠ 0
  dom : ∀ z ∈ Hd R, (y₀ : ℂ) + G z ∈ closure H \ {0}
  eq : ∀ z ∈ Hd R, l.liftMap ((y₀ : ℂ) + G z) = F z

theorem Seen.mono {y₀ R R' : ℝ} {G : ℂ → ℂ} (h : Seen l F y₀ G R) (h0 : 0 < R') (hR : R' ≤ R) : Seen l F y₀ G R' := by
  have hs : Hd R' ⊆ Hd R := fun z hz => ⟨ball_subset_ball hR hz.1, hz.2⟩
  exact ⟨h.gm.mono h0 hR, h.ne, fun z hz => h.dom z (hs hz), fun z hz => h.eq z (hs hz)⟩

/-- The ends of a lens are on both walls or at infinity. -/
theorem off_ends (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) (hl : l.incident a c) {w : ℂ}
    (hw : ¬ (w ∈ range a.pos ∧ w ∈ range c.pos)) : packed w ≠ l.entry ∧ packed w ≠ l.exit := by
  obtain ⟨s₀, s₁, t₀, t₁, hcell, hen, hex, -⟩ := N40_4Fin.cell_of_incident ha hc hac hl
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, lineArc a.pos s = lineArc c.pos t → packed w ≠ pt (lineArc a.pos s) := by
    intro s hs t ht e h
    have h1 : pk w = lineArc a.pos s := OnePoint.coe_injective h
    have hD : pk w ∈ Diam := range_pk ▸ mem_range_self w
    have hm : ∀ (q : ℝ → ℂ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → pk w = lineArc q u → w ∈ range q := fun q u hu h2 => by
      have hu' : u ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hu.1 fun h3 => ?_, lt_of_le_of_ne hu.2 fun h3 => ?_⟩
        · rw [h2, ← h3, lineArc_zero] at hD; simp [Diam] at hD
        · rw [h2, h3, lineArc_one] at hD; simp [Diam] at hD
      rw [lineArc_mid hu'] at h2
      exact ⟨_, (pk_injective h2).symm⟩
    exact hw ⟨hm _ s hs h1, hm _ t ht (h1.trans e)⟩
  exact ⟨hen ▸ key s₀ hcell.s0I t₀ hcell.t0I hcell.opening, hex ▸ key s₁ hcell.s1I t₁ hcell.t1I hcell.closing⟩

theorem pt_closure {z : ℂ} (h : pt z ∈ closure half) : z ∈ closure H := by
  by_contra h1
  have h2 : IsOpen ((pt : ℂ → Sph) '' (closure H)ᶜ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isClosed_closure.isOpen_compl
  obtain ⟨_, ⟨w, hw, rfl⟩, ⟨w', hw', e⟩⟩ := mem_closure_iff.1 h _ h2 ⟨z, h1, rfl⟩
  exact hw (subset_closure (OnePoint.coe_injective e ▸ hw'))

/-- A right inverse of a holomorphic map with a derivative is holomorphic. -/
theorem inv_diff {L Φ : ℂ → ℂ} {z L' F' : ℂ} (hc : ContinuousAt Φ z) (hL : HasDerivAt L L' (Φ z)) (h0 : L' ≠ 0)
    (hF : HasDerivAt (L ∘ Φ) F' z) : DifferentiableAt ℂ Φ z := by
  have h1 : (fun w => Φ w - Φ z) =O[𝓝 z] fun w => w - z := by
    have h2 : (fun w => Φ w - Φ z) =O[𝓝 z] fun w => L (Φ w) - L (Φ z) := by
      have h3 : Tendsto (fun w => (Φ w, Φ z)) (𝓝 z) (𝓝 (Φ z) ×ˢ pure (Φ z)) := Tendsto.prodMk hc tendsto_const_pure
      exact (HasDerivAtFilter.isTheta_sub hL h0).2.comp_tendsto h3
    exact h2.trans hF.isBigO_sub
  have h2 : (fun w => L (Φ w) - L (Φ z) - (Φ w - Φ z) • L') =o[𝓝 z] fun w => w - z :=
    ((hasDerivAt_iff_isLittleO.1 hL).comp_tendsto hc).trans_isBigO h1
  have h3 := (hasDerivAt_iff_isLittleO.1 hF).sub h2
  have h4 : (fun w => Φ w - Φ z - (w - z) • (F' / L')) =o[𝓝 z] fun w => w - z := by
    refine (h3.const_mul_left L'⁻¹).congr_left fun w => ?_
    simp only [Function.comp_apply, smul_eq_mul]
    field_simp
    ring
  exact (hasDerivAt_iff_isLittleO.2 h4).differentiableAt

/-- **A half disk on a wall of a lens.** -/
theorem lens_germ (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) (hl : l.incident a c) (hδ : 0 < δ)
    (hFc : ContinuousOn F (Hd δ)) (hFd : DifferentiableOn ℂ F (halfDisk δ)) (hFi : InjOn F (halfDisk δ)) (hFm : MapsTo F (halfDisk δ) (points l.dom))
    (hr : ∀ x : ℝ, |x| < δ → (F x ∈ range a.pos ∨ F x ∈ range c.pos) ∧ ¬ (F x ∈ range a.pos ∧ F x ∈ range c.pos)) :
    ∃ y₀ G R, R ≤ δ ∧ Seen l F y₀ G R ∧ (F 0 ∈ range a.pos → 0 < y₀) ∧ (F 0 ∈ range c.pos → y₀ < 0) := by
  obtain ⟨hL, τ, σ, hW⟩ := exists_walls (l := l) ha hc hl.1 hl.2.2
  have hv := hl.1
  have hcc := hv.2.2.1
  have hbij := hv.2.2.2.1
  have hroom : ∀ w ∈ points l.dom, packed w ∈ l.room := fun w h => ⟨w, h, rfl⟩
  have hreal : ∀ z ∈ Hd δ, z ∈ halfDisk δ ∨ ∃ x : ℝ, z = x ∧ |x| < δ := fun z hz => by
    rcases (show (0 : ℝ) ≤ z.im from hz.2).eq_or_lt with h | h
    · have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      exact Or.inr ⟨z.re, h1, by have := hz.1; rwa [h1, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at this⟩
    · exact Or.inl ⟨h, hz.1⟩
  have hpk : Continuous fun z : ℂ => packed z := OnePoint.continuous_coe.comp continuous_pk
  have hPc : ContinuousOn (fun z => packed (F z)) (Hd δ) := hpk.comp_continuousOn hFc
  have hcl : ∀ z ∈ Hd δ, packed (F z) ∈ closure l.room := fun z hz => by
    have h1 : z ∈ closure (halfDisk δ) := mem_hdcl hz.2 (mem_ball_zero_iff.1 hz.1)
    have h2 : ContinuousWithinAt (fun z => packed (F z)) (halfDisk δ) z := (hPc z hz).mono fun w hw => ⟨hw.2, le_of_lt (show 0 < w.im from hw.1)⟩
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hroom _ (hFm hw)) (h2.mem_closure_image h1)
  set J := InverseOn l.chart (closure half) with hJ
  have hJc : ContinuousOn J (closure l.room) := by
    rw [← hbij.image_eq]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hcc hbij.injOn
  have hJs : ∀ y ∈ closure l.room, J y ∈ closure half ∧ l.chart (J y) = y := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y) (hbij.surjOn hy)
  set Φ : ℂ → ℂ := fun z => value (J (packed (F z))) with hΦ
  have hgap : ∀ w ∈ points l.dom, w ∉ range a.pos ∧ w ∉ range c.pos := fun w hw => by
    obtain ⟨w', hw', e⟩ := hl.2.1
    have h2 : w ∈ Gap a.pos c.pos := connectedComponentIn_subset _ _ (e ▸ hw)
    exact ⟨connectedComponentIn_subset _ _ (Eventually.exists h2.1).choose_spec, connectedComponentIn_subset _ _ (Eventually.exists h2.2).choose_spec⟩
  have hoff : ∀ z ∈ Hd δ, ¬ (F z ∈ range a.pos ∧ F z ∈ range c.pos) := fun z hz => by
    rcases hreal z hz with h | ⟨x, rfl, hx⟩
    · exact fun h1 => (hgap _ (hFm h)).1 h1.1
    · exact (hr x hx).2
  have hfin : ∀ z ∈ Hd δ, J (packed (F z)) ≠ pole ∧ Φ z ≠ 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := hJs _ (hcl z hz)
    obtain ⟨h3, h4⟩ := off_ends ha hc hac hl (hoff z hz)
    have h5 : J (packed (F z)) ≠ pole := fun h => h4 (by rw [← h2, h]; rfl)
    refine ⟨h5, fun h => h3 ?_⟩
    rw [← h2, ← N46_2Fin.pt_val h5]
    show l.chart (pt (Φ z)) = _
    rw [h]; rfl
  have hval : ∀ z ∈ Hd δ, pt (Φ z) = J (packed (F z)) := fun z hz => N46_2Fin.pt_val (hfin z hz).1
  have hΦcl : ∀ z ∈ Hd δ, Φ z ∈ closure H \ {0} := fun z hz => by
    refine ⟨?_, (hfin z hz).2⟩
    have := (hJs _ (hcl z hz)).1
    rw [← hval z hz] at this
    exact pt_closure this
  have hΦe : ∀ z ∈ Hd δ, l.liftMap (Φ z) = F z := fun z hz => by
    have h1 := hL.chart _ (hΦcl z hz)
    rw [hval z hz, (hJs _ (hcl z hz)).2] at h1
    exact (pk_injective (OnePoint.coe_injective h1)).symm
  have hΦc : ContinuousOn Φ (Hd δ) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => J (packed (F z))) (N46_2Fin.contAt_value (hfin z hz).1) ((hJc.comp hPc hcl) z hz)
  have hsub : halfDisk δ ⊆ Hd δ := fun z hz => ⟨hz.2, le_of_lt (show 0 < z.im from hz.1)⟩
  have hwall : ∀ x : ℝ, x ≠ 0 → (0 < x → l.liftMap x ∈ range a.pos) ∧ (x < 0 → l.liftMap x ∈ range c.pos) := fun x _ =>
    ⟨fun h => hW.right x h ▸ mem_range_self _, fun h => hW.left x h ▸ mem_range_self _⟩
  have hΦH : MapsTo Φ (halfDisk δ) H := fun z hz => by
    rcases N29_7Fin.real_cases (hΦcl z (hsub hz)) with h | ⟨x, h1, h2⟩
    · exact h
    · have h3 := hgap _ (hFm hz)
      rw [← hΦe z (hsub hz), h1] at h3
      rcases h2 with h2 | h2
      · exact absurd ((hwall x h2.ne').1 h2) h3.1
      · exact absurd ((hwall x h2.ne).2 h2) h3.2
  have hΦr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (Φ z).im = 0 := fun z hz h0 => by
    have hm : z ∈ Hd δ := ⟨hz, le_of_eq h0.symm⟩
    rcases N29_7Fin.real_cases (hΦcl z hm) with h | ⟨x, h1, -⟩
    · exfalso
      have h3 := hgap _ (hL.maps h)
      rw [hΦe z hm] at h3
      have h4 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
      have h5 : |z.re| < δ := by rwa [h4, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
      have h6 := (hr z.re h5).1
      rw [← h4] at h6
      exact h6.elim h3.1 h3.2
    · rw [h1]; simp
  have hΦi : InjOn Φ (halfDisk δ) := fun z hz w hw e => hFi hz hw (by rw [← hΦe z (hsub hz), ← hΦe w (hsub hw), e])
  have ho : IsOpen (halfDisk δ) := hdo δ
  have hHo : IsOpen H := N27_1Fin.isOpen_H
  have hLi : InjOn l.liftMap H := hL.inj.mono H_sub
  have hΦd : DifferentiableOn ℂ Φ (halfDisk δ) := fun z hz => by
    have h1 : HasDerivAt l.liftMap (deriv l.liftMap (Φ z)) (Φ z) := (hL.diff.differentiableAt (hHo.mem_nhds (hΦH hz))).hasDerivAt
    have h2 : deriv l.liftMap (Φ z) ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hL.diff hLi (hΦH hz)
    have h3 : HasDerivAt F (deriv F z) z := (hFd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have h4 : ContinuousAt Φ z := (hΦc.mono hsub).continuousAt (ho.mem_nhds hz)
    have h5 : l.liftMap ∘ Φ =ᶠ[𝓝 z] F := by filter_upwards [ho.mem_nhds hz] with w hw using hΦe w (hsub hw)
    exact (inv_diff h4 h1 h2 (h3.congr_of_eventuallyEq h5)).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ Hd δ := ⟨mem_ball_self hδ, by simp⟩
  set y₀ : ℝ := (Φ 0).re with hy₀
  have hy : Φ 0 = y₀ := Complex.ext (by simp [hy₀]) (by simpa using hΦr 0 h0.1 (by simp))
  obtain ⟨G, R, hR, hG, hGe⟩ := real_germ (Φ := fun z => Φ z - y₀) hδ (hΦc.sub continuousOn_const) (hΦd.sub_const _)
    (fun z hz w hw e => hΦi hz hw (sub_left_injective e)) (fun z hz => by
      show 0 < (Φ z - y₀).im
      have : 0 < (Φ z).im := hΦH hz
      simpa using this) (fun z hz h => by simpa using hΦr z hz h) (by rw [hy, sub_self])
  have hRs : ∀ z ∈ Hd R, z ∈ Hd δ := fun z hz => ⟨ball_subset_ball hR hz.1, hz.2⟩
  have he : ∀ z ∈ Hd R, (y₀ : ℂ) + G z = Φ z := fun z hz => by rw [hGe z hz.1 hz.2]; ring
  have hne : y₀ ≠ 0 := fun h => (hfin 0 h0).2 (by rw [hy, h]; simp)
  have hF0 : l.liftMap y₀ = F 0 := by rw [← hy]; exact hΦe 0 h0
  have hr0 := (hr 0 (by simpa using hδ)).2
  rw [Complex.ofReal_zero] at hr0
  refine ⟨y₀, G, R, hR, ⟨hG, hne, fun z hz => he z hz ▸ hΦcl z (hRs z hz), fun z hz => by rw [he z hz]; exact hΦe z (hRs z hz)⟩, fun h => ?_, fun h => ?_⟩
  · refine (lt_or_gt_of_ne hne).resolve_left fun h1 => hr0 ⟨h, ?_⟩
    rw [← hF0]; exact (hwall _ hne).2 h1
  · refine (lt_or_gt_of_ne hne).resolve_right fun h1 => hr0 ⟨?_, h⟩
    rw [← hF0]; exact (hwall _ hne).1 h1

end IGBlueprint.Lib.N53_1Fin
