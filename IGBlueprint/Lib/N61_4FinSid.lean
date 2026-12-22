import IGBlueprint.Lib.N61_4FinJor
import IGBlueprint.Lib.N52_1FinLawDim

/-!
# Node 61.4: one side of a contact

`blind_local`: the blindness of the gate lines at a contact, moved to the two arcs through the gate chart.
`half_polar`: the half disc of a flattening is a Jordan domain, so that a blind set in its flat side is polar.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin

/-- **Blindness on one side of a contact.** The set `D` is a side, and `M` is a connected set which contains `D` and a point of the
second arc. -/
theorem blind_local {a b : Passage} {X Y : Set ℂ} {c d : ℝ → ℂ} {C : Set (ℝ × ℝ)} {V : Set ℂ} {φ : ℂ → ℂ}
    {s t s₀ s₁ t₀ t₁ : ℝ} {τ σ : ℝ → ℝ} (op : IsOpen V) (hol : DifferentiableOn ℂ φ V) (inj : InjOn φ V) (hs : s ∈ Ioo s₀ s₁)
    (ht : t ∈ Ioo t₀ t₁) (cτ : ContinuousOn τ (Icc s₀ s₁)) (mτ : StrictMonoOn τ (Icc s₀ s₁)) (cσ : ContinuousOn σ (Icc t₀ t₁))
    (first : ∀ r ∈ Ioc s₀ s₁, c (τ r) ∈ V ∧ φ (c (τ r)) = a.pos r)
    (second : ∀ r ∈ Ioc t₀ t₁, d (σ r) ∈ V ∧ φ (d (σ r)) = b.pos r)
    (con : ∀ r ∈ Ioc s₀ s₁, ∀ r' ∈ Ioc t₀ t₁, a.pos r = b.pos r' → (τ r, σ r') ∈ C) (hst : a.pos s = b.pos t)
    (hX : Germ a s X) (hY : Germ b t Y) (hB : Blind C c d (τ s, σ t)) :
    ∃ W ∈ 𝓝 (a.pos s), ∀ D M : Set ℂ, D ⊆ M → M ⊆ W → closure D ⊆ W → IsPreconnected M → Disjoint M X → (M ∩ Y).Nonempty →
      ∀ q : ℂ → ℂ, DifferentiableOn ℂ q H → ContinuousOn q Hc → MapsTo q H D → volume {x : ℝ | q x ∈ X ∩ Y} = 0 := by
  -- the inverse of the chart
  set G := (QuantumZipper.CA.univalentOPH op hol inj).symm with hG
  have hGl : ∀ v ∈ V, G (φ v) = v := fun v hv => QuantumZipper.CA.univalentOPH_symm_apply_apply op hol inj hv
  have hφV : IsOpen (φ '' V) := (QuantumZipper.CA.univalentOPH op hol inj).open_target
  have hGr : ∀ y ∈ φ '' V, φ (G y) = y := by rintro _ ⟨v, hv, rfl⟩; rw [hGl v hv]
  have hGd : DifferentiableOn ℂ G (φ '' V) := QuantumZipper.CA.differentiableOn_univalentOPH_symm op hol inj
  have hGa : ∀ r ∈ Ioc s₀ s₁, G (a.pos r) = c (τ r) := fun r hr => by rw [← (first r hr).2, hGl _ (first r hr).1]
  have hGb : ∀ r ∈ Ioc t₀ t₁, G (b.pos r) = d (σ r) := fun r hr => by rw [← (second r hr).2, hGl _ (second r hr).1]
  have hs' : s ∈ Ioc s₀ s₁ := Ioo_subset_Ioc_self hs
  have hsP : a.pos s ∈ φ '' V := ⟨c (τ s), (first s hs').1, (first s hs').2⟩
  -- the size of the pieces
  obtain ⟨δ₀, hδ₀, hB⟩ := hB
  obtain ⟨⟨N, hN, hNX⟩, hXl⟩ := hX
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hN
  have m0 : max s₀ (s - η / 2) < s := max_lt hs.1 (by linarith)
  have m1 : s < min s₁ (s + η / 2) := lt_min hs.2 (by linarith)
  have msub : Icc (max s₀ (s - η / 2)) (min s₁ (s + η / 2)) ⊆ Icc s₀ s₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  obtain ⟨ε₁, hε₁, hsurj⟩ := mono_surj (cτ.mono msub) (mτ.mono msub) ⟨m0, m1⟩
  set δ := min ε₁ (δ₀ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε₁ (by linarith)
  obtain ⟨ε, hε, hblind⟩ := hB δ hδ0 ((min_le_right _ _).trans_lt (by linarith))
  -- the neighbourhood
  have nA : Ioo s₀ s₁ ∩ τ ⁻¹' ball (τ s) δ ∈ 𝓝 s := inter_mem (Ioo_mem_nhds hs.1 hs.2)
    ((cτ.continuousAt (Icc_mem_nhds hs.1 hs.2)).preimage_mem_nhds (ball_mem_nhds _ hδ0))
  have nB : Ioo t₀ t₁ ∩ σ ⁻¹' ball (σ t) δ ∈ 𝓝 t := inter_mem (Ioo_mem_nhds ht.1 ht.2)
    ((cσ.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds (ball_mem_nhds _ hδ0))
  obtain ⟨O₁, hO₁, h1⟩ := hXl _ nA
  obtain ⟨O₂, hO₂, h2⟩ := hY.2 _ nB
  rw [← hst] at hO₂
  have hGc : ContinuousAt G (a.pos s) := hGd.continuousOn.continuousAt (hφV.mem_nhds hsP)
  refine ⟨φ '' V ∩ G ⁻¹' ball (c (τ s)) ε ∩ (O₁ ∩ O₂), inter_mem (inter_mem (hφV.mem_nhds hsP)
    (hGc.preimage_mem_nhds (by rw [hGa s hs']; exact ball_mem_nhds _ hε))) (inter_mem hO₁ hO₂), ?_⟩
  intro D M hDM hMW hDW hMc hMX hMY q hqd hqc hqm
  have hM := hblind (G '' M) (by rintro _ ⟨w, hw, rfl⟩; exact (hMW hw).1.2)
    (hMc.image G (hGd.continuousOn.mono fun w hw => (hMW hw).1.1)) (fun u hu => ?_) ?_
  rotate_left
  · rintro ⟨w, hw, he⟩
    obtain ⟨r, hr, rfl⟩ := hsurj u (hu.trans_le (min_le_left _ _))
    have hr' : r ∈ Ioc s₀ s₁ := ⟨(le_max_left _ _).trans_lt hr.1, (hr.2.trans_le (min_le_left _ _)).le⟩
    have h3 : w = a.pos r := by rw [← hGr w (hMW hw).1.1, he, (first r hr').2]
    refine disjoint_left.1 hMX hw (h3 ▸ hNX ⟨r, hball ?_, rfl⟩)
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, le_max_right s₀ (s - η / 2), min_le_right s₁ (s + η / 2)]
  · obtain ⟨y, hy, hyY⟩ := hMY
    obtain ⟨r, hr, rfl⟩ := h2 ⟨hyY, (hMW hy).2.2⟩
    exact ⟨σ r, hr.2, b.pos r, hy, hGb r (Ioo_subset_Ioc_self hr.1)⟩
  have hcl : ∀ w ∈ Hc, q w ∈ closure D := fun w hw => by
    have hwH : w ∈ closure H := by
      have h3 : ContinuousWithinAt (fun η : ℝ => w + η * Complex.I) (Ioi 0) 0 := by fun_prop
      have h4 := h3.mem_closure (t := H) (by rw [closure_Ioi]; exact self_mem_Ici) fun η (hη : 0 < η) => by
        show 0 < (w + η * Complex.I).im
        have : 0 ≤ w.im := hw
        simp; linarith
      simpa using h4
    exact ((hqc w hw).mono fun v (hv : 0 < v.im) => hv.le).mem_closure hwH hqm
  have hHc : ∀ w ∈ H, w ∈ Hc := fun w (hw : 0 < w.im) => hw.le
  have hn : ∀ n : ℕ, volume {x : ℝ | |x - 0| < (n : ℝ) + 1 ∧ (G ∘ q) x ∈ c '' (Prod.fst '' Near C (τ s, σ t) δ)} = 0 := fun n =>
    hM 0 (n + 1) (G ∘ q) (by positivity)
      ((hGd.comp hqd fun w hw => (hDW (hcl w (hHc w hw))).1.1).mono inter_subset_left)
      ((hGd.continuousOn.comp hqc fun w hw => (hDW (hcl w hw)).1.1).mono inter_subset_left)
      fun w hw => ⟨q w, hDM (hqm hw.1), rfl⟩
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hn)
  obtain ⟨n, hxn⟩ := exists_nat_gt |x|
  have hW := hDW (hcl x (by show (0 : ℝ) ≤ (x : ℂ).im; simp))
  obtain ⟨r₁, ⟨g1, g2⟩, g3⟩ := h1 ⟨hx.1, hW.2.1⟩
  obtain ⟨r₂, ⟨g4, g5⟩, g6⟩ := h2 ⟨hx.2, hW.2.2⟩
  have g1' := Ioo_subset_Ioc_self g1
  refine mem_iUnion.2 ⟨n, by rw [sub_zero]; linarith, τ r₁, ⟨(τ r₁, σ r₂), ⟨con r₁ g1' r₂ (Ioo_subset_Ioc_self g4)
    (g3.trans g6.symm), g2, g5⟩, rfl⟩, ?_⟩
  show c (τ r₁) = G (q x)
  rw [← g3, hGa r₁ g1']

/-- The half disc of radius `r` on the side `σ = ±1`. -/
def hd (σ r : ℝ) : Set ℂ := ball 0 r ∩ {ζ | 0 < σ * ζ.im}

theorem hd_convex (σ r : ℝ) : Convex ℝ (hd σ r) := by
  refine (convex_ball (0 : ℂ) r).inter ?_
  exact convex_halfSpace_gt (𝕜 := ℝ) (f := fun ζ : ℂ => σ * ζ.im)
    ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0

theorem hd_open (σ r : ℝ) : IsOpen (hd σ r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

theorem hd_near {σ r : ℝ} (hσ : 0 < σ * σ) {ζ : ℂ} (h1 : ‖ζ‖ < r) (h2 : ζ.im = 0) : ζ ∈ closure (hd σ r) := by
  have h3 : ContinuousAt (fun η : ℝ => ζ + (η * σ : ℝ) * Complex.I) 0 := by fun_prop
  have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, ζ + (η * σ : ℝ) * Complex.I ∈ hd σ r := by
    have h5 : ∀ᶠ η : ℝ in 𝓝 0, ζ + (η * σ : ℝ) * Complex.I ∈ ball (0 : ℂ) r :=
      h3.eventually_mem (isOpen_ball.mem_nhds (by simpa using h1))
    filter_upwards [h5.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η h6 (h7 : 0 < η)
    refine ⟨h6, ?_⟩
    show 0 < σ * (ζ + (η * σ : ℝ) * Complex.I).im
    simp only [Complex.add_im, h2, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    nlinarith [mul_pos h7 hσ]
  have h6 : Tendsto (fun η : ℝ => ζ + (η * σ : ℝ) * Complex.I) (𝓝[>] 0) (𝓝 ζ) := by
    have := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))); simpa using this
  exact mem_closure_of_tendsto h6 h4

/-- **The half disc of a flattening.** -/
theorem half_polar (F : ℂ ≃ₜ ℂ) {σ r : ℝ} (hσ : 0 < σ * σ) (hr : 0 < r) {E : Set ℂ}
    (hE : ∀ y ∈ E, ‖F y‖ < r ∧ (F y).im = 0)
    (hb : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q H → ContinuousOn q Hc → MapsTo q H (F ⁻¹' hd σ r) → volume {x : ℝ | q x ∈ E} = 0) :
    Polar (F ⁻¹' hd σ r) E := by
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hne : (hd σ r).Nonempty := by
    have h1 : (0 : ℂ) ∈ closure (hd σ r) := hd_near hσ (by simpa using hr) rfl
    exact closure_nonempty_iff.1 ⟨0, h1⟩
  have hbd : Bornology.IsBounded (hd σ r) := isBounded_ball.subset inter_subset_left
  have himg : ∀ S : Set ℂ, F ⁻¹' S = F.symm '' S := fun S => (F.symm.image_eq_preimage_symm S).symm
  have hfr : frontier (F ⁻¹' hd σ r) = F ⁻¹' frontier (hd σ r) := (F.preimage_frontier _).symm
  have hbound : ∀ ζ ∈ closure (hd σ r), ζ ∉ hd σ r → ζ ∈ frontier (hd σ r) := fun ζ h1 h2 => by
    rw [frontier, (hd_open σ r).interior_eq]; exact ⟨h1, h2⟩
  obtain ⟨e, -, -, he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (hd_convex σ r)
    (by rwa [(hd_open σ r).interior_eq]) hbd
  -- the corner point
  have hc : (r : ℂ) ∈ closure (hd σ r) := by
    have h1 : Tendsto (fun η : ℝ => ((η : ℝ) : ℂ)) (𝓝[<] r) (𝓝 (r : ℂ)) :=
      (Complex.continuous_ofReal.tendsto r).mono_left nhdsWithin_le_nhds
    refine isClosed_closure.mem_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with η hη
    refine hd_near hσ ?_ (Complex.ofReal_im η)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1]; exact hη.2
  refine polar_of_blind ((hd_open σ r).preimage F.continuous) ?_ ?_ ?_ (p₀ := F.symm (r : ℂ)) ?_ (fun y hy => ?_) (fun h => ?_) hb
  · rw [himg]; exact ((hd_convex σ r).isConnected hne).image _ F.symm.continuous.continuousOn
  · rw [himg]
    exact (((hbd.isCompact_closure).image F.symm.continuous).isBounded).subset (image_mono subset_closure)
  · refine ⟨F.symm ∘ e.symm, (F.symm.continuous.comp e.symm.continuous).continuousOn,
      (F.symm.injective.comp e.symm.injective).injOn, ?_⟩
    rw [← he, hfr, himg, image_image]
    exact image_congr fun x _ => by rw [Function.comp_apply, e.symm_apply_apply]
  · rw [hfr, mem_preimage, F.apply_symm_apply]
    exact hbound _ hc fun h => by have := h.2; simp at this
  · rw [hfr, mem_preimage]
    exact hbound _ (hd_near hσ (hE y hy).1 (hE y hy).2) fun h => by
      have h1 : 0 < σ * (F y).im := h.2
      rw [(hE y hy).2, mul_zero] at h1; exact lt_irrefl _ h1
  · have := (hE _ h).1
    rw [F.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    exact lt_irrefl _ this

end IGBlueprint.Lib.N61_4Fin
