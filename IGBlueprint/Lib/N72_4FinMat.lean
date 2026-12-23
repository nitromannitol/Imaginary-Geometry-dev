import IGBlueprint.Lib.N72_4FinCst
import IGBlueprint.Lib.N72_5FinFld
import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N29_1Z

/-!
# Node 72.4, `SeenStep`: a gate chart seen through a map of the half plane

`match_geo`: a gate chart whose rails are pieces of two curves; the curves are the images of the real line and of a wall under `exp ∘ Φ`. Then the wall
matches the second line of the gate pair near the contact. `match_field`: the same for the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N52_1Fin (Rail)
open Function (invFunOn invFunOn_mem invFunOn_eq)

/-- The geometric part of `Match`. -/
structure MatchG (g₁ g₂ : Passage) (x r : ℝ) (A : Curve) (t : ℝ) (φ : ℂ → ℂ) (u v : ℝ) (ρ τ : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn φ (hbc x r)
  inj : InjOn φ (hbc x r)
  diff : DifferentiableOn ℂ φ (points (hb x r))
  maps : MapsTo φ (hbc x r) H
  con : (u, v) ∈ g₁.gateContacts g₂
  at_ : φ x = g₁.pos u
  bank : ρ x = u ∧ ContinuousOn ρ (Ioo (x-r) (x+r)) ∧ StrictAntiOn ρ (Ioo (x-r) (x+r)) ∧
    ∀ y ∈ Ioo (x-r) (x+r), ρ y ∈ Ioo (0 : ℝ) 1 ∧ φ y = g₁.pos (ρ y)
  time : t ∈ Ioo (0 : ℝ) 1 ∧ A.run t = realPt x ∧ τ t = v
  wall : ∃ η > 0, Icc (t-η) (t+η) ⊆ Ioo 0 1 ∧ ContinuousOn τ (Icc (t-η) (t+η)) ∧ StrictMonoOn τ (Icc (t-η) (t+η)) ∧
    ∀ q ∈ Icc (t-η) (t+η), τ q ∈ Ioo (0 : ℝ) 1 ∧ A.run q ∈ pt '' hbc x r ∧ φ (value (A.run q)) = g₂.pos (τ q)

theorem hbc_mono {x r r' : ℝ} (h : r ≤ r') : hbc x r ⊆ hbc x r' := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem hb_hbc {x r : ℝ} : points (hb x r) ⊆ hbc x r := by
  exact fun z hz => ⟨(mem_hb.1 hz).1.le, (mem_hb.1 hz).2⟩

theorem rail_gate {C : GateChart} {a v : Passage} {τ : ℝ → ℝ} {s₀ s₁ s : ℝ} (h : Rail C a v τ s₀ s₁) (hs : s ∈ Ioc s₀ s₁) : v.gateArc (τ s) := by
  have h0 : τ s₀ < τ s := h.mono ⟨le_rfl, h.lt.le⟩ ⟨hs.1.le, hs.2⟩ hs.1
  have h1 : τ s ≤ τ s₁ := h.mono.monotoneOn ⟨hs.1.le, hs.2⟩ ⟨h.lt.le, le_rfl⟩ hs.2
  rw [h.zero] at h0
  obtain ⟨-, g2, g3, g4⟩ := h.gate
  exact ⟨h0, h1.trans_lt g2, g3.mono (Icc_subset_Icc_right h1), g4.mono_left (Ioc_subset_Ioc_right h1)⟩

variable {C : GateChart} {O : Window} {A B g₁ g₂ : Passage} {τ σ v ω : ℝ → ℝ} {t₀ t₁ s₀ s₁ tb sb x R tw η₀ : ℝ} {Φ : ℂ → ℂ} {W : Curve}

/-- **The matching near a contact.** -/
theorem match_geo (hC : C.good O) (R₁ : Rail C B g₁ τ t₀ t₁) (R₂ : Rail C A g₂ σ s₀ s₁) (ht : tb ∈ Ioo t₀ t₁) (hs : sb ∈ Ioo s₀ s₁)
    (hR : 0 < R) (h1 : ContinuousOn Φ (hbc x R)) (h2 : DifferentiableOn ℂ Φ (points (hb x R))) (h3 : InjOn Φ (hbc x R))
    (v1 : ContinuousOn v (Ioo (x-R) (x+R))) (v2 : StrictAntiOn v (Ioo (x-R) (x+R))) (v3 : v x = tb)
    (v4 : ∀ y ∈ Ioo (x-R) (x+R), Complex.exp (Φ y) = B.pos (v y)) (hAB : A.pos sb = B.pos tb)
    (w0 : tw ∈ Ioo (0:ℝ) 1) (w1 : W.run tw = realPt x) (w2 : 0 < η₀) (w3 : Icc (tw-η₀) (tw+η₀) ⊆ Ioo 0 1) (w4 : ContinuousOn ω (Icc (tw-η₀) (tw+η₀)))
    (w5 : StrictMonoOn ω (Icc (tw-η₀) (tw+η₀))) (w6 : ω tw = sb)
    (w7 : ∀ q ∈ Icc (tw-η₀) (tw+η₀), ∃ z : ℂ, 0 ≤ z.im ∧ W.run q = pt z ∧ Complex.exp (Φ z) = A.pos (ω q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r φ, r < ε ∧ r ≤ R ∧ MatchG g₁ g₂ x r W tw φ (τ tb) (σ sb) (τ ∘ v) (σ ∘ ω) ∧ MapsTo φ (hbc x r) (points C.cap) ∧
      ∀ z ∈ hbc x r, C.map (φ z) = Complex.exp (Φ z) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hC
  have hIm : IsOpen (C.map '' points C.cap) := SmallGammaGeodesics.CC.isOpen_image_conf C.cap.isOpen c3 c4
  have hinv : DifferentiableOn ℂ (invFunOn C.map (points C.cap)) (C.map '' points C.cap) := N11_1FinGeo.inv_diff C.cap.isOpen c3 c4
  have hx0 : (x : ℂ) ∈ hbc x R := ⟨by simp, by simpa using hR⟩
  have hF : ContinuousOn (fun z => Complex.exp (Φ z)) (hbc x R) := h1.cexp
  have hxI : x ∈ Ioo (x-R) (x+R) := ⟨by linarith, by linarith⟩
  have hx1 : Complex.exp (Φ x) ∈ C.map '' points C.cap := by
    rw [v4 x hxI, v3]; exact ⟨_, R₁.cap tb ⟨ht.1, ht.2.le⟩, R₁.pos tb ⟨ht.1, ht.2.le⟩⟩
  -- the radius
  obtain ⟨r₁, hr₁, k1⟩ : ∃ r₁ > 0, ∀ z ∈ hbc x R, ‖z - x‖ < r₁ → Complex.exp (Φ z) ∈ C.map '' points C.cap ∧ ‖Φ z - Φ x‖ < 1 := by
    have e1 := (hF x hx0).preimage_mem_nhdsWithin (hIm.mem_nhds hx1)
    have e2 := (h1 x hx0).preimage_mem_nhdsWithin (ball_mem_nhds (Φ x) one_pos)
    obtain ⟨r, hr, e3⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem e1 e2)
    refine ⟨r, hr, fun z hz hzr => ?_⟩
    have := e3 ⟨by rwa [mem_ball, dist_eq_norm], hz⟩
    exact ⟨this.1, by have := this.2; rwa [mem_preimage, mem_ball, dist_eq_norm] at this⟩
  obtain ⟨r₂, hr₂, k2⟩ : ∃ r₂ > 0, ∀ y ∈ Ioo (x-R) (x+R), |y - x| < r₂ → v y ∈ Ioo t₀ t₁ := by
    have e1 := (v1 x hxI).preimage_mem_nhdsWithin (Ioo_mem_nhds (v3 ▸ ht.1) (v3 ▸ ht.2))
    obtain ⟨r, hr, e3⟩ := Metric.mem_nhdsWithin_iff.1 e1
    exact ⟨r, hr, fun y hy hyr => e3 ⟨by rwa [mem_ball, Real.dist_eq], hy⟩⟩
  obtain ⟨r, hr0, hrε, hrR, hr1, hr2⟩ : ∃ r > 0, r < ε ∧ r ≤ R ∧ r ≤ r₁ ∧ r ≤ r₂ := by
    refine ⟨min (ε/2) (min R (min r₁ r₂)), by positivity, (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : hbc x r ⊆ hbc x R := hbc_mono hrR
  have k3 : ∀ z ∈ hbc x r, Complex.exp (Φ z) ∈ C.map '' points C.cap := fun z hz => (k1 z (hsub hz) (hz.2.trans_le hr1)).1
  set φ : ℂ → ℂ := fun z => invFunOn C.map (points C.cap) (Complex.exp (Φ z)) with hφ
  have p1 : MapsTo φ (hbc x r) (points C.cap) := fun z hz => invFunOn_mem (k3 z hz)
  have p2 : ∀ z ∈ hbc x r, C.map (φ z) = Complex.exp (Φ z) := fun z hz => invFunOn_eq (k3 z hz)
  have p3 : ∀ z ∈ hbc x r, ∀ y ∈ points C.cap, C.map y = Complex.exp (Φ z) → φ z = y := fun z hz y hy e => c4 (p1 hz) hy ((p2 z hz).trans e.symm)
  have hrI : Ioo (x-r) (x+r) ⊆ Ioo (x-R) (x+R) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hbd : ∀ {y : ℝ}, y ∈ Ioo (x-r) (x+r) → (y : ℂ) ∈ hbc x r := fun {y} hy => ⟨by simp, by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hy.1, hy.2]⟩
  have p4 : ∀ y ∈ Ioo (x-r) (x+r), v y ∈ Ioo t₀ t₁ := fun y hy => k2 y (hrI hy) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have p5 : ∀ y ∈ Ioo (x-r) (x+r), φ y = g₁.pos (τ (v y)) := fun y hy =>
    p3 _ (hbd hy) _ (R₁.cap _ ⟨(p4 y hy).1, (p4 y hy).2.le⟩) ((R₁.pos _ ⟨(p4 y hy).1, (p4 y hy).2.le⟩).trans (v4 y (hrI hy)).symm)
  have hxr : x ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
  have p6 : φ x = g₂.pos (σ sb) := p3 _ (hbd hxr) _ (R₂.cap _ ⟨hs.1, hs.2.le⟩) ((R₂.pos _ ⟨hs.1, hs.2.le⟩).trans (by rw [v4 x hxI, v3, hAB]))
  have g1 := rail_gate R₁ ⟨ht.1, ht.2.le⟩
  have g2 := rail_gate R₂ ⟨hs.1, hs.2.le⟩
  have hmem : tw ∈ Icc (tw-η₀) (tw+η₀) := ⟨by linarith, by linarith⟩
  refine ⟨r, φ, hrε, hrR, ⟨hr0, ?_, ?_, ?_, fun z hz => c1 (p1 hz), ⟨g1, g2, by show g₁.pos (τ tb) = g₂.pos (σ sb); rw [← p6, p5 x hxr, v3]⟩, by rw [p5 x hxr, v3], ⟨by show τ (v x) = _; rw [v3], ?_, ?_, ?_⟩,
    ⟨w0, w1, by show σ (ω tw) = _; rw [w6]⟩, ?_⟩, p1, p2⟩
  · exact hinv.continuousOn.comp (hF.mono hsub) k3
  · intro z hz w hw e
    have e1 : Complex.exp (Φ z) = Complex.exp (Φ w) := by rw [← p2 z hz, ← p2 w hw, e]
    refine h3 (hsub hz) (hsub hw) (N29_1.exp_injOn_ball (Φ x) ?_ ?_ e1)
    · rw [mem_ball, dist_eq_norm]; exact (k1 z (hsub hz) (hz.2.trans_le hr1)).2
    · rw [mem_ball, dist_eq_norm]; exact (k1 w (hsub hw) (hw.2.trans_le hr1)).2
  · refine hinv.comp ((h2.mono ?_).cexp) fun z hz => k3 z (hb_hbc hz)
    exact fun z hz => mem_hb.2 ⟨(mem_hb.1 hz).1, (mem_hb.1 hz).2.trans_le hrR⟩
  · exact R₁.cont.comp (v1.mono hrI) fun y hy => ⟨(p4 y hy).1.le, (p4 y hy).2.le⟩
  · exact fun y hy z hz hyz => R₁.mono ⟨(p4 z hz).1.le, (p4 z hz).2.le⟩ ⟨(p4 y hy).1.le, (p4 y hy).2.le⟩ (v2 (hrI hy) (hrI hz) hyz)
  · intro y hy
    have := rail_gate R₁ ⟨(p4 y hy).1, (p4 y hy).2.le⟩
    exact ⟨⟨this.1, this.2.1⟩, p5 y hy⟩
  · -- the wall
    have hWc : Continuous W.run := N17_2Window.continuous_run W
    have e1 : ∀ᶠ q in 𝓝 tw, W.run q ∈ pt '' ball (x : ℂ) r := by
      refine hWc.continuousAt.eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ?_)
      rw [w1]; exact ⟨x, mem_ball_self hr0, rfl⟩
    have e2 : ∀ᶠ q in 𝓝[Icc (tw-η₀) (tw+η₀)] tw, ω q ∈ Ioo s₀ s₁ := (w4 tw hmem).eventually (Ioo_mem_nhds (w6 ▸ hs.1) (w6 ▸ hs.2))
    have hN : Icc (tw-η₀) (tw+η₀) ∈ 𝓝 tw := Icc_mem_nhds (by linarith) (by linarith)
    rw [nhdsWithin_eq_nhds.2 hN] at e2
    obtain ⟨η, hη, e3⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and hN))
    have e4 : ∀ q ∈ Icc (tw-η/2) (tw+η/2), W.run q ∈ pt '' ball (x : ℂ) r ∧ ω q ∈ Ioo s₀ s₁ ∧ q ∈ Icc (tw-η₀) (tw+η₀) := fun q hq =>
      e3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
    refine ⟨η/2, by linarith, fun q hq => w3 (e4 q hq).2.2, ?_, ?_, fun q hq => ?_⟩
    · exact R₂.cont.comp (w4.mono fun q hq => (e4 q hq).2.2) fun q hq => ⟨(e4 q hq).2.1.1.le, (e4 q hq).2.1.2.le⟩
    · exact fun q hq q' hq' h => R₂.mono ⟨(e4 q hq).2.1.1.le, (e4 q hq).2.1.2.le⟩ ⟨(e4 q' hq').2.1.1.le, (e4 q' hq').2.1.2.le⟩ (w5 (e4 q hq).2.2 (e4 q' hq').2.2 h)
    · obtain ⟨z, hz, f1, f2⟩ := w7 q (e4 q hq).2.2
      obtain ⟨z', hz', f3⟩ := (e4 q hq).1
      have f4 : z' = z := OnePoint.coe_injective (f3.trans f1)
      subst f4
      have f5 : z' ∈ hbc x r := ⟨hz, by rwa [mem_ball, dist_eq_norm] at hz'⟩
      have hI : ω q ∈ Ioc s₀ s₁ := ⟨(e4 q hq).2.1.1, (e4 q hq).2.1.2.le⟩
      have := rail_gate R₂ hI
      refine ⟨⟨this.1, this.2.1⟩, ⟨z', f5, f1.symm⟩, ?_⟩
      rw [f1, N59_2Fin.value_pt]
      exact p3 _ f5 _ (R₂.cap _ hI) ((R₂.pos _ hI).trans f2.symm)

end IGBlueprint.Lib.N72_4Fin
