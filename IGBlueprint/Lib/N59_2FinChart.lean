import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N59_2FinTurn
import IGBlueprint.Lib.N4_5ZB
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N4_6PositiveReal

/-!
# Node 59.2: charts of a slit half-plane and boundary collars

`Chart E a x f g θ` collects what is used about the hydrodynamic chart `f : H → E` of a slit
half-plane with tip `a = f x`, inverse `g` and argument `θ` of `f'`. `collar`: a holomorphic
injective `ψ` from a half ball into `E`, with boundary values off `E`, gives a holomorphic extension
of `g ∘ ψ` to a full ball, real on the reals, with derivative of positive real part. `exists_germ`:
such an extension has a local inverse, as used in `read_transfer`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin

/-- The closed half-plane. -/
def Hc : Set ℂ := {z | 0 ≤ z.im}

theorem H_sub : H ⊆ Hc := fun z hz => le_of_lt (show 0 < z.im from hz)

structure Chart (E : Set ℂ) (a : ℂ) (x : ℝ) (f g : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  isOpen : IsOpen E
  sub : E ⊆ H
  cont : ContinuousOn f Hc
  diff : DifferentiableOn ℂ f H
  maps : MapsTo f H E
  gdiff : DifferentiableOn ℂ g E
  gmaps : MapsTo g E H
  left : ∀ z ∈ H, g (f z) = z
  right : ∀ w ∈ E, f (g w) = w
  tip : f x = a
  single : ∀ y : ℝ, f y = a → y = x
  bdd : ∃ M : ℝ, ∀ z ∈ H, ‖f z - z‖ ≤ M
  lift : Lift H f θ
  flat : ∀ y : ℝ, (f y).im = 0 → (∃ r > 0, ball (f y) r ∩ H ⊆ E) → Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 0)

variable {E : Set ℂ} {a : ℂ} {x : ℝ} {f g : ℂ → ℂ} {θ : ℂ → ℝ}

theorem Chart.injOn (c : Chart E a x f g θ) : InjOn f H := fun z hz w hw h => by
  rw [← c.left z hz, h, c.left w hw]

theorem uh_eq : UH = H := rfl

theorem neBot_uh (y : ℝ) : (𝓝[H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y

theorem mem_closure_uh {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure H := by
  have : closure QuantumZipper.H = QuantumZipper.Hbar := InteractingSLE.closure_H
  show z ∈ closure QuantumZipper.H
  rw [this]; exact hz

/-- **Boundary collars.** -/
theorem collar (c : Chart E a x f g θ) {ψ : ℂ → ℂ} {p r : ℝ} (hr : 0 < r)
    (hψc : ContinuousOn ψ (ball (p : ℂ) r ∩ Hc)) (hψd : DifferentiableOn ℂ ψ (ball (p : ℂ) r ∩ H))
    (hψm : MapsTo ψ (ball (p : ℂ) r ∩ H) E) (hψi : InjOn ψ (ball (p : ℂ) r ∩ H))
    (hψr : ∀ y : ℝ, (y : ℂ) ∈ ball (p : ℂ) r → ψ y ∉ E) :
    ∃ G : ℂ → ℂ, ∃ δ > 0, δ ≤ r ∧ RH G p δ ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 < z.im → G z = g (ψ z)) ∧
      (∀ z ∈ ball (p : ℂ) δ, z.im < 0 → (G z).im < 0) ∧
      (∀ z ∈ ball (p : ℂ) δ, 0 ≤ z.im → f (G z) = ψ z) ∧
      ∀ z ∈ ball (p : ℂ) δ, 0 < (deriv G z).re := by
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨M, hM⟩ := c.bdd
  have hsub : closedBall (p : ℂ) (r / 2) ⊆ ball (p : ℂ) r := closedBall_subset_ball (by linarith)
  have hHc : IsClosed Hc := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (p : ℂ) (r / 2)).inter_right hHc).exists_bound_of_continuousOn
    (hψc.mono (inter_subset_inter_left _ hsub))
  have hb : ∀ z ∈ H ∩ ball (p : ℂ) (r / 2), ‖g (ψ z)‖ ≤ C + M := by
    intro z hz
    have h1 := hψm ⟨hsub (ball_subset_closedBall hz.2), hz.1⟩
    have h2 := hM _ (c.gmaps h1)
    rw [c.right _ h1] at h2
    have h3 := hC z ⟨ball_subset_closedBall hz.2, H_sub hz.1⟩
    calc ‖g (ψ z)‖ = ‖ψ z - (ψ z - g (ψ z))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h3 h2)
  set B := ball (p : ℂ) (r / 2) ∩ Hc with hB
  have hbig : ball (p : ℂ) (r / 2) ⊆ ball (p : ℂ) r := ball_subset_ball (by linarith)
  -- limits at the real points
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ ball (p : ℂ) (r / 2) →
      ∃ v : ℝ, Tendsto (fun z => g (ψ z)) (𝓝[H] (y : ℂ)) (𝓝 (v : ℂ)) := by
    intro y hy
    obtain ⟨δ₀, hδ₀, hs⟩ := Metric.isOpen_iff.1 isOpen_ball (y : ℂ) hy
    refine N4_5ZB.exists_limit (F := f) (U := E) (p := ψ y) (δ₀ := δ₀) (M := C + M) c.cont c.diff
      c.injOn c.maps c.gmaps c.right c.gdiff.continuousOn (fun z hz => hψm ⟨hbig (hs hz.2), hz.1⟩)
      (hψd.continuousOn.mono fun z hz => ⟨hbig (hs hz.2), hz.1⟩) ?_ (hψr y (hbig hy)) hδ₀
      (fun z hz => hb z ⟨hz.1, hs hz.2⟩)
    have h1 := hψc (y : ℂ) ⟨hbig hy, by show (0:ℝ) ≤ (y : ℂ).im; simp⟩
    refine h1.tendsto.mono_left ?_
    rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hbig hy)))]
    exact nhdsWithin_mono _ H_sub
  have hΦd : DifferentiableOn ℂ (fun z => g (ψ z)) (ball (p : ℂ) r ∩ H) :=
    c.gdiff.comp hψd hψm
  have hUo : IsOpen (ball (p : ℂ) r ∩ H) := isOpen_ball.inter isOpen_uh
  have hreq : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have hlim : ∀ z ∈ B, ∃ v, Tendsto (fun z => g (ψ z)) (𝓝[H] z) (𝓝 v) := by
    intro z hz
    rcases (show (0:ℝ) ≤ z.im from hz.2).eq_or_lt with h | h
    · rw [hreq z h.symm]
      obtain ⟨v, hv⟩ := hreal z.re (by rw [← hreq z h.symm]; exact hz.1)
      exact ⟨_, hv⟩
    · exact ⟨_, ((hΦd.continuousOn.continuousAt (hUo.mem_nhds ⟨hbig hz.1, h⟩)).tendsto).mono_left
        nhdsWithin_le_nhds⟩
  set Φ := extendFrom H (fun z => g (ψ z)) with hΦ
  have hΦc : ContinuousOn Φ B := continuousOn_extendFrom (fun z hz => mem_closure_uh hz.2) hlim
  have hΦe : ∀ z ∈ ball (p : ℂ) (r / 2), 0 < z.im → Φ z = g (ψ z) := fun z hz h =>
    extendFrom_eq (mem_closure_uh h.le)
      (((hΦd.continuousOn.continuousAt (hUo.mem_nhds ⟨hbig hz, h⟩)).tendsto).mono_left
        nhdsWithin_le_nhds)
  have hΦr : ∀ z ∈ ball (p : ℂ) (r / 2), z.im = 0 → (Φ z).im = 0 := by
    intro z hz h
    obtain ⟨v, hv⟩ := hreal z.re (by rw [← hreq z h]; exact hz)
    rw [← hreq z h] at hv
    rw [hΦ, extendFrom_eq (mem_closure_uh h.ge) hv]
    simp
  have hΦu : ∀ z ∈ ball (p : ℂ) (r / 2), 0 < z.im → 0 < (Φ z).im := fun z hz h => by
    rw [hΦe z hz h]; exact c.gmaps (hψm ⟨hbig hz, h⟩)
  have hΦd' : DifferentiableOn ℂ Φ (ball (p : ℂ) (r / 2) ∩ {z | 0 < z.im}) :=
    (hΦd.mono (inter_subset_inter_left _ hbig)).congr fun z hz => hΦe z hz.1 hz.2
  obtain ⟨G, hGd, hGu, hGl⟩ := N4_1.reflection_conj Φ p (r / 2) hr2 hΦc hΦd' hΦr
  have hGr : ∀ z ∈ ball (p : ℂ) (r / 2), z.im = 0 → (G z).im = 0 := fun z hz h => by
    rw [hGu z hz h.ge]; exact hΦr z hz h
  obtain ⟨d, hd, hdG⟩ := N4_6PositiveReal.reflected_deriv_positive hr2 hGd hGr
    (fun z hz => by
      show 0 < (G z).im
      rw [hGu z hz.1 (le_of_lt hz.2)]; exact hΦu z hz.1 hz.2)
    (fun z hz w hw h => by
      rw [hGu z hz.1 (le_of_lt hz.2), hGu w hw.1 (le_of_lt hw.2), hΦe z hz.1 hz.2,
        hΦe w hw.1 hw.2] at h
      have h1 := hψm ⟨hbig hz.1, hz.2⟩
      have h2 := hψm ⟨hbig hw.1, hw.2⟩
      refine hψi ⟨hbig hz.1, hz.2⟩ ⟨hbig hw.1, hw.2⟩ ?_
      rw [← c.right _ h1, h, c.right _ h2])
  have hdc : ContinuousAt (deriv G) (p : ℂ) :=
    ((hGd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr2)
  have hev : ∀ᶠ z in 𝓝 (p : ℂ), 0 < (deriv G z).re :=
    (Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds (by
      show 0 < (deriv G p).re; rw [hdG]; simpa using hd))
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hs1 : ball (p : ℂ) (min (r / 2) η) ⊆ ball (p : ℂ) (r / 2) := ball_subset_ball (min_le_left _ _)
  refine ⟨G, min (r / 2) η, lt_min hr2 hη, (min_le_left _ _).trans (by linarith),
    ⟨hGd.mono hs1, fun y hy => hGr _ (hs1 hy) (by simp)⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz h
    rw [hGu z (hs1 hz) h.le, hΦe z (hs1 hz) h]
  · intro z hz h
    exact N4_1.im_neg_of_lower hΦu hGl (hs1 hz) h
  · intro z hz h
    have hz' := hs1 hz
    have hB' : z ∈ B := ⟨hz', h⟩
    have h1 : Tendsto (fun w => f (G w)) (𝓝[H] z) (𝓝 (f (G z))) := by
      have h2 : ContinuousWithinAt f Hc (G z) := c.cont _ (by
        show 0 ≤ (G z).im
        rcases h.eq_or_lt with h3 | h3
        · exact (hGr z hz' h3.symm).ge
        · rw [hGu z hz' h]; exact (hΦu z hz' h3).le)
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hz')).tendsto).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz')] with w h3 h4
        show 0 ≤ (G w).im
        rw [hGu w h4 (le_of_lt h3)]; exact (hΦu w h4 h3).le
    have h2 : Tendsto ψ (𝓝[H] z) (𝓝 (ψ z)) := by
      refine (hψc z ⟨hbig hz', h⟩).tendsto.mono_left ?_
      rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hbig hz')))]
      exact nhdsWithin_mono _ H_sub
    have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh h)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz')] with w h3 h4
    rw [hGu w h4 (le_of_lt h3), hΦe w h4 h3, c.right _ (hψm ⟨hbig h4, h3⟩)]
  · exact fun z hz => hηd z (ball_subset_ball (min_le_right _ _) hz)

/-- A real extension with positive derivative has a real local inverse. -/
theorem exists_germ {G : ℂ → ℂ} {p δ : ℝ} (hδ : 0 < δ) (h : RH G p δ)
    (hl : ∀ z ∈ ball (p : ℂ) δ, z.im < 0 → (G z).im < 0)
    (hre : ∀ z ∈ ball (p : ℂ) δ, 0 < (deriv G z).re) :
    ∃ Ψ : ℂ → ℂ, ∃ r ρ : ℝ, 0 < r ∧ r ≤ δ ∧ Germ G Ψ p (G p).re r ρ := by
  have hp : (p : ℂ) ∈ ball (p : ℂ) δ := mem_ball_self hδ
  have hval : G p = ((G p).re : ℂ) := Complex.ext (by simp) (by simp [h.real p hp])
  have hne : ∀ z ∈ ball (p : ℂ) δ, deriv G z ≠ 0 := fun z hz h0 => by
    have := hre z hz; rw [h0] at this; simp at this
  have hsd : HasStrictDerivAt G (deriv G p) p :=
    ((h.diff.analyticAt (isOpen_ball.mem_nhds hp)).hasStrictDerivAt)
  set e := (hsd.hasStrictFDerivAt_equiv (hne _ hp)).toOpenPartialHomeomorph G with he
  have hec : ∀ z, e z = G z := fun z => rfl
  have hps : (p : ℂ) ∈ e.source := (hsd.hasStrictFDerivAt_equiv (hne _ hp)).mem_toOpenPartialHomeomorph_source
  have hpt : G p ∈ e.target := by rw [← hec]; exact e.map_source hps
  have hsy : e.symm (G p) = p := by rw [← hec]; exact e.left_inv hps
  have hcs : ContinuousAt e.symm (G p) := e.continuousAt_symm hpt
  have h1 : ∀ᶠ w in 𝓝 (G p), w ∈ e.target ∧ e.symm w ∈ ball (p : ℂ) δ :=
    Filter.Eventually.and (e.open_target.mem_nhds hpt) (hcs.eventually (by rw [hsy]; exact isOpen_ball.mem_nhds hp))
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hGc : ContinuousAt G p := h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hp)
  have h2 : ∀ᶠ z in 𝓝 (p : ℂ), z ∈ e.source ∧ G z ∈ ball (G p) ρ :=
    Filter.Eventually.and (e.open_source.mem_nhds hps) (hGc.eventually (ball_mem_nhds _ hρ))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hs : ball (p : ℂ) (min r δ) ⊆ ball (p : ℂ) δ := ball_subset_ball (min_le_right _ _)
  have hs' : ball (p : ℂ) (min r δ) ⊆ ball (p : ℂ) r := ball_subset_ball (min_le_left _ _)
  have hu : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → 0 < (G z).im := fun z hz hi => im_pos_of_re h hre hz hi
  refine ⟨e.symm, min r δ, ρ, lt_min hr hδ, min_le_right _ _, ?_⟩
  rw [hval] at hρ' hr'
  refine ⟨⟨h.diff.mono hs, fun y hy => h.real y (hs hy)⟩, ⟨?_, ?_⟩, ?_, hval, fun z hz => hre z (hs hz),
    fun z hz => (hr' z (hs' hz)).2, fun z hz => e.left_inv (hr' z (hs' hz)).1⟩
  · intro w hw
    obtain ⟨h3, h4⟩ := hρ' w hw
    have h5 : HasDerivAt G (deriv G (e.symm w)) (e.symm w) :=
      (h.diff.differentiableAt (isOpen_ball.mem_nhds h4)).hasDerivAt
    exact (e.hasDerivAt_symm h3 (hne _ h4) h5).differentiableAt.differentiableWithinAt
  · intro y hy
    obtain ⟨h3, h4⟩ := hρ' y hy
    have h5 : G (e.symm y) = y := e.right_inv h3
    rcases lt_trichotomy (e.symm (y : ℂ)).im 0 with h6 | h6 | h6
    · have := hl _ h4 h6; rw [h5] at this; simp at this
    · exact h6
    · have := hu _ h4 h6; rw [h5] at this; simp at this
  · exact e.symm.injOn.mono fun w hw => (hρ' w hw).1

end IGBlueprint.Lib.N59_2Fin
