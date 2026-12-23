import QuantumZipper.Proofs.Complex.BasicsMontel
import SmallGammaGeodesics.CC.Pullback
import Mathlib.MeasureTheory.Topology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Node 22.1: limits of families of harmonic functions, an alternative

Let `u t = Re (Φ t)` be functions on a connected open set `D`, with `Φ t` holomorphic and derivatives
bounded on compact sets uniformly in `t`. Then the pointwise limit of `u t` along a countably
generated filter either exists nowhere outside a null set, or it exists at every point and is the
real part of a holomorphic function (`limit_dich`). The reason is that the real part of a
holomorphic function vanishes on a null set or identically (`re_eq_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ContDiff

namespace IGBlueprint.Lib.N22_1Mdual

/-- The imaginary axis is null. -/
theorem volume_re_zero : volume {w : ℂ | w.re = 0} = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker Complex.reLm) fun h => ?_
  have h1 : (1 : ℂ) ∈ LinearMap.ker Complex.reLm := h ▸ Submodule.mem_top
  have h2 : (1 : ℂ).re = 0 := h1
  simp at h2

/-- Near a point of nonzero derivative the zero set of the real part is null. -/
theorem local_null {D : Set ℂ} (hD : IsOpen D) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) {x : ℂ}
    (hx : x ∈ D) (hd : deriv h x ≠ 0) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ volume {z | z ∈ O ∧ (h z).re = 0} = 0 := by
  have hs : HasStrictDerivAt h (deriv h x) x :=
    ((hh.analyticAt (hD.mem_nhds hx)).hasStrictDerivAt)
  have hs' := hs.hasStrictFDerivAt_equiv hd
  set φ := hs'.toOpenPartialHomeomorph h with hφ
  set O := φ.source ∩ D with hO
  have hOo : IsOpen O := φ.open_source.inter hD
  have hOi : InjOn h O := fun a ha b hb hab => φ.injOn ha.1 hb.1 hab
  have hOd : DifferentiableOn ℂ h O := hh.mono inter_subset_right
  have hl : ∀ z ∈ O, φ.symm (h z) = z := fun z hz => φ.left_inv hz.1
  refine ⟨O, hOo, ⟨hs'.mem_toOpenPartialHomeomorph_source, hx⟩, ?_⟩
  set S := {z | z ∈ O ∧ (h z).re = 0} with hS
  have h1 : volume (h '' S) = 0 := measure_mono_null (by
    rintro _ ⟨z, hz, rfl⟩; exact hz.2) volume_re_zero
  have h2 : DifferentiableOn ℝ φ.symm (h '' S) := by
    rintro _ ⟨z, hz, rfl⟩
    have := (SmallGammaGeodesics.CC.hasDerivAt_leftInv hOo hOd hOi hl
      (mem_image_of_mem h hz.1)).differentiableAt
    exact (this.restrictScalars ℝ).differentiableWithinAt
  have h3 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h2 h1
  refine measure_mono_null (fun z hz => ?_) h3
  exact ⟨h z, mem_image_of_mem h hz, hl z hz.1⟩

/-- **The real part of a holomorphic function vanishes on a null set or identically.** -/
theorem re_eq_zero {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h D) {E : Set ℂ} (hED : E ⊆ D) (hE : ∀ z ∈ E, (h z).re = 0)
    (hpos : volume E ≠ 0) : ∀ z ∈ D, (h z).re = 0 := by
  have ha : AnalyticOnNhd ℂ (deriv h) D := (hh.deriv hD).analyticOnNhd hD
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected hDc with h0 | h0
  · obtain ⟨z₀, hz₀⟩ : E.Nonempty := nonempty_of_measure_ne_zero hpos
    intro z hz
    rw [hD.is_const_of_deriv_eq_zero hDc hh h0 hz (hED hz₀)]
    exact hE z₀ hz₀
  · refine absurd ?_ hpos
    have h1 : ∀ᵐ z ∂(volume.restrict D), deriv h z ≠ 0 :=
      ae_restrict_le_codiscreteWithin hD.measurableSet h0
    rw [ae_restrict_iff' hD.measurableSet] at h1
    have h2 : volume {z | z ∈ E ∧ deriv h z ≠ 0} = 0 := by
      refine measure_null_of_locally_null _ fun x hx => ?_
      obtain ⟨O, hO, hxO, hn⟩ := local_null hD hh (hED hx.1) hx.2
      refine ⟨{z | z ∈ O ∧ (h z).re = 0}, ?_, hn⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin] with z hz hzE
      exact ⟨hz, hE z hzE.1⟩
    refine measure_mono_null (t := {z | z ∈ E ∧ deriv h z ≠ 0} ∪ {z | ¬(z ∈ D → deriv h z ≠ 0)})
      (fun z hz => ?_) (measure_union_null h2 (ae_iff.1 h1))
    by_cases hd : deriv h z = 0
    · exact Or.inr fun hc => hc (hED hz) hd
    · exact Or.inl ⟨hz, hd⟩

/-- the value of a limit which does not exist -/
def junk : ℝ := Classical.epsilon fun _ : ℝ => False

theorem limUnder_junk {ι : Type} {l : Filter ι} {f : ι → ℝ} (h : ¬∃ c, Tendsto f l (𝓝 c)) :
    limUnder l f = junk := by
  have e : (fun x : ℝ => Filter.map f l ≤ 𝓝 x) = fun _ => False := by
    funext x; exact propext ⟨fun hx => h ⟨x, hx⟩, False.elim⟩
  show Classical.epsilon (fun x : ℝ => Filter.map f l ≤ 𝓝 x) = junk
  rw [e]; rfl

/-- Functions with common local derivative bounds which vanish at a point are bounded on compact
sets of a connected open set. -/
theorem unif_bdd {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) {G G' : ℕ → ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (h1 : ∀ n, ∀ w ∈ D, HasDerivAt (G n) (G' n w) w)
    (h2 : ∀ n, ∀ w ∈ D, ∀ d : ℝ, 0 < d → ball w (d / 2) ⊆ D → ‖G' n w‖ ≤ A / d) {z₀ : ℂ}
    (hz₀ : z₀ ∈ D) (h0 : ∀ n, G n z₀ = 0) {K : Set ℂ} (hKD : K ⊆ D) (hK : IsCompact K) :
    ∃ M, ∀ n, ∀ z ∈ K, ‖G n z‖ ≤ M := by
  -- the variation on a small ball
  have key : ∀ z ∈ D, ∃ d > 0, ball z d ⊆ D ∧ ∀ n, ∀ w ∈ ball z d, ‖G n w - G n z‖ ≤ A := fun z hz => by
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hD z hz
    have hs : ball z (r / 2) ⊆ ball z r := ball_subset_ball (by linarith)
    refine ⟨r / 2, half_pos hr, hs.trans hB, fun n w hw => ?_⟩
    have hb : ∀ x ∈ ball z (r / 2), ‖G' n x‖ ≤ A / r := fun x hx => by
      refine h2 n x (hB (hs hx)) r hr (Subset.trans (fun y hy => ?_) hB)
      rw [mem_ball] at hx hy ⊢
      linarith [dist_triangle y x z]
    have h4 := (convex_ball z (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h1 n x (hB (hs hx))).hasDerivWithinAt) hb (mem_ball_self (half_pos hr)) hw
    refine h4.trans ?_
    rw [mem_ball, dist_eq_norm] at hw
    calc A / r * ‖w - z‖ ≤ A / r * r := by gcongr; linarith
      _ = A := div_mul_cancel₀ _ hr.ne'
  set S := {z | z ∈ D ∧ ∃ M, ∀ n, ‖G n z‖ ≤ M} with hS
  have hSD : D ⊆ S := by
    have ho : IsOpen S := by
      refine Metric.isOpen_iff.2 fun z hz => ?_
      obtain ⟨d, hd, hB, hv⟩ := key z hz.1
      obtain ⟨M, hM⟩ := hz.2
      refine ⟨d, hd, fun w hw => ⟨hB hw, M + A, fun n => ?_⟩⟩
      have := norm_sub_norm_le (G n w) (G n z)
      linarith [hv n w hw, hM n]
    have ho' : IsOpen (D \ S) := by
      refine Metric.isOpen_iff.2 fun z hz => ?_
      obtain ⟨d, hd, hB, hv⟩ := key z hz.1
      refine ⟨d, hd, fun w hw => ⟨hB hw, fun hwS => hz.2 ⟨hz.1, ?_⟩⟩⟩
      obtain ⟨M, hM⟩ := hwS.2
      refine ⟨M + A, fun n => ?_⟩
      have := norm_sub_norm_le (G n z) (G n w)
      rw [norm_sub_rev] at this
      linarith [hv n w hw, hM n]
    by_contra hc
    obtain ⟨y, hyD, hyS⟩ := not_subset.1 hc
    obtain ⟨x, -, hx1, hx2⟩ := hDc S (D \ S) ho ho' (fun x hx => by
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨hx, hxS⟩) ⟨z₀, hz₀, hz₀, 0, fun n => by rw [h0 n, norm_zero]⟩ ⟨y, hyD, hyD, hyS⟩
    exact hx2.2 hx1
  refine hK.induction_on (p := fun s => ∃ M, ∀ n, ∀ z ∈ s, ‖G n z‖ ≤ M) ⟨0, fun _ _ h => h.elim⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun n z hz => hM n z (hst hz)⟩)
    (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun n z hz => hz.elim
      (fun h => (hM n z h).trans (le_max_left _ _)) fun h => (hN n z h).trans (le_max_right _ _)⟩)
    fun z hz => ?_
  obtain ⟨d, hd, hB, hv⟩ := key z (hKD hz)
  obtain ⟨M, hM⟩ := (hSD (hKD hz)).2
  refine ⟨ball z d, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hd), M + A, fun n w hw => ?_⟩
  have := norm_sub_norm_le (G n w) (G n z)
  linarith [hv n w hw, hM n]

/-- The real part of a holomorphic function is smooth. -/
theorem contDiffOn_re {D : Set ℂ} (hD : IsOpen D) {Φ : ℂ → ℂ} (h : DifferentiableOn ℂ Φ D) :
    ContDiffOn ℝ ∞ (fun z => (Φ z).re) D :=
  Complex.reCLM.contDiff.comp_contDiffOn ((h.contDiffOn (n := ∞) hD).restrict_scalars ℝ)

/-- **The alternative for the limit.** -/
theorem limit_dich {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) {l : Filter ℝ} [NeBot l]
    [l.IsCountablyGenerated] {u : ℝ → ℂ → ℝ} {Φ Φ' : ℝ → ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A) {S : Set ℝ}
    (hS : S ∈ l) (h1 : ∀ t ∈ S, ∀ w ∈ D, HasDerivAt (Φ t) (Φ' t w) w)
    (hu : ∀ t ∈ S, ∀ w ∈ D, u t w = (Φ t w).re)
    (h2 : ∀ t ∈ S, ∀ w ∈ D, ∀ d : ℝ, 0 < d → ball w (d / 2) ⊆ D → ‖Φ' t w‖ ≤ A / d) :
    ContDiffOn ℝ ∞ (fun w => limUnder l fun t => u t w) D ∨
      ∀ᵐ w, w ∈ D → (limUnder l fun t => u t w) = junk := by
  set E := {w | w ∈ D ∧ ∃ c, Tendsto (fun t => u t w) l (𝓝 c)} with hE
  by_cases hE0 : volume E = 0
  · right
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with w hw hwD
    exact limUnder_junk fun hc => hw ⟨hwD, hc⟩
  left
  obtain ⟨z₀, hz₀, c₀, hc₀⟩ : E.Nonempty := nonempty_of_measure_ne_zero hE0
  have key : ∀ t : ℕ → ℝ, Tendsto t atTop l → ∃ (φ : ℕ → ℕ) (F : ℂ → ℂ), DifferentiableOn ℂ F D ∧
      ∀ w ∈ D, Tendsto (fun k => u (t (φ k)) w) atTop (𝓝 (c₀ + (F w).re)) ∧ Tendsto φ atTop atTop :=
    fun t ht => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht hS)
      have hN' : ∀ n, t (n + N) ∈ S := fun n => hN _ (Nat.le_add_left N n)
      obtain ⟨φ, F, hφ, hF, hlim⟩ := QuantumZipper.CA.montel hD
        (F := fun n w => Φ (t (n + N)) w - Φ (t (n + N)) z₀)
        (fun n w hw => ((h1 _ (hN' n) w hw).sub_const _).differentiableAt.differentiableWithinAt)
        fun K hKD hK => unif_bdd hD hDc hA (G' := fun n => Φ' (t (n + N)))
          (fun n w hw => (h1 _ (hN' n) w hw).sub_const _) (fun n => h2 _ (hN' n)) hz₀
          (fun n => sub_self _) hKD hK
      have hs : Tendsto (fun k => φ k + N) atTop atTop :=
        (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
      refine ⟨fun k => φ k + N, F, hF, fun w hw => ⟨?_, hs⟩⟩
      have h3 := (hc₀.comp (ht.comp hs)).add
        ((Complex.continuous_re.tendsto _).comp (hlim.tendsto_at hw))
      refine h3.congr fun k => ?_
      show u (t (φ k + N)) z₀ + (Φ (t (φ k + N)) w - Φ (t (φ k + N)) z₀).re = u (t (φ k + N)) w
      rw [hu _ (hN' _) _ hz₀, hu _ (hN' _) _ hw, Complex.sub_re]; ring
  obtain ⟨t₀, ht₀⟩ := exists_seq_tendsto l
  obtain ⟨φ₀, F, hF, hF1⟩ := key t₀ ht₀
  have hall : ∀ w ∈ D, Tendsto (fun t => u t w) l (𝓝 (c₀ + (F w).re)) := fun w hw => by
    refine tendsto_of_subseq_tendsto fun t ht => ?_
    obtain ⟨φ, F₂, hF₂, hF₃⟩ := key t ht
    refine ⟨φ, ?_⟩
    have h3 := re_eq_zero hD hDc (hF.sub hF₂) (E := E) (fun z hz => hz.1) (fun z hz => by
      obtain ⟨hzD, c, hc⟩ := hz
      have e1 := tendsto_nhds_unique (hF1 z hzD).1 (hc.comp (ht₀.comp (hF1 z hzD).2))
      have e2 := tendsto_nhds_unique (hF₃ z hzD).1 (hc.comp (ht.comp (hF₃ z hzD).2))
      show (F z - F₂ z).re = 0
      rw [Complex.sub_re]; linarith) hE0 w hw
    have h4 : (F w - F₂ w).re = 0 := h3
    rw [Complex.sub_re] at h4
    rw [show (F w).re = (F₂ w).re by linarith]
    exact (hF₃ w hw).1
  exact (contDiffOn_const.add (contDiffOn_re hD hF)).congr fun w hw => (hall w hw).limUnder_eq

end IGBlueprint.Lib.N22_1Mdual
