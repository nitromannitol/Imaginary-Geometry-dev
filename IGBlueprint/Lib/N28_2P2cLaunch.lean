import IGBlueprint.Lib.N28_2P2Def
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N4_6LaunchGeometry

/-!
# Node 28.2, piece P2c: the launch of an inlay

`Inlay.valid`, `Inlay.matches`: an inlay of an open subset of the half-plane is a valid launch which matches the
identity. `Inlay.probe`: the points `i / (n + 1)` have preimages which tend to the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

variable {N : Nest} {V : Set ℂ} {c : ℂ} {B : ℂ → ℂ} {β : ℂ → ℝ}

theorem Inlay.maps (h : Inlay N V c B β) (hV : V ⊆ H) : MapsTo B H H := fun _ hz =>
  hV (connectedComponentIn_subset _ _ (h.bij.mapsTo hz))

theorem mem_closure_points {A : Cap} (hA : A.valid) {z : Sph} (hz : z ∈ closure (onSphere A.inside)) :
    pt (value z) = z ∧ value z ∈ closure (points A.inside) := by
  have h1 : pt (value z) = z := N4_5.pt_value' fun he => hA.2.2.2.2.2.2.2 (he ▸ hz)
  refine ⟨h1, ?_⟩
  have h2 : closure (points A.inside) = pt ⁻¹' closure (onSphere A.inside) :=
    OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image _
  rw [h2, mem_preimage, h1]
  exact hz

theorem pt_mem_closure {A : Cap} {w : ℂ} (hw : w ∈ closure (points A.inside)) :
    pt w ∈ closure (onSphere A.inside) :=
  map_mem_closure OnePoint.continuous_coe hw (mapsTo_image _ _)

theorem flat_mem_closure {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat) : (x : ℂ) ∈ closure (points A.inside) :=
  (mem_closure_points hA (N4_1.realPt_mem_closure hA hx)).2

theorem half_ball (hN : N.valid) : ∃ ε > 0, ∀ w ∈ ball (0 : ℂ) ε, w ∈ H → w ∈ points N.outer.inside := by
  have h0 : (0 : ℝ) ∈ N.inner.flat := ⟨hN.1.1.le, hN.1.2.1.le⟩
  have h2 : realPt 0 ∉ N.middle.edge.trace := fun h =>
    disjoint_left.1 hN.2.2.2.1.2.2.2 (N4_1.realPt_mem_closure hN.1 h0) h
  obtain ⟨ε, hε, h3, -⟩ := N4_1.nhd_inside hN.2.1 ⟨hN.2.1.1.le, hN.2.1.2.1.le⟩ h2
  refine ⟨ε, hε, fun w hw hwH => N4_1.middle_subset_outer hN ?_⟩
  obtain ⟨z, hz, hzw⟩ := h3 w (by simpa using hw) hwH
  rwa [← show z = w from OnePoint.coe_injective hzw]

/-- **The boundary map increases.** -/
theorem Inlay.mono (h : Inlay N V c B β) (hN : N.valid) : StrictMonoOn (fun x : ℝ => (B x).re) N.outer.flat := by
  have hl : N.outer.l ≤ N.outer.r := (hN.2.2.1.1.trans hN.2.2.1.2.1).le
  have hc : ContinuousOn (fun x : ℝ => (B x).re) (Icc N.outer.l N.outer.r) :=
    Complex.continuous_re.comp_continuousOn (h.cont.comp Complex.continuous_ofReal.continuousOn
      fun x hx => flat_mem_closure hN.2.2.1 hx)
  have hi : InjOn (fun x : ℝ => (B x).re) (Icc N.outer.l N.outer.r) := fun x hx y hy he =>
    Complex.ofReal_injective (h.inj (flat_mem_closure hN.2.2.1 hx) (flat_mem_closure hN.2.2.1 hy)
      (Complex.ext he ((h.real x hx).trans (h.real y hy).symm)))
  refine (hc.strictMonoOn_of_injOn_Icc' hl hi).resolve_right fun hanti => ?_
  -- near the origin the derivative has positive real part
  obtain ⟨ε, hε, hball⟩ := half_ball hN
  have h0 : (0 : ℝ) ∈ Ioo N.outer.l N.outer.r := ⟨hN.2.2.1.1, hN.2.2.1.2.1⟩
  have h1 : ∀ᶠ z in 𝓝[points N.outer.inside] ((0 : ℝ) : ℂ), |β z| < 1 := by
    have := (h.flat 0 h0).abs.eventually_lt_const (show |(0 : ℝ)| < 1 by simp)
    exact this
  obtain ⟨δ₀, hδ₀, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set δ := min (min ε δ₀) N.outer.r with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε hδ₀) h0.2
  have hpos : ∀ z ∈ ball (0 : ℂ) δ, z ∈ H → 0 < (deriv B z).re := fun z hz hzH => by
    have hz1 : z ∈ points N.outer.inside := hball z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz) hzH
    have hz2 : |β z| < 1 := h2 ⟨by
      rw [Complex.ofReal_zero]; exact ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz, hz1⟩
    obtain ⟨h3, h4⟩ := h.lift.2 z hzH
    have h5 : (deriv B z).re = ‖deriv B z‖ * Real.cos (β z) := by
      conv_lhs => rw [h4]
      unfold cis
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [h5]
    refine mul_pos (norm_pos_iff.2 h3) (Real.cos_pos_of_mem_Ioo ?_)
    rw [abs_lt] at hz2
    constructor <;> linarith [Real.pi_gt_three]
  -- so the map increases along horizontal segments
  set s := δ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hline : ∀ η ∈ Ioo 0 s, (B ((0 : ℝ) + η * Complex.I)).re ≤ (B ((s : ℝ) + η * Complex.I)).re := fun η hη => by
    have hmem : ∀ x ∈ Icc 0 s, ((x : ℂ) + η * Complex.I) ∈ ball (0 : ℂ) δ ∧ ((x : ℂ) + η * Complex.I) ∈ H :=
      fun x hx => by
      refine ⟨?_, show 0 < ((x : ℂ) + η * Complex.I).im by simpa using hη.1⟩
      rw [mem_ball_zero_iff]
      calc ‖(x : ℂ) + η * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = x + η := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.1,
            Real.norm_of_nonneg hη.1.le]
        _ < δ := by have := hx.2; have := hη.2; rw [hs] at *; linarith
    have hD : ∀ x ∈ Icc 0 s, HasDerivAt (fun x : ℝ => (B ((x : ℂ) + η * Complex.I)).re)
        (deriv B ((x : ℂ) + η * Complex.I)).re x := fun x hx => by
      have h3 : HasDerivAt B (deriv B ((x : ℂ) + η * Complex.I)) ((x : ℂ) + η * Complex.I) :=
        (h.holo.differentiableAt (isOpen_H.mem_nhds (hmem x hx).2)).hasDerivAt
      have h4 : HasDerivAt (fun x : ℝ => (x : ℂ) + η * Complex.I) 1 x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
      have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (HasDerivAt.scomp x h3 h4)
      simpa [Function.comp_def] using h5
    have h6 : MonotoneOn (fun x : ℝ => (B ((x : ℂ) + η * Complex.I)).re) (Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hD x (interior_subset hx)).deriv]
      exact (hpos _ (hmem x (interior_subset hx)).1 (hmem x (interior_subset hx)).2).le
    exact h6 ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0.le
  have hsflat : s ∈ N.outer.flat := ⟨(h0.1.trans hs0).le, by
    have := min_le_right (min ε δ₀) N.outer.r; rw [← hδ] at this; linarith⟩
  -- the limit on the line
  have hlim : ∀ x ∈ Icc 0 s, Tendsto (fun η : ℝ => (B ((x : ℝ) + η * Complex.I)).re) (𝓝[>] 0) (𝓝 (B x).re) :=
    fun x hx => by
    have hxf : x ∈ N.outer.flat := ⟨h0.1.le.trans hx.1, hx.2.trans hsflat.2⟩
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine (h.cont x (flat_mem_closure hN.2.2.1 hxf)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun η : ℝ => (x : ℂ) + η * Complex.I) (𝓝 0) (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := by
        have hc : Continuous fun η : ℝ => (x : ℂ) + η * Complex.I := by fun_prop
        exact hc.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hs0] with η hη
      refine subset_closure (hball _ ?_ (show 0 < ((x : ℂ) + η * Complex.I).im by simpa using hη.1))
      rw [mem_ball_zero_iff]
      calc ‖(x : ℂ) + η * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = x + η := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.1,
            Real.norm_of_nonneg hη.1.le]
        _ < ε := by
          have := hx.2; have := hη.2
          have : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
          rw [hs] at *; linarith
  have hle : (B ((0 : ℝ) : ℂ)).re ≤ (B ((s : ℝ) : ℂ)).re :=
    le_of_tendsto_of_tendsto (hlim 0 ⟨le_rfl, hs0.le⟩) (hlim s ⟨hs0.le, le_rfl⟩)
      (by filter_upwards [Ioo_mem_nhdsGT hs0] with η hη using hline η hη)
  exact absurd hle (not_le.2 (hanti ⟨h0.1.le, h0.2.le⟩ hsflat hs0))

/-- **The launch of an inlay is valid.** -/
theorem Inlay.valid (h : Inlay N V c B β) (hN : N.valid) (hV : V ⊆ H) {w : Word} (hw : w.ready) :
    (launchOf w B β).valid N := by
  have hC := hN.2.2.1
  have hsub : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hC
  have hE : EqOn (atInfinity B) (pt ∘ B ∘ value) (closure (onSphere N.outer.inside)) := fun z hz => by
    conv_lhs => rw [← (mem_closure_points hC hz).1]
    rfl
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, h.holo.mono hsub, ⟨h.lift.1.mono hsub, fun z hz => h.lift.2 z (hsub hz)⟩,
    h.mono hN, fun x hx => ?_⟩
  · show pt (B 0) = pt 0
    rw [h.zero]
  · refine ContinuousOn.congr ?_ hE
    refine OnePoint.continuous_coe.comp_continuousOn (h.cont.comp (fun z hz => ?_) fun z hz =>
      (mem_closure_points hC hz).2)
    exact (N4_5.continuousAt_value fun he => hC.2.2.2.2.2.2.2 (he ▸ hz)).continuousWithinAt
  · intro z hz z' hz' he
    have he : atInfinity B z = atInfinity B z' := he
    rw [hE hz, hE hz'] at he
    rw [← (mem_closure_points hC hz).1, ← (mem_closure_points hC hz').1,
      h.inj (mem_closure_points hC hz).2 (mem_closure_points hC hz').2 (OnePoint.coe_injective he)]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨B z, h.maps hV (hsub hz), rfl⟩
  · rintro ⟨z, hz, he⟩
    exact OnePoint.coe_ne_infty _ ((hE hz).symm.trans he)
  · show pt (B x) = pt ((B x).re : ℂ)
    exact congrArg pt (Complex.ext rfl (by rw [h.real x hx, Complex.ofReal_im]))

/-- **The launch of an inlay matches the identity.** -/
theorem Inlay.matches (h : Inlay N V c B β) (hN : N.valid) (k m : ℝ) (s : Side) :
    (⟨.one s 0 m, id, 0⟩ : Launch).matchesOn N k (launchOf (.one s 0 m) B β) := by
  intro x hx
  have h0 : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hx' : x ∈ N.outer.flat := ⟨hx.1.le, hx.2.le⟩
  have hB0 : (B ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h.zero, Complex.zero_re]
  have hray : ∀ i : Side, x ∈ i.ray → (B x).re ∈ i.ray := fun i hi => by
    cases i
    · have h1 : x < 0 := by have : 0 < (-1 : ℝ) * x := hi; linarith
      have h2 := h.mono hN hx' h0 h1
      simp only [hB0] at h2
      show 0 < (-1 : ℝ) * (B x).re
      linarith
    · have h1 : 0 < x := by have : 0 < (1 : ℝ) * x := hi; linarith
      have h2 := h.mono hN h0 hx' h1
      simp only [hB0] at h2
      show 0 < (1 : ℝ) * (B x).re
      linarith
  have ha : ∃ a : ℝ, Tendsto (0 : ℂ → ℝ) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a) ∧
      Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a) := ⟨0, tendsto_const_nhds, h.flat x hx⟩
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : (0 : ℝ) ∈ (Word.one s 0 m).marks := Or.inl rfl
    refine ⟨iff_of_true h1 ?_, ha, fun h2 => absurd h1 h2⟩
    show (B ((0 : ℝ) : ℂ)).re ∈ _
    rw [hB0]; exact h1
  · obtain ⟨i, hi⟩ : ∃ i : Side, x ∈ i.ray := by
      rcases lt_or_gt_of_ne hx0 with h1 | h1
      · exact ⟨.left, show 0 < (-1 : ℝ) * x by linarith⟩
      · exact ⟨.right, show 0 < (1 : ℝ) * x by linarith⟩
    have h1 := N28_2P1.one_heights k m s i hi
    have h2 := N28_2P1.one_heights k m s i (hray i hi)
    exact ⟨iff_of_false h1.1 h2.1, ha, fun _ => h1.2.trans h2.2.symm⟩

/-- The points `i / (n + 1)`. -/
def prb (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem prb_mem (n : ℕ) : prb n ∈ H := by
  show 0 < (prb n).im
  have : (prb n).im = 1 / ((n : ℝ) + 1) := by
    unfold prb; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [this]; positivity

theorem prb_tendsto : Tendsto prb atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I) atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rw [Complex.ofReal_zero, zero_mul] at h1
  exact h1

/-- **Preimages of the probes.** -/
theorem Inlay.probe (h : Inlay N V c B β) (hN : N.valid) (hV : V ⊆ H) :
    ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 0) ∧ ∀ᶠ n in atTop, z n ∈ H ∧ B (z n) = prb n := by
  have hL := h.valid hN hV (N4_6.ready_one .left (show (-2 : ℝ) < 0 by norm_num))
  set L := launchOf (.one .left 0 0) B β
  have hC := hN.2.2.1
  have h0i : (0 : ℝ) ∈ N.inner.flat := ⟨hN.1.1.le, hN.1.2.1.le⟩
  have hx0 : realPt 0 ∉ N.inner.edge.trace := fun hx => by
    rcases IGBlueprint.Lib.N4_1Chain.real_edge hN.1 hx with h1 | h1
    · exact absurd h1 hN.1.1.ne'
    · exact absurd h1 hN.1.2.1.ne
  obtain ⟨W, hW, hW0, hWs⟩ := N4_1.base_nhd_cap hL hN.1 (N4_1.onSphere_inner_subset hN)
    (fun x hx => N4_1.flat_mem_outer hN hx) h0i hx0
  have hz0 : realPt 0 ∈ closure (onSphere N.inner.inside) := N4_1.realPt_mem_closure hN.1 h0i
  set K := closure (onSphere N.outer.inside)
  have hinv : ∀ y ∈ closure (onSphere N.inner.inside), InverseOn L.embed K (L.embed y) = y := fun y hy => by
    have h1 : ∃ x, x ∈ K ∧ L.embed x = L.embed y := ⟨y, N4_1.closure_inner_subset hN hy, rfl⟩
    have h2 := Classical.epsilon_spec h1
    exact hL.2.2.2.1 h2.1 (N4_1.closure_inner_subset hN hy) h2.2
  have hp : Tendsto (fun n => pt (prb n)) atTop (𝓝 (L.embed (realPt 0))) := by
    rw [show L.embed (realPt 0) = pt 0 from hL.2.1]
    exact (OnePoint.continuous_coe.tendsto _).comp prb_tendsto
  have hev : ∀ᶠ n in atTop, pt (prb n) ∈ L.embed '' closure (onSphere N.inner.inside) := by
    filter_upwards [hp.eventually (hW.mem_nhds hW0)] with n hn
    exact hWs ⟨hn, subset_closure ⟨_, prb_mem n, rfl⟩⟩
  have hlim : Tendsto (fun n => InverseOn L.embed K (pt (prb n))) atTop (𝓝 (realPt 0)) := by
    have h1 := (N4_1.continuousOn_inverseOn hN hL (L.embed (realPt 0)) ⟨_, hz0, rfl⟩).tendsto
    rw [hinv _ hz0] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hp, hev⟩)
  refine ⟨fun n => value (InverseOn L.embed K (pt (prb n))), ?_, ?_⟩
  · exact (N1_1.continuousAt_value (0 : ℂ)).tendsto.comp hlim
  · filter_upwards [hev] with n hn
    obtain ⟨y, hy, hye⟩ := hn
    rw [← hye, hinv y hy]
    obtain ⟨h1, h2⟩ := mem_closure_points hC (N4_1.closure_inner_subset hN hy)
    have h3 : B (value y) = prb n := OnePoint.coe_injective (by rw [← h1] at hye; exact hye)
    refine ⟨?_, h3⟩
    have h4 : 0 ≤ (value y).im := by
      have h5 : closure (points N.outer.inside) ⊆ {z | 0 ≤ z.im} :=
        closure_minimal (fun z hz => show 0 ≤ z.im from le_of_lt (show 0 < z.im from N4_1.inside_le_hWin hC hz))
          (isClosed_le continuous_const Complex.continuous_im)
      exact h5 h2
    refine lt_of_le_of_ne h4 fun h5 => ?_
    have h6 : value y = (((value y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, ← h5])
    have h7 : (value y).re ∈ N.outer.flat := N4_6LaunchGeometry.cap_real_mem_flat hC (by
      show pt (((value y).re : ℝ) : ℂ) ∈ _
      rw [← h6]; exact pt_mem_closure h2)
    have h8 := h.real _ h7
    rw [← h6, h3] at h8
    exact absurd h8 (ne_of_gt (prb_mem n))

end IGBlueprint.Lib.N28_2P2
