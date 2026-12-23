import IGBlueprint.Lib.N79_BoundaryClass
import IGBlueprint.Lib.N79_BoundaryRead
import IGBlueprint.Lib.N29_6FinBack
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N1_1Curve

/-! The two parts of the new inner edge of a slit cut read the two sides of the slit.

`M` is the ring map of the old cut in the disc uniformization at time `s₀` of the driving ray `e`, `g` the ring map of
the disc minus the hull grown to the time `t'`, `α` the line in the strip and `σ` the capacity time along the line.
The statement is that the new inner edge `y ↦ Φ (y i)` reads, from the tip `d`, first the side of the slit and the old
edge up to the force mark, and then the other side. -/

open Complex Set Metric Filter
open scoped Real Topology NNReal

namespace IGBlueprint.Lib.N79_Arms
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N79_Boundary
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

lemma pt_value' {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- A point of the circle is not read at a finite value taken inside the disc. -/
lemma boundary_off {v : SphereMap} {U : Region} (hv : Extended v disc U) {z y : ℂ} (hz : ‖z‖ = 1)
    (hy : ‖y‖ < 1) (hne : v (pt y) ≠ pole) : v (pt z) ≠ v (pt y) := by
  classical
  intro heq
  have hbij : BijOn v disc U := hv.1.2.2.1
  have hpD : ∀ y ∈ ball (0 : ℂ) 1, pt y ∈ disc := fun y hy => mem_image_of_mem pt hy
  set V : Set ℂ := {y | y ∈ ball (0 : ℂ) 1 ∧ v (pt y) ≠ pole} with hV
  have hVo : IsOpen V := by
    have hc : ContinuousOn (fun y : ℂ => v (pt y)) (ball 0 1) :=
      hv.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun y hy => hpD y hy
    exact hc.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
  set f : ℂ → ℂ := fun y => value (v (pt y)) with hf
  have hfd : DifferentiableOn ℂ f V := fun y hy =>
    (hv.1.2.2.2.2 y (hpD y hy.1) hy.2).differentiableWithinAt
  have hfi : InjOn f V := by
    intro a ha b hb h
    have e : v (pt a) = v (pt b) := by
      rw [← pt_value' ha.2, ← pt_value' hb.2]
      exact congrArg pt h
    exact OnePoint.coe_injective (hbij.injOn (hpD a ha.1) (hpD b hb.1) e)
  set ε := QuantumZipper.CA.univalentOPH hVo hfd hfi with hε
  have hsd : DifferentiableOn ℂ ε.symm (f '' V) := QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo hfd hfi
  have hfo : IsOpen (f '' V) := by
    have h : f '' V = ε.target := by
      have h1 := ε.image_source_eq_target
      exact h1
    rw [h]; exact ε.open_target
  have hyV : y ∈ V := ⟨mem_ball_zero_iff.2 hy, hne⟩
  have hvc : ContinuousOn (fun w : ℂ => v (pt w)) (closedBall 0 1) := by
    refine hv.2.comp OnePoint.continuous_coe.continuousOn fun w hw => ?_
    have : w ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    exact map_mem_closure OnePoint.continuous_coe this (mapsTo_image _ _)
  have hzc : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have : NeBot (𝓝[ball (0 : ℂ) 1] z) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_ball _ one_ne_zero]; exact hzc
  have h1 : Tendsto (fun w : ℂ => v (pt w)) (𝓝[ball (0 : ℂ) 1] z) (𝓝 (v (pt y))) :=
    heq ▸ (hvc z hzc).mono ball_subset_closedBall
  have h2 : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] z, w ∈ V := by
    have h3 : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] z, v (pt w) ≠ pole := h1.eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [h3, self_mem_nhdsWithin] with w hw hwb
    exact ⟨hwb, hw⟩
  have h4 : Tendsto f (𝓝[ball (0 : ℂ) 1] z) (𝓝 (f y)) := by
    have hc : ContinuousAt value (v (pt y)) := by
      have hcv := N1_1.continuousAt_value (value (v (pt y)))
      rwa [pt_value' hne] at hcv
    exact hc.tendsto.comp h1
  have h5 : Tendsto (fun w => ε.symm (f w)) (𝓝[ball (0 : ℂ) 1] z) (𝓝 (ε.symm (f y))) :=
    (hsd.continuousOn.continuousAt (hfo.mem_nhds (mem_image_of_mem f hyV))).tendsto.comp h4
  have h6 : Tendsto (fun w : ℂ => w) (𝓝[ball (0 : ℂ) 1] z) (𝓝 y) := by
    have hy' : ε.symm (f y) = y := QuantumZipper.CA.univalentOPH_symm_apply_apply hVo hfd hfi hyV
    rw [hy'] at h5
    refine h5.congr' (h2.mono fun w hw => ?_)
    exact QuantumZipper.CA.univalentOPH_symm_apply_apply hVo hfd hfi hw
  have h7 : y = z := tendsto_nhds_unique h6 (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [h7, hz] at hy
  exact lt_irrefl _ hy

/-- A ring map into the domain of time `t`, with its inner circle outside, read in the disc of time `t`. -/
theorem chart (e : PlaneRay) (hg : e.generated) (t a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (m : ℂ → Sph)
    (hmc : ContinuousOn m {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) (hmi : InjOn m (Ann a 1))
    (hmU : MapsTo m (Ann a 1) (unboundedComp (e.trace t))) (hmp : ∀ z ∈ Ann a 1, m z ≠ pole)
    (hmd : DifferentiableOn ℂ (fun z => value (m z)) (Ann a 1))
    (hin : ∀ z : ℂ, ‖z‖ = a → m z ∉ unboundedComp (e.trace t)) :
    ∃ G : ℂ → ℂ, ∃ θ : ℝ → ℝ, (∀ z, G z = value (InverseOn (e.inv t) disc (m z))) ∧
      Continuous θ ∧ StrictAnti θ ∧ (∀ y, θ (y + 2 * π) = θ y - 2 * π) ∧
      ContinuousOn G (Ann a 1) ∧ (∀ z ∈ Ann a 1, ‖G z‖ < 1 ∧ e.inv t (pt (G z)) = m z) ∧
      InjOn G (Ann a 1) ∧
      (∀ y, Tendsto G (𝓝[Ann a 1] N79_Boundary.ringPt a y) (𝓝 (cis (θ y)))) := by
  classical
  set v := e.inv t with hvdef
  set U := unboundedComp (e.trace t) with hUdef
  have hrd := (N24_5Ray.atTip_of_generated hg t).1
  have hv : Extended v disc U := hrd.1
  have hv0 : v (pt 0) = pole := hrd.2.1
  set G : ℂ → ℂ := fun z => value (InverseOn v disc (m z)) with hG
  set C : Set ℂ := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1} with hC
  have hsubC : Ann a 1 ⊆ C := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hbij : BijOn v disc U := hv.1.2.2.1
  have hGv : ∀ z ∈ Ann a 1, G z ∈ ball (0 : ℂ) 1 ∧ v (pt (G z)) = m z := by
    intro z hz
    obtain ⟨p, hp, hpv⟩ := hbij.surjOn (hmU hz)
    have hex : ∃ x ∈ disc, v x = m z := ⟨p, hp, hpv⟩
    obtain ⟨h1, h2⟩ : InverseOn v disc (m z) ∈ disc ∧ v (InverseOn v disc (m z)) = m z :=
      Classical.epsilon_spec (p := fun x => x ∈ disc ∧ v x = m z) hex
    obtain ⟨y, hy, hye⟩ := h1
    have hGy : G z = y := by simp only [hG, ← hye]; rfl
    rw [hGy]
    exact ⟨hy, by rw [hye]; exact h2⟩
  have hGinj : InjOn G (Ann a 1) := by
    intro z hz w hw h
    refine hmi hz hw ?_
    rw [← (hGv z hz).2, ← (hGv w hw).2, h]
  set V : Set ℂ := {y | y ∈ ball (0 : ℂ) 1 ∧ v (pt y) ≠ pole} with hV
  have hpD : ∀ y ∈ ball (0 : ℂ) 1, pt y ∈ disc := fun y hy => mem_image_of_mem pt hy
  have hVo : IsOpen V := by
    have hc : ContinuousOn (fun y : ℂ => v (pt y)) (ball 0 1) :=
      hv.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun y hy => hpD y hy
    exact hc.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
  set f : ℂ → ℂ := fun y => value (v (pt y)) with hf
  have hfd : DifferentiableOn ℂ f V := fun y hy =>
    (hv.1.2.2.2.2 y (hpD y hy.1) hy.2).differentiableWithinAt
  have hfi : InjOn f V := by
    intro y hy w hw h
    have e' : v (pt y) = v (pt w) := by
      rw [← pt_value' hy.2, ← pt_value' hw.2]
      exact congrArg pt h
    exact OnePoint.coe_injective (hbij.injOn (hpD y hy.1) (hpD w hw.1) e')
  have hGV : ∀ z ∈ Ann a 1, G z ∈ V ∧ f (G z) = value (m z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hGv z hz
    refine ⟨⟨h1, by rw [h2]; exact hmp z hz⟩, ?_⟩
    simp only [hf, h2]
  have hGd : DifferentiableOn ℂ G (Ann a 1) := by
    set ε := QuantumZipper.CA.univalentOPH hVo hfd hfi with hε
    have hsd : DifferentiableOn ℂ ε.symm (f '' V) :=
      QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo hfd hfi
    have hmaps : MapsTo (fun z => value (m z)) (Ann a 1) (f '' V) := fun z hz =>
      ⟨G z, (hGV z hz).1, (hGV z hz).2⟩
    refine (hsd.comp hmd hmaps).congr fun z hz => ?_
    show G z = ε.symm (value (m z))
    rw [← (hGV z hz).2]
    exact (QuantumZipper.CA.univalentOPH_symm_apply_apply hVo hfd hfi (hGV z hz).1).symm
  have hvc : ContinuousOn (fun y : ℂ => v (pt y)) (closedBall 0 1) := by
    refine hv.2.comp OnePoint.continuous_coe.continuousOn fun y hy => ?_
    have : y ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    exact map_mem_closure OnePoint.continuous_coe this (mapsTo_image _ _)
  have hvb : ∀ y ∈ ball (0 : ℂ) 1, v (pt y) ∈ U := fun y hy => hbij.mapsTo (hpD y hy)
  have hCk : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hproper : ∀ ε > (0 : ℝ), ∃ t > a, ∀ z ∈ Ann a 1, ‖z‖ < t → 1 - ε < ‖G z‖ := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ z ∈ Ann a 1, ‖z‖ < a + 1 / (n + 1) ∧ ‖G z‖ ≤ 1 - ε := fun n =>
      hcon _ (lt_add_of_pos_right a (by positivity))
    choose z hz hzn hzG using hseq
    obtain ⟨z0, hz0, φ, hφ, hzt⟩ := hCk.tendsto_subseq fun n => hsubC (hz n)
    obtain ⟨y, hy, ψ, hψ, hyt⟩ := (isCompact_closedBall (0 : ℂ) (1 - ε)).tendsto_subseq
      (x := fun n => G (z (φ n))) fun n => mem_closedBall_zero_iff.mpr (hzG _)
    have hzt' : Tendsto (fun n => z (φ (ψ n))) atTop (𝓝 z0) := hzt.comp hψ.tendsto_atTop
    have hz0a : ‖z0‖ = a := by
      refine le_antisymm ?_ hz0.1
      have h1 : Tendsto (fun n => ‖z (φ (ψ n))‖) atTop (𝓝 ‖z0‖) := hzt'.norm
      have h2 : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h2
      refine le_of_tendsto_of_tendsto' h1 h2 fun n => (hzn _).le.trans ?_
      have : n ≤ φ (ψ n) := (hψ.id_le n).trans (hφ.id_le _)
      have h3 : (n : ℝ) + 1 ≤ (φ (ψ n) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ this
      exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) h3)
    have hy1 : y ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by linarith) hy
    have h1 : Tendsto (fun n => m (z (φ (ψ n)))) atTop (𝓝 (m z0)) :=
      (hmc z0 hz0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hzt', Eventually.of_forall fun n => hsubC (hz _)⟩)
    have h2 : Tendsto (fun n => m (z (φ (ψ n)))) atTop (𝓝 (v (pt y))) := by
      have hc : ContinuousAt (fun y : ℂ => v (pt y)) y :=
        hvc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy1) ball_subset_closedBall)
      refine (hc.tendsto.comp hyt).congr fun n => ?_
      exact (hGv _ (hz _)).2
    have h3 := tendsto_nhds_unique h1 h2
    exact hin z0 hz0a (h3 ▸ hvb y hy1)
  have h0 : ∀ z ∈ Ann a 1, G z ≠ 0 := by
    intro z hz h
    have h1 := (hGv z hz).2
    rw [h, hv0] at h1
    exact hmp z hz h1.symm
  obtain ⟨θ, hθc, hθa, hθp, hθt⟩ := N79_Boundary.boundary_read ha0 ha1 hGd hGinj h0
    (fun z hz => mem_ball_zero_iff.1 (hGv z hz).1) hproper
  exact ⟨G, θ, fun _ => rfl, hθc, hθa, hθp, hGd.continuousOn,
    fun z hz => ⟨mem_ball_zero_iff.1 (hGv z hz).1, (hGv z hz).2⟩, hGinj, hθt⟩

/-- A continuous real function all of whose values are multiples of a turn is constant. -/
lemma const_turns {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (hf : ContinuousOn f S) (hint : ∀ x ∈ S, ∃ n : ℤ, f x = n * (2 * π)) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  by_contra hne
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have key : ∀ a ∈ S, ∀ b ∈ S, f a < f b → False := by
    intro a ha b hb hlt
    obtain ⟨n, hn⟩ := hint a ha
    obtain ⟨p, hp⟩ := hint b hb
    have hnp : n < p := by
      rw [hn, hp] at hlt; exact_mod_cast lt_of_mul_lt_mul_right hlt h2π.le
    have hp' : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
    have h1 : ((n : ℝ) + 1) * (2 * π) ≤ p * (2 * π) := mul_le_mul_of_nonneg_right hp' h2π.le
    have hmem : ((n : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) := by
      rw [hn, hp]; constructor <;> nlinarith
    obtain ⟨c, hc, hfc⟩ := hS.intermediate_value ha hb hf hmem
    obtain ⟨r, hr⟩ := hint c hc
    rw [hr] at hfc
    have h3 := mul_right_cancel₀ h2π.ne' hfc
    have h4 : (2 * r : ℤ) = 2 * n + 1 := by
      have : (2 : ℝ) * r = 2 * n + 1 := by linarith
      exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a ha b hb h
  · exact key b hb a ha h

lemma cis_eq_turns {a b : ℝ} (h : cis a = cis b) : ∃ n : ℤ, a - b = n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

lemma cis_turns (a : ℝ) (n : ℤ) : cis (a + n * (2 * π)) = cis a := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- The logarithm of a chart on the half-open strip, with the inner edge included. -/
theorem strip_log {m : ℝ} (hm : 0 < m) {G : ℂ → ℂ} {θ : ℝ → ℝ} (hθc : Continuous θ)
    (hθp : ∀ y, θ (y + 2 * π) = θ y - 2 * π) (hθa : StrictAnti θ)
    (hGc : ContinuousOn G (Ann (Real.exp (-m)) 1)) (hG1 : ∀ z ∈ Ann (Real.exp (-m)) 1, ‖G z‖ < 1)
    (hG0 : ∀ z ∈ Ann (Real.exp (-m)) 1, G z ≠ 0) (hGi : InjOn G (Ann (Real.exp (-m)) 1))
    (hGt : ∀ y, Tendsto G (𝓝[Ann (Real.exp (-m)) 1] N79_Boundary.ringPt (Real.exp (-m)) y) (𝓝 (cis (θ y)))) :
    ∃ Θ : ℂ → ℂ, ∃ k : ℤ, ContinuousOn Θ {w : ℂ | w.re ∈ Ico 0 m} ∧
      InjOn Θ {w : ℂ | w.re ∈ Ico 0 m} ∧
      (∀ w : ℂ, w.re ∈ Ioo 0 m → Complex.exp (Complex.I * Θ w) = G (Complex.exp (w - m))) ∧
      (∀ w : ℂ, w.re ∈ Ico 0 m → 0 ≤ (Θ w).im) ∧
      (∀ w : ℂ, w.re ∈ Ico 0 m → (Θ w).im = 0 → w.re = 0) ∧
      (∀ y : ℝ, Θ (y * Complex.I) = ((θ y + k * (2 * π) : ℝ) : ℂ)) ∧
      ∀ w : ℂ, w.re ∈ Ico 0 m → Θ (w + 2 * π * Complex.I) = Θ w - 2 * π := by
  classical
  set S : Set ℂ := {w : ℂ | w.re ∈ Ico 0 m} with hS
  set H : ℂ → ℂ := fun w => if 0 < w.re then G (Complex.exp (w - m)) else cis (θ w.im) with hH
  have hring : ∀ w : ℂ, w.re ∈ Ioo 0 m → Complex.exp (w - m) ∈ Ann (Real.exp (-m)) 1 := by
    intro w hw
    have h : ‖Complex.exp (w - m)‖ = Real.exp (w.re - m) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have hedge : ∀ w : ℂ, w.re = 0 → Complex.exp (w - m) = N79_Boundary.ringPt (Real.exp (-m)) w.im := by
    intro w hw
    have h : w = (w.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w, hw]
      simp
    unfold N79_Boundary.ringPt
    conv_lhs => rw [h]
    rw [sub_eq_neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hHi : ∀ w : ℂ, w.re ∈ Ioo 0 m → H w = G (Complex.exp (w - m)) := fun w hw => if_pos hw.1
  have hHb : ∀ w : ℂ, w.re = 0 → H w = cis (θ w.im) := fun w hw => if_neg (by simp [hw])
  have hHc : ContinuousOn H S := by
    intro w hw
    rcases hw.1.lt_or_eq with h | h
    · have hwo : w ∈ Complex.re ⁻¹' Ioo 0 m := ⟨h, hw.2⟩
      have hopen : IsOpen (Complex.re ⁻¹' Ioo 0 m) := isOpen_Ioo.preimage Complex.continuous_re
      have hc : ContinuousOn (fun z : ℂ => G (Complex.exp (z - m))) (Complex.re ⁻¹' Ioo 0 m) :=
        hGc.comp (by fun_prop) fun z hz => hring z hz
      have h1 : ContinuousAt H w := by
        refine (hc.continuousAt (hopen.mem_nhds hwo)).congr ?_
        filter_upwards [hopen.mem_nhds hwo] with z hz
        exact (hHi z hz).symm
      exact h1.continuousWithinAt
    · have h0 : w.re = 0 := h.symm
      have hsplit : S = (S ∩ {z : ℂ | 0 < z.re}) ∪ (S ∩ {z : ℂ | z.re = 0}) := by
        ext z
        refine ⟨fun hz => ?_, fun hz => hz.elim And.left And.left⟩
        rcases hz.1.lt_or_eq with h' | h'
        · exact Or.inl ⟨hz, h'⟩
        · exact Or.inr ⟨hz, h'.symm⟩
      rw [hsplit]
      refine ContinuousWithinAt.union ?_ ?_
      · have h1 : Tendsto (fun z : ℂ => Complex.exp (z - m)) (𝓝[S ∩ {z : ℂ | 0 < z.re}] w)
            (𝓝[Ann (Real.exp (-m)) 1] N79_Boundary.ringPt (Real.exp (-m)) w.im) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · rw [← hedge w h0]
            exact ((Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto w).mono_left
              nhdsWithin_le_nhds
          · exact eventually_nhdsWithin_of_forall fun z hz => hring z ⟨hz.2, hz.1.2⟩
        show Tendsto H _ (𝓝 (H w))
        rw [hHb w h0]
        refine ((hGt w.im).comp h1).congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
        exact (hHi z ⟨hz.2, hz.1.2⟩).symm
      · have h1 : Continuous fun z : ℂ => cis (θ z.im) := by
          unfold cis
          exact Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (hθc.comp Complex.continuous_im)).mul continuous_const)
        refine h1.continuousWithinAt.congr (fun z hz => hHb z hz.2) (hHb w h0)
  have hHn : ∀ w ∈ S, ‖H w‖ ≤ 1 ∧ H w ≠ 0 ∧ (‖H w‖ = 1 → w.re = 0) := by
    intro w hw
    rcases hw.1.lt_or_eq with h | h
    · have hw' : w.re ∈ Ioo 0 m := ⟨h, hw.2⟩
      rw [hHi w hw']
      refine ⟨(hG1 _ (hring w hw')).le, hG0 _ (hring w hw'), fun h1 => ?_⟩
      exact absurd h1 (ne_of_lt (hG1 _ (hring w hw')))
    · rw [hHb w h.symm]
      refine ⟨(Lib.ArcNonconstancy.norm_cis _).le, Complex.exp_ne_zero _, fun _ => h.symm⟩
  have hper : ∀ w ∈ S, H (w + 2 * π * Complex.I) = H w := by
    intro w hw
    have hre : (w + 2 * π * Complex.I).re = w.re := by simp
    have him : (w + 2 * π * Complex.I).im = w.im + 2 * π := by simp
    have hexp : Complex.exp (w + 2 * π * Complex.I - m) = Complex.exp (w - m) := by
      rw [add_sub_right_comm, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hc : cis (θ (w.im + 2 * π)) = cis (θ w.im) := by
      rw [hθp]
      have := cis_turns (θ w.im) (-1)
      simpa [sub_eq_add_neg] using this
    simp only [hH, hre, him, hexp, hc]
  have hSc : Convex ℝ S := (convex_Ico (0 : ℝ) m).linear_preimage Complex.reLm
  have h0S : (0 : ℂ) ∈ S := by
    show (0 : ℂ).re ∈ Ico 0 m
    simp [hm]
  have : ContractibleSpace S := hSc.contractibleSpace ⟨_, h0S⟩
  have : LocallyPathConnectedSpace S := hSc.locallyPathConnectedSpace
  let K : C(S, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨H w, (hHn w w.2).2.1⟩,
    (continuousOn_iff_continuous_domRestrict.mp hHc).subtype_mk _⟩
  obtain ⟨c0, hc0⟩ : ∃ c : ℂ, Complex.exp c = H 0 := ⟨_, Complex.exp_log (hHn 0 h0S).2.1⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts K ⟨_, h0S⟩ c0
    (Subtype.ext hc0)
  set L : ℂ → ℂ := fun w => if hw : w ∈ S then F ⟨w, hw⟩ else 0 with hL
  have hLS : ∀ w (hw : w ∈ S), L w = F ⟨w, hw⟩ := fun w hw => by simp [hL, hw]
  have hLc : ContinuousOn L S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict L = F := funext fun w => hLS w w.2
    rw [this]; exact F.continuous
  have hexpL : ∀ w ∈ S, Complex.exp (L w) = H w := by
    intro w hw
    rw [hLS w hw]
    exact congrArg Subtype.val (congrFun hF ⟨w, hw⟩)
  set Θ : ℂ → ℂ := fun w => -Complex.I * L w with hΘ
  have hΘc : ContinuousOn Θ S := continuousOn_const.mul hLc
  have hIΘ : ∀ w, Complex.I * Θ w = L w := fun w => by
    simp only [hΘ]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hΘe : ∀ w ∈ S, Complex.exp (Complex.I * Θ w) = H w := fun w hw => by rw [hIΘ, hexpL w hw]
  have hΘn : ∀ w ∈ S, ‖H w‖ = Real.exp (-(Θ w).im) := by
    intro w hw
    rw [← hΘe w hw, Complex.norm_exp]
    simp
  have hbS : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ S := fun y => by
    show ((y : ℂ) * Complex.I).re ∈ Ico 0 m
    simp [hm]
  have hbre : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have hbim : ∀ y : ℝ, ((y : ℂ) * Complex.I).im = y := fun y => by simp
  have hbΘ : ∀ y : ℝ, (Θ (y * Complex.I)).im = 0 := by
    intro y
    have h1 := hΘn _ (hbS y)
    rw [hHb _ (hbre y), Lib.ArcNonconstancy.norm_cis] at h1
    have := (Real.exp_eq_one_iff _).1 h1.symm
    linarith
  have hbr : ∀ y : ℝ, Θ (y * Complex.I) = (((Θ (y * Complex.I)).re : ℝ) : ℂ) := fun y =>
    Complex.ext (by simp) (by simpa using hbΘ y)
  set f : ℝ → ℝ := fun y => (Θ (y * Complex.I)).re - θ y with hf
  have hfc : Continuous f := by
    have h1 : Continuous fun y : ℝ => Θ (y * Complex.I) :=
      hΘc.comp_continuous (by fun_prop) hbS
    exact (Complex.continuous_re.comp h1).sub hθc
  have hfi : ∀ y, ∃ n : ℤ, f y = n * (2 * π) := by
    intro y
    have h1 := hΘe _ (hbS y)
    rw [hHb _ (hbre y), hbim, hbr y, mul_comm Complex.I] at h1
    exact cis_eq_turns h1
  obtain ⟨k, hk⟩ := hfi 0
  have hΘb : ∀ y : ℝ, Θ (y * Complex.I) = ((θ y + k * (2 * π) : ℝ) : ℂ) := by
    intro y
    have h1 : f y = f 0 := const_turns isPreconnected_univ hfc.continuousOn (fun x _ => hfi x)
      (mem_univ y) (mem_univ 0)
    rw [hbr y]
    congr 1
    rw [← hk, ← h1]; simp only [hf]; ring
  have hshift : ∀ w ∈ S, w + 2 * π * Complex.I ∈ S := by
    intro w hw
    have hwre : w.re ∈ Ico 0 m := hw
    show (w + 2 * π * Complex.I).re ∈ Ico 0 m
    simpa using hwre
  have hturn : ∀ w ∈ S, Θ (w + 2 * π * Complex.I) = Θ w - 2 * π := by
    set D : ℂ → ℂ := fun w => Θ (w + 2 * π * Complex.I) - Θ w with hD
    have hDc : ContinuousOn D S :=
      (hΘc.comp (continuous_id.add continuous_const).continuousOn fun w hw => hshift w hw).sub hΘc
    have hDi : ∀ w ∈ S, ∃ n : ℤ, D w = n * (2 * π) := by
      intro w hw
      have h1 : Complex.exp (Complex.I * Θ (w + 2 * π * Complex.I)) = Complex.exp (Complex.I * Θ w) := by
        rw [hΘe _ (hshift w hw), hΘe w hw, hper w hw]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨n, ?_⟩
      have h2 : Complex.I * D w = Complex.I * (n * (2 * π)) := by
        simp only [hD]; linear_combination hn
      exact mul_left_cancel₀ Complex.I_ne_zero h2
    have hDim : ∀ w ∈ S, (D w).im = 0 := fun w hw => by
      obtain ⟨n, hn⟩ := hDi w hw
      rw [hn]; simp
    have hDconst : ∀ w ∈ S, (D w).re = (D 0).re := by
      intro w hw
      refine const_turns hSc.isPreconnected (Complex.continuous_re.comp_continuousOn hDc) (fun x hx => ?_) hw h0S
      obtain ⟨n, hn⟩ := hDi x hx
      exact ⟨n, by show (D x).re = _; rw [hn]; simp⟩
    have hD0 : (D 0).re = -(2 * π) := by
      have h1 : D 0 = Θ (((2 * π : ℝ) : ℂ) * Complex.I) - Θ (((0 : ℝ) : ℂ) * Complex.I) := by
        simp only [hD]; push_cast; ring_nf
      rw [h1, hΘb, hΘb, ← Complex.ofReal_sub, Complex.ofReal_re]
      have h2 := hθp 0
      rw [zero_add] at h2
      rw [h2]; ring
    intro w hw
    have h1 : D w = -(2 * π) := by
      refine Complex.ext ?_ ?_
      · rw [hDconst w hw, hD0]; simp
      · rw [hDim w hw]; simp
    simp only [hD] at h1
    linear_combination h1
  refine ⟨Θ, k, hΘc, ?_, ?_, ?_, ?_, hΘb, hturn⟩
  · intro a ha b hb hab
    have hHab : H a = H b := by rw [← hΘe a ha, ← hΘe b hb, hab]
    rcases ha.1.lt_or_eq with h1 | h1
    · have ha' : a.re ∈ Ioo 0 m := ⟨h1, ha.2⟩
      have hb' : b.re ∈ Ioo 0 m := by
        refine ⟨hb.1.lt_of_ne fun h => ?_, hb.2⟩
        have h2 : ‖H b‖ = 1 := by rw [hHb b h.symm, Lib.ArcNonconstancy.norm_cis]
        rw [← hHab, hHi a ha'] at h2
        exact absurd h2 (ne_of_lt (hG1 _ (hring a ha')))
      rw [hHi a ha', hHi b hb'] at hHab
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hGi (hring a ha') (hring b hb') hHab)
      have hab' : a = b + n * (2 * π * Complex.I) := by linear_combination hn
      have hstep : ∀ (j : ℤ), Θ (b + j * (2 * π * Complex.I)) = Θ b - j * (2 * π) := by
        have hmem : ∀ j : ℤ, b + j * (2 * π * Complex.I) ∈ S := fun j => by
          have hbre : b.re ∈ Ico 0 m := hb
          show (b + j * (2 * π * Complex.I)).re ∈ Ico 0 m
          simpa using hbre
        intro j
        induction j using Int.induction_on with
        | zero => simp
        | succ j ih =>
          have h2 : b + ((j + 1 : ℤ) : ℂ) * (2 * π * Complex.I)
              = (b + ((j : ℤ) : ℂ) * (2 * π * Complex.I)) + 2 * π * Complex.I := by push_cast; ring
          rw [h2, hturn _ (hmem _), ih]; push_cast; ring
        | pred j ih =>
          have h2 : (b + ((-(j : ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I)) + 2 * π * Complex.I
              = b + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
          have h3 := hturn _ (hmem (-(j : ℤ) - 1))
          rw [h2, ih] at h3
          push_cast at h3 ⊢
          linear_combination -h3
      have h2 := hstep n
      rw [← hab', hab] at h2
      have h3 : (n : ℂ) * (2 * π) = 0 := by linear_combination h2
      have h4 : (n : ℂ) = 0 := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact h
        · exact absurd h (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0))
      rw [hab', h4, zero_mul, add_zero]
    · have ha' : a.re = 0 := h1.symm
      have hb' : b.re = 0 := by
        refine (hHn b hb).2.2 ?_
        rw [← hHab, hHb a ha', Lib.ArcNonconstancy.norm_cis]
      rw [hHb a ha', hHb b hb'] at hHab
      have haI : a = (a.im : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im a, ha']
        simp
      have hbI : b = (b.im : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im b, hb']
        simp
      have h2 := hab
      rw [haI, hbI, hΘb, hΘb] at h2
      have h3 := Complex.ofReal_injective h2
      have h4 : a.im = b.im := hθa.injective (by linarith)
      rw [haI, hbI, h4]
  · intro w hw
    have hw' : w ∈ S := Ioo_subset_Ico_self hw
    rw [hΘe w hw', hHi w hw]
  · intro w hw
    have h1 := (hHn w hw).1
    rw [hΘn w hw, Real.exp_le_one_iff] at h1
    linarith
  · intro w hw h
    refine (hHn w hw).2.2 ?_
    rw [hΘn w hw, h, neg_zero, Real.exp_zero]

/-- The capacity time along the line is onto and continuous. -/
lemma time_onto {e : PlaneRay} (hg : e.generated) {T s0 t' : ℝ} (hT : 0 < T) {σ : ℝ → ℝ} {M : ℝ → Sph}
    (hMc : ContinuousOn M (Icc 0 T)) (hσ0 : σ 0 = s0) (hσT : σ T = t')
    (hK : ∀ u ∈ Icc 0 T, pt '' e.trace (σ u) = pt '' e.trace s0 ∪ M '' Icc 0 u)
    (hmoves : ∀ u1 ∈ Icc 0 T, ∀ u2 ∈ Icc 0 T, u1 < u2 → σ u1 ≠ σ u2) :
    StrictMonoOn σ (Icc 0 T) ∧ SurjOn σ (Icc 0 T) (Icc s0 t') ∧ ContinuousOn σ (Icc 0 T) := by
  have huniq : ∀ a b : ℝ, e.trace a = e.trace b → a = b := by
    intro a b h
    exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) (N24_5Ray.atTip_of_generated hg a).1
      (h ▸ (N24_5Ray.atTip_of_generated hg b).1)
  have htr : ∀ a b : ℝ, a ≤ b → e.trace a ⊆ e.trace b := fun a b h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hpt : Function.Injective pt := OnePoint.coe_injective
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hTI : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.le
  have hmono : StrictMonoOn σ (Icc 0 T) := by
    intro a ha b hb hab
    rcases lt_trichotomy (σ a) (σ b) with h | h | h
    · exact h
    · exact absurd h (hmoves a ha b hb hab)
    · have h1 : pt '' e.trace (σ a) = pt '' e.trace (σ b) := by
        refine Subset.antisymm ?_ (image_mono (htr _ _ h.le))
        rw [hK a ha, hK b hb]
        exact union_subset_union_right _ (image_mono (Icc_subset_Icc_right hab.le))
      exact absurd (huniq _ _ ((image_injective.2 hpt) h1)) (hmoves a ha b hb hab)
  have hcl : ∀ a : ℝ, IsClosed (pt '' e.trace a) := by
    intro a
    rw [← Lib.N23_1.prefix_trace_eq hg a]
    exact (Lib.N19_2.isCompact_trace (e.prefixTo a)).isClosed
  have hsurj : SurjOn σ (Icc 0 T) (Icc s0 t') := by
    intro s hs
    set E : Set ℝ := {u | u ∈ Icc 0 T ∧ σ u ≤ s} with hE
    have hE0 : (0 : ℝ) ∈ E := ⟨h0I, hσ0.le.trans hs.1⟩
    have hEb : BddAbove E := ⟨T, fun u hu => hu.1.2⟩
    set w := sSup E with hw
    have hw0 : 0 ≤ w := le_csSup hEb hE0
    have hwT : w ≤ T := csSup_le ⟨0, hE0⟩ fun u hu => hu.1.2
    have hwI : w ∈ Icc 0 T := ⟨hw0, hwT⟩
    have hsub1 : pt '' e.trace (σ w) ⊆ pt '' e.trace s := by
      have hs0 : pt '' e.trace s0 ⊆ pt '' e.trace s := image_mono (htr _ _ hs.1)
      rw [hK w hwI]
      refine union_subset hs0 ?_
      rcases hw0.eq_or_lt with h | h
      · rw [← h, Icc_self, image_singleton, singleton_subset_iff]
        have h1 : M 0 ∈ pt '' e.trace (σ 0) := by
          rw [hK 0 h0I]; exact Or.inr (mem_image_of_mem _ (left_mem_Icc.2 le_rfl))
        rw [hσ0] at h1
        exact hs0 h1
      · have h1 : M '' Ico 0 w ⊆ pt '' e.trace s := by
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨x, hx, hux⟩ := exists_lt_of_lt_csSup ⟨0, hE0⟩ hu.2
          have h2 : M u ∈ pt '' e.trace (σ x) := by
            rw [hK x hx.1]; exact Or.inr (mem_image_of_mem _ ⟨hu.1, hux.le⟩)
          exact image_mono (htr _ _ hx.2) h2
        have h2 : Icc 0 w ⊆ closure (Ico 0 w) := by rw [closure_Ico h.ne]
        have h3 : ContinuousOn M (closure (Ico 0 w)) := by
          rw [closure_Ico h.ne]; exact hMc.mono (Icc_subset_Icc_right hwT)
        exact (image_mono h2).trans (h3.image_closure.trans (closure_minimal h1 (hcl s)))
    have hsub2 : pt '' e.trace s ⊆ pt '' e.trace (σ w) := by
      rcases hwT.eq_or_lt with h | h
      · rw [h, hσT]; exact image_mono (htr _ _ hs.2)
      intro p hp
      rw [hK w hwI]
      by_cases hp0 : p ∈ pt '' e.trace s0
      · exact Or.inl hp0
      refine Or.inr ?_
      have hbig : ∀ u ∈ Ioc w T, p ∈ M '' Icc 0 u := by
        intro u hu
        have huI : u ∈ Icc 0 T := ⟨hw0.trans hu.1.le, hu.2⟩
        have hsu : s < σ u := by
          by_contra h'
          exact absurd (le_csSup hEb (show u ∈ E from ⟨huI, not_lt.1 h'⟩)) (not_le.2 hu.1)
        have h1 := image_mono (f := pt) (htr _ _ hsu.le) hp
        rw [hK u huI] at h1
        exact h1.resolve_left hp0
      set P : Set ℝ := Icc 0 T ∩ M ⁻¹' {p} with hP
      have hPc : IsClosed P := hMc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hPne : P.Nonempty := by
        obtain ⟨u, hu, hup⟩ := hbig T ⟨h, le_rfl⟩
        exact ⟨u, hu, hup⟩
      have hPb : BddBelow P := ⟨0, fun u hu => hu.1.1⟩
      have hx := hPc.csInf_mem hPne hPb
      refine ⟨sInf P, ⟨hx.1.1, ?_⟩, hx.2⟩
      by_contra h'
      push Not at h'
      obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min h' h)
      obtain ⟨u, hu, hup⟩ := hbig v ⟨hv1, (hv2.trans_le (min_le_right _ _)).le⟩
      have huP : u ∈ P := ⟨⟨hu.1, hu.2.trans (hv2.trans_le (min_le_right _ _)).le⟩, hup⟩
      exact absurd ((csInf_le hPb huP).trans hu.2) (not_le.2 (hv2.trans_le (min_le_left _ _)))
    exact ⟨w, hwI, huniq _ _ ((image_injective.2 hpt) (Subset.antisymm hsub1 hsub2))⟩
  refine ⟨hmono, hsurj, ?_⟩
  have hmaps : MapsTo σ (Icc 0 T) (Icc s0 t') := by
    intro u hu
    constructor
    · rw [← hσ0]; exact hmono.monotoneOn h0I hu hu.1
    · rw [← hσT]; exact hmono.monotoneOn hu hTI hu.2
  set f : Icc (0 : ℝ) T → Icc s0 t' := hmaps.restrict σ _ _ with hf
  have hfm : Monotone f := fun a b h => hmono.monotoneOn a.2 b.2 h
  have hfs : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨u, hu, h⟩ := hsurj hs
    exact ⟨⟨u, hu⟩, Subtype.ext h⟩
  have hfc : Continuous f := hfm.continuous_of_surjective hfs
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Icc (0 : ℝ) T).domRestrict σ = fun u => (f u : ℝ) := rfl
  rw [this]
  exact continuous_subtype_val.comp hfc

/-- **The arms of the new inner edge.** -/
theorem arms (e : PlaneRay) (hg : e.generated) (s0 t' m s T h0 f d : ℝ) (M : ℂ → Sph) (g Φ : ℂ → ℂ)
    (αl : ℝ → ℂ) (σ : ℝ → ℝ) (hm : 0 < m) (hs : 0 < s) (hT : 0 < T)
    -- the old ring map
    (hMc : ContinuousOn M {z : ℂ | Real.exp (-m) ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hMi : InjOn M (Ann (Real.exp (-m)) 1))
    (hMd : DifferentiableOn ℂ (fun z => value (M z)) (Ann (Real.exp (-m)) 1))
    (hMp : ∀ z ∈ Ann (Real.exp (-m)) 1, M z ≠ pole)
    (hMU : MapsTo M (Ann (Real.exp (-m)) 1) (unboundedComp (e.trace s0)))
    (hMin : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → M z ∈ pt '' e.trace s0)
    -- the map of the grown hull
    (hgc : ContinuousOn g {z : ℂ | Real.exp (-s) ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hgd : DifferentiableOn ℂ g (Ann (Real.exp (-s)) 1))
    (hgi : InjOn g (Ann (Real.exp (-s)) 1))
    (hgm : MapsTo g (Ann (Real.exp (-s)) 1) (Ann (Real.exp (-m)) 1))
    (hgcl : MapsTo g {z : ℂ | Real.exp (-s) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} {z : ℂ | Real.exp (-m) ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hU1 : MapsTo (fun z => M (g z)) (Ann (Real.exp (-s)) 1) (unboundedComp (e.trace t')))
    (hin1 : ∀ z : ℂ, ‖z‖ = Real.exp (-s) → M (g z) ∉ unboundedComp (e.trace t'))
    -- its lift
    (hΦc : ContinuousOn Φ {w : ℂ | w.re ∈ Icc 0 s})
    (hΦe : ∀ w : ℂ, w.re ∈ Icc 0 s → Complex.exp (Φ w - m) = g (Complex.exp (w - s)))
    (hΦr : ∀ y : ℝ, (Φ (y * Complex.I)).re ∈ Ico 0 m)
    (hread : Tendsto (fun w => value (InverseOn (e.inv t') disc (M (g (Complex.exp (w - s))))))
      (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I)) (𝓝 (cis (e.w t'))))
    (htip : Φ (d * Complex.I) = αl T)
    -- the line
    (hαc : ContinuousOn αl (Icc 0 T)) (hαr : ∀ u ∈ Icc 0 T, (αl u).re ∈ Ico 0 m)
    (hα0 : αl 0 = h0 * Complex.I)
    (hσ0 : σ 0 = s0) (hσT : σ T = t')
    (hK : ∀ u ∈ Icc 0 T, pt '' e.trace (σ u)
      = pt '' e.trace s0 ∪ (fun v => M (Complex.exp (αl v - m))) '' Icc 0 u)
    (hη : ∀ u ∈ Icc 0 T, pt (e.η (σ u)) = M (Complex.exp (αl u - m)))
    (hmoves : ∀ u1 ∈ Icc 0 T, ∀ u2 ∈ Icc 0 T, u1 < u2 →
      ∃ u ∈ Icc u1 u2, M (Complex.exp (αl u - m)) ≠ M (Complex.exp (αl u1 - m)))
    (hf : f - h0 ∈ Icc 0 (2 * π)) :
    ∃ F : ℝ, F - d ∈ Icc 0 (2 * π) ∧
      (∀ y ∈ Icc d F, (∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u) ∨
        ∃ h ∈ Icc h0 f, Φ (y * Complex.I) = h * Complex.I) ∧
      ∀ y ∈ Icc F (d + 2 * π), (∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u + 2 * π * Complex.I) ∨
        ∃ h ∈ Icc f (h0 + 2 * π), Φ (y * Complex.I) = h * Complex.I := by
  classical
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hq0 : 0 < Real.exp (-m) := Real.exp_pos _
  have hq1 : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hTI : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.le
  set β : ℝ → ℂ := fun u => Complex.exp (αl u - m) with hβ
  have hβn : ∀ u, ‖β u‖ = Real.exp ((αl u).re - m) := fun u => by
    simp only [hβ, Complex.norm_exp]; simp
  have hβcl : ∀ u ∈ Icc 0 T, β u ∈ {z : ℂ | Real.exp (-m) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [hβn]; exact Real.exp_le_exp.2 (by linarith [(hαr u hu).1])
    · rw [hβn, Real.exp_le_one_iff]; linarith [(hαr u hu).2]
  have hβc : ContinuousOn β (Icc 0 T) := Complex.continuous_exp.comp_continuousOn (hαc.sub continuousOn_const)
  have hMβc : ContinuousOn (fun u => M (β u)) (Icc 0 T) := hMc.comp hβc hβcl
  -- the time along the line
  have hσne : ∀ u1 ∈ Icc 0 T, ∀ u2 ∈ Icc 0 T, u1 < u2 → σ u1 ≠ σ u2 := by
    intro u1 h1 u2 h2 h12 h
    obtain ⟨u, hu, hne⟩ := hmoves u1 h1 u2 h2 h12
    have huI : u ∈ Icc 0 T := ⟨h1.1.trans hu.1, hu.2.trans h2.2⟩
    have hconst : ∀ u ∈ Icc u1 u2, σ u = σ u1 := by
      intro x hx
      have hxI : x ∈ Icc 0 T := ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩
      have htr : ∀ a b : ℝ, a ≤ b → e.trace a ⊆ e.trace b := fun a b h =>
        insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
      have hsub : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → pt '' e.trace (σ a) ⊆ pt '' e.trace (σ b) := by
        intro a ha b hb hab
        rw [hK a ha, hK b hb]
        exact union_subset_union_right _ (image_mono (Icc_subset_Icc_right hab))
      have h3 : pt '' e.trace (σ x) = pt '' e.trace (σ u1) := by
        refine Subset.antisymm ?_ (hsub u1 h1 x hxI hx.1)
        rw [h]; exact hsub x hxI u2 h2 hx.2
      exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _)
        (N24_5Ray.atTip_of_generated hg (σ x)).1
        ((image_injective.2 OnePoint.coe_injective) h3 ▸ (N24_5Ray.atTip_of_generated hg (σ u1)).1)
    apply hne
    show M (β u) = M (β u1)
    rw [← hη u huI, ← hη u1 h1, hconst u hu]
  obtain ⟨hσm, hσs, hσc⟩ := time_onto hg hT (M := fun u => M (β u)) hMβc hσ0 hσT hK hσne
  have hσr : ∀ u ∈ Icc 0 T, σ u ∈ Icc s0 t' := fun u hu =>
    ⟨hσ0 ▸ hσm.monotoneOn h0I hu hu.1, hσT ▸ hσm.monotoneOn hu hTI hu.2⟩
  have hs0t : s0 ≤ t' := (hσr 0 h0I).2.trans' (hσr 0 h0I).1
  set τ : ℝ≥0 := (t' - s0).toNNReal with hτ
  have hτc : (τ : ℝ) = t' - s0 := Real.coe_toNNReal _ (sub_nonneg.2 hs0t)
  set W : Angle := drv e s0 with hW
  have hA : AllGen W := drv_allGen hg s0
  -- the two charts
  obtain ⟨G0, θ0, hG0e, hθ0c, hθ0a, hθ0p, hG0c, hG0v, hG0i, hG0t⟩ :=
    chart e hg s0 (Real.exp (-m)) hq0 hq1 M hMc hMi hMU hMp hMd (fun z hz h => by
      exact connectedComponentIn_subset _ _ h (hMin z hz))
  have hMgc : ContinuousOn (fun z => M (g z)) {z : ℂ | Real.exp (-s) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := hMc.comp hgc hgcl
  obtain ⟨G1, θ1, hG1e, hθ1c, hθ1a, hθ1p, hG1c, hG1v, hG1i, hG1t⟩ :=
    chart e hg t' (Real.exp (-s)) hr0 hr1 (fun z => M (g z)) hMgc (hMi.comp hgi hgm) hU1
      (fun z hz => hMp _ (hgm hz)) (hMd.comp hgd hgm) hin1
  have hv0 := (N24_5Ray.atTip_of_generated hg s0).1
  have hG00 : ∀ z ∈ Ann (Real.exp (-m)) 1, G0 z ≠ 0 := by
    intro z hz h
    have h1 := (hG0v z hz).2
    rw [h, hv0.2.1] at h1
    exact hMp z hz h1.symm
  obtain ⟨Θ, k, hΘc, hΘi, hΘe, hΘim, hΘre, hΘb, hΘp⟩ := strip_log hm hθ0c hθ0p hθ0a hG0c
    (fun z hz => (hG0v z hz).1) hG00 hG0i hG0t
  set S : Set ℂ := {w : ℂ | w.re ∈ Ico 0 m} with hS
  have hαS : ∀ u ∈ Icc 0 T, αl u ∈ S := hαr
  -- the tip function
  have htc : ContinuousOn (fun u => radialCoverTip W (σ u - s0).toNNReal) (Icc 0 T) :=
    (continuous_coverTip hA).comp_continuousOn
      (continuous_real_toNNReal.comp_continuousOn (hσc.sub continuousOn_const))
  have htipexp : ∀ r : ℝ≥0, Complex.exp (Complex.I * radialCoverTip W r) = radialTip W r := by
    intro r
    have h1 := coverStep_exp hA (u := 0) (v := r) (z := (W r : ℂ)) (by simp)
    rw [shiftW_zero, tsub_zero] at h1
    have h2 : coverStep W 0 r (W r : ℂ) = radialCoverTip W r := by
      unfold coverStep radialCoverTip
      rw [shiftW_zero, tsub_zero]
    rw [h2] at h1
    rw [h1]
    unfold radialTip cis
    rw [mul_comm]
  have hWgen : ∀ r : ℝ≥0, diskGenerated W r := fun r => by
    have := hA.gen 0 r
    rwa [shiftW_zero] at this
  -- on the open ring the line is read at the tip
  have hline : ∀ u ∈ Icc 0 T, 0 < (αl u).re →
      Complex.exp (Complex.I * Θ (αl u)) = radialTip W (σ u - s0).toNNReal := by
    intro u hu hpos
    have hur : (αl u).re ∈ Ioo 0 m := ⟨hpos, (hαr u hu).2⟩
    have hring : β u ∈ Ann (Real.exp (-m)) 1 := by
      refine ⟨?_, ?_⟩
      · rw [hβn]; exact Real.exp_lt_exp.2 (by linarith [hur.1])
      · rw [hβn, Real.exp_lt_one_iff]; linarith [hur.2]
    rw [hΘe _ hur]
    set r : ℝ≥0 := (σ u - s0).toNNReal with hr
    have hrc : s0 + (r : ℝ) = σ u := by
      rw [hr, Real.coe_toNNReal _ (sub_nonneg.2 (hσr u hu).1)]; ring
    have hstep := step_at hg s0 r
    have h1 : e.inv s0 (pt (radialTip W r)) = pt (e.η (σ u)) := by
      have h2 := hstep.2.1
      rw [hrc] at h2
      have h3 : (e.inward s0).tip r = radialTip W r := by
        show radialTip (e.inward s0).W r = radialTip (drv e s0) r
        unfold radialTip
        rw [inv_drv, cis_drv]
      rwa [h3] at h2
    have h4 : e.inv s0 (pt (G0 (β u))) = M (β u) := (hG0v _ hring).2
    have h5 : e.inv s0 (pt (radialTip W r)) = e.inv s0 (pt (G0 (β u))) := by
      rw [h1, h4]; exact hη u hu
    have hmem : radialTip W r ∈ closure D := by
      have h6 := tip_closure hg s0 r
      have h3 : radialTip (e.inward s0).W r = radialTip W r := by
        unfold radialTip
        rw [inv_drv, cis_drv]
      rwa [h3] at h6
    have hGD : ‖G0 (β u)‖ < 1 := (hG0v _ hring).1
    rcases closure_D_cases hmem with h | h
    · have hd : pt (radialTip W r) ∈ disc := mem_image_of_mem pt h
      have hd' : pt (G0 (β u)) ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 hGD)
      exact (OnePoint.coe_injective (hv0.1.1.2.2.1.injOn hd hd' h5)).symm
    · have hn : ‖radialTip W r‖ = 1 := mem_sphere_zero_iff_norm.1 h
      exact absurd h5 (boundary_off hv0.1 hn hGD (by rw [h4]; exact hMp _ hring))
  have hdense : ∀ u ∈ Icc 0 T, u ∈ closure {v | v ∈ Icc 0 T ∧ 0 < (αl v).re} := by
    intro u hu
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨u1, u2, h1, h2, h12, hd⟩ : ∃ u1 u2 : ℝ, u1 ∈ Icc 0 T ∧ u2 ∈ Icc 0 T ∧ u1 < u2 ∧
        ∀ v ∈ Icc u1 u2, dist u v < ε := by
      rcases hu.2.lt_or_eq with h | h
      · refine ⟨u, min T (u + ε / 2), hu, ⟨le_min hT.le (by linarith [hu.1]), min_le_left _ _⟩,
          lt_min h (by linarith), fun v hv => ?_⟩
        have := hv.2.trans (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hv.1]
      · refine ⟨max 0 (u - ε / 2), u, ⟨le_max_left _ _, max_le hT.le (by linarith [hu.2])⟩, hu,
          max_lt (by rw [h]; exact hT) (by linarith), fun v hv => ?_⟩
        have := (le_max_right _ _).trans hv.1
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hv.2]
    by_contra hcon
    push Not at hcon
    have hzero : ∀ v ∈ Icc u1 u2, v ∈ Icc 0 T ∧ (αl v).re = 0 := by
      intro v hv
      have hvI : v ∈ Icc 0 T := ⟨h1.1.trans hv.1, hv.2.trans h2.2⟩
      refine ⟨hvI, le_antisymm (not_lt.1 fun h => ?_) (hαr v hvI).1⟩
      exact absurd (hd v hv) (not_lt.2 (hcon v ⟨hvI, h⟩))
    apply hσne u1 h1 u2 h2 h12
    have h3 : pt '' e.trace (σ u2) ⊆ pt '' e.trace (σ u1) := by
      rw [hK u2 h2]
      refine union_subset ?_ ?_
      · rw [hK u1 h1]; exact subset_union_left
      rintro _ ⟨v, hv, rfl⟩
      rcases le_or_gt v u1 with h | h
      · rw [hK u1 h1]; exact Or.inr ⟨v, ⟨hv.1, h⟩, rfl⟩
      · obtain ⟨hvI, hv0'⟩ := hzero v ⟨h.le, hv.2⟩
        have h4 : ‖β v‖ = Real.exp (-m) := by rw [hβn, hv0']; simp
        rw [hK u1 h1]
        exact Or.inl (hMin _ h4)
    have h4 : pt '' e.trace (σ u1) = pt '' e.trace (σ u2) := by
      refine Subset.antisymm ?_ h3
      rw [hK u1 h1, hK u2 h2]
      exact union_subset_union_right _ (image_mono (Icc_subset_Icc_right h12.le))
    exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _)
      (N24_5Ray.atTip_of_generated hg (σ u1)).1
      ((image_injective.2 OnePoint.coe_injective) h4 ▸ (N24_5Ray.atTip_of_generated hg (σ u2)).1)
  -- the difference of the two readings of the line is a constant number of turns
  set D0 : ℝ → ℂ := fun u => Θ (αl u) - radialCoverTip W (σ u - s0).toNNReal with hD0
  have hD0c : ContinuousOn D0 (Icc 0 T) := (hΘc.comp hαc hαS).sub htc
  have hexp0 : ∀ u ∈ Icc 0 T, Complex.exp (Complex.I * D0 u) = 1 := by
    have hc : ContinuousOn (fun u => Complex.exp (Complex.I * D0 u)) (Icc 0 T) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hD0c)
    have heq : EqOn (fun u => Complex.exp (Complex.I * D0 u)) (fun _ => 1)
        {v | v ∈ Icc 0 T ∧ 0 < (αl v).re} := by
      intro u hu
      have h1 := hline u hu.1 hu.2
      rw [← htipexp] at h1
      simp only [hD0, mul_sub, Complex.exp_sub, h1]
      exact div_self (Complex.exp_ne_zero _)
    intro u hu
    exact heq.of_subset_closure hc continuousOn_const (fun v hv => hv.1) hdense hu
  have hD0i : ∀ u ∈ Icc 0 T, ∃ n : ℤ, D0 u = n * (2 * π) := by
    intro u hu
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hexp0 u hu)
    refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    rw [hn]; ring
  obtain ⟨j, hj⟩ := hD0i 0 h0I
  have hD0const : ∀ u ∈ Icc 0 T, D0 u = j * (2 * π) := by
    intro u hu
    obtain ⟨n, hn⟩ := hD0i u hu
    have h1 : (D0 u).re = (D0 0).re := by
      refine const_turns isPreconnected_Icc (Complex.continuous_re.comp_continuousOn hD0c) (fun x hx => ?_) hu h0I
      obtain ⟨p, hp⟩ := hD0i x hx
      exact ⟨p, by show (D0 x).re = _; rw [hp]; simp⟩
    rw [hn, hj] at h1
    simp at h1
    have h2 : n = j := by simpa [Real.pi_ne_zero] using h1
    rw [hn, h2]
  -- the reading of the old inner edge, normalised along the line
  set ψ : ℝ → ℝ := fun y => θ0 y + (k - j + 1) * (2 * π) with hψ
  set Ψ : ℂ → ℂ := fun w => Θ w - (j - 1) * (2 * π) with hΨ
  have hΨi : InjOn Ψ S := fun a ha b hb h => hΘi ha hb (by simp only [hΨ] at h; linear_combination h)
  have hΨb : ∀ y : ℝ, Ψ (y * Complex.I) = (ψ y : ℂ) := by
    intro y
    simp only [hΨ, hΘb, hψ]; push_cast; ring
  have hΨim : ∀ w, (Ψ w).im = (Θ w).im := fun w => by simp [hΨ]
  have hΨα : ∀ u ∈ Icc 0 T, Ψ (αl u) = radialCoverTip W (σ u - s0).toNNReal + 2 * π := by
    intro u hu
    have h1 := hD0const u hu
    simp only [hD0] at h1
    simp only [hΨ]
    linear_combination h1
  have hτ0 : radialCoverTip W 0 = (W 0 : ℂ) := by
    have h1 : radialCoverTip W 0 = coverStep W 0 0 (W 0 : ℂ) := by
      unfold coverStep radialCoverTip
      rw [shiftW_zero, tsub_zero]
    rw [h1]
    exact step_self hA (W 0)
  have hψ0 : ψ h0 = W 0 + 2 * π := by
    have h1 := hΨα 0 h0I
    rw [hα0, hΨb, hσ0, sub_self, Real.toNNReal_zero, hτ0] at h1
    exact_mod_cast h1
  have hψa : StrictAnti ψ := fun a b h => by
    simp only [hψ]; linarith [hθ0a h]
  have hψc : Continuous ψ := hθ0c.add continuous_const
  have hψ2 : ψ (h0 + 2 * π) = W 0 := by
    simp only [hψ, hθ0p]
    simp only [hψ] at hψ0
    linarith
  -- the reading of the new inner edge
  have hwW : cis (W τ) = cis (e.w t') := by
    have h1 : W τ = -e.U t' := by
      show -e.U (s0 + (τ : ℝ)) = -e.U t'
      rw [hτc]; congr 2; ring
    rw [h1, cis_w]
  have hedge1 : ∀ y : ℝ, Tendsto (fun w : ℂ => Complex.exp (w - s)) (𝓝[Complex.re ⁻¹' Ioo 0 s] (y * Complex.I))
      (𝓝[Ann (Real.exp (-s)) 1] N79_Boundary.ringPt (Real.exp (-s)) y) := by
    intro y
    have hval : Complex.exp ((y : ℂ) * Complex.I - s) = N79_Boundary.ringPt (Real.exp (-s)) y := by
      unfold N79_Boundary.ringPt
      rw [sub_eq_neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
    · rw [← hval]
      exact ((Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _).mono_left
        nhdsWithin_le_nhds
    · have h : ‖Complex.exp (w - s)‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
      refine ⟨?_, ?_⟩
      · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have hne : ∀ y : ℝ, NeBot (𝓝[Complex.re ⁻¹' Ioo 0 s] ((y : ℂ) * Complex.I)) := by
    intro y
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [Complex.closure_preimage_re, closure_Ioo hs.ne]
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have hθ1d : cis (θ1 d) = cis (W τ) := by
    have := hne d
    have h1 := (hG1t d).comp (hedge1 d)
    have h2 : Tendsto (fun w => G1 (Complex.exp (w - s))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
        (𝓝 (cis (e.w t'))) := hread.congr fun w => (hG1e _).symm
    rw [hwW]
    exact tendsto_nhds_unique h1 h2
  obtain ⟨i, hi⟩ := cis_eq_turns hθ1d
  set φ : ℝ → ℝ := fun y => θ1 y - (i - 1) * (2 * π) with hφ
  have hφd : φ d = W τ + 2 * π := by simp only [hφ]; linear_combination hi
  have hφa : StrictAnti φ := fun a b h => by
    simp only [hφ]; linarith [hθ1a h]
  have hφcis : ∀ y, cis (φ y) = cis (θ1 y) := by
    intro y
    have h1 := cis_turns (θ1 y) (-(i - 1))
    rw [← h1]
    congr 1
    simp only [hφ]; push_cast; ring
  have hφp : φ (d + 2 * π) = W τ := by
    have h1 : φ (d + 2 * π) = φ d - 2 * π := by simp only [hφ, hθ1p]; ring
    rw [h1, hφd]; ring
  -- the two readings agree
  have hrad : ∀ θ : ℝ, Complex.exp (Complex.I * radialCoverInv W τ θ) = radialInv W τ (cis θ) := by
    intro θ
    have h1 := coverStep_exp hA (u := 0) (v := τ) (z := (θ : ℂ)) (by simp)
    rw [shiftW_zero, tsub_zero] at h1
    have h2 : coverStep W 0 τ (θ : ℂ) = radialCoverInv W τ θ := by
      unfold coverStep
      rw [shiftW_zero, tsub_zero]
    rw [h2] at h1
    rw [h1]
    unfold cis
    rw [mul_comm]
  have hstrip : ∀ w : ℂ, w.re ∈ Ioo 0 s → (Φ w).re ∈ Ioo 0 m ∧
      Complex.exp (Complex.I * Θ (Φ w)) = radialInv W τ (G1 (Complex.exp (w - s))) := by
    intro w hw
    set z := Complex.exp (w - s) with hz
    have hzr : z ∈ Ann (Real.exp (-s)) 1 := by
      have h : ‖z‖ = Real.exp (w.re - s) := by rw [hz, Complex.norm_exp]; simp
      refine ⟨?_, ?_⟩
      · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
    have hgz := hgm hzr
    have he := hΦe w (Ioo_subset_Icc_self hw)
    rw [← hz] at he
    have hn : Real.exp ((Φ w).re - m) = ‖g z‖ := by rw [← he, Complex.norm_exp]; simp
    have hΦw : (Φ w).re ∈ Ioo 0 m := by
      have h1 := hgz.1
      have h2 := hgz.2
      rw [← hn] at h1 h2
      rw [Real.exp_lt_exp] at h1
      rw [Real.exp_lt_one_iff] at h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨hΦw, ?_⟩
    rw [hΘe _ hΦw, he]
    have hG1D : ‖G1 z‖ < 1 := (hG1v z hzr).1
    have hG1cl : G1 z ∈ closure D := subset_closure (mem_ball_zero_iff.2 hG1D)
    have hstep := step_at hg s0 τ
    have hst : s0 + (τ : ℝ) = t' := by rw [hτc]; ring
    have h3 := hstep.2.2 (G1 z) hG1cl
    rw [hst] at h3
    have h4 : (e.inward s0).inv τ (G1 z) = radialInv W τ (G1 z) := by
      show radialInv (e.inward s0).W τ (G1 z) = radialInv (drv e s0) τ (G1 z)
      rw [inv_drv]
    rw [h4, (hG1v z hzr).2] at h3
    have h5 : radialInv W τ (G1 z) ∈ D := by
      have hgen := hWgen τ
      have h6 := hgen.2.2.1.mapsTo (mem_ball_zero_iff.2 hG1D : G1 z ∈ D)
      rw [hgen.2.2.2.2.2] at h6
      exact (connectedComponentIn_subset _ _ h6).1
    have h7 : e.inv s0 (pt (G0 (g z))) = M (g z) := (hG0v _ hgz).2
    have hd : pt (radialInv W τ (G1 z)) ∈ disc := mem_image_of_mem pt h5
    have hd' : pt (G0 (g z)) ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 (hG0v _ hgz).1)
    exact OnePoint.coe_injective (hv0.1.1.2.2.1.injOn hd' hd (h7.trans h3))
  have hbS : ∀ y : ℝ, Φ (y * Complex.I) ∈ S := hΦr
  have hyS : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ {w : ℂ | w.re ∈ Icc 0 s} := fun y => by
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have hΦI : Continuous fun y : ℝ => Φ (y * Complex.I) := hΦc.comp_continuous (by fun_prop) hyS
  have hexpe : ∀ y : ℝ, Complex.exp (Complex.I * Ψ (Φ (y * Complex.I)))
      = Complex.exp (Complex.I * radialCoverInv W τ (φ y)) := by
    intro y
    have h1 : Complex.exp (Complex.I * Ψ (Φ (y * Complex.I)))
        = Complex.exp (Complex.I * Θ (Φ (y * Complex.I))) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(j - 1), ?_⟩
      simp only [hΨ]; push_cast; ring
    rw [h1, hrad, hφcis]
    have := hne y
    have hA1 : Tendsto (fun w => Complex.exp (Complex.I * Θ (Φ w))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (y * Complex.I))
        (𝓝 (Complex.exp (Complex.I * Θ (Φ (y * Complex.I))))) := by
      have h2 : Tendsto Φ (𝓝[Complex.re ⁻¹' Ioo 0 s] (y * Complex.I)) (𝓝[S] Φ (y * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw =>
          Ioo_subset_Ico_self (hstrip w hw).1⟩
        exact (hΦc _ (hyS y)).mono_left (nhdsWithin_mono _ fun w hw => Ioo_subset_Icc_self hw)
      have h3 := (hΘc _ (hbS y)).tendsto.comp h2
      exact (Complex.continuous_exp.tendsto _).comp (h3.const_mul Complex.I)
    have hA2 : Tendsto (fun w => radialInv W τ (G1 (Complex.exp (w - s))))
        (𝓝[Complex.re ⁻¹' Ioo 0 s] (y * Complex.I)) (𝓝 (radialInv W τ (cis (θ1 y)))) := by
      have hcis : cis (θ1 y) ∈ closure D := by
        show cis (θ1 y) ∈ closure (ball (0 : ℂ) 1)
        rw [closure_ball _ one_ne_zero]
        exact mem_closedBall_zero_iff.2 (Lib.ArcNonconstancy.norm_cis _).le
      have h2 : Tendsto (fun w => G1 (Complex.exp (w - s))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (y * Complex.I))
          (𝓝[closure D] cis (θ1 y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hG1t y).comp (hedge1 y), ?_⟩
        filter_upwards [(hedge1 y).eventually self_mem_nhdsWithin] with w hw
        exact subset_closure (mem_ball_zero_iff.2 (hG1v _ hw).1)
      exact ((hWgen τ).1 _ hcis).tendsto.comp h2
    exact tendsto_nhds_unique hA1
      (hA2.congr' (eventually_nhdsWithin_of_forall fun w hw => (hstrip w hw).2.symm))
  have hτtip : radialCoverInv W τ (φ d) = radialCoverTip W τ + 2 * π := by
    have h1 := (radialCoverInv_spec hA.cont (hWgen τ)).2.2.2.2.2.2 (W τ : ℂ) 1
    have h2 : ((φ d : ℝ) : ℂ) = (W τ : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by rw [hφd]; push_cast; ring
    rw [h2, h1]
    unfold radialCoverTip
    push_cast; ring
  have hcov : ∀ y : ℝ, Ψ (Φ (y * Complex.I)) = radialCoverInv W τ (φ y) := by
    set E : ℝ → ℂ := fun y => Ψ (Φ (y * Complex.I)) - radialCoverInv W τ (φ y) with hE
    have hEc : Continuous E := by
      have h1 : Continuous fun y : ℝ => Ψ (Φ (y * Complex.I)) :=
        (hΘc.comp_continuous hΦI hbS).sub continuous_const
      have h2 : Continuous fun y : ℝ => radialCoverInv W τ (φ y) := by
        have h3 := (radialCoverInv_spec hA.cont (hWgen τ)).1
        refine h3.comp_continuous ?_ fun y => by simp
        exact Complex.continuous_ofReal.comp (hθ1c.sub continuous_const)
      exact h1.sub h2
    have hEi : ∀ y, ∃ n : ℤ, E y = n * (2 * π) := by
      intro y
      have h1 : Complex.exp (Complex.I * E y) = 1 := by
        simp only [hE, mul_sub, Complex.exp_sub, hexpe y]
        exact div_self (Complex.exp_ne_zero _)
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
      rw [hn]; ring
    have hEd : E d = 0 := by
      simp only [hE]
      rw [htip, hΨα T hTI, hσT, hτtip]
      simp only [← hτ, sub_self]
    intro y
    obtain ⟨n, hn⟩ := hEi y
    have h1 : (E y).re = (E d).re := by
      refine const_turns isPreconnected_univ (Complex.continuous_re.comp hEc).continuousOn (fun x _ => ?_)
        (mem_univ y) (mem_univ d)
      obtain ⟨p, hp⟩ := hEi x
      exact ⟨p, by show (E x).re = _; rw [hp]; simp⟩
    rw [hn, hEd] at h1
    simp at h1
    have h2 : n = 0 := by simpa [Real.pi_ne_zero] using h1
    have h3 : E y = 0 := by rw [hn, h2]; simp
    simp only [hE] at h3
    linear_combination h3
  -- the three cases
  have hrange : ∀ y ∈ Icc d (d + 2 * π), φ y ∈ Icc (W τ) (W τ + 2 * π) := by
    intro y hy
    constructor
    · rw [← hφp]; exact hφa.antitone hy.2
    · rw [← hφd]; exact hφa.antitone hy.1
  have hfind : ∀ σ' ≤ τ, ∃ u ∈ Icc 0 T, Ψ (αl u) = radialCoverTip W σ' + 2 * π := by
    intro σ' hσ'
    have h1 : s0 + (σ' : ℝ) ∈ Icc s0 t' := by
      refine ⟨by linarith [σ'.coe_nonneg], ?_⟩
      have : (σ' : ℝ) ≤ τ := by exact_mod_cast hσ'
      linarith
    obtain ⟨u, hu, h⟩ := hσs h1
    refine ⟨u, hu, ?_⟩
    rw [hΨα u hu, h, add_sub_cancel_left, Real.toNNReal_coe]
  have htop : ∀ y : ℝ, Exits W τ (φ y) (2 * π) → ∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u := by
    intro y h
    obtain ⟨σ', hσ', he⟩ := tip_of_exits hA (k := 1) (θ := φ y) (by simpa using h)
    obtain ⟨u, hu, h1⟩ := hfind σ' hσ'
    refine ⟨u, hu, hΨi (hbS y) (hαS u hu) ?_⟩
    rw [hcov, h1, he]; simp
  have hbot : ∀ y : ℝ, Exits W τ (φ y) 0 → ∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u + 2 * π * Complex.I := by
    intro y h
    obtain ⟨σ', hσ', he⟩ := tip_of_exits hA (k := 0) (θ := φ y) (by simpa using h)
    obtain ⟨u, hu, h1⟩ := hfind σ' hσ'
    have h2 : αl u + 2 * π * Complex.I ∈ S := by
      show (αl u + 2 * π * Complex.I).re ∈ Ico 0 m
      simpa using hαr u hu
    refine ⟨u, hu, hΨi (hbS y) h2 ?_⟩
    have h3 : Ψ (αl u + 2 * π * Complex.I) = Ψ (αl u) - 2 * π := by
      simp only [hΨ]; rw [hΘp _ (hαS u hu)]; ring
    rw [hcov, h3, h1, he]; simp
  have hmid : ∀ y : ℝ, Survives W τ (φ y) → ∃ h ∈ Icc h0 (h0 + 2 * π), Φ (y * Complex.I) = h * Complex.I ∧
      ψ h = (radialCoverInv W τ (φ y)).re := by
    intro y hsur
    have hb := base_mem hsur
    set w := Φ (y * Complex.I) with hw
    have hΨw : Ψ w = radialCoverInv W τ (φ y) := hcov y
    have hre : w.re = 0 := by
      refine hΘre w (hbS y) ?_
      rw [← hΨim, hΨw]; exact hb.1
    have hwI : w = (w.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w, hre]
      simp
    have hψw : ψ w.im = (radialCoverInv W τ (φ y)).re := by
      have h1 := hΨb w.im
      rw [← hwI, hΨw] at h1
      rw [h1, Complex.ofReal_re]
    refine ⟨w.im, ⟨?_, ?_⟩, hwI, hψw⟩
    · refine (hψa.le_iff_ge).1 ?_
      rw [hψ0, hψw]; exact hb.2.2.le
    · refine (hψa.le_iff_ge).1 ?_
      rw [hψ2, hψw]; exact hb.2.1.le
  -- the force mark
  set S1 : ℝ → Prop := fun y => Exits W τ (φ y) (2 * π) ∨
    (Survives W τ (φ y) ∧ ψ f ≤ (radialCoverInv W τ (φ y)).re) with hS1
  set E : Set ℝ := {y | y ∈ Icc d (d + 2 * π) ∧ S1 y} with hE
  have hdE : d ∈ E := by
    refine ⟨left_mem_Icc.2 (by linarith), Or.inl ⟨τ, le_rfl, fun u hu => ?_, ?_, ?_⟩⟩
    · exact absurd hu.1 (not_lt.2 hu.2)
    · rw [step_self hA]; simp
    · rw [gap_self hA, hφd]; ring
  have hEb : BddAbove E := ⟨d + 2 * π, fun y hy => hy.1.2⟩
  set F := sSup E with hF
  have hdF : d ≤ F := le_csSup hEb hdE
  have hFd : F ≤ d + 2 * π := csSup_le ⟨d, hdE⟩ fun y hy => hy.1.2
  have hdown : ∀ y1 ∈ Icc d (d + 2 * π), ∀ y2 ∈ E, y1 < y2 → S1 y1 := by
    intro y1 h1 y2 h2 h12
    have hlt : φ y2 < φ y1 := hφa h12
    have r1 := hrange y1 h1
    have r2 := hrange y2 h2.1
    rcases h2.2 with h | ⟨hsur, hbase⟩
    · exact Or.inl (upper_up hA r2 r1 hlt h)
    · rcases trichotomy hA r1 with h | h | h
      · exact Or.inr ⟨h, hbase.trans (base_lt hA hlt hsur h).le⟩
      · exact Or.inl h
      · exact absurd hsur (not_survives_of_exits (Or.inl rfl) (lower_down hA r2 r1 hlt h))
  set P1 : ℝ → Prop := fun y => (∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u) ∨
    ∃ h ∈ Icc h0 f, Φ (y * Complex.I) = h * Complex.I with hP1
  set P2 : ℝ → Prop := fun y => (∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u + 2 * π * Complex.I) ∨
    ∃ h ∈ Icc f (h0 + 2 * π), Φ (y * Complex.I) = h * Complex.I with hP2
  have hclosed : ∀ (c : ℂ) (a b : ℝ), IsClosed {y : ℝ | (∃ u ∈ Icc 0 T, Φ (y * Complex.I) = αl u + c) ∨
      ∃ h ∈ Icc a b, Φ (y * Complex.I) = h * Complex.I} := by
    intro c a b
    have h1 : IsCompact ((fun u => αl u + c) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hαc.add continuousOn_const)
    have h2 : IsCompact ((fun h : ℝ => (h : ℂ) * Complex.I) '' Icc a b) :=
      isCompact_Icc.image (by fun_prop)
    have h3 := (h1.isClosed.union h2.isClosed).preimage hΦI
    convert h3 using 1
    ext y
    simp only [mem_setOf_eq, mem_preimage, mem_union, mem_image]
    constructor
    · rintro (⟨u, hu, h⟩ | ⟨x, hx, h⟩)
      · exact Or.inl ⟨u, hu, h.symm⟩
      · exact Or.inr ⟨x, hx, h.symm⟩
    · rintro (⟨u, hu, h⟩ | ⟨x, hx, h⟩)
      · exact Or.inl ⟨u, hu, h.symm⟩
      · exact Or.inr ⟨x, hx, h.symm⟩
  have hP1c : IsClosed {y | P1 y} := by
    have h := hclosed 0 h0 f
    simpa only [add_zero] using h
  have hP2c : IsClosed {y | P2 y} := hclosed (2 * π * Complex.I) f (h0 + 2 * π)
  have h1of : ∀ y, S1 y → P1 y := by
    rintro y (h | ⟨hsur, hbase⟩)
    · exact Or.inl (htop y h)
    · obtain ⟨x, hx, hΦx, hψx⟩ := hmid y hsur
      refine Or.inr ⟨x, ⟨hx.1, (hψa.le_iff_ge).1 ?_⟩, hΦx⟩
      rw [hψx]; exact hbase
  have h2of : ∀ y ∈ Icc d (d + 2 * π), ¬S1 y → P2 y := by
    intro y hy hn
    rcases trichotomy hA (hrange y hy) with h | h | h
    · obtain ⟨x, hx, hΦx, hψx⟩ := hmid y h
      refine Or.inr ⟨x, ⟨(hψa.le_iff_ge).1 ?_, hx.2⟩, hΦx⟩
      rw [hψx]
      exact (not_le.1 fun h' => hn (Or.inr ⟨h, h'⟩)).le
    · exact absurd (Or.inl h) hn
    · exact Or.inl (hbot y h)
  have hfirst : ∀ y ∈ Icc d F, P1 y := by
    intro y hy
    have hlt : ∀ x ∈ Ico d F, P1 x := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup ⟨d, hdE⟩ hx.2
      exact h1of x (hdown x ⟨hx.1, (hx.2.le).trans hFd⟩ z hz hxz)
    rcases hdF.eq_or_lt with h | h
    · have : y = d := le_antisymm (hy.2.trans h.ge) hy.1
      rw [this]; exact h1of d hdE.2
    · have h1 : closure (Ico d F) ⊆ {y | P1 y} := closure_minimal hlt hP1c
      rw [closure_Ico h.ne] at h1
      exact h1 hy
  have hlast : P2 (d + 2 * π) := by
    refine Or.inl (hbot _ ⟨τ, le_rfl, fun u hu => ?_, ?_, ?_⟩)
    · exact absurd hu.1 (not_lt.2 hu.2)
    · rw [step_self hA]; simp
    · rw [gap_self hA, hφp]; ring
  have hsecond : ∀ y ∈ Icc F (d + 2 * π), P2 y := by
    intro y hy
    rcases hFd.eq_or_lt with h | h
    · have : y = d + 2 * π := le_antisymm hy.2 (h ▸ hy.1)
      rw [this]; exact hlast
    · have hgt : ∀ x ∈ Ioc F (d + 2 * π), P2 x := by
        intro x hx
        have hxI : x ∈ Icc d (d + 2 * π) := ⟨hdF.trans hx.1.le, hx.2⟩
        exact h2of x hxI fun h' => absurd (le_csSup hEb (show x ∈ E from ⟨hxI, h'⟩)) (not_le.2 hx.1)
      have h1 : closure (Ioc F (d + 2 * π)) ⊆ {y | P2 y} := closure_minimal hgt hP2c
      rw [closure_Ioc h.ne] at h1
      exact h1 hy
  exact ⟨F, ⟨by linarith, by linarith⟩, hfirst, hsecond⟩

end IGBlueprint.Lib.N79_Arms
