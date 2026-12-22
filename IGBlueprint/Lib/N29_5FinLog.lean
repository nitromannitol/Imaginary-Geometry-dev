import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lenses
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 29.5: continuous logarithms up to the boundary

* `extend_log`: a continuous logarithm extends to boundary points at which the domain is locally
  connected and the function does not vanish.
* `exists_log_convex`: a nonvanishing continuous function on a convex open set has a logarithm.
* `exists_pairLift`: the increments of an injective map which is holomorphic on a convex open set and
  continuous up to a part of the boundary have a symmetric continuous argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint

/-- **Extension of a continuous logarithm to boundary points.** -/
theorem extend_log {X : Type*} [TopologicalSpace X] {S T : Set X} {q ℓ : X → ℂ} (hST : S ⊆ T)
    (hTS : T ⊆ closure S) (hq : ContinuousOn q T) (hq0 : ∀ x ∈ T, q x ≠ 0) (hℓ : ContinuousOn ℓ S)
    (he : ∀ x ∈ S, Complex.exp (ℓ x) = q x)
    (hloc : ∀ b ∈ T, ∀ U ∈ 𝓝 b, ∃ N ∈ 𝓝 b, N ⊆ U ∧ IsPreconnected (N ∩ S)) :
    ∃ m : X → ℂ, ContinuousOn m T ∧ (∀ x ∈ T, Complex.exp (m x) = q x) ∧ EqOn m ℓ S := by
  have key : ∀ b ∈ T, ∃ y, Tendsto ℓ (𝓝[S] b) (𝓝 y) := by
    intro b hb
    have hqb := hq0 b hb
    have h1 : Tendsto (fun x => q x / q b) (𝓝[T] b) (𝓝 1) := by
      have := (hq b hb).div_const (q b)
      rwa [ContinuousWithinAt, div_self hqb] at this
    have h1' := h1.mono_left (nhdsWithin_mono b hST)
    have h2 := h1.eventually (ball_mem_nhds 1 one_pos)
    obtain ⟨U, hU, hUT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
    obtain ⟨N, hN, hNU, hNc⟩ := hloc b hb U hU
    have hball : ∀ x ∈ N ∩ S, q x / q b ∈ ball (1 : ℂ) 1 := fun x hx => hUT ⟨hNU hx.1, hST hx.2⟩
    have hslit : ∀ x ∈ N ∩ S, q x / q b ∈ Complex.slitPlane := fun x hx => by
      have h := hball x hx
      rw [mem_ball, dist_eq_norm] at h
      have := one_sub_mem_slit (w := 1 - q x / q b) (by rwa [norm_sub_rev])
      rwa [sub_sub_cancel] at this
    obtain ⟨x₀, hx₀⟩ : (N ∩ S).Nonempty := mem_closure_iff_nhds.1 (hTS hb) N hN
    set d : X → ℂ := fun x => ℓ x - Complex.log (q x / q b) with hd
    have hdc : ContinuousOn d (N ∩ S) := (hℓ.mono inter_subset_right).sub
      (((hq.mono (inter_subset_right.trans hST)).div_const _).clog hslit)
    have hde : ∀ x ∈ N ∩ S, Complex.exp (d x) = q b := fun x hx => by
      have h0 := hq0 x (hST hx.2)
      rw [hd]
      simp only
      rw [Complex.exp_sub, he x hx.2, Complex.exp_log (div_ne_zero h0 hqb)]
      field_simp
    have hconst : ∀ x ∈ N ∩ S, d x = d x₀ := by
      intro x hx
      have := const_of_exp_one hNc (d := fun y => d y - d x₀) (hdc.sub continuousOn_const)
        (fun y hy => by rw [Complex.exp_sub, hde y hy, hde x₀ hx₀, div_self hqb]) hx hx₀
      simpa [sub_eq_zero] using this
    refine ⟨d x₀ + Complex.log 1, ?_⟩
    have h3 : Tendsto (fun x => d x₀ + Complex.log (q x / q b)) (𝓝[S] b) (𝓝 (d x₀ + Complex.log 1)) :=
      ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1').const_add _
    refine h3.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with x h4 h5
    rw [← hconst x ⟨h4, h5⟩, hd]
    simp
  choose! y hy using key
  have hm : ∀ b ∈ T, extendFrom S ℓ b = y b := fun b hb => extendFrom_eq (hTS hb) (hy b hb)
  have hmc := continuousOn_extendFrom hTS fun b hb => ⟨y b, hy b hb⟩
  have hmS : EqOn (extendFrom S ℓ) ℓ S := fun x hx => extendFrom_eq (subset_closure hx) (hℓ x hx)
  refine ⟨extendFrom S ℓ, hmc, fun x hx => ?_, hmS⟩
  have h1 : EqOn (Complex.exp ∘ extendFrom S ℓ) q S := fun z hz => by
    rw [Function.comp_apply, hmS hz, he z hz]
  exact h1.of_subset_closure (Complex.continuous_exp.comp_continuousOn hmc) hq hST hTS hx

theorem exists_log_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}
    (hW : Convex ℝ W) (ho : IsOpen W) (hne : W.Nonempty) {q : E → ℂ} (hq : ContinuousOn q W)
    (hq0 : ∀ x ∈ W, q x ≠ 0) : ∃ ℓ : E → ℂ, ContinuousOn ℓ W ∧ ∀ x ∈ W, Complex.exp (ℓ x) = q x := by
  have hs : IsSimplyConnected W := by
    have : ContractibleSpace W := hW.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace W)
  obtain ⟨ℓ, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho hq (by
    rintro ⟨x, hx, h⟩; exact hq0 x hx h)
  exact ⟨ℓ, h1, fun x hx => h2 hx⟩

/-- The divided difference of a holomorphic function is jointly continuous. -/
theorem continuousOn_dslope {g : ℂ → ℂ} {W : Set ℂ} (ho : IsOpen W) (hg : DifferentiableOn ℂ g W) :
    ContinuousOn (fun p : ℂ × ℂ => dslope g p.1 p.2) (W ×ˢ W) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hzw : z = w
  · subst hzw
    have hA := hg.analyticAt (ho.mem_nhds hz)
    have hs : HasStrictDerivAt g (deriv g z) z := hA.hasStrictDerivAt
    have hd : ContinuousAt (fun p : ℂ × ℂ => deriv g p.1) (z, z) :=
      hA.deriv.continuousAt.comp continuousAt_fst
    rw [Metric.continuousAt_iff']
    intro ε hε
    have h1 := (hasStrictFDerivAt_iff_isLittleO.1 hs.hasStrictFDerivAt).bound (half_pos hε)
    have h2 := Metric.continuousAt_iff'.1 hd ε hε
    filter_upwards [h1, h2] with p h1 h2
    show dist (dslope g p.1 p.2) (dslope g z z) < ε
    rw [dslope_same]
    by_cases hp : p.1 = p.2
    · rw [← hp, dslope_same]; exact h2
    · rw [dslope_of_ne _ (Ne.symm hp), slope_def_field, dist_eq_norm]
      have h3 : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
      have h4 : (g p.2 - g p.1) / (p.2 - p.1) - deriv g z =
          (g p.1 - g p.2 - (p.1 - p.2) • deriv g z) / (p.1 - p.2) := by
        have h5 : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
        rw [smul_eq_mul]; field_simp; ring
      rw [h4, norm_div, div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hp))]
      have h6 := norm_pos_iff.2 (sub_ne_zero.2 hp)
      calc _ ≤ ε / 2 * ‖p.1 - p.2‖ := by simpa using h1
        _ < ε * ‖p.1 - p.2‖ := by nlinarith
  · have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.2 ≠ p.1 := by
      have : IsOpen {p : ℂ × ℂ | p.2 ≠ p.1} := isOpen_ne_fun continuous_snd continuous_fst
      exact this.mem_nhds (Ne.symm hzw)
    have e : (fun p : ℂ × ℂ => dslope g p.1 p.2) =ᶠ[𝓝 (z, w)]
        fun p => (g p.2 - g p.1) / (p.2 - p.1) := by
      filter_upwards [hne] with p hp
      rw [dslope_of_ne _ hp, slope_def_field]
    refine ContinuousAt.congr ?_ e.symm
    have c1 : ContinuousAt (fun p : ℂ × ℂ => g p.1) (z, w) :=
      ((hg z hz).differentiableAt (ho.mem_nhds hz)).continuousAt.comp continuousAt_fst
    have c2 : ContinuousAt (fun p : ℂ × ℂ => g p.2) (z, w) :=
      ((hg w hw).differentiableAt (ho.mem_nhds hw)).continuousAt.comp continuousAt_snd
    exact (c2.sub c1).div (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.2 (Ne.symm hzw))

theorem dslope_ne_zero {g : ℂ → ℂ} {W : Set ℂ} (ho : IsOpen W) (hg : DifferentiableOn ℂ g W)
    (hi : InjOn g W) {z w : ℂ} (hz : z ∈ W) (hw : w ∈ W) : dslope g z w ≠ 0 := by
  by_cases h : w = z
  · rw [h, dslope_same]; exact QuantumZipper.CA.deriv_ne_zero_of_injOn ho hg hi hz
  · rw [dslope_of_ne _ h, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun he => h (hi hw hz he)) (sub_ne_zero.2 h)

theorem dslope_symm (g : ℂ → ℂ) (z w : ℂ) : dslope g z w = dslope g w z := by
  by_cases h : w = z
  · rw [h]
  · rw [dslope_of_ne _ h, dslope_of_ne _ (Ne.symm h), slope_comm]

/-- **The symmetric continuous argument of the increments.** -/
theorem exists_pairLift {g : ℂ → ℂ} {W T : Set ℂ} (hW : Convex ℝ W) (ho : IsOpen W)
    (hne : W.Nonempty) (hWT : W ⊆ T) (hTW : T ⊆ closure W) (hg : DifferentiableOn ℂ g W)
    (hc : ContinuousOn g T) (hi : InjOn g T) : ∃ L : ℂ → ℂ → ℝ, PairLift T g L := by
  obtain ⟨ℓ, hℓ, he⟩ := exists_log_convex (hW.prod hW) (ho.prod ho) (hne.prod hne)
    (continuousOn_dslope ho hg)
    (fun p hp => dslope_ne_zero ho hg (hi.mono hWT) hp.1 hp.2)
  -- symmetry on the interior
  have hsym : ∀ p ∈ W ×ˢ W, ℓ p = ℓ p.swap := by
    intro p hp
    have hsw : MapsTo Prod.swap (W ×ˢ W) (W ×ˢ W) := fun q hq => ⟨hq.2, hq.1⟩
    have h1 := const_of_exp_one (hW.prod hW).isPreconnected (d := fun q => ℓ q - ℓ q.swap)
      (hℓ.sub (hℓ.comp continuous_swap.continuousOn hsw)) (fun q hq => by
        rw [Complex.exp_sub, he q hq, he _ (hsw hq)]
        show dslope g q.1 q.2 / dslope g q.2 q.1 = 1
        rw [dslope_symm g q.2 q.1, div_self (dslope_ne_zero ho hg (hi.mono hWT) hq.1 hq.2)]) hp
      (show (p.1, p.1) ∈ W ×ˢ W from ⟨hp.1, hp.1⟩)
    have h2 : ℓ (p.1, p.1) - ℓ (p.1, p.1).swap = 0 := sub_self _
    rw [h2] at h1
    exact sub_eq_zero.1 h1
  set S : Set (ℂ × ℂ) := {p | p.1 ∈ W ∧ p.2 ∈ W ∧ p.1 ≠ p.2} with hS
  set T' : Set (ℂ × ℂ) := {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2} with hT'
  have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hST : S ⊆ T' := fun p hp => ⟨hWT hp.1, hWT hp.2.1, hp.2.2⟩
  have hTS : T' ⊆ closure S := by
    intro p hp
    have h1 : p ∈ closure (W ×ˢ W) := by rw [closure_prod_eq]; exact ⟨hTW hp.1, hTW hp.2.1⟩
    rw [_root_.mem_closure_iff] at h1 ⊢
    intro o hoo hpo
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := h1 _ (hoo.inter hopen) ⟨hpo, hp.2.2⟩
    exact ⟨q, hq1, hq3.1, hq3.2, hq2⟩
  have hqc : ContinuousOn (fun p : ℂ × ℂ => (g p.2 - g p.1) / (p.2 - p.1)) T' :=
    ((hc.comp continuous_snd.continuousOn fun p hp => hp.2.1).sub
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)).div
      (continuous_snd.sub continuous_fst).continuousOn fun p hp => sub_ne_zero.2 hp.2.2.symm
  obtain ⟨m, hmc, hme, hmS⟩ := extend_log (ℓ := ℓ) hST hTS hqc (fun p hp =>
      div_ne_zero (sub_ne_zero.2 fun h => hp.2.2 (hi hp.2.1 hp.1 h).symm) (sub_ne_zero.2 hp.2.2.symm))
    (hℓ.mono fun p hp => ⟨hp.1, hp.2.1⟩) (fun p hp => by
      rw [he p ⟨hp.1, hp.2.1⟩, dslope_of_ne _ hp.2.2.symm, slope_def_field]) (by
      intro b hb U hU
      have hU' : U ∩ {p : ℂ × ℂ | p.1 ≠ p.2} ∈ 𝓝 b := inter_mem hU (hopen.mem_nhds hb.2.2)
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
      refine ⟨ball b ε, ball_mem_nhds b hε, hεU.trans inter_subset_left, ?_⟩
      have e : ball b ε ∩ S = ball b ε ∩ W ×ˢ W := by
        ext p
        exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, (hεU h.1).2⟩⟩
      rw [e]
      exact ((convex_ball b ε).inter (hW.prod hW)).isPreconnected)
  have hsymT : EqOn m (m ∘ Prod.swap) T' := by
    refine EqOn.of_subset_closure (fun p hp => ?_) hmc (hmc.comp continuous_swap.continuousOn
      fun p hp => ⟨hp.2.1, hp.1, hp.2.2.symm⟩) hST hTS
    rw [Function.comp_apply, hmS hp, hmS (show p.swap ∈ S from ⟨hp.2.1, hp.1, hp.2.2.symm⟩)]
    exact hsym p ⟨hp.1, hp.2.1⟩
  refine ⟨fun z w => (m (z, w)).im, Complex.continuous_im.comp_continuousOn hmc, ?_⟩
  intro z hz w hw hzw
  have hp : ((z, w) : ℂ × ℂ) ∈ T' := ⟨hz, hw, hzw⟩
  refine ⟨?_, congrArg Complex.im (hsymT hp)⟩
  have h1 := hme _ hp
  simp only at h1
  rw [← h1]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

end IGBlueprint.Lib.N29_5Fin
