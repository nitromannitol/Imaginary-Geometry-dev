import IGBlueprint.Lib.N34_5FinRadA
import IGBlueprint.Lib.N34_5FinRadB

/-!
# Node 34.5, step `RadStep`

`radStep`: minus the logarithm of the conformal radius of the component of the origin is the clock. It is continuous from the left and
from the right by the kernel theorem, it is monotone and determines the domain by the lemma of Schwarz, and it is onto by Koebe.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexOrder
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos)

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

/-- **The clock.** -/
theorem radStep : RadStep := by
  intro γ b h
  have h1 : ∀ t, ∃ f, t < b → Nm (Srv γ t) f := fun t => by
    by_cases ht : t < b
    · obtain ⟨f, hf⟩ := exists_nm (srv_open h t) (srv_conn h ht) (srv_simply h ht) (srv_ne γ t) (srv_zero h ht)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨id, fun h => absurd h ht⟩
  choose f hf using h1
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Window, ∀ t, points (V t) = Srv γ t := ⟨fun t => ⟨Srv γ t, srv_open h t⟩, fun t => rfl⟩
  have hf' : ∀ t < b, Nm (points (V t)) (f t) := fun t ht => by rw [hV]; exact hf t ht
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun t => -Real.log ‖deriv (f t) 0‖ := ⟨_, rfl⟩
  have hC : ∀ t < b, normalizedDisk (V t) (A t) (atInfinity (f t)) := fun t ht => by rw [hA]; exact (hf' t ht).chart
  have hsub : ∀ {s t : ℝ}, s ≤ t → points (V t) ⊆ points (V s) := fun hst => by rw [hV, hV]; exact srv_mono γ hst
  have hmono : MonotoneOn A (Iio b) := fun s hs t ht hst => (chart_mono (hC s hs) (hC t ht) (hsub hst)).1
  have hdom : ∀ s < b, ∀ t < b, A s = A t → Srv γ s = Srv γ t := fun s hs t ht e => by
    rw [← hV, ← hV]
    rcases le_total s t with hst | hst
    · exact Subset.antisymm ((chart_mono (hC s hs) (hC t ht) (hsub hst)).2 e) (hsub hst)
    · exact Subset.antisymm (hsub hst) ((chart_mono (hC t ht) (hC s hs) (hsub hst)).2 e.symm)
  have hlim : ∀ t < b, ∀ u : ℕ → ℝ, Tendsto (fun n => deriv (f (u n)) 0) atTop (𝓝 (deriv (f t) 0)) →
      Tendsto (fun n => A (u n)) atTop (𝓝 (A t)) := fun t ht u hu => by
    rw [hA]
    exact (hu.norm.log (hf t ht).pos.ne').neg
  have hcont : ContinuousOn A (Iio b) := fun t ht => by
    refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
    · obtain ⟨u, hu, hul, hut⟩ := exists_seq_strictMono_tendsto t
      have hub : ∀ n, u n < b := fun n => (hul n).trans ht
      have h2 := (InteractingSLE.tendsto_deriv_of_antitone (G := fun n => Srv γ (u n)) (f := fun n => f (u n)) (g := f t) (w₀ := 0)
        (fun m n hmn => srv_mono γ (hu.monotone hmn)) (fun n => srv_open h _) (srv_ne γ _)
        (interior_maximal (subset_iInter fun n => srv_mono γ (hul n).le) (srv_open h t) (srv_zero h ht))
        (fun n => (hf _ (hub n)).1) (fun n => (hf _ (hub n)).2.1) (fun n => (hf _ (hub n)).2.2)
        (by rw [srv_left h ht hul hut]; exact (hf t ht).1) (hf t ht).2.1 (hf t ht).2.2).2
      obtain ⟨n, hn⟩ := ((hlim t ht u h2).eventually (lt_mem_nhds ha)).exists
      filter_upwards [Ioo_mem_nhds (hul n) ht] with s hs
      exact hn.trans_le (hmono (hub n) hs.2 hs.1.le)
    · obtain ⟨u, hu, hul, hut⟩ := exists_seq_strictAnti_tendsto' (mem_Iio.1 ht)
      have hU := srv_right h ht (fun n => (hul n).1) hut
      have h2 := (InteractingSLE.tendsto_deriv_of_monotone (G := fun n => Srv γ (u n)) (f := fun n => f (u n)) (g := f t) (w₀ := 0)
        (fun m n hmn => srv_mono γ (hu.antitone hmn)) (fun n => srv_open h _) (fun n => (srv_conn h (hul n).2).isPreconnected)
        (srv_zero h (hul 0).2) (by rw [hU]; exact srv_ne γ t)
        (fun n => (hf _ (hul n).2).1) (fun n => (hf _ (hul n).2).2.1) (fun n => (hf _ (hul n).2).2.2)
        (by rw [hU]; exact (hf t ht).1) (hf t ht).2.1 (hf t ht).2.2).2
      obtain ⟨n, hn⟩ := ((hlim t ht u h2).eventually (gt_mem_nhds ha)).exists
      filter_upwards [Iio_mem_nhds (hul n).1] with s hs
      exact (hmono (hs.trans (hul n).2) (hul n).2 (le_of_lt hs)).trans_lt hn
  have hlow : ∀ a, ∃ t < b, A t ≤ a := fun a => by
    have h2 : ∀ᶠ s in atBot, Real.exp (-a) < ‖γ s‖ := (tendsto_norm_cobounded_atTop.comp h.bot).eventually (eventually_gt_atTop _)
    obtain ⟨t, ht⟩ := eventually_atBot.1 (h2.and (eventually_lt_atBot b))
    refine ⟨t, (ht t le_rfl).2, ?_⟩
    have h3 : ball (0 : ℂ) (Real.exp (-a)) ⊆ Srv γ t := by
      refine (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self (Real.exp_pos _)) ?_
      rintro _ hz ⟨s, hs, rfl⟩
      exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 (ht s hs).1.le)
    have h4 := (hf t (ht t le_rfl).2).level_far (srv_ne γ t) (Real.exp_pos _) h3
    rw [Real.log_exp, neg_neg] at h4
    rw [hA]; exact h4
  have hhigh : ∀ a, ∃ t < b, a ≤ A t := fun a => by
    have hk := koebeCovConst_pos
    have h2 : ∀ᶠ s in 𝓝[<] b, ‖γ s‖ < koebeCovConst * Real.exp (-a) := by
      have h3 : Tendsto (fun s => ‖γ s‖) (𝓝[<] b) (𝓝 ‖γ b‖) := (h.cont.norm.tendsto b).mono_left nhdsWithin_le_nhds
      rw [(h.zero b).2 rfl, norm_zero] at h3
      exact h3.eventually (gt_mem_nhds (by positivity))
    obtain ⟨t, h3, ht⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨t, ht, ?_⟩
    have h4 := lt_of_mul_lt_mul_left (((hf t ht).level_near (srv_off γ le_rfl)).trans_lt h3) hk.le
    have h5 := (Real.log_lt_log (hf t ht).pos h4).le
    rw [Real.log_exp] at h5
    rw [hA]
    show a ≤ -Real.log ‖deriv (f t) 0‖
    linarith
  have honto : A '' Iio b = univ := eq_univ_of_forall fun a => by
    obtain ⟨s, hs, h2⟩ := hlow a
    obtain ⟨t, ht, h3⟩ := hhigh a
    exact isPreconnected_Iio.intermediate_value hs ht hcont ⟨h2, h3⟩
  have h2 : ∀ a, ∃ t < b, A t = a := fun a => by
    obtain ⟨t, ht, e⟩ : a ∈ A '' Iio b := by rw [honto]; trivial
    exact ⟨t, ht, e⟩
  choose τ hτ hτ' using h2
  refine ⟨A, fun a => V (τ a), hcont, hmono, honto, fun t ht => ?_, fun a => ⟨atInfinity (f (τ a)), ?_⟩⟩
  · rw [hV]; exact hdom _ (hτ _) t ht (hτ' _)
  · have h3 := hC (τ a) (hτ a)
    rwa [hτ'] at h3

end IGBlueprint.Lib.N34_5Fin
