import IGBlueprint.Lib.N45_1FinNorm
import IGBlueprint.Lib.N45_1FinDom
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N34_5FinRadB

/-! # Node 45.1: the clock

`RadStep` is applied to the path in the time `-exp (-t)`, which reaches the origin at the time zero. The charts come from the Riemann
map with the extension of Carathéodory, and strict monotonicity is the equality case of the lemma of Schwarz. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin InwardLift

variable {d : InwardLift}

theorem exists_chart (hd : d.valid) (t : ℝ) : ∃ s F, Chart (win (d.dom t)) s F := by
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended (spast_compact hd t) (spast_connected hd t) (spast_nontrivial t)
    (spast_locConn hd t) (dom_comp hd t)
  exact exists_norm hf (by rw [points_dom hd]; exact zero_dom hd t)

theorem time_spec (hd : d.valid) (t : ℝ) : ∃ F, Chart (win (d.dom t)) (d.time t) F := by
  obtain ⟨s, F, h⟩ := exists_chart hd t
  obtain ⟨G, hG⟩ : ∃ F, normalizedDisk (win (d.dom t)) (d.time t) F :=
    Classical.epsilon_spec (p := fun s => ∃ F, normalizedDisk (win (d.dom t)) s F) ⟨s, F, h.norm⟩
  rw [lvl_eq hG h.norm]; exact ⟨F, h⟩

/-- The path in a time which ends at zero. -/
def ended (d : InwardLift) (u : ℝ) : ℂ := if u < 0 then d.X (-Real.log (-u)) else (u : ℂ)

theorem ended_neg (d : InwardLift) {u : ℝ} (hu : u < 0) : ended d u = d.X (-Real.log (-u)) := by
  show (if _ then _ else _) = _; rw [ite_eq_left hu]

theorem ended_exp (d : InwardLift) (t : ℝ) : ended d (-Real.exp (-t)) = d.X t := by
  rw [ended_neg d (neg_neg_of_pos (Real.exp_pos _)), neg_neg, Real.log_exp, neg_neg]

theorem ended_image (d : InwardLift) (t : ℝ) : ended d '' Iic (-Real.exp (-t)) = d.X '' Iic t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h0 : u < 0 := lt_of_le_of_lt hu (neg_neg_of_pos (Real.exp_pos _))
    refine ⟨-Real.log (-u), ?_, (ended_neg d h0).symm⟩
    have h1 : Real.exp (-t) ≤ -u := by rw [mem_Iic] at hu; linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [mem_Iic]; linarith
  · rintro ⟨r, hr, rfl⟩
    refine ⟨-Real.exp (-r), ?_, ended_exp d r⟩
    rw [mem_Iic] at hr ⊢
    exact neg_le_neg (Real.exp_le_exp.2 (neg_le_neg hr))

theorem ended_inc (hd : d.valid) : Inc (ended d) 0 where
  cont := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have h1 : ContinuousAt (fun u => d.X (-Real.log (-u))) u :=
        hd.1.continuousAt.comp ((continuousAt_id.neg.log (by simpa using hu.ne)).neg)
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds hu] with v hv
      exact (ended_neg d hv).symm
    · have h0 : ended d 0 = 0 := by simp [ended]
      rw [ContinuousAt, h0]
      have h1 : Tendsto (ended d) (𝓝[<] 0) (𝓝 0) := by
        have h2 : Tendsto (fun u : ℝ => -Real.log (-u)) (𝓝[<] 0) atTop := by
          refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := (continuous_neg (G := ℝ)).tendsto 0
            rw [neg_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with v hv
            exact neg_pos.2 (show v < 0 from hv)
        refine (hd.2.2.1.comp h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact (ended_neg d hv).symm
      have h2 : Tendsto (ended d) (𝓝[≥] 0) (𝓝 0) := by
        have h3 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≥] 0) (𝓝 0) := by
          have := Complex.continuous_ofReal.tendsto 0
          rw [Complex.ofReal_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        show _ = if _ then _ else _
        rw [ite_eq_right (not_lt.2 hv)]
      rw [← nhdsLT_sup_nhdsGE]; exact h1.sup h2
    · refine Complex.continuous_ofReal.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hu] with v hv
      show _ = if _ then _ else _
      rw [ite_eq_right (not_lt.2 (le_of_lt hv))]
  bot := by
    have h1 : Tendsto (fun u : ℝ => -Real.log (-u)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop)
    have h2 : Tendsto d.X atBot (Bornology.cobounded ℂ) := by
      rw [SphereRiemann.cobounded_eq_coclosedCompact]
      have h3 := hd.2.1
      rw [show pole = (OnePoint.infty : Sph) from rfl] at h3
      rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      exact h3
    refine (h2.comp h1).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with u hu
    exact (ended_neg d hu).symm
  zero t := by
    refine ⟨fun h => ?_, fun h => by simp [h, ended]⟩
    by_cases ht : t < 0
    · rw [ended_neg d ht] at h; exact absurd h (hd.2.2.2.2.1 _).2
    · rw [ended, ite_eq_right ht] at h; exact_mod_cast h

/-- **The log conformal radius is a clock.** -/
theorem clockStep : ClockStep := by
  intro hR d hd
  obtain ⟨A, U, hA⟩ := hR _ _ (ended_inc hd)
  have hneg : ∀ t, -Real.exp (-t) < 0 := fun t => neg_neg_of_pos (Real.exp_pos _)
  have ht : ∀ t, d.time t = A (-Real.exp (-t)) := fun t => by
    obtain ⟨F, hF⟩ := time_spec hd t
    obtain ⟨G, hG⟩ := hA.chart (A (-Real.exp (-t)))
    have h1 : U (A (-Real.exp (-t))) = win (d.dom t) := by
      refine TopologicalSpace.Opens.ext ?_
      have h2 := hA.dom _ (hneg t)
      rw [Srv, ended_image] at h2
      exact h2.trans (points_dom hd t).symm
    rw [h1] at hG
    exact lvl_eq hF.norm hG
  have hmono : StrictMono d.time := fun a b hab => by
    obtain ⟨F, hF⟩ := time_spec hd a
    obtain ⟨G, hG⟩ := time_spec hd b
    have h1 := hd.2.2.2.2.2.1 a b hab
    have h2 := chart_mono hF.norm hG.norm (by rw [points_dom hd, points_dom hd]; exact h1.1)
    refine lt_of_le_of_ne h2.1 fun h3 => h1.2 ?_
    have h4 := h2.2 h3
    rwa [points_dom hd, points_dom hd] at h4
  have hcont : Continuous d.time := by
    have : d.time = fun t => A (-Real.exp (-t)) := funext ht
    rw [this]
    exact hA.cont.comp_continuous (by fun_prop) hneg
  have honto : Function.Surjective d.time := fun a => by
    obtain ⟨u, hu, h1⟩ : a ∈ A '' Iio 0 := by rw [hA.onto]; trivial
    refine ⟨-Real.log (-u), ?_⟩
    rw [ht, neg_neg, Real.exp_log (neg_pos.2 hu), neg_neg]; exact h1
  refine ⟨hmono, hcont, honto, fun s => ?_⟩
  obtain ⟨F, hF⟩ := time_spec hd (d.phys s)
  rw [show d.time (d.phys s) = s from Function.rightInverse_invFun honto s] at hF
  exact Classical.epsilon_spec (p := fun F => normalizedDisk (win (d.regionAt s)) s F ∧ ContinuousOn F (closure disc))
    ⟨F, hF.norm, hF.cont⟩

end IGBlueprint.Lib.N45_1Fin
