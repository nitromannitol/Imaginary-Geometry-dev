import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra

set_option autoImplicit false

/-! 9.3/41. The exposed wall has boundedly many breaks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

set_option maxHeartbeats 1600000 in
theorem ExposedBreaks {p : Pass} (hp : p.good) {N : ℕ}
    (ht : ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), m ≤ N ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m, ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay) ∨
       (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), p.arc.run t ∈ p.side.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), p.data.val |(value (p.arc.run t')).re| = v))) :
    ∃ (m : ℕ) (b : Fin m → ℝ), m ≤ N ∧
      ∀ r > 0, r ∉ Set.range b → ∀ᶠ t in 𝓝 r, p.exposed t = p.exposed r := by
  classical
  obtain ⟨m, τ, hmN, hτm, hτ0, hτ1, hpieces⟩ := ht
  have hsimp : p.arc.Simple := hp.2.2.1
  have hss : p.side.sign * p.side.sign = 1 := by cases p.side <;> norm_num [Side.sign]
  have hq : p.retained.ofChord p.arc := hp.2.2.2.2.1
  have hbank : bank p.retained.chart p.side = p.arc.openTrace :=
    N7_3Geometry.retained_bank hsimp hp.2.1 hp.2.2.2.1
  let θ : ℝ → ℝ := fun r => p.arc.firstTime {p.retained.chart (realPt (p.side.sign * r))}
  have hθ_mem : ∀ r > 0, θ r ∈ Ioo (0 : ℝ) 1 ∧
      p.arc.run (θ r) = p.retained.chart (realPt (p.side.sign * r)) := by
    intro r hr
    have hsr : p.side.sign * r ∈ p.side.ray := by
      show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, hss, one_mul]; exact hr
    have hmem : p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.openTrace :=
      hbank ▸ ⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩
    obtain ⟨t, ht, htr⟩ := hmem
    have hft : θ r = t := by
      obtain ⟨hu, he⟩ := N17_2Step.firstTime_spec
        (show p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.trace from
          ⟨t, ⟨ht.1.le, ht.2.le⟩, htr⟩)
      exact hsimp hu ⟨ht.1.le, ht.2.le⟩ (he.trans htr.symm)
    exact ⟨hft ▸ ht, hft ▸ htr⟩
  have hθ_inj : InjOn θ (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (hθ_mem r₁ hr₁).2
    have h2 := (hθ_mem r₂ hr₂).2
    rw [heq] at h1
    have hinj := hq.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _)
      (h1.symm.trans h2)
    have hreal := Complex.ofReal_injective (OnePoint.coe_injective hinj)
    have hmul := congrArg (fun x => p.side.sign * x) hreal
    simpa only [← mul_assoc, hss, one_mul] using hmul
  have hθ_cont : ContinuousOn θ (Ioi (0 : ℝ)) := by
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K_out : Set ℝ := Icc (0 : ℝ) 1 \ Metric.ball (θ r) ε
    have hK_comp : IsCompact K_out := isCompact_Icc.diff Metric.isOpen_ball
    have hImg_cl : IsClosed (p.arc.run '' K_out) :=
      (hK_comp.image_of_continuousOn (N17_2Window.continuous_run p.arc).continuousOn).isClosed
    have hnot : p.retained.chart (realPt (p.side.sign * r)) ∉ p.arc.run '' K_out := by
      rintro ⟨u, huK, hur⟩
      have heq := hsimp huK.1 ⟨(hθ_mem r hr).1.1.le, (hθ_mem r hr).1.2.le⟩ (hur.trans (hθ_mem r hr).2.symm)
      rw [heq] at huK; exact huK.2 (Metric.mem_ball_self hε)
    have hchart_cont : ContinuousOn (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) (Ioi (0 : ℝ)) :=
      hq.2.2.2.2.1.1.1.2.comp (N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn
        fun a _ => N4_5J.realPt_mem_closure _
    have hpre := (hchart_cont r hr).preimage_mem_nhdsWithin (hImg_cl.isOpen_compl.mem_nhds hnot)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    refine ⟨δ, hδ, fun a ha0 had => ?_⟩
    have hnot_in := hball ⟨had, ha0⟩
    by_contra hge
    exact hnot_in ⟨θ a, ⟨⟨(hθ_mem a ha0).1.1.le, (hθ_mem a ha0).1.2.le⟩, hge⟩, (hθ_mem a ha0).2⟩
  let b : Fin m → ℝ := fun i =>
    if h : ∃ r : ℝ, 0 < r ∧ θ r = τ i.castSucc then h.choose else 0
  refine ⟨m, b, hmN, fun r hr hrb => ?_⟩
  have hθr := hθ_mem r hr
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : (Fin.last m) = 0 := Fin.ext (by simp [h])
      rw [this, hτ0] at hτ1
      exact zero_ne_one hτ1
    · exact h
  have hne : ∀ i : Fin m, τ i.castSucc ≠ θ r := by
    intro i hi
    have hex : ∃ r' : ℝ, 0 < r' ∧ θ r' = τ i.castSucc := ⟨r, hr, hi.symm⟩
    have hbi : b i = hex.choose := dif_pos hex
    have : hex.choose = r :=
      hθ_inj hex.choose_spec.1 hr (hex.choose_spec.2.trans hi)
    exact hrb ⟨i, hbi.trans this⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun i => τ i.castSucc ≤ θ r)
  have hS : S.Nonempty := by
    refine ⟨⟨0, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have : (⟨0, hm⟩ : Fin m).castSucc = 0 := Fin.ext rfl
    rw [this, hτ0]; exact hθr.1.1.le
  set i := S.max' hS with hi
  have hil : τ i.castSucc < θ r :=
    lt_of_le_of_ne (Finset.mem_filter.1 (S.max'_mem hS)).2 (hne i)
  have hir : θ r < τ i.succ := by
    by_contra hge
    push Not at hge
    by_cases hlast : i.1 + 1 < m
    · have hj : (⟨i.1+1, hlast⟩ : Fin m) ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have : (⟨i.1+1, hlast⟩ : Fin m).castSucc = i.succ := Fin.ext rfl
          rw [this]; exact hge⟩
      have := S.le_max' _ hj
      rw [← hi] at this
      exact absurd (Fin.le_def.1 this) (by simp)
    · have : i.succ = Fin.last m := Fin.ext (by have := i.2; simp; omega)
      rw [this, hτ1] at hge
      exact absurd hθr.1.2 (not_lt.2 hge)
  have hopen : ∀ᶠ t in 𝓝 r, 0 < t ∧ θ t ∈ Ioo (τ i.castSucc) (τ i.succ) := by
    refine Filter.Eventually.and (lt_mem_nhds hr) ?_
    exact (hθ_cont.continuousAt (Ioi_mem_nhds hr)).preimage_mem_nhds (Ioo_mem_nhds hil hir)
  rcases hpieces i with hact | hcon
  · have hzero : ∀ t : ℝ, 0 < t → θ t ∈ Ioo (τ i.castSucc) (τ i.succ) → p.exposed t = 0 := by
      intro t ht0 htc
      unfold Pass.exposed
      rw [if_neg]
      intro horig
      apply hact (θ t) htc
      have horig' : ∀ᶠ a in 𝓝 t,
          p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay ∧ 0 < a :=
        Filter.Eventually.and horig (lt_mem_nhds ht0)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 horig'
      let t₁ := t - δ/2
      let t₂ := t + δ/2
      have hin : ∀ a ∈ Icc t₁ t₂,
          p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay ∧ 0 < a := by
        intro a ha
        apply hball
        rw [Real.dist_eq, abs_lt]
        have h1 : t - δ/2 ≤ a := ha.1
        have h2 : a ≤ t + δ/2 := ha.2
        constructor <;> linarith
      have h12 : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith
      have hsub : Icc t₁ t₂ ⊆ Ioi (0:ℝ) := fun a ha => (hin a ha).2
      have ht_in : t ∈ Icc t₁ t₂ := by
        constructor <;> dsimp only [t₁, t₂] <;> linarith
      have h1mem : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, h12⟩
      have h2mem : t₂ ∈ Icc t₁ t₂ := ⟨h12, le_rfl⟩
      have h1t : t₁ < t := by dsimp only [t₁]; linarith
      have ht2 : t < t₂ := by dsimp only [t₂]; linarith
      have hbetween : θ t ∈ Ioo (min (θ t₁) (θ t₂)) (max (θ t₁) (θ t₂)) := by
        rcases ContinuousOn.strictMonoOn_of_injOn_Icc' h12 (hθ_cont.mono hsub)
            (hθ_inj.mono hsub) with h | h
        · have a := h h1mem ht_in h1t
          have c := h ht_in h2mem ht2
          exact ⟨lt_of_le_of_lt (min_le_left _ _) a, lt_of_lt_of_le c (le_max_right _ _)⟩
        · have a := h h1mem ht_in h1t
          have c := h ht_in h2mem ht2
          exact ⟨lt_of_le_of_lt (min_le_right _ _) c, lt_of_lt_of_le a (le_max_left _ _)⟩
      filter_upwards [Ioo_mem_nhds hbetween.1 hbetween.2] with w hw
      have hw' : w ∈ uIcc (θ t₁) (θ t₂) := ⟨hw.1.le, hw.2.le⟩
      have hcont' : ContinuousOn θ (uIcc t₁ t₂) := by
        rw [uIcc_of_le h12]; exact hθ_cont.mono hsub
      obtain ⟨a, ha, haw⟩ := intermediate_value_uIcc hcont' hw'
      rw [uIcc_of_le h12] at ha
      rw [← haw, (hθ_mem a (hin a ha).2).2]
      exact (hin a ha).1
    filter_upwards [hopen] with t ht
    rw [hzero t ht.1 ht.2, hzero r hr ⟨hil, hir⟩]
  · obtain ⟨_, v, _, hv⟩ := hcon (θ r) ⟨hil, hir⟩
    have hval : ∀ t : ℝ, 0 < t → θ t ∈ Ioo (τ i.castSucc) (τ i.succ) →
        (∀ᶠ a in 𝓝 t, 0 < a ∧ θ a ∈ Ioo (τ i.castSucc) (τ i.succ)) → p.exposed t = v := by
      intro t ht0 htc hnear
      have horig : p.original t := by
        refine hnear.mono fun a ha => ?_
        rw [← (hθ_mem a ha.1).2]
        exact (hcon (θ a) ha.2).1
      unfold Pass.exposed
      rw [if_pos horig]
      unfold Pocket.atReal
      rw [← (hθ_mem t ht0).2]
      exact hv (θ t) htc
    filter_upwards [hopen, hopen.eventually_nhds] with t ht hnear
    rw [hval t ht.1 ht.2 hnear, hval r hr ⟨hil, hir⟩ hopen]

end IGBlueprint.Lib.N9_3
