import IGBlueprint.Lib.N72_5FinSid
import IGBlueprint.Lib.N47_2FinLawEsc
import IGBlueprint.Lib.N47_2FinLawPal

/-!
# Node 72.5, the walks: the secants

`secants`: the secants of the image of the end of a walk are those of the walk plus the turn of the chart; both are normalised at the ends,
and near a common point the difference is the argument of the derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped ComplexConjugate NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N47_2FinLaw (Path01 br ar0 ar0_mem br_far br_zero walk_sec path01_of argMul inv_cont vl)

/-- The secants of a chord from the origin to the pole. -/
theorem chord_sec {R : Curve} (hs : R.Simple) (hh : halfChord R) : ∃ β, SecantLift R β ∧
    ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), β s t ∈ Icc (-(1 / 2)) (π + 1 / 2) := by
  obtain ⟨hW, h0, hinf, -⟩ := path01_of hs hh
  obtain ⟨β, h1, h2⟩ := walk_sec hW
  have h3 : ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), β s t ∈ Icc (-(1 / 2)) (π + 1 / 2) := fun s hs => by
    filter_upwards [hinf.eventually (br_far hs.1 (hW.seg hs.2) (show (0 : ℝ) < 1 / 2 by norm_num)), Ioo_mem_nhdsLT hs.2] with t h5 h6
    rw [h2 s t hs.1 h6.1 h6.2]
    have h7 := ar0_mem (w := vl R t - vl R 0) (by rw [Complex.sub_im, hW.zero, sub_zero]; exact hW.up t ⟨hs.1.trans h6.1.le, h6.2⟩)
    have h9 := abs_lt.1 h5
    constructor <;> linarith [h7.1, h7.2, h9.1, h9.2]
  refine ⟨β, ⟨h1, fun _ t ht => ?_, fun _ s hs => ?_⟩, h3⟩
  · rw [h2 0 t le_rfl ht.1 ht.2, br_zero]
    exact ar0_mem (by rw [Complex.sub_im, hW.zero, sub_zero]; exact hW.up t ⟨ht.1.le, ht.2⟩)
  · filter_upwards [h3 s hs] with t ht
    have hp := Real.pi_gt_three
    constructor <;> linarith [ht.1, ht.2]

variable {ℓ : ℂ → ℂ} {r : ℝ}

/-- **The secants of the image of an end.** -/
theorem secants (hl : Slt r ℓ) {x : ℝ} {R B : Curve} {c : ℝ} {γ : ℝ → ℝ} (hs : R.Simple) (hh : halfChord R) (hT : Tl R B c (fc ℓ x) γ)
    (hin : ∀ o ∈ Icc c 1, ‖mE (fr x (R.run o))‖ < 1) {A : ℂ × ℂ → ℝ} (hA : ContinuousOn A (ball 0 1 ×ˢ ball 0 1))
    (hA1 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ' ≠ 0 → ζ ≠ ζ' →
      ArgOf (A (ζ, ζ')) ((-Complex.I / ℓ ζ' - -Complex.I / ℓ ζ) / (-(sE ζ')⁻¹ - -(sE ζ)⁻¹)))
    (hA2 : ∀ ζ, A (ζ, 0) = 0) :
    ∀ q ∈ Ico c 1, ∀ w ∈ Ioc q 1, Calibrated (fc ℓ x) (fun y => A (zt x y, zt x y)) B R (Ioo (γ q) (γ w)) (Ioo q w) := by
  obtain ⟨β, hβ, hβ1⟩ := chord_sec hs hh
  have hRc : R.trace ⊆ closure half := hh.2.2
  have hRm : ∀ o ∈ Icc c 1, R.run o ∈ closure half := fun o ho => hRc ⟨o, ⟨hT.mem.1.trans ho.1, ho.2⟩, rfl⟩
  have hc1 := hT.mem.2
  -- the points
  set Z : ℝ → ℂ := fun o => mE (fr x (R.run o)) with hZ
  have hZc : ContinuousOn Z (Icc c 1) := mE_cont.comp ((turn_fr x).cont.comp (N17_2Window.continuous_run R)).continuousOn fun o ho => (turn_fr x).maps' (hRm o ho)
  have hZb : ∀ o ∈ Icc c 1, Z o ∈ ball (0 : ℂ) 1 := fun o ho => mem_ball_zero_iff.2 (hin o ho)
  have hZ1 : Z 1 = 0 := by
    have h1 : R.run 1 = pole := hh.2.1
    show mE (exchange (translate (x : ℂ) (R.run 1))) = 0
    rw [h1]
    show mE (exchange pole) = 0
    rw [N59_2Fin.exchange_pole]
    have h2 : kE 0 = pt 0 := by unfold kE; rw [ite_eq_right Complex.I_ne_zero.symm, sE_eq, zero_div]
    rw [← h2]; exact mE_kE ⟨le_rfl, by simp⟩
  -- the finite points
  have hW : ∀ o ∈ Ico c 1, ∃ z : ℂ, 0 ≤ z.im ∧ R.run o = pt z ∧ Z o = zt x z := fun o ho => by
    have hoI : o ∈ unitInterval := ⟨hT.mem.1.trans ho.1, ho.2.le⟩
    rcases N5_3Fin.closed_half_cases (hRm o ⟨ho.1, ho.2.le⟩) with h2 | ⟨z, hz, h2⟩
    · exact absurd (hs hoI ⟨zero_le_one, le_rfl⟩ (h2.trans (show R.run 1 = pole from hh.2.1).symm)) ho.2.ne
    · refine ⟨z, hz, h2, ?_⟩
      show mE (fr x (R.run o)) = _
      rw [h2]; rfl
  -- the clock
  have hγc := hT.cont
  have him : γ '' Icc c 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨o, ho, rfl⟩
      rw [← hT.zero, ← hT.one]
      exact ⟨hT.mono.monotoneOn ⟨le_rfl, hc1.le⟩ ho ho.1, hT.mono.monotoneOn ho ⟨hc1.le, le_rfl⟩ ho.2⟩
    · have := intermediate_value_Icc hc1.le hγc
      rwa [hT.zero, hT.one] at this
  set τ := Function.invFunOn γ (Icc c 1) with hτ
  have hτc : ContinuousOn τ (Icc 0 1) := by rw [← him]; exact inv_cont isCompact_Icc hγc hT.mono.injOn
  have hτm : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc c 1 ∧ γ (τ s) = s := fun s hs => by
    rw [← him] at hs; exact ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩
  have hτγ : ∀ o ∈ Icc c 1, τ (γ o) = o := fun o ho => hT.mono.injOn.leftInvOn_invFunOn ho
  have hτlt : ∀ {s s'}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → s < s' → τ s < τ s' := fun {s s'} h h' hlt => by
    rw [← hT.mono.lt_iff_lt (hτm s h).1 (hτm s' h').1, (hτm s h).2, (hτm s' h').2]; exact hlt
  have hτ1 : τ 1 = 1 := by have := hτγ 1 ⟨hc1.le, le_rfl⟩; rwa [hT.one] at this
  have hτI : ∀ s ∈ Ico (0 : ℝ) 1, τ s ∈ Ico c 1 := fun s hs => ⟨(hτm s ⟨hs.1, hs.2.le⟩).1.1, by
    have := hτlt ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2; rwa [hτ1] at this⟩
  -- the two values
  have hval : ∀ s ∈ Ico (0 : ℝ) 1, value (B.run s) = -Complex.I / ℓ (Z (τ s)) ∧ value (R.run (τ s)) = -(sE (Z (τ s)))⁻¹ - x ∧ Z (τ s) ≠ 0 := fun s hs => by
    have h1 := hτI s hs
    obtain ⟨z, hz, h2, h3⟩ := hW _ h1
    have h4 : ‖zt x z‖ < 1 := by rw [← h3]; exact hin _ ⟨h1.1, h1.2.le⟩
    refine ⟨?_, ?_, by rw [h3]; exact zt_ne hz⟩
    · conv_lhs => rw [← (hτm s ⟨hs.1, hs.2.le⟩).2, hT.run _ ⟨h1.1, h1.2.le⟩, h2, hl.fc_pt x hz h4]
      rw [h3]; rfl
    · rw [h2, h3]; exact zt_inv hz h4
  have hdom : ∀ {a b : ℝ}, (a, b) ∈ secantDomain (Ico (0 : ℝ) 1) → (τ a, τ b) ∈ secantDomain (Ico (0 : ℝ) 1) := fun {a b} h =>
    ⟨⟨hT.mem.1.trans (hτI a h.1).1, (hτI a h.1).2⟩, ⟨hT.mem.1.trans (hτI b h.2.1).1, (hτI b h.2.1).2⟩,
      hτlt ⟨h.1.1, h.1.2.le⟩ ⟨h.2.1.1, h.2.1.2.le⟩ h.2.2⟩
  have hZt : ∀ s ∈ Ico (0 : ℝ) 1, Z (τ s) ∈ ball (0 : ℂ) 1 := fun s hs => hZb _ ⟨(hτI s hs).1, (hτI s hs).2.le⟩
  have hZτ : ContinuousOn (fun s => Z (τ s)) (Icc 0 1) := hZc.comp hτc fun s hs => (hτm s hs).1
  set α : ℝ → ℝ → ℝ := fun s s' => A (Z (τ s), Z (τ s')) + β (τ s) (τ s') with hα
  have hαl : SecantLift B α := by
    refine ⟨⟨?_, fun q hq => ?_⟩, fun h => ?_, fun _ s hs => ?_⟩
    · have c1 : ContinuousOn (fun q : ℝ × ℝ => (Z (τ q.1), Z (τ q.2))) (secantDomain (Ico (0 : ℝ) 1)) :=
        (hZτ.comp continuousOn_fst fun q hq => ⟨hq.1.1, hq.1.2.le⟩).prodMk (hZτ.comp continuousOn_snd fun q hq => ⟨hq.2.1.1, hq.2.1.2.le⟩)
      have c2 : ContinuousOn (fun q : ℝ × ℝ => (τ q.1, τ q.2)) (secantDomain (Ico (0 : ℝ) 1)) :=
        (hτc.comp continuousOn_fst fun q hq => ⟨hq.1.1, hq.1.2.le⟩).prodMk (hτc.comp continuousOn_snd fun q hq => ⟨hq.2.1.1, hq.2.1.2.le⟩)
      exact (hA.comp c1 fun q hq => ⟨hZt _ hq.1, hZt _ hq.2.1⟩).add (hβ.1.1.comp c2 fun q hq => hdom hq)
    · obtain ⟨a1, a2, a3⟩ := hval _ hq.1
      obtain ⟨b1, b2, b3⟩ := hval _ hq.2.1
      have h1 := hβ.1.2 _ (hdom hq)
      simp only at h1
      have h2 : Z (τ q.1) ≠ Z (τ q.2) := fun e => h1.1 (by rw [a2, b2, e, sub_self])
      have h3 := argMul (hA1 _ (hZt _ hq.1) _ (hZt _ hq.2.1) a3 b3 h2) h1
      show ArgOf (α q.1 q.2) (value (B.run q.2) - value (B.run q.1))
      rw [a1, b1]
      convert h3 using 1
      rw [a2, b2] at h1 ⊢
      rw [show -(sE (Z (τ q.2)))⁻¹ - (x : ℂ) - (-(sE (Z (τ q.1)))⁻¹ - x) = -(sE (Z (τ q.2)))⁻¹ - -(sE (Z (τ q.1)))⁻¹ by ring] at h1 ⊢
      rw [div_mul_cancel₀ _ h1.1]
    · exfalso
      have h1 := hT.run c ⟨le_rfl, hc1.le⟩
      rw [hT.zero] at h1
      exact cv_nz _ (h1.symm.trans h)
    · have hτs := hτI s hs
      have h1 : Tendsto τ (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
        have h2 : Tendsto τ (𝓝[<] (1 : ℝ)) (𝓝 1) := by
          have := hτc 1 ⟨zero_le_one, le_rfl⟩
          rw [ContinuousWithinAt, hτ1] at this
          exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)) Ioo_subset_Icc_self))
        refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht using (hτI t ⟨ht.1.le, ht.2⟩).2
      have h2 : Tendsto (fun t => A (Z (τ s), Z (τ t))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have h3 : ContinuousAt A (Z (τ s), 0) := hA.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hZt s hs, mem_ball_self one_pos⟩)
        rw [ContinuousAt, hA2] at h3
        have h4 : Tendsto (fun t => Z (τ t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have := hZτ 1 ⟨zero_le_one, le_rfl⟩
          rw [ContinuousWithinAt, hτ1, hZ1] at this
          exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)) Ioo_subset_Icc_self))
        exact h3.comp (tendsto_const_nhds.prodMk_nhds h4)
      filter_upwards [h2.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)),
        h1.eventually (hβ1 (τ s) ⟨hT.mem.1.trans hτs.1, hτs.2⟩)] with t h5 h6
      rw [Real.dist_eq, sub_zero] at h5
      have h7 := abs_lt.1 h5
      have hp := Real.pi_gt_three
      show A _ + β _ _ ∈ _
      constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  intro q hq w hw
  have hqI : q ∈ Icc c 1 := ⟨hq.1, hq.2.le⟩
  have hwI : w ∈ Icc c 1 := ⟨hq.1.trans hw.1.le, hw.2⟩
  obtain ⟨v, hv⟩ := exists_between hw.1
  have hvo : v ∈ Ioo c 1 := ⟨hq.1.trans_lt hv.1, hv.2.trans_le hw.2⟩
  have hvI : v ∈ Icc c 1 := ⟨hvo.1.le, hvo.2.le⟩
  have ht0 : γ v ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← hT.zero]; exact hT.mono ⟨le_rfl, hc1.le⟩ hvI hvo.1, by rw [← hT.one]; exact hT.mono hvI ⟨hc1.le, le_rfl⟩ hvo.2⟩
  refine ⟨α, β, hαl, hβ, γ v, ⟨hT.mono hqI hvI hv.1, hT.mono hvI hwI hv.2⟩, v, hv, (hT.run v hvI).symm, fun ε hε => ?_⟩
  obtain ⟨z₀, hz₀, h1, h2⟩ := hW v ⟨hvI.1, hvo.2⟩
  have hAc : ContinuousAt A (Z v, Z v) := hA.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hZb v hvI, hZb v hvI⟩)
  obtain ⟨η, hη, h3⟩ := Metric.continuousAt_iff.1 hAc (ε / 2) (half_pos hε)
  have hZv : ContinuousAt Z v := hZc.continuousAt (Icc_mem_nhds hvo.1 hvo.2)
  obtain ⟨δ₁, hδ₁, h4⟩ := Metric.continuousAt_iff.1 hZv η hη
  obtain ⟨δ₂, hδ₂, h5⟩ := Metric.continuousWithinAt_iff.1 (zt_cont (x := x) z₀ hz₀) η hη
  obtain ⟨δ₃, hδ₃, h6⟩ := Metric.isOpen_iff.1 isOpen_Ioo v hvo
  obtain ⟨δ₄, hδ₄, h7⟩ := Metric.isOpen_iff.1 isOpen_Ioo (γ v) ht0
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun s hsv s' hs' o ho o' ho' e1 e2 z hz hzd => ?_⟩
  have m1 := (min_le_left (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_left _ _)
  have m2 := (min_le_left (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_right _ _)
  have m3 := (min_le_right (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_left _ _)
  have m4 := (min_le_right (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_right _ _)
  set δ := min (min δ₁ δ₂) (min δ₃ δ₄) with hδ
  have near : ∀ {u u' : ℝ}, u' ∈ Ioo (u - δ) (u + δ) → dist u' u < δ := fun {u u'} h => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]
  have ho2 : o' ∈ Ioo (v - δ) (v + δ) := ⟨ho.1.trans ho'.1, ho'.2⟩
  have hs2 : s' ∈ Ioo (γ v - δ) (γ v + δ) := ⟨hsv.1.trans hs'.1, hs'.2⟩
  have same : ∀ {u o : ℝ}, dist u (γ v) < δ → dist o v < δ → fc ℓ x (R.run o) = B.run u → τ u = o := fun {u o} hu ho e => by
    have a1 := h7 (Metric.mem_ball.2 (hu.trans_le m4))
    have a2 := h6 (Metric.mem_ball.2 (ho.trans_le m3))
    have a3 := hτm u ⟨a1.1.le, a1.2.le⟩
    have a4 : B.run u = fc ℓ x (R.run (τ u)) := by rw [← hT.run _ a3.1, a3.2]
    have a5 := hl.fc_inj x (hRm o ⟨a2.1.le, a2.2.le⟩) (hRm _ a3.1) (e.trans a4)
    exact (hs ⟨hT.mem.1.trans a2.1.le, a2.2.le⟩ ⟨hT.mem.1.trans a3.1.1, a3.1.2⟩ a5).symm
  have k1 := same (near hsv) (near ho) e1
  have k2 := same (near hs2) (near ho2) e2
  have k3 : |A (Z o, Z o') - A (Z v, Z v)| < ε / 2 := by
    have := h3 (x := (Z o, Z o')) (by rw [Prod.dist_eq]; exact max_lt (h4 ((near ho).trans_le m1)) (h4 ((near ho2).trans_le m1)))
    rwa [Real.dist_eq] at this
  have k4 : |A (zt x z, zt x z) - A (Z v, Z v)| < ε / 2 := by
    have h8 : dist (zt x z) (Z v) < η := by
      rw [h2]; refine h5 (show 0 ≤ z.im from le_of_lt hz) ?_
      rw [h1] at hzd
      rw [dist_eq_norm]; exact hzd.trans_le m2
    have := h3 (x := (zt x z, zt x z)) (by rw [Prod.dist_eq]; exact max_lt h8 h8)
    rwa [Real.dist_eq] at this
  show |A (Z (τ s), Z (τ s')) + β (τ s) (τ s') - β o o' - A (zt x z, zt x z)| < ε
  rw [k1, k2]
  rw [abs_lt] at k3 k4 ⊢
  constructor <;> linarith [k3.1, k3.2, k4.1, k4.2]

end IGBlueprint.Lib.N72_5Fin
