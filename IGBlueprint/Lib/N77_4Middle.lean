import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N1_1Curve

/-! # 77.4, first half: the middle of a model path, read in the half plane

The first path is `A`, then the chart image of a chord `η`, then `D`. The middle of its lift is a continuous
lift of the chart along the chord, up to the first time the lift reaches the end of the middle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_4Middle

open IGBlueprint IGBlueprint.Lib

theorem middle_path {A D η X : Curve} {chart : SphereMap} (hf : ContinuousOn chart (closure half))
    (h1 : chart (pt 0) = A.finish) (h2 : chart pole = D.start) (hst : η.start = pt 0) (hfi : η.finish = pole)
    (htr : η.trace ⊆ closure half) (hX : X = (A.join (η.map chart)).join D) {a : Passage} (ha : a.line)
    (e : ℝ ≃o Ioo (0:ℝ) 1) (hrun : ∀ u, X.run (e u) = pt (Complex.exp (a.pos u))) {s t : ℝ} (hlt : s < t)
    (u1 : ∀ u ∈ Icc (0:ℝ) 1, X.run u = A.finish → u = e s)
    (u2 : ∀ u ∈ Icc (0:ℝ) 1, X.run u = D.start → u = e t) :
    ∃ (S : Set ℝ) (p g : ℝ → ℂ), S.OrdConnected ∧ 0 ∈ S ∧ S ⊆ Ici 0 ∧ ContinuousOn p S ∧ p 0 = 0 ∧
      (∀ v ∈ S, 0 ≤ (p v).im) ∧
      (∀ v ∈ S, ContinuousWithinAt (fun w => value (chart (pt w))) {w : ℂ | 0 ≤ w.im} (p v)) ∧
      ContinuousOn g S ∧ (∀ v ∈ S, Complex.exp (g v) = value (chart (pt (p v)))) ∧ g 0 = a.pos s ∧
      ∀ u ∈ Icc s t, a.pos u ∈ closure (g '' S) := by
  set β := η.map chart with hβ
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hηc := N5_2Fin.continuousOn_run η
  have hηm : MapsTo η.run (Icc 0 1) (closure half) := fun r hr => htr ⟨r, hr, rfl⟩
  have hFc : ContinuousOn (fun r => chart (η.run r)) (Icc 0 1) := hf.comp hηc hηm
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hFc
  have hβr : ∀ r ∈ Icc (0:ℝ) 1, β.run (ψ r) = chart (η.run r) := hψ.run
  have hη0 : η.run 0 = pt 0 := hst
  have hη1 : η.run 1 = pole := hfi
  have hβ0 : A.finish = β.start := by
    show A.finish = β.run 0
    rw [← hψ.toClk.zero, hβr 0 z0, hη0, h1]
  have hβ1 : β.finish = D.start := by
    show β.run 1 = D.start
    rw [← hψ.toClk.one, hβr 1 z1, hη1, h2]
  have hc := N77_4Stubs.continuousOn_three hβ0 hβ1
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  have hr := hφ.run
  rw [← N77_4Stubs.join_join hβ0 hβ1, ← hX] at hr
  set τ : ℝ → ℝ := fun r => (1 + ψ (projIcc 0 1 zero_le_one r)) / 3 with hτ
  have hpm : ∀ r : ℝ, (projIcc (0:ℝ) 1 zero_le_one r : ℝ) ∈ Icc (0:ℝ) 1 := fun r => (projIcc 0 1 zero_le_one r).2
  have hτm : ∀ r, τ r ∈ Icc (1/3 : ℝ) (2/3) := by
    intro r
    have := hψ.toClk.maps (hpm r)
    refine ⟨?_, ?_⟩ <;> simp only [hτ] <;> linarith [this.1, this.2]
  have hτI : ∀ r, τ r ∈ Icc (0:ℝ) 1 := fun r =>
    ⟨le_trans (by norm_num) (hτm r).1, (hτm r).2.trans (by norm_num)⟩
  have m1 : (1/3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m2 : (2/3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have v1 : N77_4Stubs.three A β D (1/3) = A.finish := by
    unfold N77_4Stubs.three
    rw [if_pos le_rfl, show (3:ℝ) * (1/3) = 1 by norm_num]
    rfl
  have v2 : N77_4Stubs.three A β D (2/3) = D.start := by
    unfold N77_4Stubs.three
    rw [if_neg (by norm_num), if_pos le_rfl, show (3:ℝ) * (2/3) - 1 = 1 by norm_num]
    exact hβ1
  have e1 : φ (1/3) = e s := u1 _ (hφ.maps m1) ((hr _ m1).trans v1)
  have e2 : φ (2/3) = e t := u2 _ (hφ.maps m2) ((hr _ m2).trans v2)
  have hmm : ∀ r, φ (τ r) ∈ Ioo (0:ℝ) 1 := by
    intro r
    have a1 := hφ.mono m1 (hτI r) (hτm r).1
    have a2 := hφ.mono (hτI r) m2 (hτm r).2
    rw [e1] at a1; rw [e2] at a2
    exact ⟨(e s).2.1.trans_le a1, a2.trans_lt (e t).2.2⟩
  set θ : ℝ → ℝ := fun r => e.symm ⟨φ (τ r), hmm r⟩ with hθ
  have eθ : ∀ r, (e (θ r) : ℝ) = φ (τ r) := fun r => by simp [hθ]
  have τc : Continuous τ := by
    have : Continuous fun r => ψ (projIcc (0:ℝ) 1 zero_le_one r) :=
      hψ.toClk.cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hpm
    exact (continuous_const.add this).div_const 3
  have θc : Continuous θ :=
    e.symm.continuous.comp ((hφ.toClk.cont.comp_continuous τc hτI).subtype_mk _)
  have val : ∀ r ∈ Icc (0:ℝ) 1, chart (η.run r) = pt (Complex.exp (a.pos (θ r))) := by
    intro r hr1
    have hp : (projIcc (0:ℝ) 1 zero_le_one r : ℝ) = r := by rw [projIcc_of_mem zero_le_one hr1]
    have hτr : τ r = (1 + ψ r) / 3 := by simp only [hτ, hp]
    have h3 : N77_4Stubs.three A β D (τ r) = β.run (ψ r) := by
      have hm := hψ.toClk.maps hr1
      rcases eq_or_lt_of_le hm.1 with h | h
      · rw [hτr, ← h, show (1 + (0:ℝ)) / 3 = 1/3 by norm_num, v1]
        exact hβ0
      unfold N77_4Stubs.three
      rw [if_neg (by rw [hτr]; linarith), if_pos (hτm r).2, hτr,
        show 3 * ((1 + ψ r) / 3) - 1 = ψ r by ring]
    rw [← hβr r hr1, ← h3, ← hr _ (hτI r), ← eθ r, hrun]
  have θ0 : θ 0 = s := by
    have : τ 0 = 1/3 := by
      simp only [hτ, projIcc_left, hψ.toClk.zero]; norm_num
    refine e.injective (Subtype.ext ?_)
    rw [eθ, this, e1]
  have θ1 : θ 1 = t := by
    have : τ 1 = 2/3 := by
      simp only [hτ, projIcc_right, hψ.toClk.one]; norm_num
    refine e.injective (Subtype.ext ?_)
    rw [eθ, this, e2]
  set Z : Set ℝ := Icc 0 1 ∩ θ ⁻¹' {t} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage θc)
  have hZn : Z.Nonempty := ⟨1, z1, θ1⟩
  have hZb : BddBelow Z := ⟨0, fun r hr => hr.1.1⟩
  set T := sInf Z with hT
  have hTZ : T ∈ Z := hZc.csInf_mem hZn hZb
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTZ.1.1 fun h => hlt.ne ?_
    rw [← θ0, h]; exact hTZ.2
  have hlow : ∀ r ∈ Ico 0 T, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨hr.1, hr.2.le.trans hTZ.1.2⟩
  have hfin : ∀ r ∈ Ico 0 T, ∃ z : ℂ, η.run r = pt z := by
    intro r hr1
    have hne : η.run r ≠ pole := by
      intro h
      have h3 : X.run (e (θ r)) = D.start := by
        rw [hrun, ← val r (hlow r hr1), h, h2]
      have h4 := u2 _ ⟨(e (θ r)).2.1.le, (e (θ r)).2.2.le⟩ h3
      have h5 : θ r = t := e.injective (Subtype.ext h4)
      exact hr1.2.not_ge (csInf_le hZb ⟨hlow r hr1, h5⟩)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨z, hz.symm⟩
  set p : ℝ → ℂ := fun r => value (η.run r) with hp
  have hpt : ∀ r ∈ Ico 0 T, pt (p r) = η.run r := by
    intro r hr1
    obtain ⟨z, hz⟩ := hfin r hr1
    simp only [hp, hz]
    rfl
  refine ⟨Ico 0 T, p, fun r => a.pos (θ r), ordConnected_Ico, ⟨le_rfl, hT0⟩, fun r hr1 => hr1.1,
    ?_, ?_, ?_, ?_, (ha.2.1.comp θc).continuousOn, ?_, congrArg a.pos θ0, ?_⟩
  · intro r hr1
    obtain ⟨z, hz⟩ := hfin r hr1
    have hv : ContinuousAt value (η.run r) := by rw [hz]; exact N1_1.continuousAt_value z
    exact hv.comp_continuousWithinAt ((hηc r (hlow r hr1)).mono fun x hx => hlow x hx)
  · simp only [hp, hη0]
    rfl
  · intro r hr1
    have h := hηm (hlow r hr1)
    rw [← hpt r hr1] at h
    exact N1_1.mem_closure_half h
  · intro r hr1
    have hm : MapsTo pt {w : ℂ | 0 ≤ w.im} (closure half) := fun w hw => N14_1.mem_closure_half_of_im hw
    have hmem : pt (p r) ∈ closure half := hpt r hr1 ▸ hηm (hlow r hr1)
    have hc1 : ContinuousWithinAt (fun w => chart (pt w)) {w : ℂ | 0 ≤ w.im} (p r) :=
      (hf _ hmem).comp N1_1.continuous_pt.continuousWithinAt hm
    have hv : ContinuousAt value (chart (pt (p r))) := by
      rw [hpt r hr1, val r (hlow r hr1)]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => chart (pt w)) hv hc1
  · intro r hr1
    show Complex.exp (a.pos (θ r)) = value (chart (pt (p r)))
    rw [hpt r hr1, val r (hlow r hr1)]
    rfl
  · intro u hu
    have hiv := intermediate_value_Icc hT0.le θc.continuousOn
    rw [θ0, show θ T = t from hTZ.2] at hiv
    obtain ⟨r, hr1, rfl⟩ := hiv hu
    have hcl : r ∈ closure (Ico 0 T) := by rwa [closure_Ico hT0.ne]
    exact image_closure_subset_closure_image (ha.2.1.comp θc) (mem_image_of_mem _ hcl)

end IGBlueprint.Lib.N77_4Middle
