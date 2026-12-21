import IGBlueprint.Lib.N3_2ActualColumnSeedChart
import IGBlueprint.Lib.N3_2CombinedTraceFilling

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- The actual tilted column's target-normalized driver generates
the physical image of the original protected source trace, with its
genuine combined capacity parameter. This explicitly includes the
seed value and the endpoint of the stopped trace. -/
theorem actual_column_trace {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) {η : ℝ→ℂ}
    (hη0 : η 0=0) (hηc : ContinuousOn η (Icc 0 S))
    (hηH : ∀ t∈Ioc 0 S,η t∈H)
    (hηfill : ∀ t∈Icc 0 S,IsFilling (fwdHull W₁ t) (η '' Icc 0 t)) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let φ := frzChart W₂ y
    let c t := intermediateCornerAt W₁ U a V₁ φ (V₂ y) (W₂ y) t
    let A t := (c t).A
    let J t := (c t).A1
    let O t := (c t).O
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let v t := (α t*J t/(O t-A t)^2)^2
    let D t := β t+α t/(O t-A t)
    let M t (z : ℂ) := (β t:ℂ)+(α t:ℂ)/((O t:ℂ)-z)
    let E t := M 0 (φ (η t))
    ∃ W : ℝ→ℝ,Continuous W ∧ W 0=0 ∧
      (∀ t∈Icc 0 (clk v S),W t=D (invClk v t)) ∧
      IsGeneratingTrace (fun t=>W t) (ENNReal.ofReal (clk v S)) (fun t=>E (invClk v t)) := by
  intro U a φ c A J O α β v D M E
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨hv,hDc,-⟩ := actual_retarget_mark_rates h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨hφc,hφ0,hO0,ε,hε,hPole⟩ := actual_column_seed_chart h h0 hy
  obtain ⟨W,hWc,hW0,hWe,hWhull⟩ := actual_column_hull h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  have hAO (t : ℝ) (ht : t∈Icc 0 S) : A t<O t := by
    obtain ⟨hAB,hBC,-,-,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ t ht y (Ioc_subset_Icc_self hy)
    exact hAB.trans_lt ((sub_pos.1 (hγ.trans_le hBC)).trans (hCO (hsep₂ y hy)))
  have hα : 0<α 0 := mul_pos (sub_pos.2 (hAO 0 ⟨le_rfl,h.pos₁.le⟩)) (Real.exp_pos _)
  have hE0 : E 0=0 := by
    rw [show E 0=M 0 (φ (η 0)) from rfl,hη0,hφ0]
    dsimp [M,α,β,combinedRetargetAlpha,combinedRetargetBeta]
    simp [(sub_pos.2 (hAO 0 ⟨le_rfl,h.pos₁.le⟩)).ne']
  have hηK (t : ℝ) (ht : t∈Ioc 0 S) : η t∈fwdHull W₁ t :=
    Sec5.CrossRestart.inter_H_subset_of_isFilling (hηfill t (Ioc_subset_Icc_self ht))
      ⟨⟨t,⟨ht.1.le,le_rfl⟩,rfl⟩,hηH t ht⟩
  have hηDom (t : ℝ) (ht : t∈Ioc 0 S) : η t∈H\fwdHull W₂ y :=
    ⟨hηH t ht,fun he=>Set.disjoint_left.1 hs.disj (subset_closure he)
      (subset_closure ((fwdHull_mono).1 ht.2 (hηK t ht)))⟩
  have hEHi (t : ℝ) (ht : t∈Ioc 0 S) : E t∈H :=
    combined_retarget_im hα (hs.mapOut.1.2.mapsTo (hηDom t ht))
  have hEc : ContinuousOn E (Icc 0 S) := by
    intro t ht
    have hφt : ContinuousAt φ (η t) := by
      rcases ht.1.eq_or_lt with he|he
      · rw [←he,hη0]
        exact hφc
      · exact (hs.mapOut.1.1.differentiableAt (hs.hull.isOpen.mem_nhds (hηDom t ⟨he,ht.2⟩))).continuousAt
    have hne : (O 0:ℂ)-φ (η t)≠0 := by
      rcases ht.1.eq_or_lt with he|he
      · rw [←he,hη0,hφ0]
        exact Complex.ofReal_ne_zero.2 (sub_pos.2 (hAO 0 ⟨le_rfl,h.pos₁.le⟩)).ne'
      · intro hh
        have hi := congrArg Complex.im hh
        simp at hi
        exact (show 0<(φ (η t)).im from hs.mapOut.1.2.mapsTo (hηDom t ⟨he,ht.2⟩)).ne' hi
    have hc : ContinuousWithinAt (fun s=>φ (η s)) (Icc 0 S) t := hφt.comp_continuousWithinAt (hηc t ht)
    exact continuousWithinAt_const.add (continuousWithinAt_const.div (continuousWithinAt_const.sub hc) hne)
  refine ⟨W,hWc,hW0,hWe,generating_trace_of_capacity_fill hv hEc hE0 ?_⟩
  intro b hb
  have hbi : b∈Icc 0 S := ⟨hb.1,hb.2.le⟩
  have hab := (hs.mapsTo_clock hbi).1
  have hK := isHPHull_fwdHull h.cont₁ hb.1
  have hImage : IsHPHull (φ '' fwdHull W₁ b) := by
    rw [←hs.img b hbi]
    exact isHPHull_fwdHull hs.contW' hab
  have hdisj := hs.disj.mono_right (closure_mono ((fwdHull_mono).1 hb.2.le))
  have hpd : Disjoint (ball (O 0:ℂ) ε) (φ '' fwdHull W₁ b) := by
    rw [←hs.img b hbi]
    exact hPole.mono_right ((fwdHull_mono).1 (hs.mono.monotoneOn hbi ⟨h.pos₁.le,le_rfl⟩ hb.2.le) |>.trans subset_closure)
  have hf := combined_trace_filling hs.hull hs.mapOut hK hdisj (hηfill b hbi) hImage hα hε hpd
  rw [hWhull b hb,hs.img b hbi]
  apply Sec5.CrossRestart.isFilling_inter_H_iff.1
  have hEq : E '' Icc 0 b∩H=M 0 '' (φ '' ((η '' Icc 0 b)∩H)) := by
    ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hz⟩
      have htp : 0<t := by
        rcases ht.1.eq_or_lt with he|he
        · rw [←he,hE0] at hz
          simp [H] at hz
        · exact he
      exact ⟨φ (η t),⟨η t,⟨⟨t,ht,rfl⟩,hηH t ⟨htp,ht.2.trans hb.2.le⟩⟩,rfl⟩,rfl⟩
    · rintro ⟨w,⟨z,⟨⟨t,ht,rfl⟩,hz⟩,rfl⟩,rfl⟩
      have htp : 0<t := by
        rcases ht.1.eq_or_lt with he|he
        · rw [←he,hη0] at hz
          simp [H] at hz
        · exact he
      exact ⟨⟨t,ht,rfl⟩,hEHi t ⟨htp,ht.2.trans hb.2.le⟩⟩
  rw [hEq]
  exact hf

end IGBlueprint.Lib.N3_2
