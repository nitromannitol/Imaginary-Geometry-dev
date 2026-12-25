import IGBlueprint.S76Welding
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_4BridgeLaw
import IGBlueprint.Lib.N76_4Reverse
import IGBlueprint.Lib.N76_4Rigid
import IGBlueprint.Lib.N76_4BridgeMain
import IGBlueprint.Lib.N76_4BridgeReverse
import IGBlueprint.Lib.N76_4ConeField
import IGBlueprint.Lib.N76_5Seam
import IGBlueprint.Lib.PrintedSewCount
import IGBlueprint.Lib.N76_4OverlapBridge
import IGBlueprint.Lib.N76_4ExtCollar
import IGBlueprint.Lib.N76_4SeamSet
import IGBlueprint.Lib.N76_4AeImage
import IGBlueprint.Lib.SeamLaw
import IGBlueprint.Lib.N76_4Chart
import IGBlueprint.Lib.N76_4WeldSelect
import IGBlueprint.Lib.N76_4Extract
import IGBlueprint.Lib.N76_4Glue
import IGBlueprint.Lib.N76_4Assemble

/-! Node 76.4 proved from named pieces. `root` has the frozen statement of `n76_4`, with 76.3 as
a hypothesis in its frozen words. `config_measurable`, `bridge_config`, `marks_good` and
`weld_reverses` are proved in `IGBlueprint.Lib.N76_4*`, `weld_rigid` in `N76_4Rigid`,
`bridge_exists` in `N76_4BridgeMain`, `bridge_reverses` in `N76_4BridgeReverse`, `cone_exists` in
`N76_4ConeField`, `sew_curve` in `PrintedSewCount`, `seam_shadow` in `SeamLaw` and `weld_select`
in `N76_4WeldSelect`. The three deterministic steps of the gluing, `wedge_chart`, `glue_wedge_charts` and
`assemble`, are proved in `N76_4Extract`, `N76_4Glue` and `N76_4Assemble`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

/-- A thin cone law exists (needed to use 76.3 at all). -/
theorem cone_exists (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ∃ P0 : Measure (C(ℝ, ℝ) × PlaneField), thinCone γ W P0 :=
  IGBlueprint.Lib.N76_4Cone.cone_exists γ W hγ hW

/-- The bridge of the bead process ending at `(ℓ,ℓ)` exists. -/
theorem bridge_exists (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hdisk : DiskReadings γ W)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    ∃ R, bridgeBeads γ T ℓ P q R :=
  IGBlueprint.Lib.N76_4Poisson.bridge_exists γ W T ℓ (lt_of_lt_of_le one_pos hT.1)
    (lt_of_lt_of_le one_pos hℓ.1) P q hdisk hP hq

/-- The reversed bridge is a bridge. -/
theorem bridge_reverses (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hdisk : DiskReadings γ W)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    AEMeasurable (revBeads T) R ∧ bridgeBeads γ T ℓ P q (R.map (revBeads T)) :=
  IGBlueprint.Lib.N76_4Poisson.bridge_reverses γ W T ℓ (lt_of_lt_of_le one_pos hT.1)
    (lt_of_lt_of_le one_pos hℓ.1) P q hdisk hP hq R hR

/-- The cone seam is covered by compact sets with charts of finite shadow sums. -/
theorem seam_shadow (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ∀ᵐ A ∂(zipperOrientedLaw γ W),
      IGBlueprint.Lib.N76_5Tail.SeamShadow (pt ⁻¹' A.trace) :=
  IGBlueprint.Lib.N76_5Tail.seam_shadow_law γ W hγ hW

open Metric Complex Asymptotics Bornology IGBlueprint.PrintedIV.Sew in
/-- Sewing a sphere: two charts glued conformally along a collar have one global coordinate. The
inner chart lives on the inside of the image curve. -/
theorem sew_curve {phi : ℂ → ℂ} {a b : ℝ} (ha : a < 1) (hb : 1 < b)
    (hd : DifferentiableOn ℂ phi {z | a < ‖z‖ ∧ ‖z‖ < b})
    (hi : InjOn phi {z | a < ‖z‖ ∧ ‖z‖ < b})
    (hor : (inside phi).Nonempty) :
    ∃ (F G : ℂ → ℂ) (r' r1 : ℝ), a ≤ r' ∧ r' < 1 ∧ 1 < r1 ∧ r1 ≤ b ∧
      DifferentiableOn ℂ F {z | r' < ‖z‖} ∧ InjOn F {z | r' < ‖z‖} ∧
      DifferentiableOn ℂ G (inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}) ∧
      InjOn G (inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}) ∧
      (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      (∀ z, r' < ‖z‖ → ‖z‖ < r1 → F z = G (phi z)) ∧
      IsCompl (F '' {z | 1 ≤ ‖z‖}) (G '' inside phi) :=
  IGBlueprint.PrintedIV.Sew.sew_curve ha hb hd hi hor

open IGBlueprint.Lib.N76_4Poisson in
/-- The deterministic gluing: a chart from each end and a bead in both whose two shore intervals
overlap give the welded sphere. -/
theorem glue_charts (γ T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hT : 0 < T) (hℓ : 0 < ℓ)
    (D : BeadSequence) (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ)
    {t1 t2 : ℝ} (ht1 : t1 ∈ Ioo 0 T) (ht2 : t2 ∈ Ioo 0 T)
    (D1 : BeadSequence) (A1 : Curve) (hw1 : weldedSeam γ D1 A1)
    (hgeo1 : ∀ k, (D1 k).2.geometry A1) (hd1 : WedgeData γ D1) (hr1 : IGBlueprint.LocRem (pt ⁻¹' A1.trace))
    (hg1 : GoodWindow γ (Ioo 0 t1) D1) (hm1 : Matched γ (Ioo 0 t1) D D1)
    (D2 : BeadSequence) (A2 : Curve) (hw2 : weldedSeam γ D2 A2)
    (hgeo2 : ∀ k, (D2 k).2.geometry A2) (hd2 : WedgeData γ D2) (hr2 : IGBlueprint.LocRem (pt ⁻¹' A2.trace))
    (hg2 : GoodWindow γ (Ioo 0 t2) D2) (hm2 : Matched γ (Ioo 0 t2) (revBeads T D) D2)
    (n : ℕ) (hn : (D n).1 ∈ Ioo (T - t2) t1)
    (hov : max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
      min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
        ((totals γ (part (Ioo 0 (D n).1) D)).2 + (fieldLength γ .right (D n).2.field).toReal)) :
    ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace := by
  obtain ⟨α1, c1, G1, h1, hl1⟩ := wedge_chart γ D1 A1 hw1 hgeo1 hd1 hr1
  obtain ⟨α2, c2, G2, h2, hl2⟩ := wedge_chart γ D2 A2 hw2 hgeo2 hd2 hr2
  obtain ⟨α, G, h, hloc⟩ := glue_wedge_charts γ T ℓ hT hℓ D htimes hside hmarks ht1 ht2
    D1 hd1 hm1 α1 c1 G1 h1 hl1 D2 hd2 hm2 α2 c2 G2 h2 hl2 n hn hov
  exact assemble γ T ℓ hT hℓ D htimes hside hmarks
    (window_open γ T D ht1 ht2 D1 A1 hw1 hgeo1 hd1.times hd1.pos hm1 D2 A2 hw2 hgeo2 hd2.times
      hd2.pos hm2 n hn) α G h hloc

/-- Length welding of the bridge: two cone charts from 76.3, glued in a bead whose shore
intervals overlap; the seam is removable. -/
theorem weld_exists (h763 : type_of% @IGBlueprint.n76_3)
    (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    ∀ᵐ D ∂ R, ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace := by
  obtain ⟨P0, hP0⟩ := cone_exists γ W hγ hW
  have h := h763 γ W hγ hW P0 hP0
  have hdisk : DiskReadings γ W := h.1
  haveI := thinCone_prob hP0
  obtain ⟨Dc, hDm, hM, hae⟩ := h.2.2
  have hMr := (h.2.1 _ hM).1
  have hweld := hae.mono fun x hx =>
    (⟨hx.1, fun n => (hx.2.1 n).1.1⟩ : weldedSeam γ (Dc x) x.1 ∧ ∀ n, (Dc x n).2.geometry x.1)
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT.1
  obtain ⟨hrm, hR'⟩ := bridge_reverses γ W T ℓ hγ hW hT hℓ P q hdisk hP hq R hR
  have ht1 : T/2 ∈ Ioo 0 T := ⟨half_pos hT0, half_lt_self hT0⟩
  have ht2 : ∀ k : ℕ, T - T/(k+2) ∈ Ioo 0 T := fun k => by
    have h2 : (1:ℝ) < (k:ℝ)+2 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact ⟨sub_pos.2 (div_lt_self hT0 h2), sub_lt_self _ (div_pos hT0 (one_pos.trans h2))⟩
  have c1 := window_chart γ W T ℓ hγ hW P q hP hq R hR hdisk P0 Dc hDm hM hMr hweld ht1
  have c2 := fun k : ℕ => ae_of_ae_map hrm (window_chart γ W T ℓ hγ hW P q hP hq _ hR' hdisk
    P0 Dc hDm hM hMr hweld (ht2 k))
  have ov := IGBlueprint.Lib.N76_4Poisson.overlap_bridge γ W hdisk P q hP hq (ℓ := ℓ) ht1 R hR
  filter_upwards [c1, ae_all_iff.2 c2, ov, hR.2.1,
    IGBlueprint.Lib.N76_4.marks_good γ W T ℓ hdisk P q hP R hR] with D h1 h2 h3 h4 h5
  obtain ⟨D1, A1, hw1, hgeo1, hr1, hd1, hg1, hm1⟩ := h1
  obtain ⟨n, hn, hov⟩ := h3
  obtain ⟨k, hk⟩ := exists_nat_gt (T / (D n).1)
  have hk' : T/((k:ℝ)+2) < (D n).1 := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hn.1).1 hk
    nlinarith [hn.1]
  obtain ⟨D2, A2, hw2, hgeo2, hr2, hd2, hg2, hm2⟩ := h2 k
  exact glue_charts γ T ℓ hγ hT0 (lt_of_lt_of_le one_pos hℓ.1) D h4.2 h4.1 h5 ht1 (ht2 k)
    D1 A1 hw1 hgeo1 hd1 hr1 hg1 hm1 D2 A2 hw2 hgeo2 hd2 hr2 hg2 hm2 n ⟨by linarith, hn.2⟩ hov

/-- Uniqueness of the welding when one solution has a removable seam. No probability. -/
theorem weld_rigid (γ ℓ T : ℝ) (D : BeadSequence) (A A' : Curve)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (h : diagonalWeld γ ℓ D T A) (h' : diagonalWeld γ ℓ D T A')
    (hrem : SeamRemovable A.trace) : A = A' :=
  IGBlueprint.Lib.N76_4Rigid.weld_rigid γ ℓ T D A A' hinj h h' hrem

/-- A welding can be chosen as a measurable function of the configuration. -/
theorem weld_select (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (hex : ∀ R, bridgeBeads γ T ℓ P q R →
      ∀ᵐ D ∂ R, ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace) :
    ∃ f : Measure (ℝ × Fld quantumStrip) → Curve, Measurable f ∧
      ∀ R, bridgeBeads γ T ℓ P q R →
        ∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (f (bridgeConfiguration T D)) :=
  IGBlueprint.Lib.N76_4Weld.weld_select γ W T ℓ hγ hW hT hℓ P q hP hq hex

attribute [-instance] IGBlueprint.curveTopology in
theorem root (h763 : type_of% @IGBlueprint.n76_3) :
    ∀ (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
      (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
      (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
      (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q),
    (∀ t, Measurable (bridgeConfiguration t)) ∧
    (∀ R, bridgeBeads γ T ℓ P q R →
      (∀ᵐ D ∂ R, ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) ∧
      ∀ A : BeadSequence → Curve, (∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (A D)) →
        AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A) ∧
    ∃ (R : Measure BeadSequence) (A : BeadSequence → Curve),
      bridgeBeads γ T ℓ P q R ∧ AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A ∧
      (∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (A D)) ∧
      (R.map A).map invertedReverse = R.map A := by
  intro γ W T ℓ hγ hW hT hℓ P q hP hq
  obtain ⟨P0, hP0⟩ := cone_exists γ W hγ hW
  have hdisk : DiskReadings γ W := (h763 γ W hγ hW P0 hP0).1
  have hex := fun R hR => weld_exists h763 γ W T ℓ hγ hW hT hℓ P q hP hq R hR
  obtain ⟨f, hf, hweld⟩ := weld_select γ W T ℓ hγ hW hT hℓ P q hP hq hex
  have huniq : ∀ R, bridgeBeads γ T ℓ P q R → ∀ᵐ D ∂ R, ∀ A, diagonalWeld γ ℓ D T A →
      A = f (bridgeConfiguration T D) := by
    intro R hR
    filter_upwards [hex R hR, hweld R hR, hR.2.1] with D h0 hfD hD A hA
    obtain ⟨A0, h0, hrem⟩ := h0
    rw [← weld_rigid γ ℓ T D A0 (f (bridgeConfiguration T D)) hD.2 h0 hfD hrem,
      ← weld_rigid γ ℓ T D A0 A hD.2 h0 hA hrem]
  have hcomp : Measurable fun D : BeadSequence => f (bridgeConfiguration T D) :=
    hf.comp (config_measurable T)
  refine ⟨config_measurable, ?_, ?_⟩
  · intro R hR
    refine ⟨marks_good γ W T ℓ hdisk P q hP R hR, fun A hA => ?_⟩
    have hAf : A =ᵐ[R] fun D => f (bridgeConfiguration T D) := by
      filter_upwards [hA, huniq R hR] with D h1 h2 using h2 _ h1
    exact ⟨hcomp.aemeasurable.congr hAf.symm, (config_measurable T).aemeasurable, f, hf,
      hAf.symm⟩
  · obtain ⟨R, hR⟩ := bridge_exists γ W T ℓ hγ hW hT hℓ P q hdisk hP hq
    refine ⟨R, fun D => f (bridgeConfiguration T D), hR, hcomp.aemeasurable,
      ⟨(config_measurable T).aemeasurable, f, hf, ae_of_all _ fun _ => rfl⟩, hweld R hR, ?_⟩
    obtain ⟨hrm, hR'⟩ := bridge_reverses γ W T ℓ hγ hW hT hℓ P q hdisk hP hq R hR
    have hinv : Measurable invertedReverse :=
      IGBlueprint.Lib.N73_1Fin.continuous_invertedReverse.measurable
    have key : (fun D => invertedReverse (f (bridgeConfiguration T D))) =ᵐ[R]
        fun D => f (bridgeConfiguration T (revBeads T D)) := by
      filter_upwards [ae_of_ae_map hrm (huniq _ hR'), hweld R hR] with D h1 h2
      exact h1 _ (weld_reverses γ ℓ T D _ h2)
    calc (R.map fun D => f (bridgeConfiguration T D)).map invertedReverse
        = R.map fun D => invertedReverse (f (bridgeConfiguration T D)) :=
          AEMeasurable.map_map_of_aemeasurable hinv.aemeasurable hcomp.aemeasurable
      _ = R.map ((fun D => f (bridgeConfiguration T D)) ∘ revBeads T) := Measure.map_congr key
      _ = (R.map (revBeads T)).map (fun D => f (bridgeConfiguration T D)) :=
          (AEMeasurable.map_map_of_aemeasurable hcomp.aemeasurable hrm).symm
      _ = ((R.map (revBeads T)).map (bridgeConfiguration T)).map f :=
          (Measure.map_map hf (config_measurable T)).symm
      _ = (R.map (bridgeConfiguration T)).map f := by
          rw [bridge_config γ T ℓ P q _ R hR' hR]
      _ = R.map fun D => f (bridgeConfiguration T D) := Measure.map_map hf (config_measurable T)

end IGBlueprint.Lib.N76_4
