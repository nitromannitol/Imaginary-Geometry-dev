import MoT.S03A10BA
import MoT.S03A10A

/-!
# 3.A10b, part B: one test in one small disk

`cell_read`: for a test `τ` in a disk there is one Borel function `L` of the area with `L (area of f) = f τ` for almost every field `f`
of every law which is dominated by zero boundary field plus continuous function on the disk. The subsequence depends on `τ` only.
The good event is that of 3.A2 (`S03A2.area_class`, `S03A2M.class_test`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A10B

open MoT.Anc MoT.Sk03 MoT.S03S2

/-- A law which is dominated on a disk belongs to the class. -/
theorem loc_of_dom {p : ℂ} {δ : ℝ} {κ : Measure (Fld (ballW p δ))} (H : DomGFF (ballW p δ) κ) : LocGFF (ballW p δ) κ := by
  refine locGFF_of fun z hz => ?_
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z hz
  have h1 : Metric.closedBall z (r / 2) ⊆ Metric.ball p δ := (Metric.closedBall_subset_ball (by linarith)).trans hb
  exact ⟨r / 2, half_pos hr, h1, S03S2A.n3_S2a.1 p δ κ H z (r / 2) (half_pos hr) h1⟩

/-- Almost every field of the class is good, and its area is locally finite and charges every open set. -/
theorem good_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, AreaGood γ h ∧ Pos (points U) (qArea γ h) := by
  filter_upwards [S03A2.area_class hγ U μ hμ, S03A2M.class_test.1 U μ hμ, (S03A5.diffuse_support hγ).1 U μ hμ] with h H ht H2
  exact ⟨⟨H.self.lim, H.self.bands, ht⟩, H.self.lim.2.1, H2.2⟩

theorem meas_app {U : Window} (φ : Test U) : Measurable fun h : Fld U => h φ := Lib.N2_3R.measurable_fld_iff.1 measurable_id φ

theorem reg_zero (U : Window) : regular U (fun _ => 0) = 0 := Lib.N25_2.regular_zero U

/-- **One test in one disk.** -/
theorem cell_read {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (p : ℂ) {δ : ℝ} (hδ : 0 < δ) (τ : Test (ballW p δ)) :
    ∃ L : Measure ℂ → ℝ, Measurable L ∧
      (∀ m m' : Measure ℂ, (∀ B ⊆ Metric.ball p δ, MeasurableSet B → m B = m' B) → L m = L m') ∧
      ∀ κ, DomGFF (ballW p δ) κ → ∀ᵐ f ∂κ, L (qArea γ f) = f τ := by
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW p δ)), GFF P Z (fun _ => 0)
  swap
  · refine ⟨fun _ => 0, measurable_const, fun _ _ _ => rfl, fun κ hκ => ?_⟩
    obtain ⟨Ω, m, P, Z, u, hZ, -⟩ := hκ
    exact absurd ⟨Ω, m, P, Z, hZ⟩ hex
  obtain ⟨Ω₀, _, P₀, Z₀, hZ₀⟩ := hex
  obtain ⟨e, he, H⟩ := MoT.S03A10A.core hγ p hδ
  have hτm : Measurable τ := τ.continuous.measurable
  have hA := ((S03A2M.choice_borel γ).1 (ballW p δ)).1
  have hJ : ∀ ε > 0, Measurable (Jt γ τ (e ε) ε) := fun ε hε => meas_Jt γ hτm (he ε hε).1 ε
  let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hs0 : ∀ k, 0 < s k := fun k => Nat.one_div_pos_of_nat
  have hs : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hs0⟩
  have hm1 : TendstoInMeasure P₀ (fun k ω => Jt γ τ (e (s k)) (s k) (qArea γ (Z₀ ω))) atTop fun ω => Z₀ ω τ := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun k => ((hJ _ (hs0 k)).comp (hA.comp hZ₀.2.1)).aestronglyMeasurable)
      ((meas_app τ).comp hZ₀.2.1).aestronglyMeasurable ?_
    exact (H Ω₀ _ P₀ Z₀ hZ₀ τ).comp hs
  obtain ⟨ns, hns, hlim⟩ := hm1.exists_seq_tendsto_ae
  let ε : ℕ → ℝ := fun j => s (ns j)
  have hε0 : ∀ j, 0 < ε j := fun j => hs0 _
  have hε : Tendsto ε atTop (𝓝 0) := (hs.mono_right nhdsWithin_le_nhds).comp hns.tendsto_atTop
  let R : Fld (ballW p δ) → Prop := fun f => Tendsto (fun j => Jt γ τ (e (ε j)) (ε j) (qArea γ f)) atTop (𝓝 (f τ))
  have hR : MeasurableSet {f | R f} :=
    measurableSet_tendsto_fun (fun j => (hJ _ (hε0 j)).comp hA) (meas_app τ)
  have hZR : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW p δ)), GFF P Z (fun _ => 0) →
      ∀ᵐ ω ∂P, R (Z ω) := fun Ω _ P Z hZ => by
    obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
    obtain ⟨hP₀, hz₀⟩ := gff_iff_zb.1 hZ₀
    have h1 : ∀ᵐ f ∂P₀.map Z₀, R f := (ae_map_iff hz₀.measurable.aemeasurable hR).2 hlim
    rw [hz₀.map_eq hz] at h1
    exact ae_of_ae_map hz.measurable.aemeasurable h1
  let L : Measure ℂ → ℝ := fun m => limsup (fun j => Jt γ τ (e (ε j)) (ε j) m) atTop
  have hL : Measurable L := Measurable.limsup fun j => hJ _ (hε0 j)
  refine ⟨L, hL, fun m m' hmm => ?_, fun κ hκ => ?_⟩
  · refine limsup_congr ?_
    have hKc : IsCompact (tsupport τ) := τ.hasCompactSupport
    obtain ⟨d, hd, hdU⟩ := hKc.exists_cthickening_subset_open Metric.isOpen_ball τ.tsupport_subset
    filter_upwards [hε.eventually (gt_mem_nhds hd)] with j hj
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ tsupport τ
    · have h1 : Metric.ball w (ε j) ⊆ Metric.ball p δ := fun z hz =>
        hdU (Metric.mem_cthickening_of_dist_le z w d _ hw ((Metric.mem_ball.1 hz).le.trans hj.le))
      simp only [hmm _ h1 Metric.isOpen_ball.measurableSet]
    · simp only [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  · obtain ⟨Ω, _, P, Z, u, hZ, hu, hF, hac⟩ := id hκ
    refine hac.ae_le ?_
    refine (ae_map_iff hF (measurableSet_eq_fun (hL.comp hA) (meas_app τ))).2 ?_
    have hdZ : DomGFF (ballW p δ) (P.map Z) := by
      refine ⟨Ω, _, P, Z, fun _ _ => 0, hZ, fun _ => continuousOn_const, ?_, ?_⟩ <;> simp only [reg_zero, add_zero]
      · exact hZ.2.1.aemeasurable
      · exact Measure.AbsolutelyContinuous.rfl
    have hdF : DomGFF (ballW p δ) (P.map fun ω => Z ω + regular (ballW p δ) (u ω)) :=
      ⟨Ω, _, P, Z, u, hZ, hu, hF, Measure.AbsolutelyContinuous.rfl⟩
    filter_upwards [hZR Ω _ P Z hZ, ae_of_ae_map hZ.2.1.aemeasurable (good_pos hγ (loc_of_dom hdZ)),
      ae_of_ae_map hF (good_pos hγ (loc_of_dom hdF))] with ω h1 h2 h3
    have h4 := (S03A2M.area_add hγ h2.1 (hu ω)).2
    have h5 := h3.2
    rw [h4] at h5
    have h6 := Jt_add hγ.1 (ballW p δ).isOpen h2.2 (hu ω) h5 τ.continuous τ.hasCompactSupport τ.tsupport_subset
      (fun j => (he _ (hε0 j)).1) (fun j => (he _ (hε0 j)).2) hε0 hε h1
    rw [← h4] at h6
    show limsup _ _ = _
    rw [h6.limsup_eq, add_app, reg_apply (loc_cont (hu ω))]

end MoT.S03A10B
