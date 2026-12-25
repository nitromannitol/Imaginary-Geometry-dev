import MoT.S03A10BB
import MoT.S03A10BC
import MoT.S05M6

/-!
# 3.A10b, part D: one test read from the area, in all charts of a measurable family

`test_read`: for a test `φ` on the plane there is one Borel function `L` of the area with `L (area of f) = f φ` for the fields
`f = h ∘ ψ_g + Q log |ψ_g'|` on `W g`, for almost every `h` and almost every `g` with `supp φ ⊆ W g`. The windows `W g` may vary. The law of
`h` need not be s-finite: Fubini is used on each cell of `U`, where the law is dominated by a probability measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A10B

open MoT.Anc MoT.Sk03 MoT.S03S2 IGBlueprint.Lib.N2_3

variable {U : Window} {Γ : Type} [MeasurableSpace Γ] {ν : Measure Γ} {ψ : Γ → ℂ → ℂ} {W : Γ → Window}

theorem sum_app {V : Window} {ι : Type} (s : Finset ι) (F : ι → Test V) (w : ℂ) : (∑ i ∈ s, F i) w = ∑ i ∈ s, F i w := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- The parameters whose chart carries a closed disk into a disk. -/
theorem meas_cell (hc : ∀ g, Conf (ψ g) (W g) U) (hW : ∀ p δ, MeasurableSet {g | Metric.closedBall p δ ⊆ points (W g)})
    (hψ : ∀ z, Measurable fun g => (points (W g)).indicator (ψ g) z) (p : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (r : ℝ) :
    MeasurableSet {g | Metric.closedBall p δ ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p δ) (Metric.ball z r)} := by
  have hne : Nonempty (Metric.closedBall p δ) := ⟨⟨p, Metric.mem_closedBall_self hδ.le⟩⟩
  let d : ℕ → Metric.closedBall p δ := TopologicalSpace.denseSeq _
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have e : {g | Metric.closedBall p δ ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p δ) (Metric.ball z r)} =
      {g | Metric.closedBall p δ ⊆ points (W g)} ∩
        ⋃ k : ℕ, ⋂ n : ℕ, {g | dist ((points (W g)).indicator (ψ g) (d n)) z ≤ r - 1 / ((k : ℝ) + 1)} := by
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    refine and_congr_right fun hg => ?_
    have hv : ∀ w ∈ Metric.closedBall p δ, (points (W g)).indicator (ψ g) w = ψ g w := fun w hw => indicator_of_mem (hg hw) _
    have hcont : ContinuousOn (fun w => dist (ψ g w) z) (Metric.closedBall p δ) :=
      (continuous_id.dist continuous_const).comp_continuousOn ((hc g).diff.continuousOn.mono hg)
    constructor
    · intro hm
      obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall p δ).exists_isMaxOn ⟨p, Metric.mem_closedBall_self hδ.le⟩ hcont
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (Metric.mem_ball.1 (hm hw)))
      refine ⟨k, fun n => ?_⟩
      rw [hv _ (d n).2]
      have := hmax (d n).2
      simp only [mem_ofPred_eq] at this
      linarith
    · rintro ⟨k, hk⟩ w hw
      have h1 : ∀ x : Metric.closedBall p δ, dist (ψ g x) z ≤ r - 1 / ((k : ℝ) + 1) := fun x => by
        refine hd.induction_on (p := fun x : Metric.closedBall p δ => dist (ψ g x) z ≤ r - 1 / ((k : ℝ) + 1)) x ?_ fun n => ?_
        · exact isClosed_le (continuousOn_iff_continuous_domRestrict.1 hcont) continuous_const
        · have := hk n; rwa [hv _ (d n).2] at this
      have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact Metric.mem_ball.2 (by linarith [h1 ⟨w, hw⟩])
  rw [e]
  exact (hW p δ).inter (MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le ((hψ (d n)).dist measurable_const) measurable_const)

/-- One test in one small disk, one cell of `U`: Fubini. -/
theorem cell_family' [IsFiniteMeasure ν] {γ : ℝ} {μ : Measure (Fld U)} (hc : ∀ g, Conf (ψ g) (W g) U)
    (hW : ∀ p δ, MeasurableSet {g | Metric.closedBall p δ ⊆ points (W g)})
    (hψ : ∀ z, Measurable fun g => (points (W g)).indicator (ψ g) z) {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (τ : Test (ballW p δ))
    {L : Measure ℂ → ℝ} (hL : Measurable L) (H : ∀ κ, DomGFF (ballW p δ) κ → ∀ᵐ f ∂κ, L (qArea γ f) = f τ)
    {z : ℂ} {r : ℝ} (hz : Metric.closedBall z r ⊆ points U) (hd : DomGFF (ballW z r) (μ.map (restrictField (ballW z r)))) :
    ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, Metric.closedBall p δ ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p δ) (Metric.ball z r) →
      L (qArea γ (chg γ (ballW p δ) (ψ g) h)) = chg γ (ballW p δ) (ψ g) h τ := by
  set G : Set Γ := {g | Metric.closedBall p δ ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p δ) (Metric.ball z r)} with hGd
  have hG : MeasurableSet G := meas_cell hc hW hψ p hδ z r
  have hB : ballW z r ≤ U := Metric.ball_subset_closedBall.trans hz
  have hconf : ∀ g : G, Conf (ψ g) (ballW p δ) (ballW z r) := fun g =>
    ⟨(hc g).diff.mono (Metric.ball_subset_closedBall.trans g.2.1), (hc g).inj.mono (Metric.ball_subset_closedBall.trans g.2.1),
      fun w hw => g.2.2 (Metric.ball_subset_closedBall hw)⟩
  have hF : Measurable fun q : Fld (ballW z r) × G => chg γ (ballW p δ) (ψ q.2) q.1 := by
    refine S05M6.measurable_chg_family γ hconf fun w hw => ?_
    have h0 : Measurable fun g : G => (points (W g)).indicator (ψ g) w := (hψ w).comp measurable_subtype_coe
    have e0 : (fun g : G => ψ g w) = fun g : G => (points (W g)).indicator (ψ g) w :=
      funext fun g => (indicator_of_mem (g.2.1 (Metric.ball_subset_closedBall hw)) _).symm
    rw [e0]; exact h0
  have hA := ((S03A2M.choice_borel γ).1 (ballW p δ)).1
  have hN : MeasurableSet {q : Fld (ballW z r) × G |
      L (qArea γ (chg γ (ballW p δ) (ψ q.2) q.1)) = chg γ (ballW p δ) (ψ q.2) q.1 τ} :=
    measurableSet_eq_fun (hL.comp (hA.comp hF)) ((meas_app τ).comp hF)
  obtain ⟨Ω, _, P, Z, u, hZ, hu, hm, hac⟩ := hd
  have hP := hZ.1
  set Q := P.map fun ω => Z ω + regular (ballW z r) (u ω) with hQ
  have hQd : DomGFF (ballW z r) Q := ⟨Ω, _, P, Z, u, hZ, hu, hm, Measure.AbsolutelyContinuous.rfl⟩
  have : IsFiniteMeasure (ν.comap (Subtype.val : G → Γ)) := inferInstance
  have h1 : ∀ᵐ g : G ∂ν.comap (Subtype.val : G → Γ), ∀ᵐ y ∂Q,
      L (qArea γ (chg γ (ballW p δ) (ψ g) y)) = chg γ (ballW p δ) (ψ g) y τ := ae_of_all _ fun g =>
    ae_of_ae_map (measurable_chg γ (hconf g)).aemeasurable (H _ (domGFF_chg γ (D := ballW z r) (Metric.isBounded_ball (x := z) (r := r)) (hconf g) hQd))
  have h2 := (Measure.ae_ae_comm hN).2 h1
  have h3 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField hB).aemeasurable (hac.ae_le h2)
  filter_upwards [h3] with h hh
  refine (ae_restrict_iff' hG).1 ((ae_restrict_iff_subtype hG).2 ?_)
  filter_upwards [hh] with g hg
  rwa [chg_rest γ (hconf g) hB] at hg

/-- One test in one small disk, one cell of `U`: Fubini, `ν` s-finite. -/
theorem cell_family [SFinite ν] {γ : ℝ} {μ : Measure (Fld U)} (hc : ∀ g, Conf (ψ g) (W g) U)
    (hW : ∀ p δ, MeasurableSet {g | Metric.closedBall p δ ⊆ points (W g)})
    (hψ : ∀ z, Measurable fun g => (points (W g)).indicator (ψ g) z) {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (τ : Test (ballW p δ))
    {L : Measure ℂ → ℝ} (hL : Measurable L) (H : ∀ κ, DomGFF (ballW p δ) κ → ∀ᵐ f ∂κ, L (qArea γ f) = f τ)
    {z : ℂ} {r : ℝ} (hz : Metric.closedBall z r ⊆ points U) (hd : DomGFF (ballW z r) (μ.map (restrictField (ballW z r)))) :
    ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, Metric.closedBall p δ ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p δ) (Metric.ball z r) →
      L (qArea γ (chg γ (ballW p δ) (ψ g) h)) = chg γ (ballW p δ) (ψ g) h τ := by
  have h := cell_family' (ν := ν.toFinite) hc hW hψ hδ τ hL H hz hd
  simpa only [ae_toFinite] using h

/-- **One test on the plane, all charts of a measurable family.** -/
theorem test_read {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : PlaneTest) : ∃ L : Measure ℂ → ℝ, Measurable L ∧
    ∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν)
      (ψ : Γ → ℂ → ℂ) (W : Γ → Window), (∀ g, Conf (ψ g) (W g) U) →
      (∀ p δ, MeasurableSet {g | Metric.closedBall p δ ⊆ points (W g)}) →
      (∀ z, Measurable fun g => (points (W g)).indicator (ψ g) z) →
        ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, tsupport φ ⊆ points (W g) →
          L (qArea γ (chg γ (W g) (ψ g) h)) = chg γ (W g) (ψ g) h (asTest (W g) φ) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => Nat.one_div_pos_of_nat
  choose I τ hI hsum using fun k => split_test φ (hδ k)
  choose L hL hloc hread using fun k p => cell_read hγ p (hδ k) (τ k p)
  refine ⟨fun m => limsup (fun k => ∑ p ∈ I k, L k p m) atTop,
    Measurable.limsup fun k => Finset.measurable_sum _ fun p _ => hL k p, fun U μ hμ Γ _ ν _ ψ W hc hW hψ => ?_⟩
  obtain ⟨z, r, hz, hcov, hd⟩ := id hμ
  have h1 : ∀ᵐ h ∂μ, ∀ i k, ∀ p ∈ I k, ∀ᵐ g ∂ν,
      Metric.closedBall p (δ k) ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p (δ k)) (Metric.ball (z i) (r i)) →
      L k p (qArea γ (chg γ (ballW p (δ k)) (ψ g) h)) = chg γ (ballW p (δ k)) (ψ g) h (τ k p) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => (ae_ball_iff (I k).countable_toSet).2 fun p _ => ?_
    exact cell_family hc hW hψ (hδ k) (τ k p) (hL k p) (hread k p) (hz i) (hd i)
  filter_upwards [h1, good_pos hγ hμ] with h hh hgood
  have h2 : ∀ᵐ g ∂ν, ∀ i k, ∀ p ∈ I k,
      Metric.closedBall p (δ k) ⊆ points (W g) ∧ MapsTo (ψ g) (Metric.closedBall p (δ k)) (Metric.ball (z i) (r i)) →
      L k p (qArea γ (chg γ (ballW p (δ k)) (ψ g) h)) = chg γ (ballW p (δ k)) (ψ g) h (τ k p) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (ae_ball_iff (I k).countable_toSet).2 fun p hp => hh i k p hp
  filter_upwards [h2] with g hg hs
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (s := tsupport φ)
    (c := fun i => points (W g) ∩ ψ g ⁻¹' Metric.ball (z i) (r i)) hK
    (fun i => (hc g).diff.continuousOn.isOpen_inter_preimage (W g).isOpen Metric.isOpen_ball) fun w hw => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ((hc g).maps (hs hw)))
      exact mem_iUnion.2 ⟨i, hs hw, hi⟩
  set f := chg γ (W g) (ψ g) h with hf
  have hev : ∀ᶠ k in atTop, ∑ p ∈ I k, L k p (qArea γ f) = f (asTest (W g) φ) := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hη)] with k hk
    have hcell : ∀ p ∈ I k, points (ballW p (δ k)) ⊆ points (W g) ∧ L k p (qArea γ f) = f (asTest (W g) (τ k p)) := by
      intro p hp
      obtain ⟨i, hi⟩ := hleb p (hI k p hp)
      have hb : Metric.closedBall p (δ k) ⊆ points (W g) ∩ ψ g ⁻¹' Metric.ball (z i) (r i) :=
        (Metric.closedBall_subset_ball hk).trans hi
      have h3 := hg i k p hp ⟨fun w hw => (hb hw).1, fun w hw => (hb hw).2⟩
      have hle : ballW p (δ k) ≤ W g := fun w hw => (hb (Metric.ball_subset_closedBall hw)).1
      refine ⟨hle, ?_⟩
      rw [hloc k p (qArea γ f) (qArea γ (chg γ (ballW p (δ k)) (ψ g) h)) fun B hB hBm => ?_, h3, ← rest_chg γ (hc g) hle,
        S03F1.restrict_eval hle]
      rw [(S03A4.area_chart hγ hgood.1 (hc g)).2 B (hB.trans hle) hBm, (S03A4.area_chart hγ hgood.1 (conf_mono (hc g) hle)).2 B hB hBm]
    rw [Finset.sum_congr rfl fun p hp => (hcell p hp).2, ← map_sum]
    congr 1
    ext w
    rw [asTest_val _ hs, hsum k w, sum_app]
    exact Finset.sum_congr rfl fun p hp => S03F1.asTest_apply (hcell p hp).1 _ w
  exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq

end MoT.S03A10B
