import IGBlueprint.Lib.N79_1FsdRea
import IGBlueprint.Lib.N79_1FsdPul
import IGBlueprint.Lib.N79_1FsvSht
import IGBlueprint.Lib.N79_1FstHgt
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N22_1FinPlane
import IGBlueprint.Lib.N22_1FinGreen
import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N35_1Copies

/-!
# Node 79.1, `DiskStep`: the characters in the punctured disc

`plane_char`: given the survey, the field of the disc is Gaussian on the preimage of `rest` in the chart of the stub, with the mean `N` read in the chart; this holds for all tests of
the punctured disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N79_1F

variable {p : PairParameters} {v : ℝ} {k : Smp p}

/-- The chart maps the punctured disc onto the outside of the stub. -/
theorem conf_chart (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) :
    IsConformalBijection (chart p v k) (D \ {0}) ((one p k).exterior 1) := by
  refine ⟨N79_1For.chart_diff hf, fun u hu => N79_1For.chart_ext hf hu, N79_1For.chart_inj hf, fun z hz => ?_⟩
  rw [← N21_3.exterior_eq hf] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  refine ⟨cis (-rot p v k) * u, N79_1For.turn_mem _ hu, ?_⟩
  show localCoord ((one p k).inv 1) (cis (rot p v k) * (cis (-rot p v k) * u)) = _
  rw [← mul_assoc, ← N42_1Fin.cis_add, add_neg_cancel, show cis 0 = 1 by unfold cis; simp, one_mul]; rfl

/-- The summand is continuous. -/
theorem smd_cont (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) : ContinuousOn (smd p v k) (D \ {0}) :=
  (continuousOn_const.sub (N79_1For.term_cont hf)).add continuousOn_const

theorem rest_open {Y : Smp p → Radial} {t : ℝ≥0} (h1 : (one p k).generated) (h2 : (two p k).generated) : IsOpen (rest p v Y t k) :=
  ((N21_2Fin.trace_closed h1 1).union (N21_2Fin.trace_closed h2 _)).isOpen_compl

/-- What the lines leave of the plane is admissible. -/
theorem rest_adm {Y : Smp p → Radial} {t : ℝ≥0} (h1 : (one p k).generated) (h2 : (two p k).generated) :
    LQGMetric.ZBAdmissible (⟨rest p v Y t k, rest_open h1 h2⟩ : Window) := by
  have c1 := N22_1Fin.trace_isConnected (h1 1).1 (h1 1).2.2.1
  have c2 := N22_1Fin.trace_isConnected (h2 (clk p v Y k t)).1 (h2 (clk p v Y k t)).2.2.1
  have z1 : (0 : ℂ) ∈ (one p k).trace 1 := mem_insert _ _
  have z2 : (0 : ℂ) ∈ (two p k).trace (clk p v Y k t) := mem_insert _ _
  obtain ⟨z, hz, hz0⟩ := N21_3.exists_ne_zero_of_reciprocalDisk (N24_5Ray.atTip_of_generated h1 1).1 z1
  exact N25_1Fin.adm_of_anch (N22_1Fin.anch_compl ((N21_2Fin.trace_closed h1 1).union (N21_2Fin.trace_closed h2 _)) (c1.union ⟨0, z1, z2⟩ c2) (Or.inl z1) ⟨z, Or.inl hz, hz0⟩)

/-- The outside of the stub is closed in what the lines leave. -/
theorem ext_closed {Y : Smp p → Radial} {t : ℝ≥0} {z : ℂ} (hz : z ∈ rest p v Y t k) (hc : z ∈ closure ((one p k).exterior 1)) : z ∈ (one p k).exterior 1 := by
  by_contra h
  have h1 : pt z ∈ closure (unboundedComp ((one p k).trace 1)) := map_mem_closure OnePoint.continuous_coe hc fun x hx => hx
  obtain ⟨w, hw, he⟩ := N28_2.mem_of_adherent h1 h
  have he' : w = z := OnePoint.coe_injective he
  exact hz (Or.inl (he' ▸ hw))

/-- The field of the disc is the sheet of the first line, read in the chart. -/
theorem based_sheet (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) {T : DiskField}
    (h : restrictField punctured T = pullAdd punctured (chart p v k)
      (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N79_1For.whole p k (lift p k)) * (ps p).r) k.rep) :
    restrictField punctured T = pullAdd punctured (chart p v k) (smd p v k) (sheet p k) := by
  have hc := conf_chart (v := v) hf
  rw [← N79_1For.points_punct] at hc
  have hs : ContinuousOn (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N79_1For.whole p k (lift p k)) * (ps p).r) (points punctured) := by
    rw [N79_1For.points_punct]; exact (continuousOn_const.sub (N79_1For.term_cont hf)).add continuousOn_const
  have h1 := N21_2Fin.pullAdd_shift (U := ⊤) (g' := smd p v k) hc.1 hc.2.injOn (mapsTo_univ _ _) hs (-(lift p k : ℝ) * (ps p).r) (-(lift p k : ℝ) * (ps p).r) (fun z _ => by
    unfold smd
    rw [whole_eq (lift p k)]; ring) k.rep
  rw [sub_self, N25_2Pin.shift_zero] at h1
  rw [h]; exact h1.symm

/-- **The characters in the punctured disc.** -/
theorem plane_char (hp : p.good) {Y : Smp p → Radial} {φ : Smp p → DiskField} (hB : Based p v φ) {t : ℝ≥0} {N : Smp p → PlaneField} (hN : PlaneMean p v Y t N) (ψ : Test punctured) :
    ∀ᵐ k ∂wpField (ps p).r, condExp (Gw p v Y t) (wpField (ps p).r) (fun x => cis (restrictField punctured (φ x) ψ)) k =
      charGaussian (pullAdd punctured (chart p v k) (smd p v k) (N k) ψ) (greenCov {w | w ∈ D \ {0} ∧ chart p v k w ∈ rest p v Y t k} ψ ψ) := by
  have hP := N79_1Fst.prob_wp hp
  have hG : Gw p v Y t ≤ _ := N21_3.readSigma_le (wpField (ps p).r) fun k => ((one p k).record (ps p).ρ 1, (two p k).record (ps p).ρ (clk p v Y k t), cod t (Y k))
  obtain ⟨γ, β, hγ, hβ, he⟩ := exists_read hp v Y t
  obtain ⟨hD, hl⟩ := sheet_meas hp
  have g1 : ∀ᵐ k ∂wpField (ps p).r, (one p k).generated := (ae_canon hp).mono fun k h T => (h.2 T).1
  have g2 : ∀ᵐ k ∂wpField (ps p).r, (two p k).generated := N79_1For.ae_two hp (Q := fun x => x.1.generated) (N40_2Rep.ae_generated (ps_good hp))
  -- a measurable set where the readings are right
  obtain ⟨S, hS, hSa, hSg⟩ := OnGood.exists_good (g1.and he)
  have hSG : MeasurableSet[Gw p v Y t] S := N22_1Fin.mem_readSigma.2 ⟨hS, univ, MeasurableSet.univ, hSa.mono fun k hk => by simp [hk]⟩
  let γ' : Smp p → ℂ → ℂ := fun k => if k ∈ S then γ k else id
  let β' : Smp p → ℂ → ℝ := fun k => if k ∈ S then β k else 0
  have hγ' : ∀ w, Measurable[Gw p v Y t] fun k => γ' k w := fun w => by
    have e : (fun k => γ' k w) = fun k => if k ∈ S then γ k w else w := funext fun k => by
      show (if k ∈ S then γ k else id) w = _
      split_ifs <;> rfl
    rw [e]; exact @Measurable.ite _ _ (fun k => γ k w) (fun _ => w) (Gw p v Y t) _ (fun k => k ∈ S) _ hSG (hγ w) (@measurable_const _ _ _ (Gw p v Y t) _)
  have hβ' : ∀ w, Measurable[Gw p v Y t] fun k => β' k w := fun w => by
    have e : (fun k => β' k w) = fun k => if k ∈ S then β k w else 0 := funext fun k => by
      show (if k ∈ S then β k else 0) w = _
      split_ifs <;> rfl
    rw [e]; exact @Measurable.ite _ _ (fun k => β k w) (fun _ => 0) (Gw p v Y t) _ (fun k => k ∈ S) _ hSG (hβ w) (@measurable_const _ _ _ (Gw p v Y t) _)
  have hpu : points punctured = D \ {0} := N79_1For.points_punct
  have hrd : ∀ k ∈ S, reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1) := fun k hk => (N24_5Ray.atTip_of_generated (hSg k hk).1 1).1
  have ec : ∀ k ∈ S, EqOn (γ' k) (chart p v k) (points punctured) ∧ EqOn (β' k) (smd p v k) (points punctured) := fun k hk => by
    have e1 : γ' k = γ k := ite_eq_left hk
    have e2 : β' k = β k := ite_eq_left hk
    rw [e1, e2, hpu]; exact (hSg k hk).2
  have hV : ∀ k, ∃ V : Window, IsConformalBijection (γ' k) (punctured : Set ℂ) (V : Set ℂ) ∧ (k ∈ S → points V = (one p k).exterior 1) := fun k => by
    by_cases hk : k ∈ S
    · have hc := conf_chart (v := v) (hrd k hk)
      rw [← hpu] at hc
      exact ⟨⟨(one p k).exterior 1, N79_1For.open_ext (hrd k hk)⟩, ⟨hc.1.congr (ec k hk).1, hc.2.congr (ec k hk).1.symm⟩, fun _ => rfl⟩
    · have e1 : γ' k = id := ite_eq_right hk
      rw [e1]
      exact ⟨punctured, ⟨differentiableOn_id, bijOn_id _⟩, fun h => absurd h hk⟩
  choose V hVc hVe using hV
  have hβc : ∀ k, ContinuousOn (β' k) (points punctured) := fun k => by
    by_cases hk : k ∈ S
    · refine ContinuousOn.congr ?_ (ec k hk).2
      rw [hpu]; exact smd_cont (hrd k hk)
    · rw [show β' k = 0 from ite_eq_right hk]; exact continuousOn_const
  -- the plane kernel
  let O : Smp p → Window := fun k => win (rest p v Y t k)
  have hO : ∀ᵐ k ∂wpField (ps p).r, points (O k) = rest p v Y t k ∧ LQGMetric.ZBAdmissible (O k) := by
    filter_upwards [g1, g2] with k h1 h2
    have e : O k = ⟨rest p v Y t k, rest_open h1 h2⟩ := TopologicalSpace.Opens.ext (rest_open h1 h2).interior_eq
    exact ⟨(rest_open h1 h2).interior_eq, by rw [e]; exact rest_adm h1 h2⟩
  have hid : @MeasurableSpace.comap (Smp p) (Smp p) id (Gw p v Y t) = Gw p v Y t := @MeasurableSpace.comap_id _ (Gw p v Y t)
  have key := @pull_gen (Smp p) (Smp p) _ (Gw p v Y t) (wpField (ps p).r) hP id (sheet p) N O punctured N35_1.punct_admissible (measurable_id'' hG) hD (hO.mono fun k h => h.2)
    (fun ξ => by
      rw [hid]
      filter_upwards [hN.green.2.2 ξ, hO] with k h1 h2
      rw [h1, h2.1]) γ' β' V hVc (fun w _ => hγ' w) hβc (fun w _ => hβ' w)
    (by
      filter_upwards [hO, hSa] with k h1 h2 z hz hc
      simp only [id] at hc ⊢
      rw [hVe k h2] at hc ⊢
      rw [h1.1] at hz
      exact ext_closed hz hc) ψ
  rw [hid] at key
  -- the readings are the chart and its summand
  have hfe : (fun x => cis (restrictField punctured (φ x) ψ)) =ᵐ[wpField (ps p).r] fun x => cis (pullAdd punctured (γ' x) (β' x) (sheet p x) ψ) := by
    filter_upwards [hB, hl, hSa] with x h1 h2 h3
    rw [based_sheet (hrd x h3) (h1 _ h2), N14_1.pullAdd_congrOn (ec x h3).1 (ec x h3).2]
  filter_upwards [key, condExp_congr_ae (m := Gw p v Y t) hfe, hO, hSa] with k h1 h2 h3 h4
  rw [h2]
  refine h1.trans ?_
  show charGaussian (pullAdd punctured (γ' k) (β' k) (N k) ψ) (greenCov {w | w ∈ points punctured ∧ γ' k w ∈ points (O k)} ψ ψ) = _
  have e3 : {w | w ∈ points punctured ∧ γ' k w ∈ points (O k)} = {w | w ∈ D \ {0} ∧ chart p v k w ∈ rest p v Y t k} := by
    ext w
    rw [h3.1]
    constructor
    · rintro ⟨a, b⟩; exact ⟨hpu ▸ a, by rw [← (ec k h4).1 a]; exact b⟩
    · rintro ⟨a, b⟩
      have a' : w ∈ points punctured := hpu ▸ a
      exact ⟨a', by rw [(ec k h4).1 a']; exact b⟩
  rw [N14_1.pullAdd_congrOn (ec k h4).1 (ec k h4).2, e3]

end IGBlueprint.Lib.N79_1Fsd
