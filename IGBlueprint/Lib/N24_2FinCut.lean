import IGBlueprint.Lib.N24_2FinCap
import IGBlueprint.Lib.N24_2FinGeo
import IGBlueprint.Lib.N24_1FinFib
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N21_1PairRadialOneContact

/-!
# Node 24.2: the field reads the first piece of the path

`Xi (cod δ r)` is the code of the path stopped at the short time `δ`, on the event that its driver
oscillates by at most `1/128` before `δ`. By the graph statement of node 24.1, applied to a uniform
opening, the field of a surviving pair recovers it (`read_first`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N35_2Fin (Cls Good ae_good)
open IGBlueprint.Lib.N24_1Fin (Reg Geo Gd GSet geo_of_valid exists_gset exists_cutM XF localField_eq measurable_XF)

variable {q μ b C ε : ℝ} {a e : CircleWord} {r r' : Radial} {δ : ℝ≥0}

/-- Codes of paths whose driver oscillates by at most `1/128`. -/
def Osc : Set RadialCode :=
  {c | ∀ u : ℚ≥0, |(decodeRadial c).W (u : ℝ≥0) - (decodeRadial c).W 0| ≤ 1 / 128}

theorem measurableSet_Osc : MeasurableSet Osc := by
  have h : ∀ t : ℝ≥0, Measurable fun c : RadialCode => (decodeRadial c).W t := fun t =>
    measurable_decodeRadial_W.comp (measurable_id.prodMk measurable_const)
  have e : Osc = ⋂ u : ℚ≥0, {c : RadialCode |
      |(decodeRadial c).W (u : ℝ≥0) - (decodeRadial c).W 0| ≤ 1 / 128} := by
    ext c; simp [Osc]
  rw [e]
  exact MeasurableSet.iInter fun u =>
    measurableSet_le (((h _).sub (h _)).norm) measurable_const

theorem dense_nnrat : DenseRange ((↑) : ℚ≥0 → ℝ≥0) := fun u => by
  refine mem_closure_of_tendsto (N24_1Fin.tendsto_flr u) (Eventually.of_forall fun n => ?_)
  exact ⟨(⌊(2 : ℝ≥0) ^ n * u⌋₊ : ℚ≥0) / 2 ^ n, by simp [N24_1Fin.flr]⟩

theorem osc_cod (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (δ : ℝ≥0) :
    cod δ r ∈ Osc ↔ ∀ u ≤ δ, |r.W u - r.W 0| ≤ 1 / 128 := by
  have h0 : (stp δ r).W 0 = r.W 0 := stp_W zero_le r
  constructor
  · intro ho u hu
    have hc : Continuous fun s : ℝ≥0 => |(stp δ r).W s - r.W 0| :=
      ((stp_cset δ h).1.sub continuous_const).abs
    have hcl : IsClosed {s : ℝ≥0 | |(stp δ r).W s - r.W 0| ≤ 1 / 128} := isClosed_le hc continuous_const
    have hsub : range ((↑) : ℚ≥0 → ℝ≥0) ⊆ {s : ℝ≥0 | |(stp δ r).W s - r.W 0| ≤ 1 / 128} := by
      rintro _ ⟨s, rfl⟩
      have := ho s
      rw [decode_cod h hl, h0] at this
      exact this
    have := closure_minimal hsub hcl (dense_nnrat u)
    rwa [mem_ofPred_eq, stp_W hu] at this
  · intro ho u
    rw [decode_cod h hl, h0]
    exact ho _ (min_le_left _ _)

/-- The code, read on the event of small oscillation. -/
def Xi (c : RadialCode) : RadialCode := if c ∈ Osc then c else default

theorem measurable_Xi : Measurable Xi := Measurable.ite measurableSet_Osc measurable_id measurable_const

theorem cod_congr (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (h' : r' ∈ N21_3.Cset) (hl' : r'.life = ⊤)
    (hW : ∀ u ≤ δ, r.W u = r'.W u) (hV : ∀ u ≤ δ, ∀ i, r.V i u = r'.V i u) : cod δ r = cod δ r' := by
  rw [cod_eq h hl, cod_eq h' hl']
  have : stp δ r = stp δ r' := by
    unfold stp
    congr 1
    · funext s; exact hW _ (min_le_left _ _)
    · funext i s; exact hV _ (min_le_left _ _) i
  rw [this]

theorem Rg.reg {o : Opening} (h : Rg q μ a ε e r) (ho : o.a = e) : Reg o r :=
  ⟨h.good.valid, h.gp.life, h.gp.cset.1, by rw [ho]; exact h.W_zero⟩

/-- Two good paths with the same opened path have the same first piece. -/
theorem xi_eq {o : Opening} (hs : Std o) (h : Rg q μ a ε e r) (h' : Rg q μ a ε e r') (ho : o.a = e)
    (hδ : (δ : ℝ) < 1 / 65536) (hc : o.cut r = o.cut r') : Xi (cod δ r) = Xi (cod δ r') := by
  have key : ∀ {r r' : Radial}, Rg q μ a ε e r → Rg q μ a ε e r' → o.cut r = o.cut r' →
      cod δ r ∈ Osc → cod δ r = cod δ r' := by
    intro r r' h h' hc hm
    have hlt := lt_time hs (h.reg ho) hδ ((osc_cod h.gp.cset h.gp.life δ).1 hm)
    have hW : ∀ u ≤ δ, r.W u = r'.W u := fun u hu =>
      cut_inj (h.reg ho) (h'.reg ho) (geo_of_valid hs.valid) hc u (hu.trans hlt.le)
    obtain ⟨B, hB⟩ := h.gp.sol
    obtain ⟨B', hB'⟩ := h'.gp.sol
    exact cod_congr h.gp.cset h.gp.life h'.gp.cset h'.gp.life hW
      (radial_force_eq_of_driver_eq hB hB' (by rw [h.gp.life]; exact le_top)
        (by rw [h'.gp.life]; exact le_top) hW)
  by_cases hm : cod δ r ∈ Osc
  · rw [key h h' hc hm]
  · by_cases hm' : cod δ r' ∈ Osc
    · rw [key h' h hc.symm hm']
    · rw [Xi, Xi, ite_eq_right hm, ite_eq_right hm']

/-- **The field recovers the first piece of the path.** -/
theorem read_first
    (h24 : ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J)
    (hq : 0 < q) (hε : 0 < ε) (he : Cls a ε e) {J : Measure DiskPair} (hJ : DiskSurvival q b C e J)
    (hδ : (δ : ℝ) < 1 / 65536) : Recovers J Prod.snd fun x => Xi (cod δ x.1) := by
  obtain ⟨o, ho, hs⟩ := exists_opening (legal_of_cls hε he)
  have hpJ : IsProbabilityMeasure J := hJ.1
  have g := geo_of_valid hs.valid
  have hR0 := ae_rg (μ := b / Real.sqrt q) hq hε he
  have hR : ∀ᵐ x ∂J, Rg q (b / Real.sqrt q) a ε e x.1 := ae_pair hJ.2.1.1 hR0
  have hgd : ∀ᵐ r ∂J.map Prod.fst, Gd q (b / Real.sqrt q) o r := by
    rw [hJ.2.1.1]
    filter_upwards [hR0] with r hr
    exact ⟨hr.reg ho, by rw [ho]; exact hr.gp.sol⟩
  obtain ⟨A⟩ := exists_gset hgd
  obtain ⟨c, hcm, hc⟩ := exists_cutM A g
  obtain ⟨-, -, G, hG, hGJ, -⟩ := h24 q b C o hq hs.valid J (by rw [ho]; exact hJ)
  have hLm : Measurable (o.localField q b C) := by
    have : o.localField q b C = fun h => restrictField (hCap (2 * o.R)) (XF (geo_of_valid hs.valid) q b C h) :=
      funext (localField_eq hs.valid q b C)
    rw [this]
    exact (N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp (measurable_XF _ q b C)
  have hΦ : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) J := by
    refine ⟨fun x => (c x.1, o.localField q b C x.2),
      (hcm.comp measurable_fst).prodMk (hLm.comp measurable_snd), ?_⟩
    filter_upwards [A.ae] with x hx
    rw [hc _ hx]
  have hread : ∀ᵐ x ∂J, G (o.localField q b C x.2) = o.cut x.1 := ae_of_ae_map hΦ hGJ
  have hXm : Measurable fun x : DiskPair => Xi (cod δ x.1) :=
    measurable_Xi.comp ((measurable_cod δ).comp measurable_fst)
  obtain ⟨f, hf, hfe⟩ := N26_1Fin.inj_factor (P := J)
    (stdAe_pair (hR.mono fun x hx => hx.gp.cset)) (F := Prod.snd) measurable_snd.aemeasurable
    (G := fun x : DiskPair => Xi (cod δ x.1)) hXm.aemeasurable (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl)
    (E := {x | Rg q (b / Real.sqrt q) a ε e x.1 ∧ G (o.localField q b C x.2) = o.cut x.1})
    (by filter_upwards [hR, hread] with x h1 h2; exact ⟨h1, h2⟩) (by
      rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ hxy
      refine xi_eq hs h1 h3 ho hδ ?_
      rw [← h2, ← h4, hxy])
  exact ⟨measurable_snd.aemeasurable, f, hf, hfe.mono fun x hx => hx.symm⟩

end IGBlueprint.Lib.N24_2Fin
