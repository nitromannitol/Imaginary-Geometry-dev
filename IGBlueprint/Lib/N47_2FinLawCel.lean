import IGBlueprint.Lib.N47_2FinLawGeo
import IGBlueprint.Lib.N47_2FinLawPre
import IGBlueprint.Lib.N19_1CorKer
import IGBlueprint.Lib.N47_2FinWalOrd

/-!
# Node 47.2, step `LawStep`: the component charts of the first paper as charts of cells

`Geom.scale`: a chart of a cell is the component chart up to a dilation. `geom_of`: the component chart extends to a chart of the cell.
The lift: `N47_2FinLawPal.lean`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open InteractingSLE (betweenComponents IsComponentChart)

variable {L R c₀ : Curve} {sp : SphereMap} {g : ℂ → ℂ} {C : Chamber} {V : Set ℂ} {ch : InteractingSLE.Chart}

theorem closed_finite (c : Curve) : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe

/-- **A component chart with its chamber**: the exit of the chamber is the value at the origin. -/
structure Cel (L R : Curve) (V : Set ℂ) (ch : InteractingSLE.Chart) (C : Chamber) : Prop where
  mem : V ∈ betweenComponents R.finiteTrace L.finiteTrace
  gap : C.gap L R
  reg : C.U = pt '' V
  cht : IsComponentChart R.finiteTrace L.finiteTrace V ch
  zero : ∃ p₀ : ℂ, Tendsto ch.2.1 (𝓝[QuantumZipper.H] 0) (𝓝 p₀) ∧ pt p₀ = C.leave

theorem Cel.isOpen (h : Cel L R V ch C) : IsOpen V :=
  InteractingSLE.Theorem14.GW4Reg.isOpen_of_mem_betweenComponents (closed_finite R) (closed_finite L) h.mem

theorem Cel.off (h : Cel L R V ch C) : ∀ z ∈ V, z ∉ R.finiteTrace := by
  obtain ⟨z, -, -, -, rfl⟩ := h.mem
  exact fun w hw hwR => (connectedComponentIn_subset _ _ hw).2 (Or.inl hwR)

theorem common (hf : frontierOrder L R c₀) (h : Cel L R V ch C) : ∀ z, z ∈ insert pole (pt '' R.finiteTrace) →
    z ∈ insert pole (pt '' L.finiteTrace) → z ∈ frontier (pt '' V) → z = C.leave ∨ z = C.enter := fun z h1 h2 h3 =>
  N17_1Fin.gap_common h.gap hf.1 hf.2.1 hf.2.2.2.2.1 (by rw [N17_1Fin.trace_of_finite hf.2.2.2.1]; exact h1)
    (by rw [N17_1Fin.trace_of_finite hf.2.2.1]; exact h2) (h.reg ▸ h3)

/-- **A chart of the cell is the component chart up to a dilation.** -/
theorem Geom.scale (hf : frontierOrder L R c₀) (hG : Geom L R sp g) (h : Cel L R V ch C) {z₀ : ℂ} (hz₀ : z₀ ∈ H) (hzV : g z₀ ∈ V) :
    g '' H = V ∧ sp (pt 0) = C.leave ∧ sp pole = C.enter ∧ ∃ β : ℝ, 0 < β ∧ ∀ z ∈ H, ch.2.1 z = g (β * z) := by
  have hV : g '' H = V := by
    rw [hG.comp hz₀]
    obtain ⟨v, -, -, -, rfl⟩ := h.mem
    exact (connectedComponentIn_eq hzV).symm
  have hst := hG.strip
  rw [hV] at hst
  have hcom := common hf h
  have hmem : ∀ q ∈ closure half, q ∉ half → sp q ∈ frontier (pt '' V) := fun q hq hn => by
    have ho : IsOpen (pt '' (g '' H)) := OnePoint.isOpenMap_coe _ hG.gopen
    rw [← hV, ho.frontier_eq, hG.pt_image]
    refine ⟨(hG.cont q hq).mono subset_closure |>.mem_closure_image hq, ?_⟩
    rintro ⟨w, hw, e⟩
    exact hn (hG.inj hq (subset_closure hw) e.symm ▸ hw)
  have hp0 : pt 0 ∈ closure half := pt_cl (by simpa using real_cl 0)
  have e0 : sp (pt 0) = pt (g 0) := hG.val 0 (by simpa using real_cl 0)
  have hpf : pole ∈ closure half := N17_2Chart.pole_mem
  have h0 : sp (pt 0) = C.leave ∨ sp (pt 0) = C.enter := hcom _
    (by rw [← N17_1Fin.trace_of_finite hf.2.2.2.1, e0]; simpa using hG.rgt 0 le_rfl)
    (by rw [← N17_1Fin.trace_of_finite hf.2.2.1, e0]; simpa using hG.lft 0 le_rfl)
    (hmem _ hp0 (by rintro ⟨w, hw, e⟩; exact off_real hw 0 (by rw [OnePoint.coe_injective e]; simp)))
  have h1 : sp pole = C.leave ∨ sp pole = C.enter := hcom _
    (by rw [← N17_1Fin.trace_of_finite hf.2.2.2.1]; exact hG.far.2)
    (by rw [← N17_1Fin.trace_of_finite hf.2.2.1]; exact hG.far.1)
    (hmem _ hpf (by rintro ⟨w, hw, e⟩; exact OnePoint.coe_ne_infty _ e))
  have hne : sp (pt 0) ≠ sp pole := fun e => OnePoint.coe_ne_infty (0 : ℂ) (hG.inj hp0 hpf e)
  have hle : sp (pt 0) = C.leave ∧ sp pole = C.enter := by
    rcases h0 with h0 | h0
    · exact ⟨h0, h1.resolve_left fun h2 => hne (h0.trans h2.symm)⟩
    · have h2 := h1.resolve_right fun h2 => hne (h0.trans h2.symm)
      have h3 := hG.ord.1
      rw [h0, h2] at h3
      have h4 : L.firstTime {C.leave} = L.firstTime {C.enter} := le_antisymm h.gap.2.2.1.2.2 h3.2.2
      have h5 : C.leave = C.enter := by
        rw [← N47_2Fin.first_run h.gap.2.2.1.1, h4, N47_2Fin.first_run h.gap.2.2.1.2.1]
      exact ⟨h0.trans h5.symm, h2.trans h5⟩
  obtain ⟨p₀, hp₀, hpl⟩ := h.zero
  obtain ⟨β, hβ, hsc⟩ := N17_1Fin.chart_scale hst h.isOpen (closed_finite R) (closed_finite L) h.off (by
    rw [hle.1, hle.2]; exact hcom) h.cht hp₀ (hpl.trans hle.1.symm)
  refine ⟨hV, hle.1, hle.2, β, hβ, fun z hz => ?_⟩
  have h2 := hsc z hz
  rw [hG.val _ (subset_closure (dil_memH hβ hz))] at h2
  exact OnePoint.coe_injective h2

/-- **The component chart extends to a chart of the cell.** -/
theorem Cel.geom (hf : frontierOrder L R c₀) (h : Cel L R V ch C) : ∃ sp g, Geom L R sp g ∧ (∀ z ∈ H, g z = ch.2.1 z) ∧
    sp (pt 0) = C.leave ∧ sp pole = C.enter := by
  have hst : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec h.gap.1
  have hste := N15_7Fin.chart_exchange hst
  rw [h.reg] at hste
  obtain ⟨p₀, hp₀, hpl⟩ := h.zero
  obtain ⟨β, hβ, hsc⟩ := N17_1Fin.chart_scale hste h.isOpen (closed_finite R) (closed_finite L) h.off (common hf h) h.cht hp₀ hpl
  set sp : SphereMap := (C.chart ∘ exchange) ∘ dilation β with hsp
  have hdm : MapsTo (dilation β) (closure half) (closure half) := fun q hq => by
    rcases half_cases hq with rfl | ⟨w, hw, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact pt_cl (dil_mem hβ hw)
  have hdi : Function.Injective (dilation β) := by
    intro q r e
    induction q using OnePoint.rec with
    | infty =>
      induction r using OnePoint.rec with
      | infty => rfl
      | coe z => exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe w =>
      induction r using OnePoint.rec with
      | infty => exact absurd e (OnePoint.coe_ne_infty _)
      | coe z =>
        have e1 : (β : ℂ) * w = β * z := OnePoint.coe_injective e
        exact congrArg _ (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ.ne') e1)
  have hc : ContinuousOn sp (closure half) := hste.1.1.2.comp (N17_1Fin.dil_cont hβ).continuousOn hdm
  have hi : InjOn sp (closure half) := hste.2.comp hdi.injOn hdm
  have e0 : sp (pt 0) = C.leave := by
    show (C.chart ∘ exchange) (pt (β * 0)) = _
    rw [mul_zero]; exact hste.1.2.1
  have e1 : sp pole = C.enter := hste.1.2.2
  have eH : ∀ z ∈ H, sp (pt z) = pt (ch.2.1 z) := fun z hz => (hsc z hz).symm
  have hzL : pole ∈ L.trace := by rw [N17_1Fin.trace_of_finite hf.2.2.1]; exact mem_insert _ _
  have hzR : pole ∈ R.trace := by rw [N17_1Fin.trace_of_finite hf.2.2.2.1]; exact mem_insert _ _
  have hne : ∀ z ∈ closure H, sp (pt z) ≠ pole := fun z hz e => by
    have h1 : pole ∈ frontier C.U := by
      have ho : IsOpen (pt '' V) := OnePoint.isOpenMap_coe _ h.isOpen
      rw [h.reg, ho.frontier_eq]
      refine ⟨?_, by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e⟩
      rw [← e]
      have h2 : sp (pt z) ∈ closure (sp '' half) := ((hc _ (pt_cl hz)).mono subset_closure).mem_closure_image (pt_cl hz)
      refine closure_mono ?_ h2
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [eH w hw]
      exact mem_image_of_mem _ (h.cht.2.2.1 hw)
    rcases N17_1Fin.gap_common h.gap hf.1 hf.2.1 hf.2.2.2.2.1 hzR hzL h1 with h2 | h2
    · exact OnePoint.coe_ne_infty _ (hpl.trans h2.symm)
    · exact OnePoint.coe_ne_infty _ (hi (pt_cl hz) N17_2Chart.pole_mem (e.trans (h2.trans e1.symm)))
  have hval : ∀ z ∈ closure H, sp (pt z) = pt (value (sp (pt z))) := fun z hz => (N47_2Fin.Wal.pt_value' (hne z hz)).symm
  have eg : ∀ z ∈ H, value (sp (pt z)) = ch.2.1 z := fun z hz => by rw [eH z hz]; rfl
  have hoff : ∀ z ∈ H, ch.2.1 z ∈ QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) := fun z hz => by
    have h1 := h.cht.2.2.1 hz
    obtain ⟨v, -, -, -, rfl⟩ := h.mem
    exact connectedComponentIn_subset _ _ h1
  have hlim : ∀ x : ℝ, Tendsto ch.2.1 (𝓝[H] (x : ℂ)) (𝓝 (value (sp (pt x)))) := fun x => by
    have h1 : Tendsto (fun z : ℂ => sp (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (sp (pt x))) :=
      ((hc _ (pt_cl (real_cl x))).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz using pt_cl (subset_closure hz)⟩)
    rw [hval _ (real_cl x)] at h1
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.tendsto_nhds_iff.2 (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using eH z hz
  have hwall : ∀ x : ℝ, (0 < x → value (sp (pt x)) ∈ R.finiteTrace) ∧ (x < 0 → value (sp (pt x)) ∈ L.finiteTrace) := fun x => by
    have := nebot_real x
    obtain ⟨p, hp, h1, h2⟩ := h.cht.2.2.2.2.1 x
    have h3 : p = value (sp (pt x)) := tendsto_nhds_unique hp (hlim x)
    exact ⟨fun hx => h3 ▸ h1 hx, fun hx => h3 ▸ h2 hx⟩
  refine ⟨sp, fun z => value (sp (pt z)), ⟨hc, ?_, hval, hi, fun z hz => ?_, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩, eg, e0, e1⟩
  · exact (InteractingSLE.Theorem14.GW3Word.differentiableOn_inv_of_isComponentChart h.cht h.isOpen).congr eg
  · show value (sp (pt z)) ∈ H
    rw [eg z hz]; exact (hoff z hz).1
  · show pt (value (sp (pt z))) ∉ _ ∧ pt (value (sp (pt z))) ∉ _
    rw [eg z hz]; exact ⟨fun h => (hoff z hz).2 (Or.inr h), fun h => (hoff z hz).2 (Or.inl h)⟩
  · rcases hx.lt_or_eq with h1 | rfl
    · exact (hwall x).1 h1
    · rw [← hval _ (real_cl 0), Complex.ofReal_zero, e0]; exact h.gap.2.2.2.1.1
  · rcases hx.lt_or_eq with h1 | rfl
    · exact (hwall x).2 h1
    · rw [← hval _ (real_cl 0), Complex.ofReal_zero, e0]; exact h.gap.2.2.1.1
  · rw [e1]; exact ⟨h.gap.2.2.1.2.1, h.gap.2.2.2.1.2.1⟩
  · rw [e0, e1]; exact ⟨h.gap.2.2.1, h.gap.2.2.2.1⟩

end IGBlueprint.Lib.N47_2FinLaw
