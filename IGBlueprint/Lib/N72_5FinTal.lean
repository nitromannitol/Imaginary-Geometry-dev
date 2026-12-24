import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N72_3FinTop
import IGBlueprint.Lib.N60_4FinAsm

/-!
# Node 72.5: the tails of late bands

`late_tail`: a tail of a side of the band of the path up to the full fusion is a tail of the side of each late band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N62_7Fin (up up_inj up_ne Clocked exists_clocked)
open IGBlueprint.Lib.N60_4Fin (toModel toModel_cont toModel_inj toModel_pole toModel_half ofModel_cont ofModel_inj Fresh modelStep one_disc one_cdisc
  part_tr part_all part_finish run_cont suffix_map model_back fillStep tailStep i0 i1)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen)

variable {p : ConeProfile} {r : Radial}

/-- Lifted bands at a dense set of times. -/
def DenseB (p : ConeProfile) (r : Radial) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ T p r → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt r v X ∧ W.encloses X

/-- The clock in the disc. -/
structure Clk (p : ConeProfile) (r : Radial) (χ : ℝ → ℝ) : Prop where
  cont : ContinuousOn χ (Icc 0 1)
  mono : MonotoneOn χ (Icc 0 1)
  zero : χ 0 = 0
  one : χ 1 = 1
  lt : ∀ v ∈ Ico (0 : ℝ) 1, χ v < 1
  part : ∀ (t : ℝ≥0) (X : Curve), t ≤ T p r → LiftAt r t X → ((old p r).map toModel).part 0 (χ (t / T p r)) = X.map toModel

theorem exists_clk (h : Good p r) : ∃ χ, Clk p r χ := by
  obtain ⟨φ, hφ⟩ := h.exists_clock
  obtain ⟨σ, hσ⟩ := exists_seen (c := old p r) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  have hT := h.T_pos
  refine ⟨fun v => σ (φ v), hσ.cont.comp_continuousOn hφ.toClk.cont, fun v hv v' hv' hvv => hσ.mono.monotoneOn (hφ.maps hv) (hφ.maps hv') (hφ.mono hv hv' hvv), ?_, ?_,
    fun v hv => ?_, fun t X ht hX => ?_⟩
  · show σ (φ 0) = 0; rw [show φ 0 = 0 from hφ.toClk.zero, hσ.zero]
  · show σ (φ 1) = 1; rw [hφ.one, hσ.one]
  · have := hσ.mono (hφ.maps ⟨hv.1, hv.2.le⟩) i1 (h.clock_lt hφ hv); rwa [hσ.one] at this
  · have hvI : (t : ℝ) / T p r ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 ht⟩
    have h5 := hσ.part i0 (hφ.maps hvI) (hφ.maps hvI).1
    rw [hσ.zero] at h5
    show ((old p r).map toModel).part 0 (σ (φ (t / T p r))) = _
    rw [h5, ← h.stop hφ ht hX]

/-- The lifted path in the disc. (ADAPTED COPY of `N72_3Fin.Good.fresh`, with less asked of the bands.) -/
theorem fresh_of (h : Good p r) (hd : DenseB p r) {χ : ℝ → ℝ} (hχ : Clk p r χ) : Fresh 5 ((old p r).map toModel) := by
  obtain ⟨φ, hφ⟩ := h.exists_clock
  obtain ⟨σ, hσ⟩ := exists_seen (c := old p r) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  have hl := h.old_lift
  have hst : ((old p r).map toModel).start = pt 1 := by rw [hσ.start, hl.start, toModel_pole]
  refine ⟨by rw [hst]; exact one_disc, by rw [hst]; exact one_cdisc, ?_, ?_, fun a b ha hab hb => ?_⟩
  · rw [hσ.trace, hst]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hp : x = pole
    · left; rw [hp, toModel_pole]
    · right; exact toModel_half (hl.sub hx) hp
  · have h1 := hσ.times (z := (old p r).finish) ⟨1, i1, rfl⟩
    rw [h.old_new hφ, image_singleton, hσ.one] at h1
    rw [hσ.finish]; exact h1
  · have hiv := intermediate_value_Icc zero_le_one hχ.cont
    rw [hχ.zero, hχ.one] at hiv
    obtain ⟨t₁, h1, e1⟩ := hiv (show a + (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    obtain ⟨t₂, h2, e2⟩ := hiv (show a + 2 * (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    have h12 : t₁ < t₂ := by
      by_contra hn
      have := hχ.mono h2 h1 (not_lt.1 hn)
      rw [e1, e2] at this; linarith
    have hT := h.T_pos
    obtain ⟨v, hv, X, W, hX, hW⟩ := hd (T p r * t₁.toNNReal) (T p r * t₂.toNNReal)
      (by rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ h1.1, Real.coe_toNNReal _ h2.1]
          exact mul_lt_mul_of_pos_left h12 hT)
      (by rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ h2.1]; exact mul_le_of_le_one_right hT.le h2.2)
    have g1 := NNReal.coe_lt_coe.2 hv.1
    have g2 := NNReal.coe_lt_coe.2 hv.2
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h1.1, ← lt_div_iff₀' hT] at g1
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h2.1, ← div_lt_iff₀' hT] at g2
    have hvI : (v : ℝ) / T p r ∈ Icc (0 : ℝ) 1 := ⟨h1.1.trans g1.le, g2.le.trans h2.2⟩
    have hvT : v ≤ T p r := (div_le_one hT).1 hvI.2
    have h3 := hχ.mono h1 hvI g1.le
    have h4 := hχ.mono hvI h2 g2.le
    rw [e1] at h3
    rw [e2] at h4
    refine ⟨χ (v / T p r), ⟨by linarith, by linarith⟩, W.projected toModel, ?_⟩
    rw [hχ.part v X hvT hX]
    exact (modelStep 5 X narrow5 hX.sub hX.zero).1 W hW

/-- **The tails of late bands.** (ADAPTED COPY of `N60_4Fin.late_band`.) -/
theorem late_tail (h : Good p r) (hd : DenseB p r) {Z : BankPair} (hZ : Z.encloses (old p r)) (s : Side) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ t₀ < T p r, ∀ t ∈ Ioo t₀ (T p r), ∀ (X : Curve) (W : BankPair), LiftAt r t X → W.encloses X → ((Z s).part θ 1).suffixOf (W s) := by
  obtain ⟨χ, hχ⟩ := exists_clk h
  have hFr := fresh_of h hd hχ
  have hT := h.T_pos
  have hl := h.old_lift
  have hZb := (modelStep 5 _ narrow5 hl.sub hl.zero).1 Z hZ
  set X' := (old p r).map toModel with hX'
  set A := Z s with hA
  have hAs : A.Simple := (hZ.1.1 s).1
  obtain ⟨ρ, hρ⟩ := exists_seen (c := A) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  have hθI : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  have hXf : X'.finish = toModel (old p r).finish := (N7_4Fin.map_facts' toModel_cont.continuousOn).2.1
  have hfin : X'.finish ∉ toModel '' (A.run '' Icc θ 1) := by
    rintro ⟨_, ⟨v, hv, rfl⟩, e⟩
    rw [hXf] at e
    have h1 : A.run v = A.run 0 := (toModel_inj e).trans (hZ.1.1 s).2.1.symm
    have := hAs ⟨hθ.1.le.trans hv.1, hv.2⟩ i0 h1
    linarith [hv.1, hθ.1]
  have hTc : IsClosed (toModel '' (A.run '' Icc θ 1)) := ((isCompact_Icc.image (run_cont A)).image toModel_cont).isClosed
  obtain ⟨B, hB, hBc, hBs⟩ := exists_mem_nhds_isClosed_subset (hTc.isOpen_compl.mem_nhds hfin)
  obtain ⟨O, hOB, hO, hfO⟩ := mem_nhds_iff.1 hB
  obtain ⟨σ₀, hσ₀, hrun, hfill⟩ := fillStep 5 X' hFr O hO hfO
  have hiv := intermediate_value_Icc zero_le_one hχ.cont
  rw [hχ.zero, hχ.one] at hiv
  obtain ⟨v₀, hv₀, e₀⟩ := hiv (show (σ₀ + 1) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hσ₀.1], by linarith [hσ₀.2]⟩)
  have hv1 : v₀ < 1 := hv₀.2.lt_of_ne fun e => by rw [e, hχ.one] at e₀; linarith [hσ₀.2]
  refine ⟨T p r * v₀.toNNReal, ?_, fun t ht X W hX hW => ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv₀.1]; exact mul_lt_of_lt_one_right hT hv1
  have g1 := NNReal.coe_lt_coe.2 ht.1
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hv₀.1, ← lt_div_iff₀' hT] at g1
  have g2 : (t : ℝ) / T p r < 1 := (div_lt_one hT).2 (NNReal.coe_lt_coe.2 ht.2)
  have hvI : (t : ℝ) / T p r ∈ Icc (0 : ℝ) 1 := ⟨by positivity, g2.le⟩
  set c := χ (t / T p r) with hc
  have hσt : c ∈ Ioo σ₀ 1 := ⟨by have := hχ.mono hv₀ hvI g1.le; rw [e₀] at this; linarith [hσ₀.2], hχ.lt _ ⟨hvI.1, g2⟩⟩
  have hWb : (W.projected toModel).bandLaw 5 (X'.part 0 c) := by
    rw [hχ.part t X ht.2.le hX]
    exact (modelStep 5 X narrow5 hX.sub hX.zero).1 W hW
  have hs0 : (0 : ℝ) ≤ c := hσ₀.1.trans hσt.1.le
  have hYtr : (X'.part 0 c).trace = X'.run '' Icc 0 c := part_tr _ le_rfl hs0 hσt.2.le
  have hYX : (X'.part 0 c).trace ⊆ X'.trace := by rw [hYtr]; exact image_mono (Icc_subset_Icc_right hσt.2.le)
  have hf1 := hfill _ hσt ⟨_, hWb⟩ 1 ⟨hσt.2.le, le_rfl⟩
  rw [part_all] at hf1
  have hf2 : planarFill (X'.part 0 c).trace ⊆ planarFill X'.trace := compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 hYX))
  have hd1 : X'.trace \ B = (X'.part 0 c).trace \ B := by
    refine Subset.antisymm ?_ (sdiff_subset_sdiff_left hYX)
    rintro _ ⟨⟨v, hv, rfl⟩, hvB⟩
    refine ⟨?_, hvB⟩
    rw [hYtr]
    refine ⟨v, ⟨hv.1, not_lt.1 fun hlt => hvB (hOB (hrun ⟨v, ⟨(hσt.1.trans hlt).le, hv.2⟩, rfl⟩))⟩, rfl⟩
  have hd2 : planarFill X'.trace \ B = planarFill (X'.part 0 c).trace \ B :=
    Subset.antisymm (fun x hx => ⟨hf1 ⟨hx.1, fun hxO => hx.2 (hOB hxO)⟩, hx.2⟩) (sdiff_subset_sdiff_left hf2)
  have h1 := tailStep 5 X' _ _ _ B hFr.start hFr.sub ⟨_, ⟨hs0, hσt.2.le⟩, rfl⟩ hZb hWb hBc hd1 hd2 (by
    rw [part_finish]; exact hOB (hrun ⟨_, ⟨hσt.1.le, hσt.2.le⟩, rfl⟩)) s (ρ θ) ⟨hρ.zero ▸ hρ.mono i0 hθI hθ.1, hρ.one ▸ hρ.mono hθI i1 hθ.2⟩ (fun r hr hrB => by
      obtain ⟨v, hv, rfl⟩ := hρ.surj ⟨(hρ.mem hθI).1.trans hr.1, hr.2⟩
      refine hBs hrB ?_
      show (A.map toModel).run (ρ v) ∈ _
      rw [hρ.run v hv]
      exact ⟨_, ⟨v, ⟨(hρ.mono.le_iff_le hθI hv).1 hr.1, hv.2⟩, rfl⟩, rfl⟩)
  have h2 := hρ.part hθI i1 hθI.2
  rw [hρ.one] at h2
  have h3 : ((A.part θ 1).map toModel).suffixOf ((W s).map toModel) := by rw [← h2]; exact h1
  have h4 := suffix_map ofModel_cont ofModel_inj h3
  rwa [model_back, model_back] at h4

end IGBlueprint.Lib.N72_5Fin
