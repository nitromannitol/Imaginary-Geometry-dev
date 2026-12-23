import IGBlueprint.Lib.N72_3FinNulDefs
import IGBlueprint.Lib.N72_3FinNulInt
import IGBlueprint.Lib.N72_3FinRnn
import IGBlueprint.Lib.N72_2FinSpa
import IGBlueprint.Lib.N72_2FinAsm

/-!
# Node 72.3, `NullStep`: the split points inside the disc are null

`gap_in`: at a time before the fusion at which the tip is inside the disc, no gap to a mark is `0` or `2π`. `ae_win`: the null sets in all rational
windows. `inStep`: **`InStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : ConeProfile} {r : Radial}

theorem len_marked (p : ConeProfile) : (markedWord p).data.length = p.circular.data.length + 2 := N72_2Fin.marked_len p

/-- The first mark. -/
def iF (p : ConeProfile) : (markedWord p).Idx := ⟨0, by rw [len_marked]; omega⟩

/-- The last mark. -/
def iL (p : ConeProfile) : (markedWord p).Idx := ⟨p.circular.data.length + 1, by rw [len_marked]; omega⟩

/-- The gap to a mark is the plain difference. -/
theorem gap_plain (r : Radial) (i : (markedWord p).Idx) (t : ℝ≥0) : r.gap (markedWord p) i t = r.V i.val t - r.W t := by
  unfold Radial.gap; rw [all_offset, add_zero]

/-- **No gap is at an end while the tip is inside the disc.** -/
theorem gap_in (hA : AllGen r.W) (hS : Sol p r) {s : ℝ≥0} (hu : r.untouched (markedWord p) s) (hc : r.tip s ∉ circle) (i : (markedWord p).Idx) :
    r.gap (markedWord p) i s ∈ Ioo 0 (2 * π) := by
  obtain ⟨B, hB⟩ := hS.run
  obtain ⟨⟨x, hx⟩, -, -, h⟩ := hu
  set a := r.V 0 s with ha
  set b := r.V ((markedWord p).data.length - 1) s with hb
  have hab : a < b := hx.1.trans hx.2
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hcl : IsClosed {x : ℝ | radialInv r.W s (cis x) ∈ circle} :=
    Metric.isClosed_sphere.preimage ((hA.gen0 s).1.comp_continuous hcis fun x => cis_cl x)
  have hI : Icc a b ⊆ {x : ℝ | radialInv r.W s (cis x) ∈ circle} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun x hx => (h x hx).1.1) hcl
  have hf : r.gap (markedWord p) (iF p) s = a - r.W s := gap_plain r _ s
  have hl : r.gap (markedWord p) (iL p) s = b - r.W s := by
    rw [gap_plain]
    have : (iL p).val = (markedWord p).data.length - 1 := by
      have h2 := len_marked p
      show p.circular.data.length + 1 = _; omega
    rw [this]
  have hfi : iF p ≤ i := Fin.le_def.2 (Nat.zero_le _)
  have hli : i ≤ iL p := by
    have h1 := i.isLt
    have h2 := len_marked p
    exact Fin.le_def.2 (show i.val ≤ p.circular.data.length + 1 by omega)
  have h1 := hB.mono _ _ s hfi
  have h2 := hB.mono _ _ s hli
  have h3 := hB.mem (iF p) s
  have h4 := hB.mem (iL p) s
  have h5 := hB.mem i s
  rw [hf] at h1 h3
  rw [hl] at h2 h4
  refine ⟨lt_of_le_of_ne h5.1 fun h0 => hc ?_, lt_of_le_of_ne h5.2 fun h0 => hc ?_⟩
  · have e : a = r.W s := by linarith [h3.1]
    have h6 : radialInv r.W s (cis a) ∈ circle := hI ⟨le_rfl, hab.le⟩
    rw [e] at h6
    exact h6
  · have e : b = r.W s + 2 * π * (1 : ℤ) := by push_cast; linarith [h4.2]
    have h6 : radialInv r.W s (cis b) ∈ circle := hI ⟨hab.le, le_rfl⟩
    rw [e, tip_cis] at h6
    exact h6

/-- The two null sets of a window. -/
def Zw (r : Radial) (s t : ℝ≥0) : Set ℝ :=
  Zn (fun u => -(r.W (s + u.toNNReal) - r.W s)) (t - s : ℝ≥0) ∪ (fun x => 2 * π - x) ⁻¹' Zn (fun u => r.W (s + u.toNNReal) - r.W s) (t - s : ℝ≥0)

/-- All gaps keep away from the ends in the window. -/
def Wn (p : ConeProfile) (r : Radial) (s t : ℝ≥0) (m : ℕ) : Prop :=
  ∀ u ∈ Icc s t, ∀ i, r.gap (markedWord p) i u ∈ Icc (1 / ((m : ℝ) + 1)) (2 * π - 1 / ((m : ℝ) + 1))

/-- **The null sets in all rational windows.** -/
theorem ae_win (hp : Fit p) (hl : ∀ᵐ r ∂rad p, r.life = ⊤) :
    ∀ᵐ r ∂rad p, ∀ (s t : ℚ) (m : ℕ), rn s ≤ rn t → Wn p r (rn s) (rn t) m → volume (Zw r (rn s) (rn t)) = 0 := by
  have ho := marked_ordered hp.1
  have hP := prob_rad hp
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (hl.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ae_all_iff.2 fun m => ?_
  by_cases hst : rn s ≤ rn t
  · filter_upwards [win_null (μ := -p.b / Real.sqrt p.K) hp.1.1 ho hk (eps_mem m).1 (eps_mem m).2 hst, hl] with r h1 h2 _ h3
    obtain ⟨h4, h5⟩ := h1 h2 h3
    exact measure_union_null h4 ((quasiMeasurePreserving_sub_left_of_right_invariant volume (2 * π)).preimage_null h5)
  · exact ae_of_all _ fun r h => absurd h hst

/-- A window around an inner time. -/
theorem exists_win (hS : Sol p r) {s v : ℝ≥0} (hs : 0 < s) (hv : s < v) (hin : ∀ i, r.gap (markedWord p) i s ∈ Ioo 0 (2 * π)) :
    ∃ (a t : ℚ) (m : ℕ), rn a < s ∧ s < rn t ∧ rn t < v ∧ Wn p r (rn a) (rn t) m := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : ∀ᶠ m : ℕ in atTop, ∀ i, 1 / ((m : ℝ) + 1) < r.gap (markedWord p) i s ∧ 1 / ((m : ℝ) + 1) < 2 * π - r.gap (markedWord p) i s :=
    eventually_all.2 fun i => (h0.eventually_lt_const (hin i).1).and (h0.eventually_lt_const (by linarith [(hin i).2]))
  obtain ⟨m, hm⟩ := h1.exists
  have h2 : ∀ᶠ u in 𝓝 s, ∀ i, r.gap (markedWord p) i u ∈ Icc (1 / ((m : ℝ) + 1)) (2 * π - 1 / ((m : ℝ) + 1)) :=
    eventually_all.2 fun i => (hS.gap_cont i).continuousAt.eventually_mem (Icc_mem_nhds (hm i).1 (by linarith [(hm i).2]))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs⟩ ⟨v, hv⟩).1 h2
  obtain ⟨a, ha1, ha2⟩ := rn_btwn hl
  obtain ⟨t, ht1, ht2⟩ := rn_btwn (lt_min hu hv)
  exact ⟨a, t, m, ha2, ht1, ht2.trans_le (min_le_right _ _), fun x hx => hsub ⟨ha1.trans_le hx.1, hx.2.trans_lt (ht2.trans_le (min_le_left _ _))⟩⟩

/-- **The split points inside the disc are null.** -/
theorem inStep : InStep := by
  intro p hp
  have hsd := sound' p hp
  have hl : ∀ᵐ r ∂rad p, r.life = ⊤ := hsd.mono fun r h => h.life
  filter_upwards [hsd, ae_sol hp hl, to_path hp (A := fun r => ∀ t, r.beforeFusion (markedWord p) t → r.untouched (markedWord p) t) (N72_2Fin.spanStep p hp.1 (low hp)), ae_win hp hl] with r hs hS hsp hw _
  have hA := hs.gen
  set T₀ := T p r
  have hWc := nz_cont hA.cont
  set Bad : Set ℝ := ⋃ (a : ℚ) (t : ℚ) (m : ℕ), {c | rn a ≤ rn t ∧ rn t < T₀ ∧ Wn p r (rn a) (rn t) m ∧
    ∃ s < (rn t : ℝ), ∃ g, Gu (nz r.W) s T₀ g ∧ g (rn t) ∈ Zw r (rn a) (rn t) ∧ g T₀ = c} with hBad
  have hB0 : volume Bad = 0 := by
    refine measure_iUnion_null fun a => measure_iUnion_null fun t => measure_iUnion_null fun m => ?_
    by_cases h : rn a ≤ rn t ∧ rn t < T₀ ∧ Wn p r (rn a) (rn t) m
    · exact measure_mono_null (fun c hc => hc.2.2.2) (null_fwd hWc (NNReal.coe_lt_coe.2 h.2.1) (hw a t m h.1 h.2.2))
    · exact measure_mono_null (fun c hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩) measure_empty
  have hpre : volume ((fun y : ℝ => 1 + y) ⁻¹' ((fun y : ℝ => 2 * π * y) ⁻¹' Bad)) = 0 := by
    rw [measure_preimage_add, Real.volume_preimage_mul_left (by positivity), hB0, mul_zero]
  have h4 : volume ({-1, 0} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  refine measure_mono_null (fun y hy => ?_) (measure_union_null hpre h4)
  obtain ⟨hyI, ⟨q, s, t, hqs, hst, htT, hsz, hun, hsep⟩, hc⟩ := hy
  by_cases h1 : y = -1
  · exact Or.inr (Or.inl h1)
  by_cases h0 : y = 0
  · exact Or.inr (Or.inr h0)
  refine Or.inl ?_
  have hyI' : y ∈ Ioo (-1 : ℝ) 0 := ⟨lt_of_le_of_ne hyI.1 (Ne.symm h1), lt_of_le_of_ne hyI.2 h0⟩
  have hpi := Real.pi_pos
  set y1 : ℝ := r.W T₀ + 2 * π * y + 2 * π * (1 : ℤ)
  have hy1 : y1 - r.W T₀ = 2 * π * (1 + y) := by simp only [y1]; push_cast; ring
  have hin : y1 - r.W T₀ ∈ Ioo 0 (2 * π) := by
    rw [hy1]; exact ⟨by nlinarith [hyI'.1], by nlinarith [hyI'.2]⟩
  have hcis : cis y1 = cis (r.W T₀ + 2 * π * y) := by
    unfold cis
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by simp only [y1]; push_cast; ring⟩
  have hs1 : radialTip r.W s = radialInv r.W T₀ (cis y1) := by rw [hcis]; exact hsz
  have hc1 : radialTip r.W s ∉ circle := fun h => hc (hsz ▸ h)
  have hsT : s < T₀ := hst.trans htT
  have hsF : (s : ℝ≥0∞) < fusionTime p r := by
    rw [← ENNReal.coe_toNNReal hs.fuse.ne]; exact ENNReal.coe_lt_coe.2 hsT
  have hgin := gap_in hA hS (hsp s (N72_2Fin.before_of_lt hsF)) hc1
  obtain ⟨hG, v, hv, hzn⟩ := ins_zn hA hqs hst htT hin hs1 hc1 (fun u hu h => hun u hu (h.trans hsz)) fun u hu v hv => hsep u hu v hv
  obtain ⟨a, τ, m, ha, hτ, hτv, hwin⟩ := exists_win hS (zero_le.trans_lt hqs) (lt_min hv hsT) hgin
  have hτT := hτv.trans_le (min_le_right _ _)
  show 2 * π * (1 + y) ∈ Bad
  rw [hBad]
  refine mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨τ, mem_iUnion.2 ⟨m, (ha.trans hτ).le, hτT, hwin, s, NNReal.coe_lt_coe.2 hτ, _, hG, ?_, ?_⟩⟩⟩
  · exact hzn _ hτ (hτv.le.trans (min_le_left _ _)) hτT _ ha
  · rw [cg_end hA, hy1]

end IGBlueprint.Lib.N72_3Fin
