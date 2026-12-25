import MoT.S03A2MA

/-!
# 33.P1, part AM: the event "the length exists and its end bands vanish" is Borel

So it can be carried by an equation of laws such as 24.5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B MoT.S03A2M

variable {γ : ℝ}

/-! ## The event is Borel -/

theorem measurable_band_sch (S : Sch ℝ) (M : ℝ) (K : Set ℝ) (j : ℕ) :
    Measurable fun h : HField => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ x in K, ENNReal.ofReal (S.D h s x) := by
  have h0 : Measurable fun p : (HField × ℝ) × ℝ => S.D p.1.1 p.2 p.1.2 := S.meas_D2 hWin
  have hg : Measurable fun p : (HField × ℝ) × ℝ => ((p.1.1, p.2), p.1.2) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have h1 : Measurable fun p : (HField × ℝ) × ℝ => ENNReal.ofReal (S.D p.1.1 p.1.2 p.2) := (h0.comp hg).ennreal_ofReal
  have h2 : Measurable fun p : HField × ℝ => ∫⁻ x in K, ENNReal.ofReal (S.D p.1 p.2 x) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict K) h1
  have h3 : Measurable fun h : HField => ∫⁻ s in ends M (2 ^ j), ∫⁻ x in K, ENNReal.ofReal (S.D h s x) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (ends M (2 ^ j))) h2
  exact h3.const_mul _

/-- The mass of the end bands is a measurable function of the field. -/
theorem measurable_band (M : ℝ) (K : Set ℝ) (j : ℕ) :
    Measurable fun h : HField => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x) := by
  have h := measurable_band_sch (edgeS γ) M K j
  simp only [edgeS_D] at h
  exact h

/-- An open set of the line is exhausted by countably many compact sets. -/
theorem exists_exhaustion {J : Set ℝ} (hJ : IsOpen J) :
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ J) ∧ ∀ L, IsCompact L → L ⊆ J → ∃ n, L ⊆ K n := by
  have hσ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let C : CompactExhaustion J := default
  refine ⟨fun n => Subtype.val '' C n, fun n => (C.isCompact n).image continuous_subtype_val,
    fun n => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun L hL hLJ => ?_⟩
  have h1 : IsCompact ((↑) ⁻¹' L : Set J) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hLJ]; exact hL
  obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact h1
  exact ⟨n, fun x hx => ⟨⟨x, hLJ hx⟩, hn hx, rfl⟩⟩

/-- **`EdgeEvent` is a Borel set of fields.** -/
theorem measurable_event {J : Set ℝ} (hJ : IsOpen J) : MeasurableSet {h : HField | EdgeEvent γ J h} := by
  obtain ⟨K, hK, hKJ, hcov⟩ := exists_exhaustion hJ
  have e : {h : HField | EdgeEvent γ J h} = {h | QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)} ∩
      ⋂ m : ℕ, ⋂ n : ℕ, {h | Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends m (2 ^ j), ∫⁻ x in K n, ENNReal.ofReal (edgeDens γ h s x))
        atTop (𝓝 0)} := by
    ext h
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun H => ⟨H.lim, fun m n => H.bands m _ (hK n) (hKJ n)⟩, fun ⟨h1, h2⟩ => ⟨h1, fun M L hL hLJ => ?_⟩⟩
    obtain ⟨n, hn⟩ := hcov L hL hLJ
    obtain ⟨m, hm⟩ := exists_nat_ge M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 m n) (fun _ => zero_le) fun j => ?_
    have hs : ends M (2 ^ j) ⊆ ends m (2 ^ j) :=
      union_subset_union (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
    exact mul_le_mul_right ((lintegral_mono_set hs).trans (lintegral_mono fun s => lintegral_mono_set hn)) _
  rw [e]
  refine (edge_borel γ (⟨hJ, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩)).2.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_)
  exact measurableSet_tendsto (𝓝 0) fun j => measurable_band _ _ j

end MoT.S33P1
