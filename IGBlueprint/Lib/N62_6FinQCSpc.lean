import IGBlueprint.Lib.N62_6FinQCRec

/-!
# Node 62.6, `CopiesStep`: a space where the record is a random variable

`seam_landed`: the seam is measurable on the landings. `exists_space`: there is a space with a field of the given law such that the record of the arrival is
measurable up to null sets on the whole space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift)
open IGBlueprint.Lib.N62_5Fin (crv meas_crv ae_crv)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The fields whose stem does not end at the pole. -/
def Lnd (k θ : ℝ) (b : Steps) (z : ℂ) : Set HField := {h | (crv k θ b z h).finish ≠ pole}

theorem meas_lnd (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : MeasurableSet (Lnd k θ b z) :=
  ((N43_3Fin.measurable_finish.comp (meas_crv (θ := θ) hk hb hz)) (measurableSet_singleton pole)).compl

theorem seam_landed (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).seam) (b.law.restrict (Lnd k θ b z)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  let A : HField → Arrival := fun h => ⟨k, θ, b, z, h⟩
  have h1 : ∀ᵐ h ∂b.law.restrict (Lnd k θ b z), crv k θ b z h = (A h).stem ∧ Slit (A h).stem z (A h).x (A h).port (A h).seam ∧
      ∃ T, LogLift z (A h).stem T := by
    refine (ae_restrict_iff' (meas_lnd hk hb hz)).2 ?_
    filter_upwards [ae_crv (θ := θ) hk hb hz, ae_slit (θ := θ) hk hb hz] with h e1 e2 h3
    exact ⟨e1, e2 (e1 ▸ h3)⟩
  obtain ⟨N, h2, h3, h4⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hg : ∀ h ∈ Nᶜ, crv k θ b z h = (A h).stem ∧ Slit (A h).stem z (A h).x (A h).port (A h).seam ∧ ∃ T, LogLift z (A h).stem T := fun h hh => by
    by_contra h5; exact hh (h2 h5)
  have hc := meas_crv (θ := θ) hk hb hz
  obtain ⟨s, hs, hse⟩ := exists_seam (G := Nᶜ) (c := crv k θ b z) (x := fun h => (value (crv k θ b z h).finish).re) (e := fun h => (A h).port)
    (p := fun h => (A h).seam) (z := z) h3.compl hc (N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)) (fun h hh => by
      obtain ⟨e1, e2, -⟩ := hg h hh
      show Slit (crv k θ b z h) z (value (crv k θ b z h).finish).re _ _
      rw [e1]; exact e2) fun h hh => by obtain ⟨e1, -, e3⟩ := hg h hh; rw [e1]; exact e3
  refine ⟨s, hs, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with h hh using (hse h hh).symm

/-- **The index is measurable.** -/
theorem index_meas (hk : flowing k) (hk2 : k ≠ 2) (hb : b.valid) (hz : z ∈ H) :
    AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).index) b.law := by
  let A : HField → Arrival := fun h => ⟨k, θ, b, z, h⟩
  have hE : NullMeasurableSet {h | (A h).regularHit} b.law := N62_5Fin.null_hit hk hb hz
  obtain ⟨M, -, -, hC⟩ := N62_5Fin.ae_core (θ := θ) hk hb hz
  have h1 : AEMeasurable (fun h => (A h).record) (b.law.restrict {h | (A h).regularHit}) := N62_5Fin.aem_rec hk hk2 hb hz (m := fun h => hvalue (M h))
    ((ae_restrict_iff'₀ hE).2 (by filter_upwards [ae_crv (θ := θ) hk hb hz, hC] with h h1 h2 h3 using ⟨h1, h2 h3⟩))
  have h2 : AEMeasurable (fun h => (A h).index) (b.law.restrict {h | (A h).regularHit}) := (measurable_fst.comp measurable_snd).comp_aemeasurable h1
  have h3 : AEMeasurable (fun h => (A h).index) (b.law.restrict {h | (A h).regularHit}ᶜ) := by
    refine (aemeasurable_const (b := Classical.epsilon fun _ : ℤ => False)).congr ?_
    refine (ae_restrict_iff'₀ hE.compl).2 (ae_of_all _ fun h hh => ?_)
    show Classical.epsilon (fun _ : ℤ => False) = Classical.epsilon (A h).marked
    congr 1
    funext n
    exact propext ⟨False.elim, fun h4 => hh h4.1⟩
  have h4 := aemeasurable_union_iff.2 ⟨h2, h3⟩
  rwa [union_compl_self, Measure.restrict_univ] at h4

/-- **A space with a measurable record.** The base is a space of samples with a field `m` of the given law. -/
theorem exists_space (hk : flowing k) (hk2 : k ≠ 2) (hb : b.valid) (hz : z ∈ H) {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {m : X → HField} (hm : Measurable m) (hμ : μ.map m = b.law) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (q : Ω → X),
    IsProbabilityMeasure P ∧ Measurable q ∧ P.map q = μ ∧ AEMeasurable (fun ω => (⟨k, θ, b, z, m (q ω)⟩ : Arrival).record) P ∧
      ∀ Z ⊆ m ⁻¹' Lnd k θ b z, P (q ⁻¹' Z) = 0 → μ Z = 0 := by
  classical
  let A : X → Arrival := fun x => ⟨k, θ, b, z, m x⟩
  let L : Set X := m ⁻¹' Lnd k θ b z
  have hLm : MeasurableSet L := hm (meas_lnd hk hb hz)
  let σ : Fin 3 → ℝ := ![Classical.epsilon (SeamP₀ (fixE 0).1.2 (fixE 0).2.1 (fixE 0).2.2), Classical.epsilon (SeamP₀ (fixE 1).1.2 (fixE 1).2.1 (fixE 1).2.2),
    Classical.epsilon fun _ : ℝ => False]
  obtain ⟨Ω₁, _, P₁, q₁, i₁, m₁, e₁, n₁, t₁⟩ := exists_tag μ ({x | (A x).seam = σ 0} \ L)
  obtain ⟨Ω₂, _, P₂, q₂, i₂, m₂, e₂, n₂, t₂⟩ := exists_tag P₁ (q₁ ⁻¹' ({x | (A x).seam = σ 1} \ L))
  let q : Ω₂ → X := q₁ ∘ q₂
  have hq : Measurable q := m₁.comp m₂
  have hqe : P₂.map q = μ := by rw [← Measure.map_map m₁ m₂, e₂, e₁]
  have hqm : P₂.map (m ∘ q) = b.law := by rw [← Measure.map_map hm hq, hqe, hμ]
  have hmq : Measurable (m ∘ q) := hm.comp hq
  refine ⟨Ω₂, inferInstance, P₂, q, i₂, hq, hqe, ?_, fun Z hZ h0 => ?_⟩
  swap
  · refine t₁ L hLm disjoint_sdiff_left Z hZ (t₂ (q₁ ⁻¹' L) (m₁ hLm) (disjoint_sdiff_left.preimage q₁) _ (preimage_mono hZ) h0)
  have hL : MeasurableSet (q ⁻¹' L) := hq hLm
  have hstem : AEMeasurable (fun ω => (A (q ω)).stem) P₂ := by
    have h1 : AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).stem) (P₂.map (m ∘ q)) := by
      rw [hqm]; exact ⟨_, meas_crv (θ := θ) hk hb hz, (ae_crv (θ := θ) hk hb hz).mono fun h hh => hh.symm⟩
    exact h1.comp_measurable hmq
  have hidx : AEMeasurable (fun ω => (A (q ω)).index) P₂ := by
    have h1 : AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).index) (P₂.map (m ∘ q)) := by rw [hqm]; exact index_meas hk hk2 hb hz
    exact h1.comp_measurable hmq
  have hs1 : AEMeasurable (fun ω => (A (q ω)).seam) (P₂.restrict (q ⁻¹' L)) := by
    have h1 : AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).seam) ((P₂.restrict ((m ∘ q) ⁻¹' Lnd k θ b z)).map (m ∘ q)) := by
      rw [← Measure.restrict_map hmq (meas_lnd hk hb hz), hqm]; exact seam_landed hk hb hz
    exact h1.comp_measurable hmq
  have hs2 : AEMeasurable (fun ω => (A (q ω)).seam) (P₂.restrict (q ⁻¹' L)ᶜ) := by
    refine ⟨fun ω => if ω ∈ q₂ ⁻¹' (q₁ ⁻¹' ({x | (A x).seam = σ 0} \ L)) then σ 0 else if ω ∈ q₂ ⁻¹' (q₁ ⁻¹' ({x | (A x).seam = σ 1} \ L)) then σ 1
      else σ 2, Measurable.ite (m₂ n₁) measurable_const (Measurable.ite n₂ measurable_const measurable_const), ?_⟩
    refine (ae_restrict_iff' hL.compl).2 ?_
    have h1 : ∀ᵐ h ∂P₂.map (m ∘ q), crv k θ b z h = (⟨k, θ, b, z, h⟩ : Arrival).stem ∧
        ((⟨k, θ, b, z, h⟩ : Arrival).stem.finish = pole → (⟨k, θ, b, z, h⟩ : Arrival).seam ∈ seams) := by
      rw [hqm]; exact (ae_crv (θ := θ) hk hb hz).and (ae_pole (θ := θ) hk hb hz)
    filter_upwards [ae_of_ae_map hmq.aemeasurable h1] with ω ⟨h2, h3⟩ h4
    have h5 : (A (q ω)).stem.finish = pole := by
      show (Arrival.stem ⟨k, θ, b, z, (m ∘ q) ω⟩).finish = pole
      rw [← h2]; exact not_not.1 h4
    have h6 : (A (q ω)).seam = σ 0 ∨ (A (q ω)).seam = σ 1 ∨ (A (q ω)).seam = σ 2 := by
      have h7 := h3 h5
      simp only [seams, Finset.mem_insert, Finset.mem_singleton] at h7
      exact h7
    by_cases c1 : (A (q ω)).seam = σ 0
    · rw [ite_eq_left (show ω ∈ q₂ ⁻¹' (q₁ ⁻¹' ({x | (A x).seam = σ 0} \ L)) from ⟨c1, h4⟩)]; exact c1
    · rw [ite_eq_right fun h => c1 h.1]
      by_cases c2 : (A (q ω)).seam = σ 1
      · rw [ite_eq_left (show ω ∈ q₂ ⁻¹' (q₁ ⁻¹' ({x | (A x).seam = σ 1} \ L)) from ⟨c2, h4⟩)]; exact c2
      · rw [ite_eq_right fun h => c2 h.1]; exact (h6.resolve_left c1).resolve_left c2
  have hs := aemeasurable_union_iff.2 ⟨hs1, hs2⟩
  rw [union_compl_self, Measure.restrict_univ] at hs
  exact hstem.prodMk (hidx.prodMk hs)

end IGBlueprint.Lib.N62_6Fin.QC
