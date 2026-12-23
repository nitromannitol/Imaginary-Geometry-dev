import IGBlueprint.Lib.N78_MofCrv
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.Lib.N78_MscSde
import IGBlueprint.Lib.N77_5Glue
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N35_4FinCho

/-!
# Node 78.1, `OneField`: the law of the field given the chord, as a kernel

`exists_ker`: the disintegration of the field over its chord. `mix`: the measure of a null measurable event for a mixture.
`prod_mix`, `diag_mix`: two independent fields, and one field read twice.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] curveTopology

/-- The measure of an event for a mixture. -/
theorem mix {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {m : Measure Y} (κ : Kernel Y Z) {D : Set Z}
    (hD : NullMeasurableSet D (κ ∘ₘ m)) :
    AEMeasurable (fun y => κ y D) m ∧ (κ ∘ₘ m) D = ∫⁻ y, κ y D ∂m ∧ ∀ᵐ y ∂m, NullMeasurableSet D (κ y) := by
  obtain ⟨T, -, hT, he⟩ := hD.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ y ∂m, D =ᵐ[κ y] T := Measure.ae_ae_of_ae_comp (p := fun z => D z = T z) he.symm
  have h2 : ∀ᵐ y ∂m, κ y D = κ y T := h1.mono fun y h => measure_congr h
  refine ⟨(κ.measurable_coe hT).aemeasurable.congr (h2.mono fun y h => h.symm), ?_, h1.mono fun y h => hT.nullMeasurableSet.congr h.symm⟩
  rw [← measure_congr he, Measure.bind_apply hT κ.aemeasurable]
  exact lintegral_congr_ae (h2.mono fun y h => h.symm)

theorem prod_mix {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {m : Measure Y} [SFinite m] {κ : Kernel Y Z} [IsSFiniteKernel κ] :
    (κ ∘ₘ m).prod (κ ∘ₘ m) = (κ ∥ₖ κ) ∘ₘ (m.prod m) := by
  rw [Measure.prod_comp_left, Measure.prod_comp_right, Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]

theorem diag_mix {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {m : Measure Y} {κ : Kernel Y Z} {T : Type} [MeasurableSpace T] {f : Z → T}
    (hf : Measurable f) : (κ ∘ₘ m).map f = κ.map f ∘ₘ m := by
  rw [← Measure.deterministic_comp_eq_map hf, Measure.comp_assoc, Kernel.deterministic_comp_eq_map]

variable {p : PairParameters}

/-- The chord is almost surely a simple chord which misses a given point, with a pocket there. -/
theorem ae_chord (hp : p.good) (j : Bool) : ∀ᵐ c ∂chordal p.q (movingWord p j), N5_3Fin.Good c := by
  have h := N10_3Fin.ae_chord ⟨hp.1.1, hp.1.2.le⟩ (N78_Mpk.moving_legal hp j)
  exact h.mono fun c hc => ⟨hc.2, hc.1⟩

theorem ae_pocket (hp : p.good) (j : Bool) {z : ℂ} (hz : z ∈ H) : ∀ᵐ c ∂chordal p.q (movingWord p j), ∃ 𝔭, pocketAt c z 𝔭 := by
  have hr := N5_2.ready_of_legal (N78_Mpk.moving_legal hp j)
  have hi : z.im ≠ 0 := ne_of_gt (show 0 < z.im from hz)
  filter_upwards [ae_chord hp j, N35_4FinCho.ae_notMem_chordal hp.1.1 (by linarith [hp.1.2]) hr.1 hi] with c h1 h2
  exact Msc.exists_at h1 hz h2

/-- **The law of the field given the chord, as a kernel.** -/
theorem exists_ker (hp : p.good) (j : Bool) : ∃ κ : Kernel Curve HField, IsMarkovKernel κ ∧
    (movingWord p j).field p.q = κ ∘ₘ chordal p.q (movingWord p j) ∧ IsProbabilityMeasure (chordal p.q (movingWord p j)) ∧
      (∀ᵐ c ∂chordal p.q (movingWord p j), (∀ᵐ h ∂κ c, graphPath p.q (movingWord p j) h = c) ∧ PocketFields p.q (movingWord p j) c (κ c)) := by
  set w := movingWord p j with hw
  have := N7_1F.isProb_word p.q w
  obtain ⟨hGm, hch, K, hK, hP⟩ := N78_Mpk.given_chord (q := p.q) ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))
  have : IsProbabilityMeasure (chordal p.q w) := by
    rw [← hch]; exact (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance
  obtain ⟨κ, hκ, h1, h2⟩ := N77_5Glue.exists_kernel_of_given _ hK
  rw [hch] at h1 h2 hP
  have hm : Measurable fun h : HField => (graphPath p.q w h, id h) := hGm.prodMk measurable_id
  refine ⟨κ, hκ, ?_, this, ?_⟩
  · rw [← Measure.snd_compProd, ← h2]
    show _ = Measure.map _ _
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id.symm
  · have h3 : ∀ᵐ z ∂chordal p.q w ⊗ₘ κ, graphPath p.q w z.2 = z.1 := by
      rw [← h2]
      exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ => rfl)
    filter_upwards [Measure.ae_ae_of_ae_compProd h3, h1, hP] with c a1 a2 a3
    exact ⟨a1, a2 ▸ a3⟩

/-- Two points on different sides have different pockets. -/
theorem dom_ne {c : Curve} {z₁ z₂ : ℂ} (h1 : ∃ 𝔭, pocketAt c z₁ 𝔭) (h2 : ∃ 𝔭, pocketAt c z₂ 𝔭) {n : Bool}
    (s1 : onRight c z₁ ↔ n = true) (s2 : onRight c z₂ ↔ (!n) = true) : (pocketOf c z₁).dom ≠ (pocketOf c z₂).dom := by
  have key : ∀ {z}, (∃ 𝔭, pocketAt c z 𝔭) → connectedComponentIn (H \ c.finiteTrace) z = points (pocketOf c z).dom := fun {z} h => by
    have hp : pocketAt c z (pocketOf c z) := Classical.epsilon_spec h
    have hz := Msc.at_dom hp
    obtain ⟨w, -, hw⟩ := hp.1.2.2.2.1
    rw [hw] at hz ⊢
    exact (connectedComponentIn_eq hz).symm
  intro e
  have h3 : onRight c z₁ ↔ onRight c z₂ := by
    unfold onRight
    rw [key h1, key h2, e]
  have h4 := s1.symm.trans (h3.trans s2)
  cases n <;> simp at h4

end IGBlueprint.Lib.N78_Mof
