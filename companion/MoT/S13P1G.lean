import MoT.S13P1F
import MoT.S13T2F
import MoT.S13S2
import MoT.S12N
import MoT.GEN

/-!
# 13.P1, part G: one cut of a thick wedge gives a law of regular chains, seen from one bank

`raw_thick`: a thick wedge is one bead, regular, with infinite area and banks. `exists_side`: the Borel list of the pieces on the side `s` of the cut
of a thick wedge; it represents the sector, and almost surely it has `Base` and `RayReg` for the bank `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12G
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P1

variable {γ w a b : ℝ} {s : Side}

/-- What is used of a thick wedge. -/
def Thick (γ : ℝ) (r : RawChain HField) : Prop :=
  ∃ l h, r 0 = some (l, h) ∧ (∀ i, (r i).isSome → i = 0) ∧ AreaReadings γ h ∧ LengthReadings γ h ∧ (∀ x, qArea γ h (Metric.ball 0 x) < ⊤) ∧
    (∀ t x, bankLen γ h t (Ioc 0 x) < ⊤) ∧ ∀ t, bankTotal γ h t = ⊤

theorem raw_thick (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ r ∂rawWedge γ w, Thick γ r := by
  have h0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have h1 := MoT.GEN.ae_wedge_area_length hγ h0
  unfold rawWedge at h1 ⊢
  rw [ite_eq_left hw] at h1 ⊢
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty HField := ⟨0⟩
  have : StandardBorelSpace (RawChain HField) := S13T2.standard_raw _
  have h2 := (ae_of_ae_map RawChain.measurable_single.aemeasurable h1).and (MoT.GEN.ae_thick_bank hγ hw)
  refine (S13T2.ae_mem_image RawChain.measurable_single h2).mono ?_
  rintro _ ⟨g, ⟨h3, h4⟩, rfl⟩
  obtain ⟨h5, h6, h7, h8⟩ := h3 0 0 g rfl
  refine ⟨0, g, rfl, fun i hi => ?_, h5, h6, h7, h8, h4.2⟩
  by_contra h
  simp [RawChain.single, h] at hi

theorem Thick.reg {r : RawChain HField} (h : Thick γ r) : Sk13.RegChain γ r := by
  obtain ⟨l, h, e, h1, hA, hL, hb, hf, -⟩ := h
  have h3 : ∀ i, (r i).isSome → ∀ j, ¬ ((r j).isSome ∧ lab r j < lab r i) := fun i hi j hj => by
    rw [h1 i hi, h1 j hj.1] at hj; exact lt_irrefl _ hj.2
  have h4 : ∀ i l' h', r i = some (l', h') → h' = h := fun i l' h' e' => by
    have h0 := h1 i (by rw [e']; rfl)
    rw [h0, e, Option.some.injEq, Prod.mk.injEq] at e'
    exact e'.2.symm
  refine ⟨fun i j hi hj _ => (h1 i hi).trans (h1 j hj).symm, fun i l' h' e' => ?_, fun i l' h' e' => ?_, fun i hi => ?_, fun i s hi => ?_⟩
  · rw [h4 i l' h' e']; exact ⟨hA, hb⟩
  · rw [h4 i l' h' e']; exact ⟨hL, hf⟩
  · simp [h3 i hi]
  · unfold prefixLen; simp [h3 i hi]

/-- The chords of one cut. -/
def Chords (γ a b : ℝ) (G : Set (Fin 1 → Curve)) : Prop :=
  MeasurableSet G ∧ ∀ c ∈ G, ChordGeom (γ ^ 2) (fun t => t.select (a - 2) (b - 2)) (c 0)

theorem exists_chords (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    ∃ G, Chords γ a b G ∧ ∀ᵐ q ∂cutAux γ a b ρ, ∀ i l h c, q i = some (l, h, c) → c ∈ G := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  obtain ⟨G, hG, hGm, hGQ⟩ := ((chord_geometry hk (l := a - 2) (r := b - 2) (by linarith) (by linarith)).1).exists_measurable_mem
  have i1 := S12N.prob_adj hk (l := a - 2) (r := b - 2) (by linarith) (by linarith)
  have i2 : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) := S12N.prob_one
  exact ⟨(fun c => c 0) ⁻¹' G, ⟨hGm.preimage (measurable_pi_apply 0), fun c hc => hGQ _ hc⟩,
    S13S2.ae_decorate (ρ := ρ) (S15O1.ae_oneCurve hGm hG)⟩

theorem forget_some {q : RawChain (Dec hWin 1)} {l : ℝ} {h : HField} {i : ℕ} (e : forget q i = some (l, h)) : ∃ c, q i = some (l, h, c) := by
  have h1 : (q i).map (fun p => (p.1, p.2.1)) = some (l, h) := e
  obtain ⟨⟨l', h', c⟩, e1, e2⟩ := Option.map_eq_some_iff.1 h1
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  exact ⟨c, e1⟩

/-- **One side of one cut**: a law of labelled chains which represents the sector and is regular, seen from the outer bank. -/
theorem exists_side (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hab : γ ^ 2 / 2 ≤ a + b) (s : Side) :
    AEMeasurable (sector γ (sideOf s)) (cutAux γ a b (rawWedge γ (a + b))) ∧
    ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧
      ρ.map (plainBeads γ) = (cutAux γ a b (rawWedge γ (a + b))).map (sector γ (sideOf s)) ∧
      ∀ᵐ r ∂ρ, Base γ (s.select a b) r ∧ RayReg γ (s.select a b) s r := by
  set μ := cutAux γ a b (rawWedge γ (a + b)) with hμ
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have iμ : IsProbabilityMeasure μ := S13S2.prob_cut hγ ha hb _
  obtain ⟨G, ⟨hGm, hG⟩, hq⟩ := exists_chords hγ ha hb (rawWedge γ (a + b))
  have hgood : ∀ c ∈ G, S13C0.GoodWalls (walls (sideOf s) c) := fun c hc =>
    S13C0.goodWalls_chord (hG c hc).simple (fun t => (hG c hc).order t) _
  have hne : ∀ c ∈ G, points (S13C2.gap hWin (walls (sideOf s) c)) ≠ univ := fun c _ h => by
    have h0 : (0 : ℂ) ∈ points (S13C2.gap hWin (walls (sideOf s) c)) := h ▸ mem_univ _
    have h1 : 0 < (0 : ℂ).im := h0.1
    simp at h1
  obtain ⟨S⟩ := S13C2.exists_Sel (V := hWin) γ (S13C2.measurable_walls (sideOf s)) hGm hgood
  have hS := S.meas_out (S13C2.measurable_walls (sideOf s))
  have hthick : ∀ᵐ q ∂μ, Thick γ (forget q) := S13S2.ae_forget (raw_thick hγ hab)
  have hnull := (S12N.null_sets hγ).2.1 (a - 2) (b - 2) (by linarith) (by linarith) (rawWedge γ (a + b))
  have hgoodq : ∀ᵐ q ∂μ, (∃ l h c, q 0 = some (l, h, c)) ∧ (S.data q).Of γ half (walls (sideOf s)) q ∧
      sector γ (sideOf s) q = plainBeads γ (S.out q) ∧ Base γ (s.select a b) (S.out q) ∧ RayReg γ (s.select a b) s (S.out q) := by
    filter_upwards [hthick, hq, hnull] with q ⟨l, h, e, h1, hA, hL, hB, hf, hT⟩ h2 h3
    obtain ⟨c, ec⟩ := forget_some e
    have h1' : ∀ i, (q i).isSome → i = 0 := fun i hi => h1 i (by simpa [forget, RawChain.map] using hi)
    have hl : S13C0.Labelled q := fun i j hi hj _ => (h1' i hi).trans (h1' j hj).symm
    have hd : (S.data q).Of γ half (walls (sideOf s)) q := S.data_of hl h2 hne
    have hw : (fun t : Side => t.select (a - 2) (b - 2)) s = s.select a b - 2 := by cases s <;> rfl
    exact ⟨⟨l, h, c, ec⟩, hd, (S13C0.sector_chain hl _ fun j l h c e => hgood c (h2 j l h c e)).2 _ hd,
      one_bead ec h1' hd (hG c (h2 0 l h c ec)) hw hA hB hL hf (hT s) (h3 0 l h c ec).2⟩
  have hm : Measurable fun q => plainBeads γ (S.out q) := (measurable_plainBeads γ).comp hS
  have he : sector γ (sideOf s) =ᵐ[μ] fun q => plainBeads γ (S.out q) := hgoodq.mono fun q h => h.2.2.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty HField := ⟨0⟩
  have : StandardBorelSpace (RawChain HField) := S13T2.standard_raw _
  have : StandardBorelSpace (Dec hWin 1) := S13T2.standard_dec 1
  have : Nonempty (Dec hWin 1) := ⟨(0, fun _ => default)⟩
  have : StandardBorelSpace (RawChain (Dec hWin 1)) := S13T2.standard_raw _
  refine ⟨hm.aemeasurable.congr he.symm, μ.map S.out, (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 iμ, ?_, ?_⟩
  · rw [Measure.map_map (measurable_plainBeads γ) hS, Measure.map_congr he]; rfl
  · refine (S13T2.ae_mem_image hS hgoodq).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.2

end MoT.S13P1
