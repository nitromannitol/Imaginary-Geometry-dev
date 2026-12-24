import IGBlueprint.Lib.N48_4FinLaw
import IGBlueprint.Lib.N48_4FinSec
import IGBlueprint.Lib.N48_4FinChd

/-!
# Node 48.4: the chords of all disks of the past

`Okk`: the chord of a field of the critical pair is the projection of its paired reverse, and it covers both rays in order. `okk_ae`: almost
every field of the critical pair has it. `okk_all`: in almost every realization all disks of the past have it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Open34_4)
open IGBlueprint.Lib.N36_2Fin (flw per dd Two)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N48_1Fin (pairG givenG)

variable {K : ℝ} {G : HGraph}

/-- The chord of a field of the critical pair. -/
abbrev chr (K : ℝ) (g : HField) : Curve := graphPath K (criticalPair K) g

/-- The chord is the projection of the paired reverse, and it covers both rays in order. -/
def Okk (K : ℝ) (G : HGraph) (g : HField) : Prop := (∃ Q, Cho (pairG K G g) (chr K g) Q) ∧ Chd (chr K g)

theorem okk_ae (hK : narrow K) (h : ∀ᵐ g ∂(criticalPair K).field K,
    (pairG K G g).projectsTo half pole (graphPath K (criticalPair K) g) ∧ (pairG K G g).times pole = {1}) :
    ∀ᵐ g ∂(criticalPair K).field K, Okk K G g := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, N19_1Cor.Facts (chr K g) := by
    have h2 := N38_4Fin.critical_facts hK
    have h3 : critical K = (paired K (criticalPair K)).map Prod.fst := (N15_6.paired_fst hK0 hw).symm
    rw [h3] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (chr K) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact ae_of_ae_map hF.1.aemeasurable h2
  filter_upwards [h, h1] with g ⟨a1, a2⟩ a3
  have hC := chd_of_facts a3
  refine ⟨?_, hC⟩
  have e1 : (pairG K G g).run 1 = pole := by
    have : (1:ℝ) ∈ (pairG K G g).times pole := a2 ▸ rfl
    exact this.2
  have h0 : pole ≠ (pairG K G g).start := fun h => by
    have : (0:ℝ) ∈ (pairG K G g).times pole := ⟨⟨le_rfl, zero_le_one⟩, h.symm⟩
    rw [a2] at this
    exact zero_ne_one this
  have hm : pole ∈ (pairG K G g).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, e1⟩
  obtain ⟨Q, hQ⟩ := (N36_2Fin.projects_iff hm h0).1 a1
  have ef : (pairG K G g).firstTime {pole} = 1 := by
    obtain ⟨-, h2, h3, -⟩ := N36_2Fin.first_facts hm h0
    have : (pairG K G g).firstTime {pole} ∈ (pairG K G g).times pole := ⟨h2, h3⟩
    rwa [a2] at this
  rw [ef] at hQ
  exact ⟨Q, hQ, hC.real⟩

/-- A law which does not depend on the past gives a property almost surely. -/
theorem ae_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {A : Ω → X} {F : Ω → Y}
    {μ : Measure Y} (h : Given P A F fun _ => μ) {R : Y → Prop} (hR : ∀ᵐ y ∂μ, R y) : ∀ᵐ x ∂P, R (F x) := by
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h1 := h.2.2.2.2 univ N MeasurableSet.univ hm
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, h0, lintegral_zero] at h1
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) h1)
  exact hN hx

/-- **All disks of the past, from countably many.** -/
theorem okk_det {k : ℝ} {c : Contour} {d : Walls} {g : PlaneField} (hD : c.onDisks k d 0 .left)
    (hs : Str (incidentPair k d .left).1 (incidentPair k d .left).2) (hI : (incidentPair k d .left).1.I = univ)
    (hin : InjOn Complex.exp ((incidentPair k d .left).1.gapRegion (incidentPair k d .left).2)) {S : Set ℂ} (hS : Dense S) {Q : HField → Prop}
    (h : ∀ w ∈ S, w ∈ points (c.openSide 0 .left) → Q ((diskAt k d .left (w - 0)).lowerField k 0 g)) {l : Lens}
    (hl : l.atWalls k d .left) (hls : l.scaled) : Q (l.lowerField k 0 g) := by
  have hv := hl.1.1
  obtain ⟨w, hw, hwS⟩ : (points (l.window 0) ∩ S).Nonempty :=
    hS.inter_open_nonempty _ (l.window 0).isOpen (N34_5FinPrj.window_connected hv 0).nonempty
  have hsub : points (l.window 0) ⊆ points (c.openSide 0 .left) := by
    obtain ⟨v, -, e⟩ := (hD.2.2 l hl).2.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  obtain ⟨h1, h2, h3⟩ := N48_1Fin.diskAt_spec hD (hsub hw)
  have h4 := h w hwS (hsub hw)
  set l₀ := diskAt k d .left (w - 0)
  have hdom : points l₀.dom = points l.dom := by
    rw [win_zero] at hw h3
    obtain ⟨a, ha, ea⟩ := hw
    obtain ⟨b, hb, eb⟩ := h3
    obtain ⟨x, -, ex⟩ := hl.1.2.1
    obtain ⟨y, -, ey⟩ := h1.1.2.1
    have e : b = a := hin (connectedComponentIn_subset _ _ (ey ▸ hb)) (connectedComponentIn_subset _ _ (ex ▸ ha)) (eb.trans ea.symm)
    rw [e] at hb
    rw [ex] at ha ⊢
    rw [ey] at hb ⊢
    rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb]
  obtain ⟨-, e2, e3⟩ := hs.twin hl.1 h1.1 hdom
  have h5 := (gapChord_same hin hs.la hs.lc hI h1.1 h1.2 h2 hl.1 hl.2 hls hdom e2 e3 (.flow k 0 0) g).1
  have h6 : l₀.lowerField k 0 g = l.lowerField k 0 g := by
    unfold Lens.lowerField
    rw [unsigned_zero, unsigned_zero, h5]
  rwa [h6] at h4

/-- **All disks of the past have the property of the chords.** -/
theorem okk_ae_all {L R : PlaneField → Ray}
    (hg : givenG K G (plaw (sd (dual K))) 0 (wallData L R) (wallSection (dual K) L id) (ctr (dual K))) {Q : HField → Prop}
    (hQ : ∀ᵐ g ∂(criticalPair K).field K, Q g) (hG : AEMeasurable (pairG K G) ((criticalPair K).field K)) :
    ∃ S : Set ℂ, Dense S ∧ ∀ᵐ g ∂plaw (sd (dual K)), ∀ w ∈ S, w ∈ points ((ctr (dual K) g).openSide 0 .left) →
      Q ((diskAt (dual K) (wls (L g) (R g)) .left (w - 0)).lowerField (dual K) 0 (wallSection (dual K) L id g)) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℂ
  refine ⟨S, hSd, (ae_ball_iff hSc).2 fun w _ => ?_⟩
  have h1 := (hg w).2
  have h2 : ∀ᵐ y ∂((criticalPair K).field K).map fun g => (g, pairG K G g), Q y.1 := by
    have hm : AEMeasurable (fun g : HField => (g, pairG K G g)) ((criticalPair K).field K) := aemeasurable_id.prodMk hG
    have h3 : (((criticalPair K).field K).map fun g => (g, pairG K G g)).map Prod.fst = (criticalPair K).field K := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm]; exact Measure.map_id
    rw [← h3] at hQ
    exact ae_of_ae_map measurable_fst.aemeasurable hQ
  exact ae_imp_of_ae_restrict (ae_given h1 h2)

end IGBlueprint.Lib.N48_4Fin
