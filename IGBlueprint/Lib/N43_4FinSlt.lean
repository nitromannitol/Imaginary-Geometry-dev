import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N43_4FinFib
import IGBlueprint.Lib.N43_2FinChd

/-!
# Node 43.4: the second stage in the slit is followed by the rays

`slit_pieces`: after a wrong landing of the positive colour, given the ray, the compact pieces of the stage in the slit are pieces of the
rays of a dense list. The input is the law of the field in the slit (`RestartStep` of 43.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR decR_encR)
open IGBlueprint.Lib.N43_2Fin (isProb_law frozen27_3 frozen28_3 version)
open IGBlueprint.Lib.N43_1Fin (half_fits half_greenian version_of given_all)

/-- The rays of a dense list are sampled in one field. -/
theorem same_field {k θ : ℝ} {b : Steps} {d : ℕ → ℂ} (hk : flowing k) (hb : b.valid) (hd : denseList hWin d) :
    SameField (.proper hWin b.mean) k b.law d (fun _ => θ) id fun h i => halfRay k θ b (d i) h := by
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right half_greenian.2.1
  exact ⟨hk, half_fits hb, isProb_law hk hb, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩,
    fun i => (version hk hb (hd.1 ⟨i, rfl⟩)).2⟩

/-- What is known of the slit. -/
def Known (a : ArmInput) : Prop := Arc a ∧ a.slit.valid a ∧ (a.slit.steps a).valid ∧ (a.slit.word a).ready

variable {K : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ}

/-- The event of a wrong landing. -/
def wr (K : ℝ) (w : Word) (z : ℂ) : Measure HField := (w.unsigned K).law.restrict {h | Wrong (inp K w z h)}

/-- A property of the stages of a word holds in the slit, given the ray. -/
theorem slit_stage {p : Stage → Prop} (hp : ∀ v : Word, v.ready → ∀ᵐ a ∂stageLaw (dual K) v, p a) (hK : 8 ≤ K)
    {Q : RayStd → Measure HField} {W : Ray → Word} {T : Ray → ArmSlit}
    (hF : ∀ᵐ s ∂(wr K w z).map (fun h => encR (Rst.ray K w z h)), IsProbabilityMeasure (Q s) ∧ (∀ᵐ h ∂Q s, Rst.ray K w z h = decR s) ∧
      HasLawOn (Q s) (fun h => (T (Rst.ray K w z h)).actual (inp K w z h)) ((W (decR s)).field (dual K)))
    (h1 : ∀ᵐ s ∂(wr K w z).map (fun h => encR (Rst.ray K w z h)), ∀ᵐ h ∂Q s, (T (Rst.ray K w z h) = (inp K w z h).slit ∧
      W (Rst.ray K w z h) = (inp K w z h).slit.word (inp K w z h)) ∧ Known (inp K w z h)) :
    ∀ᵐ s ∂(wr K w z).map (fun h => encR (Rst.ray K w z h)), ∀ᵐ h ∂Q s, p ((inp K w z h).slit.stage (inp K w z h)) := by
  filter_upwards [hF, h1] with s ⟨a1, a2, a3⟩ a4
  obtain ⟨h, c1, c2, c3⟩ := (a2.and a4).exists
  have hr : (W (decR s)).ready := by rw [← c1, c2.2]; exact c3.2.2.2
  have h5 := N40_1Fin.ae_sample (dual_flowing hK).1 hr (hp _ hr)
  rw [← a3.2] at h5
  filter_upwards [ae_of_ae_map a3.1 h5, a2, a4] with x b1 b2 b3
  rw [← b2, b3.1.2, b3.1.1] at b1
  exact b1

/-- **The pieces of the second stage**, given the ray. -/
theorem slit_pieces (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hd : denseList hWin d)
    (hA : ∀ᵐ h ∂wr K w z, Known (inp K w z h)) :
    ∃ Q : RayStd → Measure HField, Given (wr K w z) (fun h => encR (Rst.ray K w z h)) id Q ∧
      (∀ᵐ s ∂(wr K w z).map (fun h => encR (Rst.ray K w z h)), ∀ᵐ h ∂Q s,
        ((inp K w z h).slit.stage (inp K w z h)).interiorPieces (inp K w z h).slit.chart
          (geometries hWin d fun i => halfRay (dual K) pang (w.unsigned K) (d i) h)) ∧
      ∀ p : Stage → Prop, (∀ v : Word, v.ready → ∀ᵐ a ∂stageLaw (dual K) v, p a) →
        ∀ᵐ s ∂(wr K w z).map (fun h => encR (Rst.ray K w z h)), ∀ᵐ h ∂Q s, p ((inp K w z h).slit.stage (inp K w z h)) := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hprob : IsProbabilityMeasure (w.unsigned K).law := isProb_law hk.1 hb
  have hfin : IsFiniteMeasure (wr K w z) := by unfold wr; infer_instance
  have hac : wr K w z ≪ (w.unsigned K).law := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  obtain ⟨W, T, hG, hWT⟩ := hR K w z hK hw hz
  have hr : ∀ᵐ h ∂wr K w z, decR (encR (Rst.ray K w z h)) = Rst.ray K w z h :=
    hac ((N43_2Fin.ae_rg_half (θ := Side.θ .left) hk.1 hb hz).mono fun h hh => decR_encR fun n => (hh.adm n).good)
  have hG' : Given (wr K w z) (Rst.ray K w z) (fun h => (T (Rst.ray K w z h)).actual (inp K w z h)) fun γ => (W γ).field (dual K) := hG
  have hWT' : ∀ᵐ h ∂wr K w z, T (Rst.ray K w z h) = (inp K w z h).slit ∧
    W (Rst.ray K w z h) = (inp K w z h).slit.word (inp K w z h) := hWT
  obtain ⟨Q, hQ, hF⟩ := exists_fiber hG' hr
  have g1 := given_all hQ hWT'
  have g2 := given_all hQ hA
  refine ⟨Q, hQ, ?_, fun p hp => slit_stage hp hK hF (by
    filter_upwards [g1, g2] with s a1 a2
    filter_upwards [a1, a2] with h b1 b2 using ⟨b1, b2⟩)⟩
  -- on the fibre
  have h1 := cell_on (h := fun x => shift ((T (Rst.ray K w z x)).actual (inp K w z x)) (-(pang * chi (dual K))))
    (f := fun s => (T (decR s)).chart) (arg := fun s => tau (T (decR s))) (b := fun s => low (T (decR s)) (inp K w z 0))
    hk.1 (frozen27_3 _ hk.1).1 (version_of frozen28_3 hk.1) pang (same_field hk.1 hb hd) hd hac hQ (by
      filter_upwards [hF, g1, g2] with s ⟨a1, a2, a3⟩ a4 a5
      obtain ⟨h, c1, c2, c3⟩ := (a2.and (a4.and a5)).exists
      have e : T (decR s) = (inp K w z h).slit := by rw [← c1]; exact c2.1
      have hl : (T (decR s)).valid (inp K w z h) := by rw [e]; exact c3.2.1
      have hs : ((T (decR s)).steps (inp K w z h)).valid := by rw [e]; exact c3.2.2.1
      have hrd : ((T (decR s)).word (inp K w z h)).ready := by rw [e]; exact c3.2.2.2
      have ew : W (decR s) = (T (decR s)).word (inp K w z h) := by rw [← c1, c2.2, c2.1]
      refine ⟨chart_uni c3.1 hl, ?_, chart_lift c3.1 hl, low_valid hs, ?_, ?_, ?_⟩
      · rw [chart_half hl]; exact diff_subset
      · have := low_word hs
        rw [show (low (T (decR s)) (inp K w z 0)).word (dual K) 0 pang = (T (decR s)).word (inp K w z h) from this]
        exact hrd
      · rw [ew] at a3
        exact low_law (a := inp K w z h) hk.1 hs a3
      · filter_upwards [a2, a4, a5] with x b1 b2 b3
        have e' : T (decR s) = (inp K w z x).slit := by rw [← b1]; exact b2.1
        rw [b1]
        exact field_eq (a := inp K w z x) b3.1 (by rw [e']; exact b3.2.1))
  filter_upwards [h1, hF, g1, g2] with s a1 ⟨_, a2, _⟩ a4 a5
  filter_upwards [a1, a2, a4, a5] with x b0 b1 b2 b3
  have e' : T (decR s) = (inp K w z x).slit := by rw [← b1]; exact b2.1
  rw [b1, e'] at b0
  rw [stage_eq b3.2.2.1]
  exact b0

end IGBlueprint.Lib.N43_4Fin
