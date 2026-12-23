import IGBlueprint.Lib.N33_1FinArProb
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N19_1CorFacts
import IGBlueprint.Lib.N17_2Close

/-!
# Node 33.1: the area grows along a filling chord

`ae_of_frame`: a property of the path of a frame of a filling word holds for almost every chord. No measurability is
needed, because a frame lives on a standard Borel space. `areaStep`: **the step `AreaStep` of 33.1**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outW outS outS_valid outW_facts outW_cum frame_ae)
open IGBlueprint.Lib.N17_1Fin (Frame exists_frame dual_dual)
open IGBlueprint.Lib.N33_1FinHo (Full)
open IGBlueprint.Lib.N33_1FinAr (Local ae_local grows)

variable {K : ℝ} {w : Word}

/-- The chord fills the closed half-plane. -/
theorem trace_half' (h19 : Fills19_2) (hK : 8 ≤ K) (hw : w.filling K) :
    ∀ᵐ c ∂chordal K w, c.trace = closure half := by
  have h := h19 K hK w hw half (pt 0) pole id N17_2Close.stripChart_id
  have e : chordIn id K w = chordal K w := by
    show (chordal K w).map (fun c => c.map id) = _
    have : (fun c : Curve => c.map id) = id := funext map_id_curve
    rw [this, Measure.map_id]
  rwa [e] at h

/-- **A property of filling chords with ordinary futures holds almost surely.** -/
theorem ae_of_frame (h19 : Fills19_2) (hK : 8 ≤ K) (hw : w.filling K) {p : Curve → Prop}
    (hp : ∀ a : Stage, Full a → Local a → p a.path) : ∀ᵐ c ∂chordal K w, p c := by
  have hK0 : 0 < K := by linarith
  obtain ⟨o1, o2⟩ := outW_facts hK0 hw.1.1
  have hol : (outW K w).legal := ⟨o1, fun s r hr => by rw [outW_cum hK0 hw.1.1 s hr]; exact hw.1.2 s r hr⟩
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame (by linarith) (b := outS K w) outS_valid hol rfl
  have hlaw : P.map (fun ω => (X ω).path) = chordal K w := F.law.trans o2
  have htr := trace_half' h19 hK hw
  rw [← hlaw] at htr ⊢
  obtain ⟨b', j', h', -, -, h'', 𝓕, VL, VR, B, -, hC⟩ := F.flow
  have hE := hC.1
  rw [dual_dual hK0] at hE
  refine frame_ae F.meas ?_
  filter_upwards [F.live, ae_of_ae_map F.meas htr, ae_local hK F.live hE] with ω h1 h2 h3
  exact hp _ (Full.of_trace h1 h2) h3

/-- **Step 7 of 33.1: the area grows.** -/
theorem areaStep : AreaStep := fun h19 _ _ hK hw => ae_of_frame h19 hK hw fun _ h hl => grows h hl

end IGBlueprint.Lib.N33_1Fin
