import IGBlueprint.Lib.N72_0FinVsf
import IGBlueprint.Lib.N53_4Fin
import IGBlueprint.Lib.N46_3FinRdXEnd

/-!
# Node 72.0: the survey of the plane field

`one_low`, `one_high`: the survey of nodes 53.4 and 46.3 with the first conclusion of 34.2. `OneMark K p`: in each open interval of angles there is a word
with one mark for which the banks are, near the target, the two lines of minus the field. `one_mark`: from 34.2 and the inputs of 53.4 and 46.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Vis

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N34_5Fin (Open34_2)

/-- The survey, and the two conclusions of 34.2. -/
def Surveyed (K : ℝ) (p : Seed) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (d : InwardSurvey (p.exteriorSeed K) (WPField p.r) Y) (L : WPField p.r → InwardLift) (X : WPField p.r → PlaneRay),
    Sv K p d L ∧ d.restarts (wpField p.r) ∧
      HasLawOn (wpField p.r) (fun x => (X x, invertedField (p.exteriorSeed K) (d.h x))) (entrance (p.exteriorSeed K)) ∧ ∀ᵐ x ∂wpField p.r, (d.e x).inverts (X x)

/-- **One mark**, for all windows and all nice readings of the two lines. -/
def OneMark (K : ℝ) (p : Seed) : Prop :=
  ∀ (V O : Window) (c : Side → Fld O → RayPath), (∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) → closure (points V) ⊆ Metric.ball 0 1 →
    (∀ s, Reads p (s.θ+π) V O (c s)) → (∀ s φ, Ln p V (rayDecode (c s φ))) → ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ fullTurn →
    ∃ w v : ℝ, w - v ∈ Ioo α β ∧
      ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal w v (p.exteriorSeed K).ρ), Germ V O c y.1 (-y.2)

theorem one_of {K : ℝ} {p : Seed} (h : Surveyed K p) : OneMark K p := by
  obtain ⟨Y, _, d, L, X, S, h1, h2, h3⟩ := h
  exact fun V O c hO hV hc hl α β h4 h5 h6 => one_germ S h1 h2 h3 hO hV hc hl h4 h5 h6

/-- A path of a curve in its own clock. -/
theorem dr_of {c : Curve} {w : ℝ → ℝ} (E : N46_3Fin.Ends c) (hv : (N46_3Fin.lin c).valid) (hd : (N46_3Fin.lin c).drives w) :
    Dr (N46_3Fin.rpt (N46_3Fin.lin c)) w ∧ (N46_3Fin.rpt (N46_3Fin.lin c)).packedPath = c ∧
      ∀ s, win ((N46_3Fin.lin c).regionAt s) = win ((N46_3Fin.rpt (N46_3Fin.lin c)).regionAt s) :=
  ⟨⟨N46_3Fin.rpt_valid hv hd.1, N46_3Fin.rpt_time hd.1, N46_3Fin.rpt_drives hd⟩, N46_3Fin.packed_lin E hd.1, fun s => by rw [N46_3Fin.rpt_region hd.1]⟩

section Low
open IGBlueprint.Lib.N53_4Fin

theorem one_low (h34 : Open34_2) (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) {K : ℝ} {p : Seed} (hK : narrow K) (hp : p.sector K) : Surveyed K p := by
  obtain ⟨z, hz⟩ := N46_3Fin.exists_labels
  have E := env_of h1 h3 chordStep hK hp hz
  have hG : ∀ᵐ h ∂wpField p.r, Geo K p h := E.fld.mono fun h H => by
    obtain ⟨a1, a2⟩ := nearStep K _ p z h hK hp hz H
    exact ⟨a2, a1, markStep K _ p z h hK hp hz H a1⟩
  have hM := measStep K p hK hp hG
  obtain ⟨hv, ht⟩ := srvStep K _ p z E hG hM viewStep
  obtain ⟨hr, X, hX, hXi⟩ := h34 (wpField p.r) (N46_3Fin.ext_good hp) (by show 4 < K; exact hp.1) (N46_3Fin.ext_P hp) (srv K _ p z) hv ht
  refine ⟨_, inferInstance, srv K _ p z, fun x => N46_3Fin.rpt (strp K p x), X, ⟨hp, hv, fun j => (ht j).2, fun _ => rfl, rfl, ?_⟩, hr, hX, hXi⟩
  filter_upwards [hG] with x G
  have h := dr_of G.ends G.valid G.marks.1
  refine ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  show _ = if K < 8 then _ else _
  rw [ite_eq_left hK.2]

end Low

section High
open IGBlueprint.Lib.N46_3Fin

theorem one_high (h34 : Open34_2) (h44 : N44_3Fin.Statement) (hs : N46_2Fin.Split) (h46 : Open46_1) {K : ℝ} {p : Seed} (hK : 8 ≤ K) (hp : p.sector K) :
    Surveyed K p := by
  obtain ⟨z, hz⟩ := exists_labels
  have g1 := geoStep_of h44 K p z hK hp hz
  have g2 := measStep_of (geoStep_of h44) K p hK hp
  have g3 := goodStep_of h46 K p z hK hp hz g1 g2
  obtain ⟨hv, ht⟩ := packStep K p z hK hp hz g1 g2 g3 fun i => by
    obtain ⟨M, hM, hG⟩ := N46_2Fin.meanStep_of hs p hp.2.2.1 _ g3 i
    exact ⟨M, hM, readStep_of h46 h44 K p z hK hp hz g1 g2 g3 i M hM hG⟩
  obtain ⟨hr, X, hX, hXi⟩ := h34 (wpField p.r) (ext_good hp) (by show 4 < K; exact hp.1) (ext_P hp) (srv K p z) hv ht
  refine ⟨_, inferInstance, srv K p z, fun x => rpt (strp K p x), X, ⟨hp, hv, fun j => (ht j).2, fun _ => rfl, rfl, ?_⟩, hr, hX, hXi⟩
  filter_upwards [g1] with x G
  have h := dr_of G.ends G.valid G.marks.1
  refine ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  show _ = if K < 8 then _ else _
  rw [ite_eq_right (not_lt.2 hK)]

end High

/-- **One mark, for every `K > 4`.** -/
theorem one_mark (h34 : Open34_2) (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) (h44 : N44_3Fin.Statement) (hs : N46_2Fin.Split)
    (h46 : N46_3Fin.Open46_1) {K : ℝ} {p : Seed} (hp : p.sector K) : OneMark K p := by
  rcases lt_or_ge K 8 with h | h
  · exact one_of (one_low h34 h1 h3 ⟨hp.1, h⟩ hp)
  · exact one_of (one_high h34 h44 hs h46 h hp)

end IGBlueprint.Lib.N72_0Fin.Vis
