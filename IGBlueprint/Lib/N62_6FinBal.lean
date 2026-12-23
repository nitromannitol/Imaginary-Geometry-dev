import IGBlueprint.Lib.N62_6FinLin
import IGBlueprint.Lib.N62_6FinLnk
import IGBlueprint.Lib.N65_1FinRef
import IGBlueprint.Lib.N27_4FinWindow
import IGBlueprint.Lib.N27_4FinClosed

/-!
# Node 62.6: the boundary lines in a ball

`ball_world`: when two families of heights agree near the closure of an open bounded set `B`, the field with the first heights plus a fixed `T`, which
vanishes in `B`, is a field with the second heights, up to a change of law, and the lines of the two fields run along each other in `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_4Fin (Nice ae_nice rides_ct ct_clock agree_upto agree_symm)
open IGBlueprint.Lib.N65_1Fin (Agr agr_of_zero)

/-- The curve `A` rides on the path `Γ` with the clock `τ` before the end `ζ`. -/
structure Clk (A : Curve) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (τ : ℝ → ℝ≥0) : Prop where
  mono : StrictMonoOn τ (Ico 0 1)
  zero : τ 0 = 0
  lt : ∀ u ∈ Ico (0:ℝ) 1, (τ u : ℝ≥0∞) < ζ
  surj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ u ∈ Ico (0:ℝ) 1, τ u = t
  run : ∀ u ∈ Ico (0:ℝ) 1, A.run u = pt (Γ (τ u))

theorem exists_clk {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (h : Nice x Γ ζ) : ∃ τ, Clk (completedTrace Γ ζ) Γ ζ τ := by
  obtain ⟨τ, H⟩ := rides_ct h.reg h.inj h.pos (by rw [h.zero]; rfl) (fun t ht => h.im t ht.le) 1 0
  obtain ⟨φ, hm, hs, -, hrun, hlt⟩ := ct_clock h.reg h.inj h.pos
  refine ⟨τ, H.mono, H.zero, H.lt, H.surj, fun u hu => ?_⟩
  have h2 : value ((completedTrace Γ ζ).run u) = Γ (τ u) := H.pos u hu
  obtain ⟨w, hw⟩ := hs ⟨u, hu.1, hu.2.le⟩
  have hw' : (φ w : ℝ) = u := congrArg Subtype.val hw
  obtain ⟨h4, h5⟩ := (hlt w).1 (hw' ▸ hu.2)
  have h6 := hrun w
  rw [hw', N5_2.ctFun, ite_eq_left h4] at h6
  rw [h6] at h2 ⊢
  exact congrArg pt h2

theorem Clk.image {A : Curve} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Clk A Γ ζ τ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    A.run '' Icc 0 u = (fun t => pt (Γ t)) '' Iic (τ u) := by
  ext p; constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ Ico (0:ℝ) 1 := ⟨hw.1, hw.2.trans_lt hu.2⟩
    exact ⟨τ w, (h.mono.le_iff_le hw' hu).2 hw.2, (h.run w hw').symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨w, hw, rfl⟩ := h.surj t (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) (h.lt u hu))
    exact ⟨w, ⟨hw.1, (h.mono.le_iff_le hw hu).1 ht⟩, h.run w hw⟩

/-- Paths which agree up to the exit from `B` give curves which run along each other in `B`. -/
theorem lk_of_stopped {A A' : Curve} {Γ α : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {τ τ' : ℝ → ℝ≥0} (h : Clk A Γ ζ τ) (h' : Clk A' α ξ τ') {x : ℝ} (hn : Nice x Γ ζ)
    {B : Set ℂ} (hB : IsOpen B) (hs : RLC.StoppedAgree B Γ ζ α ξ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hin : A.run '' Icc 0 u ⊆ pt '' B) :
    ∃ u' ∈ Ico (0:ℝ) 1, Lk A.run A'.run 0 0 u u' := by
  have h1 : ∀ t ≤ τ u, Γ t ∈ B := fun t ht => by
    have h2 : pt (Γ t) ∈ pt '' B := hin (h.image hu ▸ ⟨t, ht, rfl⟩)
    obtain ⟨z, hz, e⟩ := h2
    exact OnePoint.coe_injective e ▸ hz
  obtain ⟨h2, h3⟩ := agree_upto hB hs hn.reg.1 (h.lt u hu) h1
  obtain ⟨u', hu', e⟩ := h'.surj _ h2
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, one_pos⟩
  refine ⟨u', hu', hu.1, hu'.1, ?_, ?_, ?_⟩
  · rw [h.run 0 h0, h'.run 0 h0, h.zero, h'.zero, h3 0 (zero_le)]
  · rw [h.run u hu, h'.run u' hu', e, h3 _ le_rfl]
  · rw [h.image hu, h'.image hu', e]
    exact image_congr fun t ht => congrArg pt (h3 t ht)

variable {k : ℝ} {d e : Steps}

/-- The line of a field on any space is the completed trace of its flow line. -/
theorem line_eq_of (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → HField} {x θ : ℝ} {Γ : Ω → ℝ≥0 → ℂ}
    {ζ : Ω → ℝ≥0∞} (hF : IsFlowLine k d.value d.changes x θ P H Γ ζ) : ∀ᵐ ω ∂P, d.line k x θ (H ω) = completedTrace (Γ ω) (ζ ω) := by
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  filter_upwards [N6_3Fin.ae_graph hk (N5_2.word_ordered d k x θ) hP] with ω h1
  show (graphPath k (d.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (H ω))).map (translate x) = _
  have h3 : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (H ω) = h' ω := N27_4Fin.translate_eq (hT ω)
  rw [h3, h1, N6_3Fin.map_translate_back]

/-- The two curves run along each other as long as one of them stays in `B`. -/
def Together (B : Set ℂ) (A A' : Curve) : Prop :=
  (∀ u ∈ Ico (0:ℝ) 1, A.run '' Icc 0 u ⊆ pt '' B → ∃ u' ∈ Ico (0:ℝ) 1, Lk A.run A'.run 0 0 u u') ∧
    ∀ u ∈ Ico (0:ℝ) 1, A'.run '' Icc 0 u ⊆ pt '' B → ∃ u' ∈ Ico (0:ℝ) 1, Lk A'.run A.run 0 0 u u'

/-- **The lines in a ball.** -/
theorem ball_world (hk : flowing k) (hd : d.valid) (he : e.valid) {O : Set ℝ} (hO : IsOpen O) {y₀ : ℝ} (hy₀ : y₀ ∈ O)
    (hde : ∀ y ∈ O, d.value y = e.value y) {B : Set ℂ} (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hBO : ∀ z ∈ closure B, z.im = 0 → z.re ∈ O) :
    ∃ T : HField, (∀ h, Agr B h (h + T)) ∧ Measurable (fun h : HField => h + T) ∧ d.law.map (fun h => h + T) ≪ e.law ∧
      ∀ v φ : ℝ, (d.word k v φ).ready → (e.word k v φ).ready → ∀ᵐ h ∂d.law, Together B (d.line k v φ h) (e.line k v φ (h + T)) := by
  have hP : IsProbabilityMeasure d.law := N42_1Fin.prob_law hk hd
  have hgff := N27_4Fin.gff_law hd
  obtain ⟨Q, T, hQ, h1, h2, h3, h4, h5⟩ := N27_4Fin.exists_world hk.1 hk.2 hd he hO hy₀ hde hB hBb hBO hgff
  have hm : Measurable fun h : HField => h + T := h4.1
  have hQe : Q.map (fun h : HField => h + T) = e.law := by
    have h6 := N25_6Fin.mean_spec he
    have h7 : ContinuousOn e.mean (points hWin) := fun z hz => (h6.1 z hz).1.continuousAt.continuousWithinAt
    exact N9_5Fin.gff_eq N7_1F.hWin_adm (h7.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨hQ, h4.1, h4.2 _ h6⟩
  refine ⟨T, fun h => agr_of_zero hB h3 h, hm, hQe ▸ h2.map hm, fun v φ r1 r2 => ?_⟩
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hd (x := v) (θ := φ) hgff
  obtain ⟨α, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 he (x := v) (θ := φ) h4
  filter_upwards [line_eq_of hk.1 hF, h2.ae_le (line_eq_of hk.1 hG), ae_nice hk hd hgff r1 hF, h2.ae_le (ae_nice hk he h4 r2 hG),
    h5 v φ Γ α ζ ξ hF hG] with h a1 a2 a3 a4 a5
  obtain ⟨τ, c1⟩ := exists_clk a3
  obtain ⟨τ', c2⟩ := exists_clk a4
  have a1' : d.line k v φ h = completedTrace (Γ h) (ζ h) := a1
  have a2' : e.line k v φ (h + T) = completedTrace (α h) (ξ h) := a2
  rw [a1', a2']
  exact ⟨fun u hu hin => lk_of_stopped c1 c2 a3 hB a5 hu hin, fun u hu hin => lk_of_stopped c2 c1 a4 hB (agree_symm a5) hu hin⟩

end IGBlueprint.Lib.N62_6Fin
