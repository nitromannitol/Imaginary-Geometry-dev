import IGBlueprint.Lib.ExtWangWuLevelTriple
import IGBlueprint.Lib.ExtWangWuLevelEqui
import IGBlueprint.Lib.ExtWangWuLevelSelect
import IGBlueprint.Lib.N5_2Ready

/-! # Four seed lines

In the chamber of the two outer lines, each inner line is pasted along the other one, and every
branch is a fixed function of the field in its pocket. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open QuantumZipper (Hbar)
open InteractingSLE InteractingSLE.WangWu InteractingSLE.Sec7
open InteractingSLE.Sec7.Lemma71K InteractingSLE.Sec7.Lemma71O
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

/-- The field in a pocket and the field in the smaller chamber differ by a dilation. -/
theorem inPocket_eq_dil {m M : ℂ → ℂ} {C C' : Set ℂ} (hm : Room m C) (hC : C ⊆ H) (hM : Room M C')
    (hC' : C' ⊆ H) {p : Pocket} {c : Curve} (hp : p.ofChord c) {a : ℝ} (ha : 0 < a)
    (hma : ∀ z ∈ Hbar, m (localCoord p.chart z) = M (a * z)) (h : HField) (u : ℝ) :
    p.inPocket 4 (shift (pull m h) u) = dilField (inv_pos.2 ha) (shift (pull M h) u) := by
  obtain ⟨hpd, hpm, hpi, -, -⟩ := N4_5J.pocket_facts hp
  have hmm : MapsTo m H H := fun z hz => hC (hm.conf.2.mapsTo hz)
  have hMm : MapsTo M H H := fun z hz => hC' (hM.conf.2.mapsTo hz)
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hdiv : ∀ z : ℂ, z / ((a⁻¹ : ℝ) : ℂ) = a * z := fun z => by
    push_cast; rw [div_inv_eq_mul, mul_comm]
  have hgd : DifferentiableOn ℂ (fun z : ℂ => z / ((a⁻¹ : ℝ) : ℂ)) H :=
    (differentiable_id.div_const _).differentiableOn
  have hgi : InjOn (fun z : ℂ => z / ((a⁻¹ : ℝ) : ℂ)) H := fun x _ y _ hxy => by
    have : (a : ℂ) * x = a * y := by rw [← hdiv, ← hdiv]; exact hxy
    exact mul_left_cancel₀ hane this
  have hgm : MapsTo (fun z : ℂ => z / ((a⁻¹ : ℝ) : ℂ)) H H := fun z hz => by
    show z / ((a⁻¹ : ℝ) : ℂ) ∈ H
    rw [hdiv]
    show 0 < ((a : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos ha hz
  rw [inPocket_eq_pull, pull_shift hpd hpi hpm, dilField_eq_pull, pull_shift hgd hgi hgm,
    pull_comp hm.conf.1 hm.conf.2.injOn hmm hpd hpi hpm,
    pull_comp hM.conf.1 hM.conf.2.injOn hMm hgd hgi hgm]
  congr 1
  refine pull_congr (fun z hz => ?_) h
  show m (localCoord p.chart z) = M (z / ((a⁻¹ : ℝ) : ℂ))
  rw [hdiv]
  exact hma z (Hbar_sub_H hz)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem graph_of_pathOf {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {G : HField → Curve}
    {E : Set HField} (hG : ∀ᵐ g ∂w.field q, g ∈ E ∧ G g = graphPath q w g) {F : Ω → HField}
    {X : Ω → Curve} (hX : PathOf q w P F X) : ∀ᵐ ω ∂P, F ω ∈ E ∧ G (F ω) = X ω := by
  have h1 := (N15_6.fieldGraph_graphPath hq hw).2
  rw [← hX.2] at h1
  have h2 := ae_of_ae_map hX.1 h1
  have hF : AEMeasurable F P := measurable_snd.comp_aemeasurable hX.1
  have hFl : P.map F = w.field q := by
    rw [← N37_3.paired_snd hq hw, ← hX.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1]
    rfl
  rw [← hFl] at hG
  filter_upwards [h2, ae_of_ae_map hF hG] with ω h3 h4
  exact ⟨h4.1, h4.2.trans h3⟩

omit [IsProbabilityMeasure P] in
theorem good_of_pathOf {l r : ℝ} (hl : -2 < l) (hr : -2 < r) {F : Ω → HField} {X : Ω → Curve}
    (hX : PathOf 4 (Word.adjacent l r) P F X) : ∀ᵐ ω ∂P, N4_5I.Good (X ω) := by
  have hw := legal_adjacent hl hr
  have h4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
  have h1 := N4_5I.C3a 4 (Word.adjacent l r) h4 (N5_2.ready_of_legal hw) hw
  have hXl : P.map X = chordal 4 (Word.adjacent l r) := by
    rw [← N15_6.paired_fst h4.1 hw.1, ← hX.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX.1]
    rfl
  rw [← hXl] at h1
  exact ae_of_ae_map (measurable_fst.comp_aemeasurable hX.1) h1

/-- The reading clause: `y` is pasted along `c` on the side `s` and every branch is the function `G`
of the field in the pocket, raised by `u`. -/
def ReadsBy (G : HField → Curve) (s : Side) (u : ℝ) (f : HField) (c y : Curve) : Prop :=
  Pasted c y s ∧ ∀ p : Pocket, p.ofChord c → p.side = s →
    p.branch y = G (p.inPocket 4 (shift f u))

theorem readsBy_of_scene {s : Side} {m : ℂ → ℂ} {C : Set ℂ} {A B A' B' : ℝ≥0 → ℂ}
    {M : ℕ → ℂ → ℂ} {D : ℕ → ℝ≥0 → ℂ} (S : Scene s m C A B A' B' M D) (hC : C ⊆ H)
    {Ck : ℕ → Set ℂ} (hM : ∀ k, Room (M k) (Ck k)) (hCk : ∀ k, Ck k ⊆ H) {G : HField → Curve}
    {E : Set HField}
    (hE : ∀ g ∈ E, ∀ k, ∀ hk : 0 < k, dilField hk g ∈ E ∧ G (dilField hk g) = (G g).map (dilation k))
    {h : HField} {u : ℝ}
    (hD : ∀ k, shift (pull (M k) h) u ∈ E ∧ G (shift (pull (M k) h) u) = completedTrace (D k) ⊤) :
    ReadsBy G s u (pull m h) (completedTrace A' ⊤) (completedTrace B' ⊤) := by
  rw [← chordOf_eq S.rA.proper, ← chordOf_eq S.rB.proper]
  refine ⟨S.pasted, fun p hp hs => ?_⟩
  obtain ⟨-, -, i, a, ha, hma, hb⟩ := S.branch hp hs
  rw [hb, inPocket_eq_dil S.room hC (hM i) (hCk i) hp ha hma, (hE _ (hD i).1 _ (inv_pos.2 ha)).2,
    (hD i).2]

/-- **The two inner lines of four seed lines.** Heights `vr < u₁ < u₂ < vl`. In the chamber of the
lines at `vl` and `vr` the line `YL` at `u₂` and the line `YR` at `u₁` are read by one field `f`;
each is pasted along the other, by a fixed graph of the field in the pockets. -/
theorem exists_four {h : Ω → HField} {rL rR vr u₁ u₂ vl : ℝ} (hh : TwoSeed P h rL rR)
    (h01 : vr < u₁) (h12 : u₁ < u₂) (h23 : u₂ < vl) (hL : 0 ≤ rL - vl / wwLambda)
    (hR : 0 ≤ rR + vr / wwLambda) :
    ∃ (f : Ω → HField) (YL YR : Ω → Curve) (GH GF : HField → Curve),
      PathOf 4 (Word.adjacent ((vl - u₂) / wwLambda - 2) ((u₂ - vr) / wwLambda - 2)) P
        (fun ω => shift (f ω) u₂) YL ∧
      PathOf 4 (Word.adjacent ((vl - u₁) / wwLambda - 2) ((u₁ - vr) / wwLambda - 2)) P
        (fun ω => shift (f ω) u₁) YR ∧
      (∀ᵐ g ∂(Word.adjacent ((u₂ - u₁) / wwLambda - 2) ((u₁ - vr) / wwLambda - 2)).field 4,
        GH g = graphPath 4 (Word.adjacent ((u₂ - u₁) / wwLambda - 2) ((u₁ - vr) / wwLambda - 2)) g) ∧
      (∀ᵐ g ∂(Word.adjacent ((vl - u₂) / wwLambda - 2) ((u₂ - u₁) / wwLambda - 2)).field 4,
        GF g = graphPath 4 (Word.adjacent ((vl - u₂) / wwLambda - 2) ((u₂ - u₁) / wwLambda - 2)) g) ∧
      ∀ᵐ ω ∂P, ReadsBy GH .right u₁ (f ω) (YL ω) (YR ω) ∧
        ReadsBy GF .left u₂ (f ω) (YR ω) (YL ω) := by
  have hl : 0 < wwLambda := wwLambda_pos
  have dm : ∀ {x y : ℝ}, x ≤ y → x / wwLambda ≤ y / wwLambda := fun h =>
    div_le_div_of_nonneg_right h hl.le
  have hL2 : 0 ≤ rL - u₂ / wwLambda := by linarith [dm h23.le]
  have hL1 : 0 ≤ rL - u₁ / wwLambda := by linarith [dm h12.le]
  have hL0 : 0 ≤ rL - vr / wwLambda := by linarith [dm h01.le]
  have hR1 : 0 ≤ rR + u₁ / wwLambda := by linarith [dm h01.le]
  have hR2 : 0 ≤ rR + u₂ / wwLambda := by linarith [dm h12.le]
  have hR3 : 0 ≤ rR + vl / wwLambda := by linarith [dm h23.le]
  obtain ⟨ζ₀, W₀, s₀⟩ := exists_seedOf hh vr hL0 hR
  obtain ⟨ζ₁, W₁, s₁⟩ := exists_seedOf hh u₁ hL1 hR1
  obtain ⟨ζ₂, W₂, s₂⟩ := exists_seedOf hh u₂ hL2 hR2
  obtain ⟨ζ₃, W₃, s₃⟩ := exists_seedOf hh vl hL hR3
  obtain ⟨e, Cw, Np, Nx, Ny, cw, hW⟩ := exists_isWallPairChart
  choose Ck Npk Nxk Nyk ck hWk hsel using fun k => exists_wallPairChart_at hW.1 k
  obtain ⟨ηL, pL, aL⟩ := chamber_of_triple hh (h01.trans h12) h23 hL hR s₀ s₂ s₃ hW
  obtain ⟨ηR, pR, aR⟩ := chamber_of_triple hh h01 (h12.trans h23) hL hR s₀ s₁ s₃ hW
  choose DR pDR aDR using fun k => chamber_of_triple hh h01 h12 hL2 hR s₀ s₁ s₂ (hWk k)
  choose DL pDL aDL using fun k => chamber_of_triple hh h12 h23 hL hR1 s₁ s₂ s₃ (hWk k)
  have pos : ∀ {x y : ℝ}, x < y → -2 < (y - x) / wwLambda - 2 := fun h => by
    linarith [div_pos (sub_pos.2 h) hl]
  obtain ⟨GH, ER, hGR, hER⟩ := exists_equivariant (q := 4) (by norm_num)
    (N3_2.ordered_adj ((u₂ - u₁) / wwLambda - 2) ((u₁ - vr) / wwLambda - 2))
    (fun k => wdil_adjacent k _ _)
  obtain ⟨GF, EL, hGL, hEL⟩ := exists_equivariant (q := 4) (by norm_num)
    (N3_2.ordered_adj ((vl - u₂) / wwLambda - 2) ((u₂ - u₁) / wwLambda - 2))
    (fun k => wdil_adjacent k _ _)
  refine ⟨fun ω => pull (land (cw (walls ζ₃ ζ₀ W₃ W₀ ω))) (h ω), fun ω => completedTrace (ηL ω) ⊤,
    fun ω => completedTrace (ηR ω) ⊤, GH, GF, pL, pR, hGR.mono fun g hg => hg.2,
    hGL.mono fun g hg => hg.2, ?_⟩
  have gL := good_of_pathOf (pos h23) (pos (h01.trans h12)) pL
  have gR := good_of_pathOf (pos (h12.trans h23)) (pos h01) pR
  have dR := ae_all_iff.2 fun k => graph_of_pathOf (by norm_num) (N3_2.ordered_adj _ _) hGR (pDR k)
  have dL := ae_all_iff.2 fun k => graph_of_pathOf (by norm_num) (N3_2.ordered_adj _ _) hGL (pDL k)
  have hCw : ∀ x, Cw x ⊆ H := fun x => (hW.2.2.2.2.1 x).2.2.2
  have hCk : ∀ k x, Ck k x ⊆ H := fun k x => ((hWk k).2.2.2.2.1 x).2.2.2
  filter_upwards [aL, aR, ae_all_iff.2 aDR, ae_all_iff.2 aDL, gL, gR, dR, dL] with
    ω aL aR aDR aDL gL gR dR dL
  have hval : ∀ {β α : ℝ≥0 → ℂ} {C c η γ}, ChamberAt β α γ C c η →
      (toWallPair β α).1 = (β, α) := by
    intro β α C c η γ hc
    obtain ⟨h1, h2, -⟩ := hc.walls
    rw [toWallPair_eq ⟨h1.1, h2.1, h1.2.2.1, h2.2.2.1⟩]
  have o3 : LeftOf (seedCurve ζ₂ W₂ ω) (seedCurve ζ₁ W₁ ω) := (aDR 0).2.1
  constructor
  · have S := scene_right hW.1 aL.1 aR.1 aL.2.1 aL.2.2.1 o3 (aDR 0).2.2.1 (aDR 0).2.2.2.2
      (by rw [chordOf_eq]; exact gL) (by rw [chordOf_eq]; exact gR)
      (Ck := fun k => Ck k (walls ζ₂ ζ₀ W₂ W₀ ω)) (ck := fun k => ck k (walls ζ₂ ζ₀ W₂ W₀ ω))
      (Dk := fun k => DR k ω) (fun k hk => ⟨by
        have hv := hval (aDR k).1
        have := hsel k (walls ζ₂ ζ₀ W₂ W₀ ω) (by unfold walls; rw [hv]; exact hk)
        rw [this]; unfold walls; rw [hv]; rfl, (aDR k).1⟩)
    exact readsBy_of_scene S (hCw _) (fun k => (aDR k).1.reads.1) (fun k => hCk k _) hER dR
  · have S := scene_left hW.1 aL.1 aR.1 aR.2.1 aR.2.2.1 o3 (aDL 0).2.1 (aDL 0).2.2.2.1
      (by rw [chordOf_eq]; exact gL) (by rw [chordOf_eq]; exact gR)
      (Ck := fun k => Ck k (walls ζ₃ ζ₁ W₃ W₁ ω)) (ck := fun k => ck k (walls ζ₃ ζ₁ W₃ W₁ ω))
      (Dk := fun k => DL k ω) (fun k hk => ⟨by
        have hv := hval (aDL k).1
        have := hsel k (walls ζ₃ ζ₁ W₃ W₁ ω) (by unfold walls; rw [hv]; exact hk)
        rw [this]; unfold walls; rw [hv]; rfl, (aDL k).1⟩)
    exact readsBy_of_scene S (hCw _) (fun k => (aDL k).1.reads.1) (fun k => hCk k _) hEL dL

end IGBlueprint.Lib.ExtWangWuLevel
