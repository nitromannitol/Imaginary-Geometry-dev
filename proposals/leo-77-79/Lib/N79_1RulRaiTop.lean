import IGBlueprint.Lib.N79_1RulRaiCht
import IGBlueprint.Lib.N79_1RulRaiSur
import IGBlueprint.Lib.N79_1RulRaiLaw
import IGBlueprint.Lib.N79_1RulRaiRed
import IGBlueprint.Lib.N79_1RulLevAna

/-!
# `RailStepOf` for both lines, from the parts

`rail_value`: one line, one disk. `railStep_of`: the theorem, from `LocStep` and `NeatStep` and the parts of `N79_1RulRaiPts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window turn_facts)
open IGBlueprint.Lib.N79_1RulOrd (Graph graph_of)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {e : Side} {M : ℝ} {W : ℂ}

/-- One lift down raises the mean by `r`. -/
theorem turned_deck (hI : I.marked) (g : ℂ → ℝ) {w : ℂ} (hw : w ∈ I.openStrip) (second : Bool) (e : Side) :
    turned p I g (deck (-copy second e) w) = turned p I g w + p.r * copy second e := by
  obtain ⟨t1, -, -, t4⟩ := turn_facts hI
  have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have him : ∀ z : ℂ, (deck 1 z).im = z.im + fullTurn := fun z => by simp [deck]
  have hγ : AnnularCut.γ p * fullTurn = p.r := by unfold AnnularCut.γ; field_simp
  have up : ∀ z ∈ I.openStrip, turned p I g (deck 1 z) = turned p I g z - p.r := fun z hz => by
    unfold turned
    rw [look_deck, t1 z hz, t4 z hz, him, ← hγ]; ring
  have hc : copy second e = 1 ∨ copy second e = 0 ∨ copy second e = -1 := by cases second <;> cases e <;> simp [copy, Side.select]
  rcases hc with h | h | h
  · rw [h]
    have h1 := up _ (I.deck_mem_openStrip (-1) hw)
    rw [deck_neg'] at h1
    rw [h1]; push_cast; ring
  · rw [h, neg_zero, deck0]; simp
  · rw [h, neg_neg, up w hw]; push_cast; ring

theorem height_eq (p : PairParameters) (second : Bool) (e : Side) :
    level p (!second) e.opp - p.r * copy second e + lift p second = railHeight p second e := by
  cases second <;> cases e <;> first
    | (simp [level, copy, lift, railHeight, Side.select, Side.opp]; done)
    | (simp [level, copy, lift, railHeight, Side.select, Side.opp]; ring)

/-- **One line, one disk.** -/
theorem rail_value (hI : I.marked) (G : Graph M A W) (hD : D ∈ I.disks A second) (hN : Neat I A second) {J : Measure (Fld I.window)}
    [IsProbabilityMeasure J] {g : ℂ → ℝ} (hg : Right p I second A g) (hJ : HasLawOn J (restrictField (off I A)) (gffLaw (off I A) g))
    {a m : ℂ → ℝ} {T : ℂ → ℂ → ℝ} (hm : IsMean p I second J D a m) (hF : Fits I A second D T a) {x : ℝ} (hx : x ∈ e.ray)
    (hA : RailAt I A second D e x) : Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (railHeight p second e)) := by
  obtain ⟨m1, m2, m3⟩ := hm
  obtain ⟨d1, d2⟩ := disk_map hD
  obtain ⟨-, t2, t3, -⟩ := turn_facts hI
  set F := localCoord D.chart with hFd
  have hch := (chart_strip hD.2.1).1.1.1
  have hFU : ∀ z ∈ H, pt (F z) = D.chart (pt z) := fun z hz => by
    have h5 := hch.2.2.1.mapsTo ⟨z, hz, rfl⟩
    obtain ⟨y, -, h6⟩ := hD.1
    rw [h6] at h5
    obtain ⟨w, -, h7⟩ := (connectedComponentIn_subset _ _ h5).1
    show pt (value (D.chart (pt z))) = _
    rw [← h7]; rfl
  have hin : ∀ z ∈ H, F z ∈ pt ⁻¹' D.U := fun z hz => by
    show pt (F z) ∈ D.U
    rw [hFU z hz]; exact hch.2.2.1.mapsTo ⟨z, hz, rfl⟩
  obtain ⟨n1, y, -, n2⟩ := hN.1 D hD
  have hoff : ∀ z ∈ H, look I (F z) ∈ points (off I A) := fun z hz => by
    have h1 : look I (F z) ∈ seat I D := ⟨F z, hin z hz, rfl⟩
    rw [n2] at h1
    exact connectedComponentIn_subset _ _ h1
  have hw : points hWin = H := rfl
  have hdiff : DifferentiableOn ℂ (fun z => localCoord (I.logPoint ∘ value) (F z)) (points hWin) := by
    rw [hw]; exact (map_facts hI).1.comp d1 d2
  have hinj : InjOn (fun z => localCoord (I.logPoint ∘ value) (F z)) (points hWin) := by
    rw [hw]
    intro z hz w hw h
    have h1 : F z = F w := n1 (hin z hz) (hin w hw) h
    have h2 : D.chart (pt z) = D.chart (pt w) := by rw [← hFU z hz, ← hFU w hw, h1]
    exact OnePoint.coe_injective (hch.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h2)
  have hb : ContinuousOn (fun z => let w := localCoord D.chart z;
      -AnnularCut.γ p*(I.diskLift w).im - chi p.q*I.diskTurn w - chi p.q*a z + (if second then p.d else 0)) (points hWin) := by
    rw [hw]
    exact (((continuousOn_const.mul (t2.continuousOn.comp d1.continuousOn d2)).sub
      (continuousOn_const.mul (t3.continuousOn.comp d1.continuousOn d2))).sub (continuousOn_const.mul m1.1)).add continuousOn_const
  have key := mean_of_read (off_le I A) (admissible_off hI A) N6_4Fin.greenian_hWin.2 hg.1.continuousOn m2.continuousOn hdiff hinj
    (fun z hz => hoff z hz) hb hJ m3
  obtain ⟨r, b, B⟩ := disk_bank G hD hoff hF hx hA
  have h1 := hg.2.1 _ r _ _ _ b B
  rw [Int.cast_zero, mul_zero, mul_zero, add_zero] at h1
  -- from 0 to x
  have h2 : Tendsto (fun z : ℂ => z + ((-x : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] (0 : ℂ)) := by
    have h := tendsto_translate (-x) x
    rwa [add_neg_cancel, Complex.ofReal_zero] at h
  have h3 := ((h1.comp h2).sub_const (p.r * copy second e)).add_const (lift p second)
  rw [height_eq] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have e1 : z + ((-x : ℝ) : ℂ) + (x : ℂ) = z := by push_cast; ring
  show turned p I g (deck (-copy second e) (F (z + ((-x : ℝ) : ℂ) + (x : ℂ)))) - chi p.q * a (z + ((-x : ℝ) : ℂ) + (x : ℂ))
    - p.r * copy second e + lift p second = m z
  rw [e1, turned_deck hI g (d2 hz), key hz]
  show _ = g (look I (F z)) + (-AnnularCut.γ p*(I.diskLift (F z)).im - chi p.q*I.diskTurn (F z) - chi p.q*a z + (if second then p.d else 0))
  unfold turned lift
  ring

/-- **`RailStepOf` for both lines.** -/
theorem railStep_of (hLo : LocStep) (hNe : NeatStep) (hR : InMean Right) (hN : NullStep) : ∀ second, RailStepOf second := by
  intro second p hp hLi I hI hs hm K hK
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hℓ : AEMeasurable (line p I second) (onHeld p I second) := (aemeasurable_line (hLi I hI hs)).mono_measure Measure.restrict_le_self
  have hQ : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have h1 := off_law hp hLi hI hs hK (m := pick p I second) (hLo p hp hLi I hI hs hm second)
    fun E hE M hM => mean_pick hR hN hp hLi hI hs hm hE hM
  have h2 : ∀ᵐ A ∂(onHeld p I second).map (line p I second), Right p I second A (pick p I second A) ∧ Neat I A second ∧
      ∃ (M : ℝ) (W : ℂ), Graph M A W := by
    refine N79_1Image.ae_map_of_standard hℓ ?_
    obtain ⟨M, hM⟩ := hLo p hp hLi I hI hs hm second univ MeasurableSet.univ
    have h3 := hR p hp hLi I hI hs hm second univ MeasurableSet.univ M hM
    have hl : ∀ᵐ h ∂onHeld p I second, line p I second h ∈ Law.lands I second :=
      ae_restrict_mem₀ ((aemeasurable_line (hLi I hI hs)).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!second))))
    filter_upwards [ae_restrict_of_ae h3, hl, hNe p hp hLi I hI hs hm second,
      N79_1RulHld.held_graph hI (hLi I hI hs) (receiveStep I hI (!second))] with h a1 a2 a3 a4
    exact ⟨pick_spec (a1 (mem_univ _) a2), a3, _, _, graph_of hI.2.2.2.1 a4⟩
  filter_upwards [h1, h2] with A a1 a2 D hD a m T hM hF e x hx hA
  obtain ⟨b1, b2, M, W, G⟩ := a2
  have := a1.1
  exact rail_value hI G hD b2 b1 a1.2.2 hM hF hx hA

/-- **Both theorems from the open parts.** -/
theorem rail_and_sure (hLo : LocStep) (hNe : NeatStep) (hR : RayStep) (hL : LaunchStep) (hS : ShowStep) (hE : EdgeZero) (hG : GrowZero)
    (hN : NullStep) : (∀ second, RailStepOf second) ∧ SureStep :=
  ⟨railStep_of hLo hNe (rightStep hR hL hS hE hG) hN, sureStep_of (rightStep hR hL hS hE hG) hN⟩

end IGBlueprint.Lib.N79_1Rul.Rai
