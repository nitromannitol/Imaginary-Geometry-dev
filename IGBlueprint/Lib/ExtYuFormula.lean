import IGBlueprint.Lib.ExtYuSceneMk
import IGBlueprint.Lib.ExtYuWords
import IGBlueprint.Lib.ExtYuCf
import IGBlueprint.Lib.ExtYuArm

/-!
# The characteristic functional of the field in a right pocket, at a fixed time
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdHull chiC)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C

/-- The formula only depends on the driver up to the time. -/
theorem cfAt_congr {Ω : Type} {κ : ℝ} {mL mR : ℕ} {pL yL : Fin mL → ℝ} {pR yR : Fin mR → ℝ}
    {V V' : ℝ≥0 → Ω → ℝ} {r : Ω → ℝ≥0} {ω : Ω} (hV : Continuous fun t => V t ω)
    (h : ∀ t ≤ r ω, V t ω = V' t ω) (φ : ℂ → ℝ) :
    cfAt κ V (bheProc κ pL pR V (geomLW V fun _ => yL) (geomRW V fun _ => yR)) φ 1 r ω =
      cfAt κ V' (bheProc κ pL pR V' (geomLW V' fun _ => yL) (geomRW V' fun _ => yR)) φ 1 r ω := by
  have hc : Continuous fun t : ℝ => V t.toNNReal ω := hV.comp continuous_real_toNNReal
  have he : EqOn (fun t : ℝ => V' t.toNNReal ω) (fun t : ℝ => V t.toNNReal ω) (Icc 0 (r ω)) := fun t ht =>
    (h _ (Real.toNNReal_le_iff_le_coe.2 ht.2)).symm
  have h1 : bheProc κ pL pR V (geomLW V fun _ => yL) (geomRW V fun _ => yR) ω (r ω) =
      bheProc κ pL pR V' (geomLW V' fun _ => yL) (geomRW V' fun _ => yR) ω (r ω) := by
    have hL : (fun i => geomLW V (fun _ => yL) i (r ω) ω - V (r ω) ω) =
        fun i => geomLW V' (fun _ => yL) i (r ω) ω - V' (r ω) ω := funext fun i => by
      rw [h _ le_rfl]
      congr 1
      refine congrArg Neg.neg (Lemma71B.rightImg_congr (hc.neg) (r ω).coe_nonneg (fun t ht => ?_) _).symm
      exact congrArg Neg.neg (he ht)
    have hR : (fun i => geomRW V (fun _ => yR) i (r ω) ω - V (r ω) ω) =
        fun i => geomRW V' (fun _ => yR) i (r ω) ω - V' (r ω) ω := funext fun i => by
      rw [h _ le_rfl]
      congr 1
      exact (Lemma71B.rightImg_congr hc (r ω).coe_nonneg he _).symm
    simp only [bheProc, hL, hR]
  simp only [cfAt, h1]
  rw [Restart.StoppedK2.loewnerGreenEnergy_congr_Icc he.symm φ]
  simp only [Restart.StoppedK2.couplingMean_congr_Icc (r ω).coe_nonneg he.symm]

variable {c : Curve} {p : Pocket}

/-- The boundary values in the pocket of the right line. -/
theorem mean_limits (hp : p.ofChord c) (hs : p.side = .right) {w : Word} (hw : w.ordered) {ρ κ : ℝ}
    (ht : (YuWays.tildeWord w ρ).ordered) {m : ℂ → ℝ} (hm : N4_5J.PointMean κ w p m) {n : ℕ}
    {yR pR : Fin (n + 1) → ℝ}
    (hh : ∀ κ x, 0 < x → x ∉ p.changes (YuWays.tildeWord w ρ) →
        forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x = (YuWays.tildeWord w ρ).heights κ (p.atReal x))
    {x : ℝ} (hx0 : x ≠ 0) (hx : x ∉ p.changes w) (hx' : x ∉ p.changes (YuWays.tildeWord w ρ)) :
    Tendsto (fun z => m (localCoord p.chart z) - lam κ * (ρ + 2) - chi κ * (pocketLog p z).im)
      (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x)) := by
  obtain ⟨u, hu, he⟩ := hm
  have h1 := (hu.2.2 x hx).sub_const (lam κ * (ρ + 2))
  have h2 : p.pocketHeights w κ x - lam κ * (ρ + 2) =
      forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · have h3 : x ∉ p.side.ray := by rw [hs]; show ¬ (0:ℝ) < 1 * x; linarith
      have h4 : (0 : ℝ) > x := h
      rw [Pocket.pocketHeights, ite_eq_right h3, hs]
      simp only [forceBoundaryData, h4, ite_true]
      simp only [Finset.filter_true, Finset.univ_unique, Finset.sum_singleton]
      show 1 * (Real.pi / Real.sqrt κ) - Real.pi / Real.sqrt κ * (ρ + 2) = _
      ring
    · have h3 : x ∈ p.side.ray := by rw [hs]; show (0:ℝ) < 1 * x; linarith
      have h5 : p.atReal x ∈ Side.right.ray := by have := (coord_base hp h3).2.2; rwa [hs] at this
      have h6 : p.atReal x ∉ w.marks := fun h => hx (Or.inr ⟨h3, h⟩)
      have h7 : p.atReal x ∉ (YuWays.tildeWord w ρ).marks := fun h => hx' (Or.inr ⟨h3, h⟩)
      rw [hh κ x h hx', heights_ray ht κ h5 h7, Pocket.pocketHeights, ite_eq_left h3, heights_ray hw κ h5 h6]
      have h8 : (YuWays.tildeWord w ρ).cum .right |p.atReal x| = -ρ - 2 + w.cum .right |p.atReal x| := by
        rw [cum_list, cum_list]
        show (List.map _ ((0, -ρ - 2) :: w.right)).sum = _
        rw [List.map_cons, List.sum_cons]
        simp only [abs_zero, abs_nonneg, ite_true]; rfl
      rw [h8]
      show 1 * _ * _ - _ = 1 * _ * _
      ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [he z hz, pocketLog_im]; ring

/-- **The field in the pocket at time `s`** is the field of the coupling with the driver of the curve read in
the chart. -/
theorem pocket_formula {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → HField} {κ : ℝ} {L R : ℝ≥0 → ℂ}
    (S : Pair c L R) (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Pair.Times R p e l)
    {nL nR : ℕ} {ρL aL : Fin nL → ℝ} {ρR aR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous fun t => W t ω) (hW0 : W 0 ω = 0)
    (hη : IsLoewnerTrace (fun t => W t.toNNReal ω) (fun t => R t.toNNReal)) {s : ℝ≥0} (hsl : (s : ℝ≥0∞) < l)
    {w : Word} (hw : w.ordered) {ρ : ℝ} (ht : (YuWays.tildeWord w ρ).ordered) {m : ℂ → ℝ}
    (hm : N4_5J.PointMean κ w p m)
    (hchar : CharAt κ ρL ρR W VL VR h s ω (fwdHull (fun t => W t.toNNReal ω) s) (range L ∩ QuantumZipper.H)
      (fun z => m z - lam κ * (ρ + 2)) μ)
    (hVL : ∀ i, VL i s ω = -MartChar.RealFlow.rightImg (fun t => -W t.toNNReal ω) (aL i) s) (haL : ∀ i, 0 ≤ aL i)
    (hVR : ∀ j, VR j s ω = MartChar.RealFlow.rightImg (fun t => W t.toNNReal ω) (aR j) s) (haR : ∀ j, 0 ≤ aR j)
    {n : ℕ} {yR pR : Fin (n + 1) → ℝ} (hyR : ∀ j, 0 ≤ yR j)
    (hh : ∀ κ x, 0 < x → x ∉ p.changes (YuWays.tildeWord w ρ) →
        forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x = (YuWays.tildeWord w ρ).heights κ (p.atReal x))
    {ψ : HTest} (hψ : Disjoint (tsupport ψ) (fillH
      (threadPath (pull p R) e l '' Icc 0 (clk (pull p R) e l s).toReal)))
    {D : ℝ≥0 → Ω → ℝ} (hD : ∀ t, D t ω = segDriver (threadPath (pull p R) e l) t) {r : Ω → ℝ≥0}
    (hr : r ω = (clockE (threadPath (pull p R) e l) (clk (pull p R) e l s)).toNNReal) :
    ∫ ω', Complex.exp (Complex.I * (p.inPocket κ (h ω') ψ : ℂ)) ∂μ =
      cfAt κ D (bheProc κ (fun _ : Fin 1 => ρ) pR D (geomLW D fun _ _ => 0) (geomRW D fun _ => yR)) ψ 1 r ω := by
  obtain ⟨V, hV, Sc⟩ := S.exists_scene hp hs hT (W := fun t => W t ω) hW hW0 hη hsl
  rw [← hr] at hV Sc
  have hVc : Continuous V := by
    have := Sc.hV.comp NNReal.continuous_coe
    simpa only [Function.comp_def, Real.toNNReal_coe] using this
  have harg : (fun z => (pocketLog p z).im) = p.arg := funext fun z => pocketLog_im p z
  have h1 := Scene.charFun_eq_cfAt (V := fun t _ => V t) (r := r) (pL := fun _ : Fin 1 => ρ)
    (yL := fun _ => 0) (pR := pR) (yR := yR)
    (J₀ := p.changes w ∪ p.changes (YuWays.tildeWord w ρ) ∪ forceJumpSet (fun _ : Fin 1 => (0:ℝ)) yR)
    Sc rfl hchar hVL haL hVR haR (fun _ => le_rfl) hyR
    (((N4_5J.changes_finite hp w).union (N4_5J.changes_finite hp _)).union
      ((Set.finite_range _).union (Set.finite_range _) |>.insert 0)) subset_union_right
    (fun x hx => mean_limits hp hs hw ht hm hh (fun h0 => hx (Or.inr (Or.inl h0)))
      (fun h => hx (Or.inl (Or.inl h))) (fun h => hx (Or.inl (Or.inr h)))) (ψ := ψ) (by rw [Sc.hK']; exact hψ)
  rw [harg] at h1
  refine h1.trans ?_
  exact cfAt_congr (V := fun t _ => V t) (V' := D) (r := r) (ω := ω) hVc (fun t ht => (hV t ht).trans (hD t).symm) ψ

end IGBlueprint.Lib.ExtYu
