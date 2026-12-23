import IGBlueprint.Lib.N5_2FinQ
import IGBlueprint.Lib.N7_3FinField
import IGBlueprint.Lib.ExtWangWuLevelKoe

/-!
# Node 7.4: a line of a field read in a region

`View ψ x₀ y₀ K F`: the injective chart `ψ` read at the real points `x₀ ↦ y₀` in a symmetric
coordinate `K` of the source and `F` of the target. `read_view`: the field read through `F` in the
target is the field of the region read through `K`. `Step K F r c d`: while the curve `c` is in the
disc of radius `r` of the coordinate `K`, the curve `d` runs through the same points in `F`.
`track`: the line of a field and the line of its reading in a region step along each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb)

/-- The field `h` in the chart `m` with the argument `a`. -/
def readField (k : ℝ) (m : ℂ → ℂ) (a : ℂ → ℝ) (h : HField) : HField := coordField hWin m a (chi k) h

/-- The chart `ψ` in symmetric coordinates at `x₀ ↦ y₀`. -/
structure View (ψ : SphereMap) (x₀ y₀ : ℝ) (K F : ℂ → ℂ) : Prop where
  src : Sym 1 K
  tgt : Sym 1 F
  rel : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ (pt (K z + (x₀ : ℂ))) = pt (F z + (y₀ : ℂ))

theorem pt_mem_closed {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half :=
  N14_1.mem_closure_half_of_im hz

/-- **A chart has a view** in every symmetric coordinate whose diameter goes to real points. -/
theorem exists_view {ψ : SphereMap} (hψ : Emb ψ) {K : ℂ → ℂ} (hK : Sym 1 K) {x₀ y₀ : ℝ}
    (h0 : ψ (realPt x₀) = realPt y₀)
    (hre : ∀ x : ℝ, |x| < 1 → ∃ v : ℝ, ψ (realPt ((K x).re + x₀)) = realPt v) :
    ∃ F, View ψ x₀ y₀ K F := by
  set χ : ℂ → ℂ := fun z => value (ψ (pt (K z + (x₀ : ℂ)))) - (y₀ : ℂ) with hχ
  have hup : MapsTo (fun z => K z + (x₀ : ℂ)) (IGBlueprint.H ∩ ball 0 1) IGBlueprint.H := by
    intro z hz
    have h1 := hK.up z hz.2 hz.1
    show (0 : ℝ) < (K z + (x₀ : ℂ)).im
    simpa using h1
  have hge : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → 0 ≤ (K z + (x₀ : ℂ)).im := by
    intro z hz hi
    have := hK.nonneg hz hi
    simpa using this
  have hrp : ∀ x : ℝ, |x| < 1 → pt (K x + (x₀ : ℂ)) = realPt ((K x).re + x₀) := by
    intro x hx
    show _ = pt _
    rw [hK.real_eq hx]
    push_cast
    simp
  have hfin : ∀ z ∈ QuantumZipper.Hbar ∩ ball (0 : ℂ) 1,
      ψ (pt (K z + (x₀ : ℂ))) = pt (χ z + (y₀ : ℂ)) := by
    rintro z ⟨hz0, hz⟩
    show _ = pt (value (ψ (pt (K z + (x₀ : ℂ)))) - (y₀ : ℂ) + (y₀ : ℂ))
    rw [sub_add_cancel]
    rcases (show (0 : ℝ) ≤ z.im from hz0).eq_or_lt with h | h
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have hx := Sym.mem_ball_real.1 (e ▸ hz)
      obtain ⟨v, hv⟩ := hre z.re hx
      rw [e, hrp _ hx, hv]
      rfl
    · rw [hψ.pt_eq (hup ⟨h, hz⟩)]
      rfl
  have hreal' : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 → (χ z).im = 0 := by
    intro z hz h
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    have hx := Sym.mem_ball_real.1 (e ▸ hz)
    obtain ⟨v, hv⟩ := hre z.re hx
    show (value (ψ (pt (K z + (x₀ : ℂ)))) - (y₀ : ℂ)).im = 0
    rw [e, hrp _ hx, hv]
    show (((v : ℝ) : ℂ) - (y₀ : ℂ)).im = 0
    simp
  have hχc : ContinuousOn χ (QuantumZipper.Hbar ∩ ball 0 1) := by
    have h1 : ContinuousOn (fun z : ℂ => χ z + (y₀ : ℂ)) (QuantumZipper.Hbar ∩ ball 0 1) := by
      intro z hz
      have h1 : ContinuousWithinAt (fun z : ℂ => ψ (pt (K z + (x₀ : ℂ))))
          (QuantumZipper.Hbar ∩ ball 0 1) z := by
        refine ContinuousWithinAt.comp (t := closure half) (hψ.cont _ (pt_mem_closed (hge z hz.2 hz.1)))
          (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
            (((hK.diff.continuousOn z hz.2).mono inter_subset_right).add continuousWithinAt_const))
          fun z hz => pt_mem_closed (hge z hz.2 hz.1)
      exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff
        (f := fun z : ℂ => χ z + (y₀ : ℂ))).2 (h1.congr (fun z hz => (hfin z hz).symm) (hfin z hz).symm)
    exact (h1.sub (continuousOn_const (c := (y₀ : ℂ)))).congr fun z _ => (add_sub_cancel_right _ _).symm
  have hχup : EqOn χ (fun z => localCoord ψ (K z + (x₀ : ℂ)) - (y₀ : ℂ)) (IGBlueprint.H ∩ ball 0 1) :=
    fun _ _ => rfl
  obtain ⟨G, hGd, hGi, hGe⟩ := N4_5U.exists_univalent_reflection (ψ := χ) (R := 1)
    (((hψ.diff.comp ((hK.diff.mono inter_subset_right).add_const _) hup).sub_const _).congr hχup)
    (fun z hz z' hz' he => hK.inj hz.2 hz'.2
      (add_right_cancel (hψ.injH (hup hz) (hup hz') (sub_left_injective he))))
    (fun z hz => by
      have h1 : (0 : ℝ) < (localCoord ψ (K z + (x₀ : ℂ))).im := hψ.mapsH (hup hz)
      show (0 : ℝ) < (localCoord ψ (K z + (x₀ : ℂ)) - (y₀ : ℂ)).im
      simpa using h1) hχc hreal'
  refine ⟨G, hK, ⟨one_pos, hGd, hGi, fun x hx => ?_, fun z hz hi => ?_, ?_⟩, fun z hz hi => ?_⟩
  · have hx' := Sym.mem_ball_real.2 hx
    rw [hGe ⟨(Complex.ofReal_im x).ge, hx'⟩]
    exact hreal' _ hx' (Complex.ofReal_im x)
  · rw [hGe ⟨hi.le, hz⟩]
    have h1 : (0 : ℝ) < (localCoord ψ (K z + (x₀ : ℂ))).im := hψ.mapsH (hup ⟨hi, hz⟩)
    show (0 : ℝ) < (localCoord ψ (K z + (x₀ : ℂ)) - (y₀ : ℂ)).im
    simpa using h1
  · rw [hGe ⟨show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl, mem_ball_self one_pos⟩]
    show value (ψ (pt (K 0 + (x₀ : ℂ)))) - (y₀ : ℂ) = 0
    rw [hK.zero, zero_add]
    have : ψ (pt (x₀ : ℂ)) = pt (y₀ : ℂ) := h0
    rw [this]
    exact sub_self _
  · rw [hGe ⟨hi, hz⟩]
    exact hfin z ⟨hi, hz⟩

/-- **The arguments of the two launches of a view.** -/
theorem arg_view {ψ : SphereMap} (hψ : Emb ψ) {a : ℂ → ℝ} (hl : Lift IGBlueprint.H (localCoord ψ) a)
    {x₀ y₀ : ℝ} (ha0 : Tendsto a (𝓝[IGBlueprint.H] (x₀ : ℂ)) (𝓝 0)) {R : ℝ} {Q E : ℂ → ℂ}
    (hQ : Sym R Q) (hE : Sym R E) {aQ aE : ℂ → ℝ} (hlQ : Lift (ball 0 R) Q aQ)
    (hlE : Lift (ball 0 R) E aE) (h0Q : aQ 0 = 0) (h0E : aE 0 = 0)
    (hrel : ∀ z ∈ IGBlueprint.H ∩ ball (0 : ℂ) R, localCoord ψ (E z + (x₀ : ℂ)) = Q z + (y₀ : ℂ)) :
    EqOn (fun z => a (E z + (x₀ : ℂ)) + aE z) aQ (IGBlueprint.H ∩ ball (0 : ℂ) R) := by
  set D := IGBlueprint.H ∩ ball (0 : ℂ) R with hD
  have hDo : IsOpen D := isOpen_hball R
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hEm : MapsTo (fun z => E z + (x₀ : ℂ)) D IGBlueprint.H := fun z hz =>
    shift_mapsTo x₀ (hE.up z hz.2 hz.1)
  have hEd : DifferentiableOn ℂ (fun z => E z + (x₀ : ℂ)) D :=
    (hE.diff.mono inter_subset_right).add_const _
  have hlE' : Lift D (fun z => E z + (x₀ : ℂ)) aE := by
    refine ⟨hlE.1.mono inter_subset_right, fun z hz => ?_⟩
    rw [deriv_add_const]
    exact hlE.2 z hz.2
  have h1 : Lift D (localCoord ψ ∘ fun z => E z + (x₀ : ℂ))
      (fun z => a (E z + (x₀ : ℂ)) + aE z) :=
    N14_1.lift_comp_on hDo hHo hψ.diff hEd hEm hl hlE'
  have h2 : Lift D (fun z => Q z + (y₀ : ℂ)) aQ := by
    refine ⟨hlQ.1.mono inter_subset_right, fun z hz => ?_⟩
    rw [deriv_add_const]
    exact hlQ.2 z hz.2
  have h3 := lift_congr hDo h1 (g := fun z => Q z + (y₀ : ℂ)) hrel
  have := neBot_hball hQ.pos
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hQ.pos
  have t1 : Tendsto aQ (𝓝[D] 0) (𝓝 0) := by
    have := (hlQ.1.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
    rw [h0Q] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto aE (𝓝[D] 0) (𝓝 0) := by
    have := (hlE.1.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
    rw [h0E] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (fun z => E z + (x₀ : ℂ)) (𝓝[D] 0) (𝓝[IGBlueprint.H] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hE.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hb0)).add_const
        (x₀ : ℂ)).tendsto
      simp only [hE.zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hEm hz
  have t4 : Tendsto (fun z => a (E z + (x₀ : ℂ)) + aE z) (𝓝[D] 0) (𝓝 0) := by
    have := (ha0.comp t3).add t2
    simpa using this
  exact N14_1.lift_eq_of_common_limit (preconnected_hball R) h3 h2 t4 t1

/-- **The field read from the two launches of a view.** -/
theorem read_view {ψ : SphereMap} (hψ : Emb ψ) {a : ℂ → ℝ} (hl : Lift IGBlueprint.H (localCoord ψ) a)
    {x₀ y₀ : ℝ} (ha0 : Tendsto a (𝓝[IGBlueprint.H] (x₀ : ℂ)) (𝓝 0)) {R : ℝ} {Q E : ℂ → ℂ}
    (hQ : Sym R Q) (hE : Sym R E) {aQ aE : ℂ → ℝ} (hlQ : Lift (ball 0 R) Q aQ)
    (hlE : Lift (ball 0 R) E aE) (h0Q : aQ 0 = 0) (h0E : aE 0 = 0)
    (hrel : ∀ z ∈ IGBlueprint.H ∩ ball (0 : ℂ) R, localCoord ψ (E z + (x₀ : ℂ)) = Q z + (y₀ : ℂ))
    {V : Window} (hV : points V ⊆ IGBlueprint.H ∩ ball (0 : ℂ) R) (k : ℝ) (h : HField) :
    coordField V Q aQ (chi k) (shiftField y₀ h) =
      coordField V E aE (chi k) (shiftField x₀ (readField k (localCoord ψ) a h)) := by
  have e1 : ∀ (y : ℝ) (g : HField), shiftField y g =
      coordField hWin (fun z => z + (y : ℂ)) (fun _ => 0) (chi k) g := fun y g =>
    (coordField_scale hWin _ (chi k) g).symm
  have hEmV : MapsTo E (points V) (points hWin) := fun z hz => hE.up z (hV hz).2 (hV hz).1
  have hQmV : MapsTo Q (points V) (points hWin) := fun z hz => hQ.up z (hV hz).2 (hV hz).1
  have hVb : points V ⊆ ball 0 R := hV.trans inter_subset_right
  have h1 : coordField V Q aQ (chi k) (shiftField y₀ h) =
      coordField V (fun z => Q z + (y₀ : ℂ)) aQ (chi k) h := by
    rw [e1]
    exact N14_1.coordField_comp_on (chi k) (shift_diff y₀).differentiableOn (shift_injOn y₀)
      (shift_mapsTo y₀) continuousOn_const (hQ.diff.mono hVb) (hQ.inj.mono hVb) hQmV
      (hlQ.1.mono hVb) (fun _ _ => rfl) (fun z _ => zero_add _) h
  have h2 : shiftField x₀ (readField k (localCoord ψ) a h) =
      coordField hWin (fun z => localCoord ψ (z + (x₀ : ℂ))) (fun z => a (z + (x₀ : ℂ))) (chi k) h := by
    rw [e1]
    exact N14_1.coordField_comp_on (chi k) hψ.diff hψ.injH hψ.mapsH hl.1
      (shift_diff x₀).differentiableOn (shift_injOn x₀) (shift_mapsTo x₀) continuousOn_const
      (fun _ _ => rfl) (fun z _ => add_zero _) h
  have h3 : coordField V E aE (chi k) (shiftField x₀ (readField k (localCoord ψ) a h)) =
      coordField V (fun z => Q z + (y₀ : ℂ)) aQ (chi k) h := by
    rw [h2]
    refine N14_1.coordField_comp_on (U := hWin) (chi k)
      (hψ.diff.comp (shift_diff x₀).differentiableOn (shift_mapsTo x₀))
      (hψ.injH.comp (shift_injOn x₀) (shift_mapsTo x₀)) (hψ.mapsH.comp (shift_mapsTo x₀))
      (hl.1.comp (shift_diff x₀).continuous.continuousOn (shift_mapsTo x₀))
      (hE.diff.mono hVb) (hE.inj.mono hVb) hEmV (hlE.1.mono hVb) (fun z hz => hrel z (hV hz)) ?_ h
    exact fun z hz => arg_view hψ hl ha0 hQ hE hlQ hlE h0Q h0E hrel (hV hz)
  rw [h1, h3]

end IGBlueprint.Lib.N7_4Fin
