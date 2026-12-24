import IGBlueprint.Lib.N79_1SndRayCarried
import IGBlueprint.Lib.N79_1FedTaiBnk
import IGBlueprint.Lib.N79_1HitHitMovedRoot

/-!
# Node 79.1, change of coordinates in a pocket: the fields

`field`: the field of the pocket (chart `F`, argument `aP`) is, in a small half disc `D` at the entry, the edge field of `J` at its force mark, read through the
change of coordinates `T`. Both are the physical field read through one map, `θ` followed by the ring map of `J`; the angles agree since the reading
map `Φ` keeps the logarithm of the disk coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Line2
open IGBlueprint.Lib.N79_1PosSta (mem_half E)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {p : PairParameters} {I J : AnnularCut}

theorem half_strip {c ε : ℝ} (hε : 2 * ε < min π I.modulus) {ζ : ℂ} (hζ : ζ ∈ points (halfDisc c ε)) : -Complex.I * ζ ∈ I.openStrip :=
  N79_1Fed.disc_strip hε hζ

/-- The angle carried by the edge field. -/
def edgeBend (p : PairParameters) (I : AnnularCut) (ζ : ℂ) : ℝ :=
  -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2

theorem edgeBend_cont (hI : I.marked) {c ε : ℝ} (hε : 2 * ε < min π I.modulus) : ContinuousOn (edgeBend p I) (points (halfDisc c ε)) :=
  ((N79_1RulMet.corr_cont p hI).comp (by fun_prop) fun _ hζ => half_strip hε hζ).add continuousOn_const

/-- The edge field read through a further map. -/
theorem edge_pull (hI : I.marked) {c ε : ℝ} (hε : 2 * ε < min π I.modulus) (h : Fld I.window) {D : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (fd : DifferentiableOn ℂ f (points D)) (fi : InjOn f (points D)) (fm : MapsTo f (points D) (points (halfDisc c ε)))
    (hb : ContinuousOn b (points D)) :
    pullAdd D f b (I.edgeField p h c ε) = pullAdd D (fun z => E I (-Complex.I * f z)) (fun z => edgeBend p I (f z) + b z) h := by
  have hball : points (halfDisc c ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => N79_1Fed.disc_sub hz
  have e1 : I.edgeField p h c ε = pullAdd (halfDisc c ε) (fun ζ => E I (-Complex.I*ζ)) (edgeBend p I) h := rfl
  rw [e1, N4_6FieldCompose.pullAdd_comp ((N79_1PosSta.edge_diff hI (hε.trans_le (min_le_right _ _))).mono hball)
    ((N79_1PosSta.edge_inj hI hε).mono hball) (fun ζ hζ => N79_1PosSta.maps_window hI (half_strip hε hζ)) (edgeBend_cont hI hε) fd fi fm hb]
  rfl

theorem restrict_read {U A B : Window} (hAB : A ≤ B) {f : ℂ → ℂ} {b : ℂ → ℝ} (hf : DifferentiableOn ℂ f (points B))
    (hi : InjOn f (points B)) (hm : MapsTo f (points B) (points U)) (hb : ContinuousOn b (points B)) (h : Fld U) :
    restrictField A (pullAdd B f b h) = pullAdd A f b h := by
  rw [← N21_2.pullAdd_id_restrict hAB, N4_6FieldCompose.pullAdd_comp hf hi hm hb differentiableOn_id (injOn_id _) (fun _ hz => hAB hz) continuousOn_const]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun _ _ => add_zero _

/-- **The field of the pocket is the edge field of `J`.** -/
theorem field (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (hle : J.window ≤ I.window) {Φ : ℂ → ℂ}
    (hl : Root79Line2.Carried.Lifting I J Φ) (h : Fld I.window) {c ε c' ε' : ℝ} (hε : 2 * ε < min π J.modulus) (hε' : 2 * ε' < min π I.modulus)
    {g : HField} (hg : restrictField (halfDisc c' ε') g = I.edgeField p h c' ε') {D : Window} (hD : D ≤ hWin) {F : ℂ → ℂ} {aP : ℂ → ℝ}
    (Fd : DifferentiableOn ℂ F QuantumZipper.H) (Fi : InjOn F QuantumZipper.H) (Fm : MapsTo F QuantumZipper.H QuantumZipper.H)
    (Fa : ContinuousOn aP QuantumZipper.H) {x : ℝ} (hx : ∀ z ∈ points D, F z + ((-x : ℝ) : ℂ) ∈ points (halfDisc c' ε'))
    {θ T : ℂ → ℂ} {μ : ℂ → ℝ} {ρ : ℝ} (θm : MapsTo θ (points D) J.openStrip)
    (θe : ∀ z ∈ points D, Φ (θ z) = -Complex.I * (F z + ((-x : ℝ) : ℂ))) (Td : DifferentiableOn ℂ T (points D)) (Ti : InjOn T (points D))
    (Te : ∀ z ∈ points D, T z = Complex.I * θ z + J.force) (Tm : MapsTo T (points D) (points (VW ρ))) (hρ : ρ + |J.force - c| ≤ ε)
    (μc : ContinuousOn μ (points D)) (μe : ∀ z ∈ points D, μ z = aP z - (J.diskTurn (θ z) - I.diskTurn (Φ (θ z)))) :
    restrictField D (coordField hWin F aP (chi p.q)
        (pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => pathAngle p true * chi p.q) g)) =
      coordField D T μ (chi p.q) (eField p J (restrictField J.window h) c ε ρ) := by
  set d := pathAngle p true * chi p.q with hd
  have DH : points D ⊆ QuantumZipper.H := hD
  have adi : ∀ y : ℝ, Function.Injective fun z : ℂ => z + (y : ℂ) := fun y => add_left_injective _
  have add_H : ∀ (y : ℝ) (z : ℂ), z ∈ QuantumZipper.H → z + (y : ℂ) ∈ QuantumZipper.H := fun y z hz => by
    show 0 < (z + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  -- the pocket side
  have L : restrictField D (coordField hWin F aP (chi p.q) (pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => d) g)) =
      pullAdd D (fun z => E I (-Complex.I * (F z + ((-x : ℝ) : ℂ))))
        (fun z => edgeBend p I (F z + ((-x : ℝ) : ℂ)) + (d + -chi p.q * aP z)) h := by
    unfold coordField
    have c1 : ContinuousOn (fun z => -chi p.q * aP z) (points hWin) := continuousOn_const.mul Fa
    rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (by fun_prop) (adi _).injOn (fun z hz => add_H _ z hz) continuousOn_const Fd Fi Fm c1 g,
      show ((fun z : ℂ => z + ((-x : ℝ) : ℂ)) ∘ F) = fun z => F z + ((-x : ℝ) : ℂ) from rfl,
      restrict_read (U := hWin) (b := fun z => d + -chi p.q * aP z) hD ((Fd.add_const _)) (fun a ha b hb e => Fi ha hb (adi _ e)) (fun z hz => add_H (-x) _ (Fm hz)) (continuousOn_const.add c1) g,
      ← N27_1.pullAdd_restrict_input (c := fun z => d + -chi p.q * aP z) (O := halfDisc c' ε') (N79_1Clo.halfDisc_le c' ε') ((Fd.mono DH).add_const _)
        (fun a ha b hb e => Fi (DH ha) (DH hb) (adi _ e)) hx ((continuousOn_const.add c1).mono DH) g, hg]
    exact edge_pull hI hε' h ((Fd.mono DH).add_const _) (fun a ha b hb e => Fi (DH ha) (DH hb) (adi _ e)) hx ((continuousOn_const.add c1).mono DH)
  -- the side of `J`
  have VB : points (VW ρ) = ball (0:ℂ) ρ ∩ QuantumZipper.H := rfl
  have sm : MapsTo (fun z : ℂ => z - (J.force : ℂ)) (points (VW ρ)) (points (halfDisc c ε)) := by
    intro z hz
    rw [N79_1PosSta.halfDisc_eq, mem_half]
    refine ⟨?_, ?_⟩
    · have h1 : ‖z‖ < ρ := mem_ball_zero_iff.1 hz.1
      calc ‖z - (J.force : ℂ) - ((-c : ℝ) : ℂ)‖ = ‖z - ((J.force - c : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
        _ ≤ ‖z‖ + ‖((J.force - c : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + |J.force - c| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < ε := by linarith
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz.2
  have R : coordField D T μ (chi p.q) (eField p J (restrictField J.window h) c ε ρ) =
      pullAdd D (fun z => E J (-Complex.I * (T z - J.force))) (fun z => edgeBend p J (T z - J.force) + (d + -chi p.q * μ z)) h := by
    unfold coordField eField
    have c1 : ContinuousOn (fun z => -chi p.q * μ z) (points D) := continuousOn_const.mul μc
    have im : MapsTo (fun z => T z - (J.force : ℂ)) (points D) (points (halfDisc c ε)) := fun z hz => sm (Tm hz)
    have inj : InjOn (fun z => T z - (J.force : ℂ)) (points D) := fun a ha b hb e => Ti ha hb (sub_left_injective e)
    rw [N4_6FieldCompose.pullAdd_comp (U := halfDisc c ε) (V := VW ρ) (W := D) (by fun_prop) (sub_left_injective).injOn sm continuousOn_const Td Ti Tm c1 _]
    rw [show ((fun z : ℂ => z - (J.force : ℂ)) ∘ T) = fun z => T z - (J.force : ℂ) from rfl,
      edge_pull (b := fun z => pathAngle p true * chi p.q + -chi p.q * μ z) hJ hε _ (Td.sub_const _) inj im (continuousOn_const.add c1)]
    refine N27_1.pullAdd_restrict_input hle ?_ ?_ ?_ ?_ h
    · exact (N79_1PosSta.edge_diff hJ (hε.trans_le (min_le_right _ _))).comp (Td.sub_const _) fun z hz => N79_1Fed.disc_sub (im hz)
    · exact fun a ha b hb e => inj ha hb (N79_1PosSta.edge_inj hJ hε (N79_1Fed.disc_sub (im ha)) (N79_1Fed.disc_sub (im hb)) e)
    · exact fun z hz => N79_1PosSta.maps_window hJ (half_strip hε (im hz))
    · exact ((edgeBend_cont hJ hε).comp (Td.sub_const _).continuousOn im).add (continuousOn_const.add c1)
  rw [L, R]
  have back : ∀ z ∈ points D, -Complex.I * (T z - J.force) = θ z := fun z hz => by
    rw [Te z hz, add_sub_cancel_right, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) (fun z hz => ?_)
  · show E I (-Complex.I * (F z + ((-x : ℝ) : ℂ))) = E J (-Complex.I * (T z - J.force))
    rw [back z hz, ← θe z hz]
    show value (I.logPoint (Φ (θ z))) = value (J.logPoint (θ z))
    rw [(hl.2.1 _ (θm hz)).2]
  · show edgeBend p I (F z + ((-x : ℝ) : ℂ)) + (d + -chi p.q * aP z) = edgeBend p J (T z - J.force) + (d + -chi p.q * μ z)
    unfold edgeBend
    rw [back z hz, ← θe z hz, μe z hz, Root79Line2.Carried.diskLift_read hI hJ ho hl _ (θm hz)]
    ring

end IGBlueprint.Lib.N79_1Dlp
