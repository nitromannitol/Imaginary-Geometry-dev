import IGBlueprint.Windows
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N5_2P
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Node 5.2, the window step: the launches of the pocket chart

IG.tex 1997-1998 use lem:windowgraph (node 4.1, frozen `n4_1`) in the chart of a pocket. Its first
clause compares two `Launch`es on a `Nest` of caps. This file gives the `Launch.valid` conditions:

* `launch_valid_embedAt`: a launch whose embedding is `translate (−c) ∘ f ∘ translate x₀`. This
  is the common coordinate centred at `x₀`, sent so that `f (realPt x₀) = realPt c` becomes `0`.
  It is valid on every valid nest under the listed properties of `f`: continuous and injective on
  `closure half`, mapping `half` into `half`, holomorphic on `H` with a lift of the argument of
  its derivative, `pole` reached only at `pole`, real and strictly increasing on a set of real
  points containing the shifted flat.
* `pocket_chart`: the chart of a pocket of a chord has all these properties except the last two.
  Its real part on the side ray is `Pocket.atReal`.
* `launch_valid_pocket`: the ambient launch in the pocket chart; `launch_valid_id`: the launch of
  the pocket word itself (identity embedding).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N5_2L

open IGBlueprint

/-! ### Real translations -/

theorem add_real_mem {z : ℂ} (hz : z ∈ QuantumZipper.H) (x : ℝ) :
    z + (x : ℂ) ∈ QuantumZipper.H := by
  have h : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (z + (x : ℂ)).im
  simpa using h

theorem translate_half {a : ℂ} (ha : a.im = 0) : MapsTo (translate a) half half := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z + a, ?_, rfl⟩
  have h0 : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (z + a).im
  rw [Complex.add_im, ha, add_zero]
  exact h0

theorem translate_closure {a : ℂ} (ha : a.im = 0) :
    MapsTo (translate a) (closure half) (closure half) :=
  (translate_half ha).closure (N5_2.continuous_translate a)

theorem translate_injective (a : ℂ) : Function.Injective (translate a) := by
  have e : ∀ r, translate (-a) (translate a r) = r := by
    intro r
    induction r using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (z + a + -a) = pt z
      rw [add_neg_cancel_right]
  intro p q hpq
  rw [← e p, ← e q, hpq]

theorem translate_eq_pole {a : ℂ} {r : Sph} (h : translate a r = pole) : r = pole :=
  translate_injective a (h.trans (show pole = translate a pole from rfl))

theorem isOpen_H : IsOpen QuantumZipper.H :=
  isOpen_lt continuous_const Complex.continuous_im

/-! ### The embedding centred at `x₀` -/

/-- The chart `f` read in the coordinate centred at `x₀`, moved so that `f (realPt x₀)` is `0`. -/
def embedAt (f : SphereMap) (x₀ c : ℝ) : SphereMap :=
  translate (-(c : ℂ)) ∘ f ∘ translate (x₀ : ℂ)

variable {f : SphereMap} {x₀ c : ℝ}

theorem embedAt_zero (h0 : f (realPt x₀) = realPt c) : embedAt f x₀ c (pt 0) = pt 0 := by
  show translate (-(c : ℂ)) (f (pt ((0 : ℂ) + x₀))) = pt 0
  rw [zero_add]
  show translate (-(c : ℂ)) (f (realPt x₀)) = pt 0
  rw [h0]
  show pt ((c : ℂ) + -(c : ℂ)) = pt 0
  rw [add_neg_cancel]

theorem localCoord_embedAt (hm : MapsTo f half half) (x₀ c : ℝ) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) :
    localCoord (embedAt f x₀ c) z = localCoord f (z + x₀) + -(c : ℂ) := by
  have hz' : z + (x₀ : ℂ) ∈ QuantumZipper.H := add_real_mem hz x₀
  obtain ⟨y, -, hy⟩ := hm (show pt (z + (x₀ : ℂ)) ∈ half from ⟨_, hz', rfl⟩)
  show value (translate (-(c : ℂ)) (f (pt (z + (x₀ : ℂ))))) =
    value (f (pt (z + (x₀ : ℂ)))) + -(c : ℂ)
  rw [← hy]
  rfl

theorem embedAt_real {S : Set ℝ} {g : ℝ → ℝ} (hS : ∀ y ∈ S, f (realPt y) = realPt (g y))
    {x : ℝ} (hx : x + x₀ ∈ S) : embedAt f x₀ c (realPt x) = realPt (g (x + x₀) - c) := by
  have e : translate (x₀ : ℂ) (realPt x) = realPt (x + x₀) := by
    show pt ((x : ℂ) + (x₀ : ℂ)) = pt ((x + x₀ : ℝ) : ℂ)
    rw [Complex.ofReal_add]
  show translate (-(c : ℂ)) (f (translate (x₀ : ℂ) (realPt x))) = _
  rw [e, hS _ hx]
  show pt (((g (x + x₀) : ℝ) : ℂ) + -(c : ℂ)) = pt ((g (x + x₀) - c : ℝ) : ℂ)
  rw [Complex.ofReal_sub, sub_eq_add_neg]

theorem wall_embedAt {S : Set ℝ} {g : ℝ → ℝ} (hS : ∀ y ∈ S, f (realPt y) = realPt (g y))
    {x : ℝ} (hx : x + x₀ ∈ S) (w : Word) (a' : ℂ → ℝ) :
    Launch.wall ⟨w, embedAt f x₀ c, a'⟩ x = g (x + x₀) - c := by
  show (value (embedAt f x₀ c (realPt x))).re = _
  rw [embedAt_real hS hx]
  exact Complex.ofReal_re _

/-- The open set of the outer cap of a valid nest lies in `half`, and `pole` is off its closure. -/
theorem outer_facts {N : Nest} (hN : N.valid) :
    onSphere N.outer.inside ⊆ half ∧ pole ∉ closure (onSphere N.outer.inside) ∧
      ∀ z ∈ points N.outer.inside, z ∈ QuantumZipper.H := by
  obtain ⟨-, -, hout, -⟩ := hN
  obtain ⟨-, -, -, -, -, hcomp, -, hpU⟩ := hout
  have hU : onSphere N.outer.inside ⊆ half := by
    obtain ⟨z, -, hz⟩ := hcomp
    rw [hz]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨hU, hpU, fun z hz => ?_⟩
  obtain ⟨y, hy, he⟩ := hU ⟨z, hz, rfl⟩
  rw [← OnePoint.coe_injective he]
  exact hy

/-- **The launch of a chart centred at `x₀` is valid.** -/
theorem launch_valid_embedAt {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready)
    {a : ℂ → ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    (hm : MapsTo f half half) (hd : DifferentiableOn ℂ (localCoord f) QuantumZipper.H)
    (ha : Lift QuantumZipper.H (localCoord f) a)
    (hpole : ∀ q ∈ closure half, f q = pole → q = pole)
    (hS : ∀ y ∈ S, f (realPt y) = realPt (g y)) (hmono : StrictMonoOn g S)
    (h0 : f (realPt x₀) = realPt c) (hflat : ∀ x ∈ N.outer.flat, x + x₀ ∈ S) :
    Launch.valid N ⟨w, embedAt f x₀ c, fun z => a (z + x₀)⟩ := by
  obtain ⟨hU, hpU, hpts⟩ := outer_facts hN
  have hUc : closure (onSphere N.outer.inside) ⊆ closure half := closure_mono hU
  have hT : MapsTo (translate (x₀ : ℂ)) (closure half) (closure half) :=
    translate_closure (by simp)
  unfold Launch.valid
  refine ⟨hw, embedAt_zero h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ContinuousOn (translate (-(c : ℂ)) ∘ f ∘ translate (x₀ : ℂ))
      (closure (onSphere N.outer.inside))
    exact (N5_2.continuous_translate (-(c : ℂ))).comp_continuousOn
      (hc.comp (N5_2.continuous_translate (x₀ : ℂ)).continuousOn (hT.mono_left hUc))
  · intro p hp q hq hpq
    have hpq' : translate (-(c : ℂ)) (f (translate (x₀ : ℂ) p)) =
        translate (-(c : ℂ)) (f (translate (x₀ : ℂ) q)) := hpq
    exact translate_injective (x₀ : ℂ)
      (hi (hT (hUc hp)) (hT (hUc hq)) (translate_injective (-(c : ℂ)) hpq'))
  · intro q hq
    exact translate_half (a := -(c : ℂ)) (by simp)
      (hm (translate_half (a := (x₀ : ℂ)) (by simp) (hU hq)))
  · rintro ⟨q, hq, he⟩
    have he' : translate (-(c : ℂ)) (f (translate (x₀ : ℂ) q)) = pole := he
    have h2 := hpole _ (hT (hUc hq)) (translate_eq_pole he')
    rw [translate_eq_pole h2] at hq
    exact hpU hq
  · intro z hz
    have hzH := hpts z hz
    have hz' := add_real_mem hzH x₀
    have hdz : DifferentiableAt ℂ (localCoord f) (z + x₀) :=
      (hd _ hz').differentiableAt (isOpen_H.mem_nhds hz')
    have hg : DifferentiableAt ℂ (fun y => localCoord f (y + x₀) + -(c : ℂ)) z :=
      (hdz.comp z (differentiableAt_id.add_const (x₀ : ℂ))).add_const _
    exact hg.differentiableWithinAt.congr (fun y hy => localCoord_embedAt hm x₀ c (hpts y hy))
      (localCoord_embedAt hm x₀ c hzH)
  · unfold Lift
    have hcadd : Continuous fun z : ℂ => z + (x₀ : ℂ) := continuous_id.add continuous_const
    refine ⟨ha.1.comp hcadd.continuousOn
      (fun z hz => add_real_mem (hpts z hz) x₀), fun z hz => ?_⟩
    have hzH := hpts z hz
    have hz' := add_real_mem hzH x₀
    have hev : localCoord (embedAt f x₀ c) =ᶠ[𝓝 z] fun y => localCoord f (y + x₀) + -(c : ℂ) :=
      Filter.eventually_of_mem (isOpen_H.mem_nhds hzH) fun y hy => localCoord_embedAt hm x₀ c hy
    show ArgOf (a (z + x₀)) (deriv (localCoord (embedAt f x₀ c)) z)
    rw [hev.deriv_eq, deriv_add_const, deriv_comp_add_const]
    exact ha.2 _ hz'
  · intro x hx y hy hxy
    rw [wall_embedAt hS (hflat x hx), wall_embedAt hS (hflat y hy)]
    have := hmono (hflat x hx) (hflat y hy) (by linarith)
    linarith
  · intro x hx
    rw [wall_embedAt hS (hflat x hx)]
    exact embedAt_real hS (hflat x hx)

/-- **The launch with the identity embedding is valid** (the launch of the pocket word in its own
chart). -/
theorem launch_valid_id {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) :
    Launch.valid N ⟨w, id, fun _ => 0⟩ := by
  obtain ⟨hU, hpU, -⟩ := outer_facts hN
  have e : localCoord (id : SphereMap) = id := rfl
  unfold Launch.valid
  refine ⟨hw, rfl, continuousOn_id, injOn_id _, fun q hq => hU hq, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact hpU hq
  · show DifferentiableOn ℂ (localCoord (id : SphereMap)) (points N.outer.inside)
    rw [e]
    exact differentiableOn_id
  · unfold Lift
    refine ⟨continuousOn_const, fun z _ => ?_⟩
    show ArgOf 0 (deriv (localCoord (id : SphereMap)) z)
    rw [e, deriv_id]
    refine ⟨one_ne_zero, ?_⟩
    simp [cis]
  · intro x _ y _ hxy
    show ((x : ℂ)).re < ((y : ℂ)).re
    simpa using hxy
  · intro x _
    show realPt x = realPt ((x : ℂ)).re
    rw [Complex.ofReal_re]

/-! ### The chart of a pocket -/

/-- **The chart of a pocket of a chord**: continuous and injective on `closure half`, mapping
`half` into `half`, with the lift of `p.calibrated`, and real on the side ray with real part
`Pocket.atReal`. -/
theorem pocket_chart {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    ContinuousOn p.chart (closure half) ∧ InjOn p.chart (closure half) ∧
      MapsTo p.chart half half ∧ Lift QuantumZipper.H (localCoord p.chart) p.arg ∧
      ∀ y ∈ p.side.ray, p.chart (realPt y) = realPt (p.atReal y) := by
  obtain ⟨-, -, -, hcomp, hstrip, hbase, -, -, -, hcal⟩ := hp
  obtain ⟨⟨⟨⟨-, -, hbij, -, -⟩, hcont⟩, -, -⟩, hinj⟩ := hstrip
  have hdH : points p.dom ⊆ QuantumZipper.H := by
    obtain ⟨z, -, hz⟩ := hcomp
    rw [hz]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨hcont, hinj, fun q hq => ?_, hcal.1, fun y hy => ?_⟩
  · obtain ⟨w, hw, hwe⟩ := hbij.mapsTo hq
    rw [← hwe]
    exact ⟨w, hdH hw, rfl⟩
  · obtain ⟨t, -, ht⟩ := hbase ⟨realPt y, ⟨y, hy, rfl⟩, rfl⟩
    show p.chart (realPt y) = realPt ((value (p.chart (realPt y))).re)
    rw [← ht]
    show realPt t = realPt ((t : ℂ).re)
    rw [Complex.ofReal_re]

/-- When the pocket closes at `pole`, the chart reaches `pole` only at `pole`. -/
theorem pocket_pole_of_exit {p : Pocket} {c : Curve} (hp : p.ofChord c) (he : p.exit = pole) :
    ∀ q ∈ closure half, p.chart q = pole → q = pole :=
  fun q hq hq' => (pocket_chart hp).2.1 hq N4_5.pole_mem_closure_half (hq'.trans he.symm)

/-- **The ambient launch in the pocket chart is valid.** The root of the second curve is the
pocket-chart point `x₀` with `p.chart (realPt x₀) = realPt y₀`, with `y₀ = v − u`. -/
theorem launch_valid_pocket {p : Pocket} {c : Curve} (hp : p.ofChord c) {N : Nest}
    (hN : N.valid) {w : Word} (hw : w.ready) {x₀ y₀ : ℝ}
    (h0 : p.chart (realPt x₀) = realPt y₀)
    (hpole : ∀ q ∈ closure half, p.chart q = pole → q = pole)
    (hmono : StrictMonoOn p.atReal p.side.ray)
    (hflat : ∀ x ∈ N.outer.flat, x + x₀ ∈ p.side.ray) :
    Launch.valid N ⟨w, embedAt p.chart x₀ y₀, fun z => p.arg (z + x₀)⟩ := by
  obtain ⟨hc, hi, hm, ha, hS⟩ := pocket_chart hp
  exact launch_valid_embedAt hN hw hc hi hm (N4_5J.pocket_facts hp).1 ha hpole hS hmono h0 hflat

end IGBlueprint.Lib.N5_2L

