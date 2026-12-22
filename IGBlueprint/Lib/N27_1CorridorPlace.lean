import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N26_2R

/-! Node 27.1 (board draft, igc-c2), interface I-c(map): the per-slice corridor clauses of
`Route.wallTrial_of_fieldRoute_ae` from a corridor chart.

`corridor_of_chart` gives `C.fits V`, `C.matched q w m` and the measurability of the corridor coordinate
field for `C = ⟨hWin, obs, x, y, f, a⟩`. The input is a conformal bijection `f : H → D` onto a corridor
`D ⊆ V` with a lift `a` of `arg f'`. It also needs boundary limits outside `V` along the contact intervals
(the prime-end collars) and `matched` itself. `matched_of_offMark` proves `matched` from a boundary
limit of `m ∘ f − χ·a` equal to the word heights off the tip, plus, at the tip mark `0` (a mark of every
word), harmonicity and a log bound of the difference with the word mean on a half disk (node 26.2).
Only the combination `m ∘ f − χ·a` has to converge: at the tip the flanks are not smooth. The mean
need not be constant.

`bank_turn` is the contact turn at a bank contact. If `f` maps `H` above the bank `Im = b` and extends
continuously to real contact points with values on the bank, then the lift tends to one integer turn
along every contact interval. The F06 calibration needs that turn to be the wall sign `s` at the
target; this is a geometric property of the corridor's winding around the prefix and stays part of
the placement data. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CorridorPlace

/-- **Measurability of a coordinate field** from any source window, for an injective holomorphic chart
with a continuous lift (`N4_6FieldCompose.pullAdd_rule`). -/
theorem measurable_coordField {U V : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (σ : ℝ)
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (ha : ContinuousOn a (points V)) :
    Measurable (coordField (U := U) V f a σ) := by
  obtain ⟨P, -, hP, -⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (b := fun z => -σ * a z) hd hi hm
    (continuousOn_const.mul ha)
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  show Measurable fun h : Fld U => pullAdd V f (fun z => -σ * a z) h φ
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

/-- A lift of `arg f'` is also a lift for `f − c`. -/
theorem lift_sub_const {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ} (c : ℂ) (h : Lift U f a) :
    Lift U (fun z => f z - c) a := by
  refine ⟨h.1, fun z hz => ?_⟩
  rw [deriv_sub_const]
  exact h.2 z hz

/-- **Contact turn at a bank contact.** If the corridor map sends `H` above the bank `Im = b`, is
continuous up to an open set `I` of real points and sends `I` into the bank, then along every interval
inside `I` the lift tends to one integer turn (`contact_turn` for `f − b·i`). -/
theorem bank_turn {f : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ} (hI : IsOpen I) (b : ℝ)
    (hc : ContinuousOn f (QuantumZipper.H ∪ Complex.ofReal '' I))
    (hd : DifferentiableOn ℂ f QuantumZipper.H) (hreal : ∀ x ∈ I, (f x).im = b)
    (hm : ∀ z ∈ QuantumZipper.H, b < (f z).im) (hi : InjOn f QuantumZipper.H)
    (hl : Lift QuantumZipper.H f a) {l r : ℝ} (hlr : l < r) (hsub : Ioo l r ⊆ I) :
    ∃ n : ℤ, ∀ x ∈ Ioo l r,
      Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((n : ℝ) * (2 * Real.pi))) := by
  have him : ∀ z : ℂ, (f z - (b : ℂ) * Complex.I).im = (f z).im - b := by
    intro z
    simp
  refine contact_turn (F := fun z => f z - (b : ℂ) * Complex.I) hI
    (hc.sub continuousOn_const) (hd.sub_const _) (fun x hx => ?_) (fun z hz => ?_)
    (fun z hz w hw h => hi hz hw (sub_left_inj.1 h)) (lift_sub_const _ hl) hlr hsub
  · rw [him, hreal x hx, sub_self]
  · show 0 < (f z - (b : ℂ) * Complex.I).im
    rw [him]
    linarith [hm z hz]

/-- **`matched` for a general mean.** Near every contact, `m ∘ f` and the lift have boundary limits
`M` and `A` off the marks, and the word heights there are `M − χ·A`. -/
theorem matched_of_tendsto {C : Corridor} {q : ℝ} {w : Word} {m : ℂ → ℝ}
    (h : ∀ x ∈ C.contacts, ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), ∃ M A : ℝ,
      Tendsto (fun z => m (C.f z)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 M) ∧
      Tendsto C.a (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 A) ∧
      t ∉ w.marks ∧ w.heights q t = M - chi q * A) :
    C.matched q w m := by
  intro x hx
  obtain ⟨r, hr, hx'⟩ := h x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨M, A, hM, hA, hmk, hh⟩ := hx' t ht
  have hmean : Tendsto (w.mean q) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (w.heights q t)) :=
    (N4_1.mean_spec' q w).2.2 t hmk
  have hlim := (hM.sub (hA.const_mul (chi q))).sub hmean
  rw [hh, sub_self] at hlim
  exact hlim

/-- **`matched` from the combined limit.** Only `m ∘ f − χ·a` needs a boundary limit, equal to the
word height off the marks. At the tip contact the flanks are not smooth, so `m ∘ f` and the lift need
not converge separately; their combination is the boundary reading of the slice mean in the chart. -/
theorem matched_of_tendsto_sub {C : Corridor} {q : ℝ} {w : Word} {m : ℂ → ℝ}
    (h : ∀ x ∈ C.contacts, ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), ∃ L : ℝ,
      Tendsto (fun z => m (C.f z) - chi q * C.a z) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 L) ∧
      t ∉ w.marks ∧ w.heights q t = L) :
    C.matched q w m := by
  intro x hx
  obtain ⟨r, hr, hx'⟩ := h x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨L, hL, hmk, hh⟩ := hx' t ht
  have hmean : Tendsto (w.mean q) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (w.heights q t)) :=
    (N4_1.mean_spec' q w).2.2 t hmk
  have hlim := hL.sub hmean
  rw [hh, sub_self] at hlim
  exact hlim

/-- Off the marks, the combined limit gives the matched limit at one point. -/
theorem tendsto_matched_of_tendsto {f : ℂ → ℂ} {a : ℂ → ℝ} {q : ℝ} {w : Word} {m : ℂ → ℝ}
    {t L : ℝ} (hL : Tendsto (fun z => m (f z) - chi q * a z) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 L))
    (hmk : t ∉ w.marks) (hh : w.heights q t = L) :
    Tendsto (fun z => m (f z) - chi q * a z - w.mean q z) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have hmean : Tendsto (w.mean q) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (w.heights q t)) :=
    (N4_1.mean_spec' q w).2.2 t hmk
  have hlim := hL.sub hmean
  rw [hh, sub_self] at hlim
  exact hlim

/-- **`matched` with the tip mark.** `0` is a mark of every word (`forceJumpSet` inserts it), and the
tip contact contains it. Away from `0` the contact points avoid the marks and carry the combined limit.
At `0`, the difference with the word mean is harmonic and log-bounded on a half disk. Node 26.2's
removable access (`N26_2.removable_access`) then gives the limit `0` there too. -/
theorem matched_of_offMark {C : Corridor} {q : ℝ} {w : Word} {m : ℂ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hoff : ∀ x ∈ C.contacts, ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), t ≠ 0 → t ∉ w.marks ∧
      ∃ L : ℝ, Tendsto (fun z => m (C.f z) - chi q * C.a z) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 L) ∧
        w.heights q t = L)
    (h0 : ∀ t ∈ Ioo (-r₀) r₀, t ≠ 0 → t ∉ w.marks ∧
      ∃ L : ℝ, Tendsto (fun z => m (C.f z) - chi q * C.a z) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 L) ∧
        w.heights q t = L)
    (hD : Harmonic (halfDisk r₀) (fun z => m (C.f z) - chi q * C.a z - w.mean q z))
    (hb : N26_2.chartBound (fun z => m (C.f z) - chi q * C.a z - w.mean q z) r₀) :
    C.matched q w m := by
  intro x hx
  obtain ⟨r, hr, hx'⟩ := hoff x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    refine (N26_2.removable_access r₀ hr₀ _ hD hb 0 ⟨by linarith, hr₀⟩ fun x' hx' hne => ?_).1
    obtain ⟨hmk, L, hL, hh⟩ := h0 x' hx' hne
    exact tendsto_matched_of_tendsto hL hmk hh
  · obtain ⟨hmk, L, hL, hh⟩ := hx' t ht ht0
    exact tendsto_matched_of_tendsto hL hmk hh

/-- **I-c from a corridor chart.** The corridor clauses of the field route for
`C = ⟨hWin, obs, x, y, f, a⟩`: `fits`, `matched` for the slice mean `m`, and measurability of the
coordinate field. -/
theorem corridor_of_chart {V obs : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} {D : Set ℂ} {x y q : ℝ}
    {w : Word} {m : ℂ → ℝ} (hV : Greenian V)
    (hf : SupercriticalConformalCovariance.IsConformalBijection f IGBlueprint.H D)
    (hDV : D ⊆ points V) (ha : Lift IGBlueprint.H f a)
    (hobs : IsRegion (points obs)) (hcpt : IsCompact (closure (points obs)))
    (hobsH : points obs ⊆ IGBlueprint.H) (hxy : x ≠ y)
    (hx : x ∈ interior (Corridor.mk hWin obs x y f a).contacts)
    (hy : y ∈ interior (Corridor.mk hWin obs x y f a).contacts)
    (hlim : ∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u - r) (u + r), ∃ q' ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q'))
    (hmatch : (Corridor.mk hWin obs x y f a).matched q w m) :
    (Corridor.mk hWin obs x y f a).fits V ∧ (Corridor.mk hWin obs x y f a).matched q w m ∧
      Measurable (coordField (U := V) obs f a (chi q)) := by
  refine ⟨fits_of_halfPlane hV hf.1 hf.2.injOn (fun z hz => hDV (hf.2.mapsTo hz)) ha hobs hcpt
    hobsH hxy hx hy hlim, hmatch, ?_⟩
  exact measurable_coordField (chi q) (hf.1.mono hobsH) (hf.2.injOn.mono hobsH)
    (fun z hz => hDV (hf.2.mapsTo (hobsH hz))) (ha.1.mono hobsH)

/-- **I-c with the crosscut observation window.** As `corridor_of_chart`, with `obs` the image of the
open disk under the actual crosscut corridor map `g` from `0` to `x` (`N5_4.actual_crosscut_corridor`),
so both contacts `0` and `x` are interior contacts. -/
theorem corridor_of_crosscut {V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {D : Set ℂ} {x q : ℝ}
    {w : Word} {m : ℂ → ℝ} (hV : Greenian V)
    (hf : SupercriticalConformalCovariance.IsConformalBijection f IGBlueprint.H D)
    (hDV : D ⊆ points V) (ha : Lift IGBlueprint.H f a) (hx0 : x ≠ 0)
    (hgc : ContinuousOn g (Metric.closedBall 0 1)) (hgo : IsOpen (g '' Metric.ball 0 1))
    (hgH : g '' Metric.ball 0 1 ⊆ IGBlueprint.H)
    (hcol : ∀ u ∈ ({0, x} : Set ℝ), ∃ δ > 0,
      Metric.ball (u : ℂ) δ ∩ IGBlueprint.H ⊆ g '' Metric.ball 0 1)
    (hlim : ∀ u ∈ (Corridor.mk hWin ⟨g '' Metric.ball 0 1, hgo⟩ 0 x f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u - r) (u + r), ∃ q' ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q'))
    (hmatch : (Corridor.mk hWin ⟨g '' Metric.ball 0 1, hgo⟩ 0 x f a).matched q w m) :
    (Corridor.mk hWin ⟨g '' Metric.ball 0 1, hgo⟩ 0 x f a).fits V ∧
      (Corridor.mk hWin ⟨g '' Metric.ball 0 1, hgo⟩ 0 x f a).matched q w m ∧
      Measurable (coordField (U := V) ⟨g '' Metric.ball 0 1, hgo⟩ f a (chi q)) := by
  obtain ⟨hreg, hcpt, hsub, h0, hxc⟩ := obs_of_crosscut hgc hgo hgH hcol hWin f a
  exact corridor_of_chart hV hf hDV ha hreg hcpt hsub hx0.symm h0 hxc hlim hmatch

end CorridorPlace

end IGBlueprint.Lib.N27_1
