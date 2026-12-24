import IGBlueprint.Lib.N72_8FinTtcCov
import IGBlueprint.Lib.N72_8FinLstGeo
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 72.8, `TurnCone`: the fields

`pa v` is the argument of the derivative of the projection at `v`. `transfer`: two maps with the same projection, and the lift of the one from the lift of the other.
`core_fld`: let `Ψ` go into the plane of the rest of the strand and `Q` into the plane of the banks, with the same point of the disc up to the turn `m`. Then the field `h - gp` in the chart `Ψ`
is the field of the banks of the side `s` in the chart `Q`, for `gp = gapOf m N` (`N`: full turns of the argument). It is used for the cap (`Γ`, `F`) and for the way back (`Φ`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open Goi (corr plane corr_cont proj_facts)

/-- The argument of the derivative of the projection. -/
def pa (v : ℂ) : ℝ := (coverTurn v).im + (π / 2 - 2 * v.arg)

theorem pa_cont : ContinuousOn pa H := by
  have c1 : ContinuousOn coverTurn H := continuousOn_const.div continuousOn_id fun y hy => ne0 hy
  exact (Complex.continuous_im.comp_continuousOn c1).add (continuousOn_const.sub (continuousOn_const.mul N57_2Fin.arg_contH))

/-- **Two maps with the same projection.** -/
theorem transfer {S : Set ℂ} (hS : IsOpen S) {F₁ F₂ : ℂ → ℂ} {a₁ : ℂ → ℝ} (d1 : DifferentiableOn ℂ F₁ S) (d2 : DifferentiableOn ℂ F₂ S) (m1 : MapsTo F₁ S H) (m2 : MapsTo F₂ S H)
    (e : ∀ z ∈ S, localCoord coneProjection (F₁ z) = localCoord coneProjection (F₂ z)) (h : Lift S F₁ a₁) : Lift S F₂ fun z => a₁ z + pa (F₁ z) - pa (F₂ z) := by
  refine ⟨(h.1.add (pa_cont.comp d1.continuousOn m1)).sub (pa_cont.comp d2.continuousOn m2), fun z hz => ?_⟩
  have dP : DifferentiableOn ℂ (localCoord coneProjection) H := (proj_facts (W := hWin) (fun z hz => hz)).1
  have g1 := (dP.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (m1 hz))).hasDerivAt.comp z (d1.differentiableAt (hS.mem_nhds hz)).hasDerivAt
  have g2 := (dP.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (m2 hz))).hasDerivAt.comp z (d2.differentiableAt (hS.mem_nhds hz)).hasDerivAt
  have g3 := g1.congr_of_eventuallyEq (f₁ := localCoord coneProjection ∘ F₂) (eventuallyEq_of_mem (hS.mem_nhds hz) fun w hw => (e w hw).symm)
  have e1 := g3.unique g2
  have a2 := Lan.proj_arg (m2 hz)
  have e2 : deriv F₂ z = deriv (localCoord coneProjection) (F₁ z) * deriv F₁ z / deriv (localCoord coneProjection) (F₂ z) := by
    rw [e1, mul_div_cancel_left₀ _ a2.1]
  show ArgOf (a₁ z + pa (F₁ z) - pa (F₂ z)) (deriv F₂ z)
  rw [e2]
  have a3 := N27_1Fin.argOf_div' (N4_5X.argOf_mul (Lan.proj_arg (m1 hz)) (h.2 z hz)) a2
  have e3 : a₁ z + pa (F₁ z) - pa (F₂ z) = (coverTurn (F₁ z)).im + (π / 2 - 2 * (F₁ z).arg) + a₁ z - ((coverTurn (F₂ z)).im + (π / 2 - 2 * (F₂ z).arg)) := by
    unfold pa; ring
  rw [e3]; exact a3

/-- **The gap** for the turn `m` and `N` full turns of the argument. -/
def gapOf (p : ConeProfile) (s : Side) (m N : ℤ) : ℝ :=
  (Side.right.θ + π - π - s.θ) * chi (dual p.K) - 2 * π * m * p.circular.strength p.K + 2 * π * N * chi (dual p.K)

theorem add_shift {U V : Window} {f : ℂ → ℂ} {b b' : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U))
    (hb : ContinuousOn b (points V)) (c : ℝ) (e : ∀ z ∈ points V, b' z = b z + c) (g : Fld U) : pullAdd V f b' g = shift (pullAdd V f b g) c := by
  have h1 := N21_2Fin.pullAdd_shift hd hi hm hb 0 (-c) (g' := b') (fun z hz => by rw [e z hz]; ring) g
  rwa [N21_2Fin.shift_zero, zero_sub, neg_neg] at h1

variable {D : Dat}

namespace Dat.Ok

/-- The passage field on the half-plane of the walk. -/
theorem passage_eq (h : D.Ok) : N72_5Fin.passageField D.p D.x D.f D.a =
    pullAdd hWin (fun z => localCoord coneProjection (localCoord D.f z)) (fun z => corr D.p (localCoord D.f z) - chi (dual D.p.K) * D.a z) (-D.x.2) := by
  obtain ⟨fp, -, -, -⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
  · show value (coneProjection (D.f (pt z))) = value (coneProjection (pt (localCoord D.f z)))
    rw [fp z hz]
  · dsimp only
    unfold corr; ring

theorem Z_facts (h : D.Ok) : (∀ z ∈ H, D.Z (pt z) = pt (localCoord D.Z z)) ∧ DifferentiableOn ℂ (localCoord D.Z) H ∧ MapsTo (localCoord D.Z) H H ∧ InjOn (localCoord D.Z) H := by
  have h1 : D.Z '' half ⊆ half := by
    rintro y hy
    obtain ⟨z, hz, e⟩ := h.rest.comp
    rw [e] at hy
    exact (connectedComponentIn_subset _ _ hy).1
  exact N72_6Fin.Car.chart_facts ⟨h.rest.chart.1, rfl, rfl⟩ h1

/-- **The field of the strand and the field of the banks.** -/
theorem core_fld (h : D.Ok) {V' W' : Window} {Ψ Q : ℂ → ℂ} {c : ℂ → ℝ} {m N : ℤ} (d1 : DifferentiableOn ℂ Ψ (points V')) (i1 : InjOn Ψ (points V')) (m1 : MapsTo Ψ (points V') H)
    (hc : ContinuousOn c (points V')) (hO : ∀ z ∈ points V', D.Z (pt (Ψ z)) ∈ D.O) (d2 : DifferentiableOn ℂ Q (points V')) (i2 : InjOn Q (points V'))
    (m2 : MapsTo Q (points V') (points W')) (hW : points W' ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W'))
    (e : ∀ z ∈ points V', D.f (D.Z (pt (Ψ z))) = coverShift m (pt (Q z))) :
    coordField V' Ψ c (chi (dual D.p.K)) (shift D.h (-gapOf D.p D.s m N)) =
      coordField V' Q (fun z => c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N) (chi (dual D.p.K))
        (shift (plane D.p D.x W') (D.s.θ * chi (dual D.p.K))) := by
  obtain ⟨fp, Fd, Fm, Fi⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  obtain ⟨zp, Zd, Zm, Zi⟩ := h.Z_facts
  obtain ⟨c1, c2⟩ := proj_facts hW
  have hHp : points hWin = H := rfl
  set X := chi (dual D.p.K) with hX
  set k := -gapOf D.p D.s m N with hk
  set E := localCoord D.Z ∘ Ψ with hE
  have Em : MapsTo E (points V') H := Zm.comp m1
  have Ed : DifferentiableOn ℂ E (points V') := Zd.comp d1 m1
  have Ei : InjOn E (points V') := Zi.comp i1 m1
  have EV : MapsTo E (points V') (points D.V) := fun z hz => by
    have h1 : pt (E z) ∈ D.O ∩ half := ⟨by show pt (localCoord D.Z (Ψ z)) ∈ D.O; rw [← zp _ (m1 hz)]; exact hO z hz, ⟨_, Em hz, rfl⟩⟩
    rw [← h.win] at h1
    obtain ⟨u, hu, eu⟩ := h1
    rw [← OnePoint.coe_injective eu]; exact hu
  have hVle : D.V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ onSphere D.V := ⟨z, hz, rfl⟩
    rw [h.win] at h1
    obtain ⟨u, hu, eu⟩ := h1.2
    rw [← OnePoint.coe_injective eu]; exact hu
  have cα : ContinuousOn (fun z => -X * D.α z) (points hWin) := continuousOn_const.mul h.rest.lift.1
  have cc : ContinuousOn (fun z => -X * c z) (points V') := continuousOn_const.mul hc
  have cs : ContinuousOn (fun z => -X * D.α (Ψ z) + -X * c z) (points V') := (cα.comp d1.continuousOn m1).add cc
  have cP : ContinuousOn (fun z => corr D.p (localCoord D.f z) - X * D.a z) (points hWin) :=
    (corr_cont.comp Fd.continuousOn Fm).sub (continuousOn_const.mul h.lift.1)
  have Pd : DifferentiableOn ℂ (localCoord coneProjection) H := (proj_facts (W := hWin) (fun z hz => hz)).1
  have Pdc : DifferentiableOn ℂ (fun z => localCoord coneProjection (localCoord D.f z)) (points hWin) := Pd.comp Fd Fm
  have Pmc : MapsTo (fun z => localCoord coneProjection (localCoord D.f z)) (points hWin) (points dWin) := fun z hz => (proj_facts (W := hWin) (fun z hz => hz)).2 (Fm hz)
  have cv : ∀ u ∈ H, coneProjection (pt u) = pt (localCoord coneProjection u) := fun u hu => by rw [Goi.proj_plane hu]; exact N72_6Fin.cone_pt (ne0 hu)
  have Pic : InjOn (fun z => localCoord coneProjection (localCoord D.f z)) (points hWin) := fun z hz w hw e' => by
    have u1 : D.f (pt z) ∈ D.U := h.chart.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have u2 : D.f (pt w) ∈ D.U := h.chart.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
    have h1 := h.inj u1 u2 (by rw [fp z hz, fp w hw, cv _ (Fm hz), cv _ (Fm hw)]; exact congrArg pt e')
    rw [fp z hz, fp w hw] at h1
    exact Fi hz hw (OnePoint.coe_injective h1)
  -- the left side
  have hh : D.h = shift (pullAdd hWin (localCoord D.Z) (fun z => -X * D.α z) D.G) (D.θ * X) := h.rest.fld
  have L1 : coordField V' Ψ c X (shift D.h k) = shift (pullAdd V' (fun z => localCoord coneProjection (localCoord D.f (E z)))
      (fun z => corr D.p (localCoord D.f (E z)) - X * D.a (E z) + (-X * D.α (Ψ z) + -X * c z)) (-D.x.2)) (D.θ * X + k) := by
    rw [hh, N21_2Fin.shift_shift]
    unfold coordField
    rw [N21_2.pullAdd_shift_window (U := hWin) d1 i1 m1 cc, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) Zd Zi Zm cα d1 i1 m1 cc]
    congr 1
    rw [← N25_6Fin.pullAdd_restr (W := D.V) Ed Ei EV hVle cs D.G, h.fldV, N25_6Fin.pullAdd_restr Ed Ei EV hVle cs, h.passage_eq,
      N4_6FieldCompose.pullAdd_comp Pdc Pic Pmc cP Ed Ei Em cs]
    rfl
  have cb : ContinuousOn (fun z => -X * (c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N)) (points V') := by
    refine continuousOn_const.mul (((((hc.add ((h.rest.lift.1.comp d1.continuousOn m1).add (h.lift.1.comp Ed.continuousOn Em))).add
      (pa_cont.comp (Fd.comp Ed Em).continuousOn fun z hz => Fm (Em hz))).sub (pa_cont.comp d2.continuousOn fun z hz => hW (m2 hz)))).add continuousOn_const)
  have R1 : coordField V' Q (fun z => c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N) X
      (shift (plane D.p D.x W') (D.s.θ * X)) = shift (pullAdd V' (fun z => localCoord coneProjection (Q z))
      (fun z => corr D.p (Q z) + -X * (c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N)) (-D.x.2)) (D.s.θ * X) := by
    unfold coordField plane
    rw [N21_2.pullAdd_shift_window d2 i2 m2 cb, N4_6FieldCompose.pullAdd_comp c1 hWi c2 (corr_cont.mono hW) d2 i2 m2 cb]
    rfl
  -- the same point of the disc
  have T1 : ∀ z ∈ points V', localCoord D.f (E z) = N59_2Fin.sh m (Q z) := fun z hz => by
    have h1 := e z hz
    rw [zp _ (m1 hz), fp (localCoord D.Z (Ψ z)) (Em hz), N59_2Fin.shift_H m (hW (m2 hz))] at h1
    exact OnePoint.coe_injective h1
  have T2 : ∀ z ∈ points V', localCoord coneProjection (localCoord D.f (E z)) = localCoord coneProjection (Q z) := fun z hz => by
    have h1 := cone_shift m (pt (Q z))
    rw [← e z hz, zp _ (m1 hz), fp (localCoord D.Z (Ψ z)) (Em hz)] at h1
    exact congrArg value h1
  have cL : ContinuousOn (fun z => corr D.p (localCoord D.f (E z)) - X * D.a (E z) + (-X * D.α (Ψ z) + -X * c z)) (points V') := (cP.comp Ed.continuousOn Em).add cs
  rw [L1, R1, ← N14_1.pullAdd_congrOn (V := V') (fun z hz => T2 z hz) (fun z _ => rfl) (-D.x.2)]
  have Cd : DifferentiableOn ℂ (fun z => localCoord coneProjection (localCoord D.f (E z))) (points V') := Pdc.comp Ed Em
  have Ci : InjOn (fun z => localCoord coneProjection (localCoord D.f (E z))) (points V') := Pic.comp Ei Em
  have Cm : MapsTo (fun z => localCoord coneProjection (localCoord D.f (E z))) (points V') (points dWin) := Pmc.comp Em
  have cR : ContinuousOn (fun z => corr D.p (Q z) + -X * (c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N))
    (points V') := (corr_cont.comp d2.continuousOn fun z hz => hW (m2 hz)).add cb
  rw [← add_shift (b' := fun z => corr D.p (localCoord D.f (E z)) - X * D.a (E z) + (-X * D.α (Ψ z) + -X * c z) + (D.θ * X + k)) Cd Ci Cm cL _ (fun z _ => rfl),
    ← add_shift (b' := fun z => corr D.p (Q z) + -X * (c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N) + D.s.θ * X)
      Cd Ci Cm cR _ (fun z _ => rfl)]
  refine N14_1.pullAdd_congrOn (fun z hz => rfl) (fun z hz => ?_) _
  have h2 : coverTurn (localCoord D.f (E z)) = coverTurn (Q z) + 2 * π * m * Complex.I := by rw [T1 z hz]; exact turn_sh m (hW (m2 hz))
  have h3 : (coverTurn (localCoord D.f (E z))).im = (coverTurn (Q z)).im + 2 * π * m := by rw [h2]; simp
  have h4 : (coverTurn (localCoord D.f (E z))).re = (coverTurn (Q z)).re := by rw [h2]; simp
  show corr D.p (localCoord D.f (E z)) - X * D.a (E z) + (-X * D.α (Ψ z) + -X * c z) + (D.θ * X + k) =
    corr D.p (Q z) + -X * (c z + (D.α (Ψ z) + D.a (E z)) + pa (localCoord D.f (E z)) - pa (Q z) + 2 * π * N) + D.s.θ * X
  rw [hk]
  unfold corr pa gapOf Dat.θ
  rw [h3, h4, ← hX]
  ring

end Dat.Ok

end IGBlueprint.Lib.N72_8Fin.Ttc
