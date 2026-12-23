import IGBlueprint.Lib.N28_2P3FibField
import IGBlueprint.Lib.N28_2P3Cha
import IGBlueprint.Lib.N28_2P3Ret
import IGBlueprint.Lib.N28_2P3FibSeg
import IGBlueprint.Lib.N4_1ImageStop

/-!
# Node 28.2, piece P3: congruences

Two inlays with the same base point agree (`inlay_unique`); the reading of a curve reads the maps only on the outer cap
and the half-plane (`ReadsIn.congr`); landings and landing readings for another region, path or field; the curve of the
ray in the half-plane starts at the origin and stays in the closed half-plane (`tail_geom`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

/-- **An inlay is determined by its base point.** -/
theorem inlay_unique {N : Nest} (hN : N.valid) {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) {c : ℂ} {B B' : ℂ → ℂ}
    {β β' : ℂ → ℝ} (h : Inlay N V c B β) (h' : Inlay N V c B' β') :
    EqOn B B' H ∧ EqOn B B' (closure (points N.outer.inside)) := by
  obtain ⟨F, a, -, -, hF⟩ := N28_2P2c.exists_family (T := Unit) (W := fun _ => V) (c := fun _ => c) hN (fun _ => hV)
    (fun _ => hVH) (fun _ _ => (Set.toFinite _).measurableSet) measurable_const fun _ => ⟨B, β, h⟩
  have h1 : EqOn B B' H := (hF () B β h).1.symm.trans (hF () B' β' h').1
  exact ⟨h1, (h1.mono (N4_1.inside_le_hWin hN.2.2.1)).of_subset_closure h.cont h'.cont subset_closure subset_rfl⟩

/-- A segment reads the map on the closed outer cap only. -/
theorem segment_congr {N : Nest} (hN : N.valid) {w : Word} {B B' : ℂ → ℂ} {β : ℂ → ℝ}
    (hB : EqOn B B' (closure (points N.outer.inside))) (c : Curve) :
    (launchOf w B β).segment N c = (launchOf w B' β).segment N c := by
  have h1 : EqOn (atInfinity B) (atInfinity B') (closure (onSphere N.outer.inside)) := fun z hz => by
    obtain ⟨h2, h3⟩ := N28_2P2.mem_closure_points hN.2.2.1 hz
    rw [← h2]
    exact congrArg pt (hB h3)
  have h2 : N.inner.edge.trace ⊆ closure (onSphere N.outer.inside) := N4_1Image.edge_subset hN
  have h3 : InverseOn (atInfinity B) (closure (onSphere N.outer.inside)) =
      InverseOn (atInfinity B') (closure (onSphere N.outer.inside)) := by
    funext y
    unfold InverseOn
    congr 1
    funext x
    exact propext (and_congr_right fun hx => by rw [h1 hx])
  show (c.through (atInfinity B '' N.inner.edge.trace)).map (InverseOn (atInfinity B) _) =
    (c.through (atInfinity B' '' N.inner.edge.trace)).map (InverseOn (atInfinity B') _)
  rw [h3, image_congr (h1.mono h2)]

/-- **The reading in another copy of the chart.** -/
theorem ReadsIn.congr {k m : ℝ} {s : Side} {N : Nest} (hN : N.valid) {B B' χ χ' : ℂ → ℂ} {α α' : ℂ → ℝ} {c : Curve}
    {O : Window} {h : Fld O} (hB : EqOn B B' (closure (points N.outer.inside))) (hχ : EqOn χ χ' H)
    (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (hm : MapsTo χ H (points O)) (hα : Lift H χ α) (hα' : Lift H χ' α')
    (H0 : ReadsIn k m s N B χ α c h) : ReadsIn k m s N B' χ' α' c h := by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨j, hj⟩ := arg_const hHc hα'.1 hα.1 hα'.2 fun z hz => by
    have h1 : deriv χ' z = deriv χ z :=
      ((hχ.eventuallyEq_of_mem (N28_2FinPer.isOpen_H.mem_nhds hz)).deriv_eq).symm
    rw [h1]; exact hα.2 z hz
  have h2 : coordField N.middle.inside χ' α' (chi k) h =
      shift (coordField N.middle.inside χ α (chi k) h) (-chi k * j) := by
    unfold coordField
    have hc : ContinuousOn (fun z => -chi k * α z) (points N.middle.inside) :=
      continuousOn_const.mul (hα.1.mono hM)
    rw [← pullAdd_const (hd.mono hM) (hi.mono hM) (fun z hz => hm (hM hz)) hc (-chi k * j) h]
    exact N4_6FieldRead.pullAdd_congr_on h (fun z hz => (hχ (hM hz)).symm) fun z hz => by
      show -chi k * α' z = _
      rw [hj z (hM hz)]; ring
  unfold ReadsIn at H0 ⊢
  rw [← segment_congr hN hB]
  obtain ⟨a1, a2, κ, a3, a4⟩ := H0
  have h3 : shift (coordField N.middle.inside χ' α' (chi k) h) (κ - -chi k * j) =
      shift (coordField N.middle.inside χ α (chi k) h) κ := by
    rw [h2, N25_2Pin.shift_shift]; congr 1; ring
  refine ⟨a1, a2, κ - -chi k * j, ?_⟩
  rw [h3]
  exact ⟨a3, a4⟩

/-! ### Landings -/

theorem lift_congr {χ χ' : ℂ → ℂ} {α : ℂ → ℝ} (h : Lift H χ α) (he : EqOn χ χ' H) : Lift H χ' α :=
  ⟨h.1, fun z hz => by rw [← he.deriv N28_2FinPer.isOpen_H hz]; exact h.2 z hz⟩

/-- The reading does not look at the outer cap. -/
theorem landRead_reouter {k : ℝ} {N : Nest} {A : Cap} {e : Side} {χ : ℂ → ℂ} {α : ℂ → ℝ} {O : Window} {h : Fld O}
    {p : ℝ → ℂ} {τ τ' : ℝ} (hr : LandRead k (reouter N A) e χ α h p τ τ') : LandRead k N e χ α h p τ τ' := by
  obtain ⟨v, c, hv, h1, h2⟩ := hr
  exact ⟨v, c, hv, h1, ⟨h2.lt, h2.clock, h2.inside, h2.last⟩⟩

/-- The component of a point is the component in a smaller set which contains it. -/
theorem cellOf_congr {D D' W W' : Set ℂ} {u : ℂ} (hu : u ∈ cellOf D W u) (h1 : D' \ W' ⊆ D \ W)
    (h2 : cellOf D W u ⊆ D' \ W') : cellOf D' W' u = cellOf D W u := by
  refine Subset.antisymm (connectedComponentIn_mono u h1) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hu h2

theorem lands_mem {D W : Set ℂ} {u : ℂ} {N : Nest} {e : Side} {p : ℝ → ℂ} {τ : ℝ} {χ : ℂ → ℂ}
    (h : Lands D W u N e p τ χ) : u ∈ cellOf D W u := by
  have := h.bij.mapsTo (show Complex.I ∈ H by show 0 < Complex.I.im; simp)
  rwa [h.base] at this

/-- The closed outer cap goes into the closed cell. -/
theorem lands_closed {D W : Set ℂ} {u : ℂ} {N : Nest} (hN : N.valid) {e : Side} {p : ℝ → ℂ} {τ : ℝ} {χ : ℂ → ℂ}
    (h : Lands D W u N e p τ χ) : MapsTo χ (closure (points N.outer.inside)) (closure (cellOf D W u)) := fun w hw => by
  have h1 : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  exact closure_mono (image_subset_iff.2 fun v hv => h.bij.mapsTo (h1 hv))
    (((h.cont w hw).mono subset_closure).mem_closure_image hw)

/-- **A landing in a smaller region.** -/
theorem lands_congr {D D' W W' : Set ℂ} {u : ℂ} {N : Nest} (hN : N.valid) {e : Side} {p p' : ℝ → ℂ} {τ : ℝ} {χ : ℂ → ℂ}
    (h : Lands D W u N e p τ χ) (hp : ∀ᶠ t in 𝓝 τ, p t = p' t) (hc : cellOf D' W' u = cellOf D W u)
    (hD : closure (cellOf D W u) ∩ D ⊆ D') (hW : ∀ x ∈ D, x ∈ W → x ∈ W') : Lands D' W' u N e p' τ χ := by
  refine ⟨h.holo, by rw [hc]; exact h.bij, h.base, h.cont, h.inj, fun w hw => hD ⟨lands_closed hN h hw, h.maps hw⟩,
    fun x hx => ?_, ?_, ?_, ?_⟩
  · exact hW _ (h.maps (N28_2P2.flat_mem_closure hN.2.2.1 hx)) (h.wall x hx)
  · obtain ⟨x, hx, hx'⟩ := h.back
    exact ⟨x, hx, (hx'.and (hp.filter_mono nhdsWithin_le_nhds)).mono fun t ht => ⟨ht.1.1, ht.1.2.trans ht.2⟩⟩
  · obtain ⟨x, hx, hx'⟩ := h.fwd
    exact ⟨x, hx, (hx'.and (hp.filter_mono nhdsWithin_le_nhds)).mono fun t ht => ⟨ht.1.1, ht.1.2.trans ht.2⟩⟩
  · rw [hc]
    refine (h.enters.and_eventually (hp.filter_mono nhdsWithin_le_nhds)).mono fun t ht => ?_
    rw [← ht.2]; exact ht.1

/-- A reading for another field and another path. -/
theorem landRead_congr {k : ℝ} {N : Nest} {e : Side} {χ : ℂ → ℂ} {α : ℂ → ℝ} {O O' : Window} {h : Fld O} {h' : Fld O'}
    {p p' : ℝ → ℂ} {τ τ' c₀ : ℝ} (hr : LandRead k N e χ α h p τ τ')
    (hh : coordField N.middle.inside χ α (chi k) h = shift (coordField N.middle.inside χ α (chi k) h') c₀)
    (hp : ∀ t ∈ Icc τ τ', p t = p' t) : LandRead k N e χ α h' p' τ τ' := by
  obtain ⟨v, c, hv, h1, h2⟩ := hr
  rw [hh, N25_2Pin.shift_shift] at h1 h2
  refine ⟨v, c₀ + c, hv, h1, ⟨h2.lt, ?_, h2.inside, h2.last⟩⟩
  obtain ⟨ρ, a1, a2, a3, a4, a5⟩ := h2.clock
  exact ⟨ρ, a1, a2, a3, a4, fun t ht => (hp t ht).symm.trans (a5 t ht)⟩

/-! ### The curve of the ray in the half-plane -/

/-- **The curve starts at the origin and stays in the closed half-plane.** -/
theorem tail_geom {e : PlaneRay} {T τ S ρ r : ℝ} {s : Side} (hg : e.geometricTo T) (hS : S ≤ T) (hτ : τ ≤ S)
    (hr : r ∈ Ioo 0 fullTurn) : (tail (opn ρ r s e τ) e τ S).start = pt 0 ∧
      (tail (opn ρ r s e τ) e τ S).trace ⊆ closure half := by
  have hz : 0 < (opn ρ r s e τ).z.im := one_pos
  have hτT := hτ.trans hS
  obtain ⟨-, -, h1, h2⟩ := hg.2.2.2 τ hτT
  have hle : ∀ t ∈ unitInterval, τ + ((((S - τ) * t).toNNReal : ℝ≥0) : ℝ) ≤ T := fun t ht => by
    rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hτ) ht.1)]
    nlinarith [ht.2, sub_nonneg.2 hτ]
  have hc : ContinuousOn (fun t : ℝ => sinv (opn ρ r s e τ) ((e.inward τ).tip ((S - τ) * t).toNNReal)) unitInterval := by
    refine (continuous_sinv hz).comp_continuousOn (h1.comp ?_ fun t ht => hle t ht)
    exact (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
  constructor
  · unfold tail
    rw [N4_3Rep.start_ofFun hc, mul_zero, Real.toNNReal_zero]
    have h3 : (e.inward τ).tip 0 = cis (-e.U τ) := by
      have h4 := N23_1.radialTip_at_zero (h2 0 (by simpa using hτT)).1
      have h5 := N24_3Fin.cis_inward e τ 0
      rw [NNReal.coe_zero, add_zero] at h5
      exact h4.trans h5
    have h6 : (opn ρ r s e τ).f 0 = cis (-e.U τ) := N24_1Fin.f_zero hz
    have h7 : cis (-e.U τ) ≠ (opn ρ r s e τ).poleImage := N24_1Fin.cis_ne_pole hz
    rw [h3, sinv_of_ne h7, ← h6, N24_1Fin.inv_f hz (by simp)]
  · unfold tail
    rw [N5_2.trace_ofFun hc]
    rintro _ ⟨t, ht, rfl⟩
    exact sinv_half hz (N27_1Fin.inward_tip_spec hg (hle t ht)).1

end IGBlueprint.Lib.N28_2P3
