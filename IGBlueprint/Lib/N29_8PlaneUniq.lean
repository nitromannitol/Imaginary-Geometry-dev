import IGBlueprint.Lib.N29_8PlaneEnds
import IGBlueprint.Lib.N29_8GeoLens
import IGBlueprint.Lib.N29_7FinRead

/-!
# Node 29.8, from the plane to the fibres: the indices of a lens and its argument

`Key`: the indices of a lens. `arg_eq`: a code with the map and the indices of a lens has the argument of the lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo

theorem I_mem : Complex.I ∈ H := base.2

/-- The indices of a lens: a point of a dense set, the first point of `planeList` in the projection, and the turn of
the argument. -/
structure Key (l : Lens) (n j : ℕ) (k : ℤ) : Prop where
  pt : denseSeq ℂ n ∈ points l.dom
  mem : planeList j ∈ l.physical
  first : ∀ i < j, planeList i ∉ l.physical
  arg : l.argument Complex.I ∈ Ico (2 * π * k) (2 * π * (k + 1))

theorem Key.sInf {l : Lens} {n j : ℕ} {k : ℤ} (h : Key l n j k) : sInf {i | planeList i ∈ l.physical} = j :=
  le_antisymm (Nat.sInf_le h.mem) (le_csInf ⟨j, h.mem⟩ fun i hi => not_lt.1 fun hij => h.first i hij hi)

variable {p : Seed} {θ φ : ℝ} {e e₂ : PlaneRay} {l : Lens} {n j : ℕ} {k : ℤ} {F : C(Hs, ℂ)} {A : C(Hs, ℝ)}

theorem exists_key (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hs : l.scaled) : ∃ n j k, Key l n j k := by
  obtain ⟨-, hb, -, -⟩ := hc.chart hl
  obtain ⟨hL, -⟩ := exists_cellmap hc.fine p θ hl
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open l.dom.isOpen ⟨_, hL.maps I_mem⟩
  obtain ⟨z, hz, -, h1⟩ := hs
  refine ⟨n, _, ⌊l.argument Complex.I / (2 * π)⌋, hn, h1 ▸ hb.mapsTo hz, fun i hi hi' => ?_, ?_, ?_⟩
  · exact absurd (Nat.sInf_le hi') (not_le.2 hi)
  · have := Int.floor_le (l.argument Complex.I / (2 * π))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  · have := Int.lt_floor_add_one (l.argument Complex.I / (2 * π))
    rwa [div_lt_iff₀ (by positivity), mul_comm] at this

/-- The difference quotients of a conformal map to the right. -/
theorem quot_tendsto {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) {z : Hs} (h0 : deriv f z ≠ 0) :
    Tendsto (fun m : ℕ => (f (right z m) - f z) / (‖f (right z m) - f z‖ : ℂ)) atTop
      (𝓝 (deriv f z / ‖deriv f z‖)) := by
  have h1 : HasDerivAt f (deriv f z) z := (hd.differentiableAt (isOpen_Hp.mem_nhds z.2)).hasDerivAt
  have hh : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have h2 : Tendsto (fun m : ℕ => (right z m : ℂ)) atTop (𝓝[≠] (z : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have h3 : Tendsto (fun m : ℕ => (((1 / ((m : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h4 := h3.const_add (z : ℂ)
      rw [Complex.ofReal_zero, add_zero] at h4
      exact h4
    · show (z : ℂ) + _ ≠ z
      intro h
      have : (((1 / ((m : ℝ) + 1) : ℝ)) : ℂ) = 0 := by simpa using h
      exact (hh m).ne' (by exact_mod_cast this)
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).comp h2
  have h4 : Tendsto (fun m : ℕ => slope f z (right z m) / ‖slope f z (right z m)‖) atTop
      (𝓝 (deriv f z / ‖deriv f z‖)) :=
    h3.div ((Complex.continuous_ofReal.tendsto _).comp h3.norm) (by exact_mod_cast norm_ne_zero_iff.2 h0)
  refine h4.congr fun m => ?_
  have h5 : (right z m : ℂ) - z = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) := by show (z : ℂ) + _ - z = _; ring
  have h6 : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hh m).ne'
  rw [slope_def_field, h5, norm_div, Complex.norm_real, Real.norm_of_nonneg (hh m).le,
    Complex.ofReal_div ‖f (right z m) - f z‖]
  exact div_div_div_cancel_right₀ h6 _ _

/-- The lift of a code is an argument of the derivative. -/
theorem ArgOK.argOf (hA : ArgOK k F A) (hd : DifferentiableOn ℂ (ext0 F) H) (hi : InjOn (ext0 F) H) {z : ℂ}
    (hz : z ∈ H) : ArgOf (ext0 A z) (deriv (ext0 F) z) := by
  have hne : ∀ z ∈ H, deriv (ext0 F) z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_Hp hd hi hz
  have hDc : Continuous fun z : Hs => deriv (ext0 F) z :=
    continuousOn_iff_continuous_domRestrict.1 (hd.deriv isOpen_Hp).continuousOn
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hcl : IsClosed {z : Hs | deriv (ext0 F) z = (‖deriv (ext0 F) z‖ : ℂ) * cis (A z)} :=
    isClosed_eq hDc ((Complex.continuous_ofReal.comp hDc.norm).mul (hcis.comp A.continuous))
  have hsub : range (denseSeq Hs) ⊆ {z : Hs | deriv (ext0 F) z = (‖deriv (ext0 F) z‖ : ℂ) * cis (A z)} := by
    rintro _ ⟨i, rfl⟩
    have h1 := quot_tendsto hd (z := denseSeq Hs i) (hne _ (denseSeq Hs i).2)
    have h2 := tendsto_nhds_unique (h1.congr fun m => by
      rw [ext0_eq _ (right (denseSeq Hs i) m).2, ext0_eq _ (denseSeq Hs i).2]) (hA.lift i)
    show _ = _
    have h3 : (‖deriv (ext0 F) (denseSeq Hs i)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (hne _ (denseSeq Hs i).2)
    rw [← h2]; field_simp
  have h1 := closure_minimal hsub hcl
  rw [(denseRange_denseSeq Hs).closure_range] at h1
  refine ⟨hne z hz, ?_⟩
  rw [ext0_eq _ hz]
  exact h1 (mem_univ (⟨z, hz⟩ : Hs))

/-- The argument of a lens is a continuous argument of the derivative of its map. -/
theorem lens_arg (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    ContinuousOn l.argument H ∧ ∀ z ∈ H, ArgOf (l.argument z) (deriv l.liftMap z) := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hc.fine p θ hl
  obtain ⟨Θ, hΘ⟩ := C.exists_diag
  have he : ∀ z ∈ H, l.argument z = Θ (z, z) := fun z hz => argument_eq rfl hΘ hz
  refine ⟨ContinuousOn.congr ?_ he, fun z hz => ?_⟩
  · exact hΘ.cont.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩
  · rw [he z hz, ← dslope_same]; exact hΘ.arg (z, z) ⟨hz, hz⟩

/-- **A code with the map of the lens has its argument.** -/
theorem arg_eq (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hk : Key l n j k) (hA : ArgOK k F A) (hd : DifferentiableOn ℂ (ext0 F) H) (hi : InjOn (ext0 F) H)
    (he : ∀ z ∈ H, ext0 F z = l.liftMap z) : ∀ z ∈ H, ext0 A z = l.argument z := by
  obtain ⟨h1, h2⟩ := lens_arg hc hl
  have hAc : ContinuousOn (ext0 A) H := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact A.continuous.congr fun z => (ext0_eq _ z.2).symm
  have hde : ∀ z ∈ H, deriv (ext0 F) z = deriv l.liftMap z := fun z hz =>
    Filter.EventuallyEq.deriv_eq (by filter_upwards [isOpen_Hp.mem_nhds hz] with w hw using he w hw)
  obtain ⟨m, hm⟩ := arg_const N29_7Fin.convex_H.isPreconnected hAc h1
    (fun z hz => hA.argOf hd hi hz) (fun z hz => by rw [hde z hz]; exact h2 z hz)
  have h3 := hm _ I_mem
  have h4 : ext0 A Complex.I ∈ Ico (2 * π * k) (2 * π * (k + 1)) := by rw [ext0_eq _ I_mem]; exact hA.norm
  have h5 := hk.arg
  have hpi := Real.pi_pos
  have h6 : ext0 A Complex.I = l.argument Complex.I := by
    refine eq_of_near_turn h3 ?_
    rw [abs_lt]; constructor
    · linarith [h4.1, h5.2]
    · linarith [h4.2, h5.1]
  have h7 : (m : ℝ) * (2 * π) = 0 := by linarith
  intro z hz
  rw [hm z hz, h7, add_zero]

end IGBlueprint.Lib.N29_8Plane
