import IGBlueprint.Lib.N11_4BorelChart

/-!
# Node 11.4, the arrival: Borel choice of a chart scaled at an inner point

`N11_4BorelChart.exists_borel_chart` with another third condition: not the value at `1` is given, but the point over the base
point `u` has modulus `1`. The proof is the same; in the disk the condition is that the first parameter is purely imaginary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N11_4Arw
open IGBlueprint
open IGBlueprint.Lib.HydroBdry IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.CurveBorel QuantumZipper.CA IGBlueprint.Lib.N11_4BorelChart
open scoped ComplexConjugate Real
local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := sphMetric

/-- The chart of `U` with given values at `0` and at the pole, and the point over `u` on the unit circle. -/
def NormalI (U : Set Sph) (u : ℂ) (a c : Sph) (f : SphereMap) : Prop :=
  Extended f half U ∧ f (pt 0) = a ∧ f pole = c ∧ ∃ z : ℂ, 0 < z.im ∧ ‖z‖ = 1 ∧ f (pt z) = pt u

theorem cayley_re {w : ℂ} (hw : 0 < w.im) : (cayley w).re = 0 ↔ ‖w‖ = 1 := by
  have h1 : (w + Complex.I) ≠ 0 := mem_H_ne hw
  have h2 : 0 < Complex.normSq (w + Complex.I) := Complex.normSq_pos.2 h1
  have h3 : (cayley w).re = (Complex.normSq w - 1) / Complex.normSq (w + Complex.I) := by
    show ((w - Complex.I) / (w + Complex.I)).re = _
    rw [Complex.div_re, ← add_div]
    congr 1
    simp [Complex.normSq_apply]
    ring
  rw [h3, div_eq_zero_iff, or_iff_left h2.ne', sub_eq_zero, Complex.normSq_eq_norm_sq]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero

theorem normalI_congr {U : Set Sph} {u : ℂ} {a c : Sph} {f g : SphereMap} (h : EqOn g f (closure half))
    (x0 : pt 0 ∈ closure half) (x2 : pole ∈ closure half) (hf : NormalI U u a c f) : NormalI U u a c g := by
  obtain ⟨⟨⟨hH, hU, hbij, hco, hd⟩, hcl⟩, h0, h2, z, hz, hz1, hzu⟩ := hf
  have h' : EqOn g f half := h.mono subset_closure
  refine ⟨⟨⟨hH, hU, hbij.congr h'.symm, hco.congr h', fun w hw hne => ?_⟩, hcl.congr h⟩,
    (h x0).trans h0, (h x2).trans h2, z, hz, hz1, (h' (mem_image_of_mem pt hz)).trans hzu⟩
  refine (hd w hw (h' hw ▸ hne)).congr_of_eventuallyEq ?_
  filter_upwards [(hH.1.preimage OnePoint.continuous_coe).mem_nhds hw] with y hy
  exact congrArg value (h' hy)

/-- **Borel choice of the chart.** Wherever the normalised chart exists and is unique on the closed
half plane, the chosen map is it. -/
theorem exists_borel_inner {Z : Type*} [MeasurableSpace Z] (K : Z → Set Sph)
    (hK : ∀ z, IsClosed (K z))
    (hKm : ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (K z ∩ V).Nonempty}) (u : ℂ)
    (a c : Z → Sph) (ha : Measurable a) (hc : Measurable c) :
    ∃ Φ : Z → SphereMap, (Measurable fun x : Z × Sph => Φ x.1 x.2) ∧
      ∀ z, (∃ f, NormalI (region (K z) u) u (a z) (c z) f) →
        (∀ f g, NormalI (region (K z) u) u (a z) (c z) f →
          NormalI (region (K z) u) u (a z) (c z) g → EqOn f g (closure half)) →
        NormalI (region (K z) u) u (a z) (c z) (Φ z) := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart u
  set κ : Z → ℕ → Bool := fun z => code (K z) with hκ
  have hκm : Measurable κ := by
    refine measurable_pi_iff.2 fun n => measurable_to_bool ?_
    have : (fun z => κ z n) ⁻¹' {true} = {z | (K z ∩ B n).Nonempty} := by
      ext z
      simp [hκ, code]
    rw [this]
    exact hKm _ (B_open n)
  -- the three boundary points in the disk
  set τ0 : ℂ := cayley 0 with hτ0
  have h0τ : ‖τ0‖ ≤ 1 := mem_closedBall_zero_iff.1 (cayley_mem_closedBall (by
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp))
  have h2τ : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hT0 : T (pt 0) = pt τ0 := T_pt (by simp)
  have hT2 : T pole = pt 1 := T_pole
  have x0 : pt 0 ∈ closure half := symm_T hT0 ▸ symm_mem_closure h0τ
  have x2 : pole ∈ closure half := symm_T hT2 ▸ symm_mem_closure h2τ
  set F : Z → ℂ × ℂ → ℝ := fun z p => dist (gx (Ψ (κ z)) (mob p τ0)) (a z) +
    |p.1.re| + dist (gx (Ψ (κ z)) (mob p 1)) (c z) with hF
  have hFm : ∀ p, Measurable fun z => F z p := by
    intro p
    have h : ∀ w, Measurable fun z => gx (Ψ (κ z)) w := fun w =>
      (measurable_gx_const w).comp (hΨm.comp hκm)
    exact (((h _).dist ha).add measurable_const).add ((h _).dist hc)
  have hF0 : ∀ z p, 0 ≤ F z p := fun z p => by positivity
  have hFc : ∀ z, ContinuousOn (F z) Par := by
    intro z
    have h : ∀ w : ℂ, ‖w‖ ≤ 1 → ContinuousOn (fun p => gx (Ψ (κ z)) (mob p w)) Par := by
      intro w hw
      refine (continuous_gx _).comp_continuousOn ?_
      refine ContinuousOn.div ?_ ?_ fun p hp => mob_den hp hw
      · exact (continuous_snd.mul (continuous_const.sub continuous_fst)).continuousOn
      · exact (continuous_const.sub
          ((Complex.continuous_conj.comp continuous_fst).mul continuous_const)).continuousOn
    refine (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_)
    · exact fun p hp => (h _ h0τ p hp).dist tendsto_const_nhds
    · exact (continuous_abs.comp (Complex.continuous_re.comp continuous_fst)).continuousOn
    · exact fun p hp => (h _ h2τ p hp).dist tendsto_const_nhds
  obtain ⟨sel, hselm, hsel⟩ := exists_select F hFm hF0 hFc
  refine ⟨fun z x => gx (Ψ (κ z)) (mob (sel z) (value (T x))), ?_, fun z hex huniq => ?_⟩
  · have hmob : Measurable fun x : Z × Sph => mob (sel x.1) (value (T x.2)) := by
      have h1 : Measurable fun x : Z × Sph => sel x.1 := hselm.comp measurable_fst
      have h2 : Measurable fun x : Z × Sph => value (T x.2) :=
        measurable_value.comp (T.continuous.measurable.comp measurable_snd)
      exact (h1.snd.mul (h2.sub h1.fst)).div (measurable_const.sub
        ((Complex.continuous_conj.measurable.comp h1.fst).mul h2))
    have hpair : Measurable fun x : Z × Sph =>
        (Ψ (κ x.1), cl (mob (sel x.1) (value (T x.2)))) :=
      (hΨm.comp (hκm.comp measurable_fst)).prodMk (continuous_cl.measurable.comp hmob)
    exact (continuous_eval (F := E)).measurable.comp hpair
  -- correctness at `z`
  obtain ⟨f, hf⟩ := hex
  have hf' := hf
  obtain ⟨⟨⟨_, hU, hbij, _, hd⟩, hcl⟩, hfa, hfc, z1, hz1, hz1n, hz1u⟩ := hf'
  set ψ : E := ⟨fun x => f (T.symm (pt x.1)), hcl.comp_continuous
    (T.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val))
    fun x => symm_mem_closure (mem_closedBall_zero_iff.1 x.2)⟩ with hψ
  have hψx : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx ψ ζ = f (T.symm (pt ζ)) := fun ζ hζ => by
    show f (T.symm (pt (cl ζ : ℂ))) = _
    rw [cl_of hζ]
  have hψi : InjOn (gx ψ) (ball 0 1) := by
    intro y hy w hw he
    rw [mem_ball_zero_iff] at hy hw
    rw [hψx y hy.le, hψx w hw.le] at he
    exact pt_injective (T.symm.injective (hbij.injOn (symm_mem_half hy) (symm_mem_half hw) he))
  have hψim : gx ψ '' ball 0 1 = region (K z) u := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff] at hy
      rw [hψx y hy.le]
      exact hbij.mapsTo (symm_mem_half hy)
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hv
      obtain ⟨ζ, hζ, he⟩ := T_of_half hx
      exact ⟨ζ, mem_ball_zero_iff.2 hζ, by rw [hψx ζ hζ.le, symm_T he]⟩
  have hψh : Hol ψ := by
    intro ζ hζ hne
    rw [mem_ball_zero_iff] at hζ
    have h1 : ζ ≠ 1 := by
      rintro rfl
      rw [norm_one] at hζ
      exact lt_irrefl _ hζ
    have hhalf : pt (cayleyInv ζ) ∈ half := symm_pt hζ ▸ symm_mem_half hζ
    have hne' : f (pt (cayleyInv ζ)) ≠ pole := by
      rw [← symm_pt hζ, ← hψx ζ hζ.le]
      exact hne
    refine ((hd _ hhalf hne').comp ζ (differentiableAt_cayleyInv h1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ)] with y hy
    rw [mem_ball_zero_iff] at hy
    show value (gx ψ y) = value (f (pt (cayleyInv y)))
    rw [hψx y hy.le, symm_pt hy]
  have hψs : ∀ s : ℂ, ‖s‖ = 1 → gx ψ s ∉ region (K z) u := by
    intro s hs hmem
    rw [← hψim] at hmem
    obtain ⟨y, hy, hys⟩ := hmem
    obtain ⟨r, hyr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hy)
    have hV : IsOpen (gx ψ '' ball 0 r) :=
      open_image hψh hψi isOpen_ball (ball_subset_ball hr1.le)
    have hsV : gx ψ s ∈ gx ψ '' ball 0 r := ⟨y, mem_ball_zero_iff.2 hyr, hys⟩
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * s) (𝓝[<] 1) (𝓝 s) := by
      have : Tendsto (fun t : ℝ => (t : ℂ) * s) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * s)) :=
        (Complex.continuous_ofReal.mul continuous_const).tendsto _
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := ht.eventually ((continuous_gx ψ).continuousAt.preimage_mem_nhds (hV.mem_nhds hsV))
    have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, max r 0 < t ∧ t < 1 := by
      have : max r 0 < 1 := max_lt hr1 one_pos
      exact Ioo_mem_nhdsLT this
    obtain ⟨t, ⟨w, hw, hwe⟩, htr, ht1⟩ := (h1.and h2).exists
    have ht0 : 0 ≤ t := (le_max_right r 0).trans htr.le
    have hnorm : ‖(t : ℂ) * s‖ = t := by
      rw [norm_mul, hs, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
    have := hψi (ball_subset_ball hr1.le hw) (mem_ball_zero_iff.2 (show ‖(t : ℂ) * s‖ < 1 by
      rw [hnorm]
      exact ht1)) hwe
    rw [this, mem_ball_zero_iff, hnorm] at hw
    exact absurd hw (not_lt.2 ((le_max_left r 0).trans htr.le))
  have huU : pt u ∈ region (K z) u := by
    obtain ⟨v, hv⟩ := hU.2.nonempty
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩)
  obtain ⟨z0, hz0, hz0u⟩ : pt u ∈ gx ψ '' ball 0 1 := hψim.symm ▸ huU
  have hz0' : ‖z0‖ < 1 := mem_ball_zero_iff.1 hz0
  have hz0r : z0.re = 0 := by
    have h1 : z0 ≠ 1 := by
      rintro rfl
      rw [norm_one] at hz0'
      exact lt_irrefl _ hz0'
    have h2 : pt (cayleyInv z0) = pt z1 := by
      refine hbij.injOn (symm_pt hz0' ▸ symm_mem_half hz0') (mem_image_of_mem pt hz1) ?_
      rw [← symm_pt hz0', ← hψx z0 hz0'.le, hz0u, hz1u]
    rw [← cayley_cayleyInv h1, pt_injective h2]
    exact (cayley_re hz1).2 hz1n
  obtain ⟨s, hso, hzs, hsb, hne, hsd⟩ := local_holo hψh hψi hz0
  have hJ : chartJ (gx ψ z0) = Homeomorph.refl Sph := ite_eq_right (hz0u ▸ pt_ne_pole u)
  rw [hJ] at hne hsd
  set δ : ℂ := deriv (fun ζ => value (gx ψ ζ)) z0 with hδ
  have hδ0 : δ ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hso hsd
    (local_inj hψi (Homeomorph.refl Sph) hsb hne) hzs
  have hδn : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hδ0)
  set p0 : ℂ × ℂ := (z0, δ / (‖δ‖ : ℂ)) with hp0
  have hp0P : p0 ∈ Par := by
    refine ⟨hz0, mem_sphere_zero_iff_norm.2 ?_⟩
    show ‖δ / (‖δ‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hδ0)]
  have hq0 := mobInv_mem hp0P
  set g0 : E := ⟨fun x => gx ψ (mob (mobInv p0) x.1), (continuous_gx ψ).comp
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_mob hq0))⟩ with hg0
  have hg0x : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx g0 ζ = gx ψ (mob (mobInv p0) ζ) := fun ζ hζ => by
    show gx ψ (mob (mobInv p0) (cl ζ : ℂ)) = _
    rw [cl_of hζ]
  have hUr : Ur u (κ z) = region (K z) u := (region_eq (hK z) u).symm
  have hg0mem : ∀ ζ : ℂ, ‖ζ‖ < 1 → gx g0 ζ ∈ region (K z) u := fun ζ hζ => by
    rw [hg0x ζ hζ.le, ← hψim]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 (norm_mob_lt hq0 hζ))
  have hGood : Good u (κ z, g0) := by
    have hg00 : gx g0 0 = pt u := by
      rw [hg0x 0 (by simp), mobInv_zero hp0P]
      exact hz0u
    have hhol : Hol g0 := by
      intro ζ hζ hne0
      have hζ' := mem_ball_zero_iff.1 hζ
      have hmz : ‖mob (mobInv p0) ζ‖ < 1 := norm_mob_lt hq0 hζ'
      have h1 := hψh _ (mem_ball_zero_iff.2 hmz) (by rwa [hg0x ζ hζ'.le] at hne0)
      refine (h1.comp ζ (differentiableAt_mob hq0 hζ'.le)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hζ] with y hy
      show value (gx g0 y) = value (gx ψ (mob (mobInv p0) y))
      rw [hg0x y (mem_ball_zero_iff.1 hy).le]
    have hder : dg g0 = ((‖δ‖ * (1 - ‖z0‖ ^ 2) : ℝ) : ℂ) := by
      have h1 : HasDerivAt (fun ζ => value (gx ψ ζ)) δ (mob (mobInv p0) 0) := by
        rw [mobInv_zero hp0P]
        exact (hψh z0 hz0 (hz0u ▸ pt_ne_pole u)).hasDerivAt
      have h2 := h1.comp (0 : ℂ) (hasDerivAt_mobInv hp0P)
      have heq : (fun ζ => value (gx g0 ζ)) =ᶠ[𝓝 0]
          (fun ζ => value (gx ψ ζ)) ∘ mob (mobInv p0) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with y hy
        show value (gx g0 y) = value (gx ψ (mob (mobInv p0) y))
        rw [hg0x y (mem_ball_zero_iff.1 hy).le]
      have h3 := h2.congr_of_eventuallyEq heq
      rw [dg_eq h3.differentiableAt, h3.deriv]
      show δ * (conj (δ / (‖δ‖ : ℂ)) * (1 - z0 * conj z0)) = _
      have e1 : δ * conj δ = (‖δ‖ : ℂ) ^ 2 := Complex.mul_conj' δ
      have e2 : z0 * conj z0 = (‖z0‖ : ℂ) ^ 2 := Complex.mul_conj' z0
      rw [map_div₀, Complex.conj_ofReal, e2]
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc, e1, div_eq_iff hδn]
      ring
    have hpos : 0 < ‖δ‖ * (1 - ‖z0‖ ^ 2) := by
      have : ‖z0‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz0' two_ne_zero
      exact mul_pos (norm_pos_iff.2 hδ0) (by linarith)
    refine ⟨hg00, fun n hn w hw hmem => ?_, fun j => ?_, fun j m y hy w hw hdist he => ?_, hhol,
      ?_, ?_⟩
    · have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hmw : ‖mob (mobInv p0) w‖ = 1 := by
        refine le_antisymm (norm_mob_le hq0 hw1.le) (not_lt.1 fun hlt => ?_)
        have := norm_mob_lt hp0P hlt
        rw [mob_inv' hp0P hw1.le, hw1] at this
        exact lt_irrefl _ this
      refine hψs _ hmw ?_
      rw [← hg0x w hw1.le, ← hUr]
      exact mem_Ur.2 ⟨n, hn, hmem⟩
    · have hsub : gx g0 '' closedBall 0 (1 - 1 / (j + 2)) ⊆
          ⋃ n : {n // Reached u (κ z) n}, B n := by
        rintro _ ⟨w, hw, rfl⟩
        have := hg0mem w ((mem_closedBall_zero_iff.1 hw).trans_lt (level_lt j))
        rw [← hUr] at this
        obtain ⟨n, hn, hwn⟩ := mem_Ur.1 this
        exact mem_iUnion.2 ⟨⟨n, hn⟩, hwn⟩
      obtain ⟨t, ht⟩ := ((isCompact_closedBall _ _).image (continuous_gx g0)).elim_finite_subcover
        (fun n : {n // Reached u (κ z) n} => B n) (fun n => B_open _) hsub
      refine ⟨t.image Subtype.val, fun n hn => ?_, fun w hw => ?_⟩
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hn
        exact m.2
      · obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem _ hw))
        exact mem_iUnion₂.2 ⟨m.1, Finset.mem_image_of_mem _ hm, hwm⟩
    · have hy1 : ‖y‖ < 1 := (mem_closedBall_zero_iff.1 hy).trans_lt (level_lt j)
      have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt (level_lt j)
      rw [show gx (κ z, g0).2 y = gx g0 y from rfl, show gx (κ z, g0).2 w = gx g0 w from rfl,
        hg0x y hy1.le, hg0x w hw1.le] at he
      have h1 := hψi (mem_ball_zero_iff.2 (norm_mob_lt hq0 hy1))
        (mem_ball_zero_iff.2 (norm_mob_lt hq0 hw1)) he
      have h2 : y = w := by rw [← mob_inv' hp0P hy1.le, h1, mob_inv' hp0P hw1.le]
      rw [h2, dist_self] at hdist
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · show 0 < (dg g0).re
      rw [hder, Complex.ofReal_re]
      exact hpos
    · show (dg g0).im = 0
      rw [hder, Complex.ofReal_im]
  have hΨ0 : Ψ (κ z) = g0 := hΨ _ _ hGood
  -- the automorphism `p0` turns `g0` back into `f`
  have hback : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx g0 (mob p0 ζ) = f (T.symm (pt ζ)) := by
    intro ζ hζ
    rw [hg0x _ (norm_mob_le hp0P hζ), mob_inv hp0P hζ, hψx ζ hζ]
  have hfp : EqOn (fun x => gx g0 (mob p0 (value (T x)))) f (closure half) := by
    intro x hx
    obtain ⟨ζ, hζ, he⟩ := T_of_closure hx
    simp only [he, value_pt]
    rw [hback ζ hζ, symm_T he]
  have hZ : Zs F z = {p0} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hp0P, ?_⟩, fun p hp => ?_⟩
    · have e : ∀ (x : Sph) (τ : ℂ), ‖τ‖ ≤ 1 → T x = pt τ → gx g0 (mob p0 τ) = f x :=
        fun x τ hτ he => by rw [hback τ hτ, symm_T he]
      simp only [hF, hΨ0]
      rw [e _ _ h0τ hT0, e _ _ h2τ hT2, hfa, hfc]
      simp [hp0, hz0r]
    obtain ⟨hpP, hpF⟩ := hp
    simp only [hF, hΨ0] at hpF
    have n1 := dist_nonneg (x := gx g0 (mob p τ0)) (y := a z)
    have n2 := abs_nonneg p.1.re
    have n3 := dist_nonneg (x := gx g0 (mob p 1)) (y := c z)
    have hp1 : gx g0 (mob p τ0) = a z := dist_le_zero.1 (by linarith)
    have hp2 : p.1.re = 0 := abs_nonpos_iff.1 (by linarith)
    have hpn : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hpP.1
    have hp3 : gx g0 (mob p 1) = c z := dist_le_zero.1 (by linarith)
    have hN : NormalI (region (K z) u) u (a z) (c z)
        (fun x => gx g0 (mob p (value (T x)))) := by
      refine ⟨hUr ▸ extended_of_good hGood (hUr.symm ▸ hU) hpP, ?_, ?_, ?_⟩
      · simp only [hT0, value_pt]
        exact hp1
      · simp only [hT2, value_pt]
        exact hp3
      · have h1 : p.1 ≠ 1 := by
          intro h
          rw [h, norm_one] at hpn
          exact lt_irrefl _ hpn
        have h2 : 0 < (cayleyInv p.1).im := cayleyInv_mem_H (mem_ball_zero_iff.2 hpn)
        refine ⟨cayleyInv p.1, h2, (cayley_re h2).1 (by rw [cayley_cayleyInv h1]; exact hp2), ?_⟩
        show gx g0 (mob p (value (T (pt (cayleyInv p.1))))) = pt u
        rw [← symm_pt hpn, T.apply_symm_apply, value_pt, mob_self]
        exact hGood.1
    have heq := huniq _ _ hN hf
    refine mob_ext hpP hp0P fun ζ hζ => ?_
    have h1 := heq (subset_closure (symm_mem_half hζ))
    simp only [T.apply_symm_apply, value_pt] at h1
    rw [← hback ζ hζ.le] at h1
    exact good_inj hGood (mem_ball_zero_iff.2 (norm_mob_lt hpP hζ))
      (mem_ball_zero_iff.2 (norm_mob_lt hp0P hζ)) h1
  have hs : sel z = p0 := hsel z p0 hZ
  refine normalI_congr (f := f) (fun x hx => ?_) x0 x2 hf
  show gx (Ψ (κ z)) (mob (sel z) (value (T x))) = f x
  rw [hΨ0, hs]
  exact hfp hx

end IGBlueprint.Lib.N11_4Arw
