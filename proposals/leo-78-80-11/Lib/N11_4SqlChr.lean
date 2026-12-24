import IGBlueprint.Lib.N11_4BorelChart

/-! # Node 11.4, the gates of a walk: the Borel choice (1), the disc chart at a base point

`exists_good`: a face with a chart which is continuous up to the line has the chart of the disc normalised at each of its points (the middle of the proof of
`N11_4BorelChart.exists_borel_chart`, taken over without change). `exists_face_chart`: so the faces at the base point `u` which have a chart are given by a
Borel condition on the cut, and a chart is a Borel function of the cut. No corner values are needed. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N11_4Sql
open IGBlueprint
open IGBlueprint.Lib.HydroBdry IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.CurveBorel QuantumZipper.CA IGBlueprint.Lib.N11_4BorelChart
open scoped ComplexConjugate Real
local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := sphMetric
local instance : SecondCountableTopology Sph := sph_secondCountable
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

theorem exists_good {K : Set Sph} (hK : IsClosed K) {u : ℂ} {f : SphereMap} (hf : Extended f half (region K u)) : ∃ g : E, Good u (code K, g) := by
  obtain ⟨⟨_, hU, hbij, _, hd⟩, hcl⟩ := hf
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
  have hψim : gx ψ '' ball 0 1 = region K u := by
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
  have hψs : ∀ s : ℂ, ‖s‖ = 1 → gx ψ s ∉ region K u := by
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
  have huU : pt u ∈ region K u := by
    obtain ⟨v, hv⟩ := hU.2.nonempty
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩)
  obtain ⟨z0, hz0, hz0u⟩ : pt u ∈ gx ψ '' ball 0 1 := hψim.symm ▸ huU
  have hz0' : ‖z0‖ < 1 := mem_ball_zero_iff.1 hz0
  obtain ⟨s, hso, hzs, hsb, hne, hsd⟩ := local_holo hψh hψi hz0
  have hJ : chartJ (gx ψ z0) = Homeomorph.refl Sph := if_neg (hz0u ▸ pt_ne_pole u)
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
    (continuousOn_iff_continuous_restrict.1 (continuousOn_mob hq0))⟩ with hg0
  have hg0x : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx g0 ζ = gx ψ (mob (mobInv p0) ζ) := fun ζ hζ => by
    show gx ψ (mob (mobInv p0) (cl ζ : ℂ)) = _
    rw [cl_of hζ]
  have hUr : Ur u (code K) = region K u := (region_eq (hK) u).symm
  have hg0mem : ∀ ζ : ℂ, ‖ζ‖ < 1 → gx g0 ζ ∈ region K u := fun ζ hζ => by
    rw [hg0x ζ hζ.le, ← hψim]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 (norm_mob_lt hq0 hζ))
  have hGood : Good u (code K, g0) := by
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
          ⋃ n : {n // Reached u (code K) n}, B n := by
        rintro _ ⟨w, hw, rfl⟩
        have := hg0mem w ((mem_closedBall_zero_iff.1 hw).trans_lt (level_lt j))
        rw [← hUr] at this
        obtain ⟨n, hn, hwn⟩ := mem_Ur.1 this
        exact mem_iUnion.2 ⟨⟨n, hn⟩, hwn⟩
      obtain ⟨t, ht⟩ := ((isCompact_closedBall _ _).image (continuous_gx g0)).elim_finite_subcover
        (fun n : {n // Reached u (code K) n} => B n) (fun n => B_open _) hsub
      refine ⟨t.image Subtype.val, fun n hn => ?_, fun w hw => ?_⟩
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hn
        exact m.2
      · obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem _ hw))
        exact mem_iUnion₂.2 ⟨m.1, Finset.mem_image_of_mem _ hm, hwm⟩
    · have hy1 : ‖y‖ < 1 := (mem_closedBall_zero_iff.1 hy).trans_lt (level_lt j)
      have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt (level_lt j)
      rw [show gx (code K, g0).2 y = gx g0 y from rfl, show gx (code K, g0).2 w = gx g0 w from rfl,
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
  exact ⟨g0, hGood⟩

theorem one_par : ((0 : ℂ), (1 : ℂ)) ∈ Par := ⟨by simp, by simp⟩

/-- The chart of the disc, read in the half plane. -/
def rd (g : E) (x : Sph) : Sph := gx g (mob (0, 1) (value (T x)))

theorem rd_cont (g : E) : ContinuousOn (rd g) (closure half) := by
  refine (continuous_gx g).comp_continuousOn ((continuousOn_mob one_par).comp (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ζ, _, he⟩ := T_of_closure hx
    have h1 : ContinuousAt value (T x) := he ▸ continuousAt_value ζ
    exact (h1.comp (f := T) T.continuous.continuousAt).continuousWithinAt
  · obtain ⟨ζ, hζ, he⟩ := T_of_closure hx
    simp only [he, value_pt]
    exact mem_closedBall_zero_iff.2 hζ

/-- **The faces at a base point have a chart which is a Borel function of the cut.** -/
theorem exists_face_chart {Z : Type} [MeasurableSpace Z] (K : Z → Set Sph) (hK : ∀ z, IsClosed (K z))
    (hKm : ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (K z ∩ V).Nonempty}) (u : ℂ) :
    ∃ (Φ : Z → SphereMap) (G : Set Z), (Measurable fun x : Z × Sph => Φ x.1 x.2) ∧ MeasurableSet G ∧ (∀ z, ContinuousOn (Φ z) (closure half)) ∧
      (∀ z ∈ G, Extended (Φ z) half (region (K z) u)) ∧ ∀ z, (∃ f, Extended f half (region (K z) u)) → z ∈ G := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart u
  have hκm : Measurable fun z => code (K z) := by
    refine measurable_pi_iff.2 fun n => measurable_to_bool ?_
    have : (fun z => code (K z) n) ⁻¹' {true} = {z | (K z ∩ B n).Nonempty} := by
      ext z
      simp [code]
    rw [this]
    exact hKm _ (B_open n)
  have hP : Measurable fun z => (code (K z), Ψ (code (K z))) := hκm.prodMk (hΨm.comp hκm)
  refine ⟨fun z => rd (Ψ (code (K z))), {z | Good u (code (K z), Ψ (code (K z)))}, ?_, hP (measurable_good u), fun z => rd_cont _, fun z hz => ?_, fun z ⟨f, hf⟩ => ?_⟩
  · have hmob : Measurable fun x : Z × Sph => mob (0, 1) (value (T x.2)) := by
      have h2 : Measurable fun x : Z × Sph => value (T x.2) := measurable_value.comp (T.continuous.measurable.comp measurable_snd)
      exact ((h2.sub measurable_const).const_mul _).div (measurable_const.sub (h2.const_mul _))
    exact (continuous_eval (F := E)).measurable.comp ((hΨm.comp (hκm.comp measurable_fst)).prodMk (continuous_cl.measurable.comp hmob))
  · have hz' : Good u (code (K z), Ψ (code (K z))) := hz
    have h0 := good_mem hz' (z := 0) (by simp)
    rw [region_eq (hK z)]
    exact extended_of_good hz' ⟨isOpen_Ur _ _, ⟨_, h0⟩, Ur_pre _ _⟩ one_par
  · obtain ⟨g, hg⟩ := exists_good (hK z) hf
    show Good u (code (K z), Ψ (code (K z)))
    rw [hΨ _ _ hg]
    exact hg

end IGBlueprint.Lib.N11_4Sql
