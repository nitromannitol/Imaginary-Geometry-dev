import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N4_1L2

/-! The local clause of the inherited graph follows by flat-chart equivalence.
The two means have matching boundary values by odd reflection. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### The restricted fields in the identity chart -/

theorem mem_closure_points {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat) :
    (x : ℂ) ∈ closure (points A.inside) := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  rw [hind.closure_eq_preimage_closure_image]
  exact realPt_mem_closure hA hx

theorem flat_of_contact {N : Nest} (hN : N.valid) {x : ℝ}
    (hx : (x : ℂ) ∈ closure (points N.middle.inside)) : x ∈ N.outer.flat := by
  have h1 : realPt x ∈ closure (onSphere N.middle.inside) :=
    map_mem_closure (f := ((↑) : ℂ → OnePoint ℂ)) OnePoint.continuous_coe hx (mapsTo_image _ _)
  have h2 : realPt x ∈ closure (onSphere N.outer.inside) := closure_mono hN.2.2.2.2.2.2.1 h1
  rw [closure_eq_self_union_frontier, frontier_of_valid hN.2.2.1] at h2
  rcases h2 with h | h | ⟨y, hy, hyx⟩
  · exact absurd h (not_mem_onSphere_real (inside_le_hWin hN.2.2.1) x)
  · exact absurd h (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 h1)
  · have : (y : ℂ) = x := OnePoint.coe_injective hyx
    rw [← Complex.ofReal_inj.1 this]
    exact hy

theorem isConnected_points {A : Cap} (hA : A.valid) : IsConnected (points A.inside) := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hc : IsConnected (onSphere A.inside) := by
    rw [hU]
    exact isConnected_connectedComponentIn_iff.2 hz₀
  obtain ⟨_, z, hz, -⟩ := hc.1
  exact ⟨⟨z, hz⟩, hind.isPreconnected_image.1 hc.2⟩

theorem isCompact_closure_points {A : Cap} (hA : A.valid) :
    IsCompact (closure (points A.inside)) := by
  have hp : pole ∉ closure (onSphere A.inside) := hA.2.2.2.2.2.2.2
  have hn : (closure (onSphere A.inside))ᶜ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
    isClosed_closure.isOpen_compl.mem_nhds hp
  obtain ⟨s, ⟨hsc, hsk⟩, hss⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hn
  have hsub : points A.inside ⊆ s := by
    intro z hz
    by_contra hzs
    exact hss (Or.inl ⟨z, hzs, rfl⟩) (subset_closure ⟨z, hz, rfl⟩)
  exact hsk.of_isClosed_subset isClosed_closure (hsc.closure_subset_iff.2 hsub)

/-- The odd reflection of `u − u₀` across `I` matches `u` with `u₀` at the real points of `I`. -/
theorem tendsto_of_reflects {I : Set ℝ} {g : ℂ → ℝ} (hg : reflectsOn I g) {x : ℝ} (hx : x ∈ I) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r), Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, v, hv, hvg, hodd⟩ := hg x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  set s : ℂ := ((t - x : ℝ) : ℂ) with hs
  have hsb : s ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hs, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hst : star s = s := by simp [hs]
  have hv0 : v s = 0 := by
    have := hodd s hsb
    rw [hst] at this
    linarith
  have hcont : ContinuousAt v s :=
    (hv s hsb).1.continuousAt
  have hts : (t : ℂ) - x = s := by rw [hs, Complex.ofReal_sub]
  have hsh : Tendsto (fun z : ℂ => z - x) (𝓝[H] (t : ℂ)) (𝓝 s) := by
    rw [← hts]
    exact ((continuous_id.sub continuous_const).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℂ => v (z - x)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    rw [← hv0]
    exact hcont.tendsto.comp hsh
  refine hlim.congr' ?_
  have hb : ∀ᶠ z : ℂ in 𝓝[H] (t : ℂ), z - (x : ℂ) ∈ Metric.ball (0 : ℂ) r :=
    hsh (Metric.isOpen_ball.mem_nhds hsb)
  filter_upwards [hb, self_mem_nhdsWithin] with z hzb hzH
  have hzim : 0 < z.im := hzH
  have hmem : z - x ∈ halfDisk r := ⟨by
    show 0 < (z - (x : ℂ)).im
    simp [hzim], hzb⟩
  rw [hvg hmem]
  simp

/-- The identity corridor on the middle cap of a nest. -/
def idCorridor (N : Nest) : Corridor :=
  ⟨hWin, N.middle.inside, N.middle.l / 2, N.middle.r / 2, fun z => z, fun _ => 0⟩

theorem idCorridor_fits {N : Nest} (hN : N.valid) : (idCorridor N).fits hWin := by
  have hM := hN.2.1
  have hl : N.middle.l < 0 := hM.1
  have hr : 0 < N.middle.r := hM.2.1
  have hIcc : Icc N.middle.l N.middle.r ⊆ (idCorridor N).contacts :=
    fun x hx => mem_closure_points hM hx
  have hint : Ioo N.middle.l N.middle.r ⊆ interior (idCorridor N).contacts :=
    isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hIcc)
  have hHc : IsConnected QuantumZipper.H :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩
  have hx : N.middle.l / 2 ∈ Ioo N.middle.l N.middle.r := ⟨by linarith, by linarith⟩
  have hy : N.middle.r / 2 ∈ Ioo N.middle.l N.middle.r := ⟨by linarith, by linarith⟩
  refine ⟨⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, hWin_adm⟩, ⟨hWin.2, hHc⟩,
    subset_rfl, ⟨N.middle.inside.2, isConnected_points hM⟩, isCompact_closure_points hM,
    inter_subset_right, inside_le_hWin hM, ?_, hint hx, hint hy, differentiableOn_id,
    injOn_id _, fun z hz => hz, lift_id _,
    fun x _ => ⟨1, one_pos, inter_subset_right, fun t _ K hK hKc => ?_⟩⟩
  · show N.middle.l / 2 ≠ N.middle.r / 2
    intro h
    linarith
  · have htK : (t : ℂ) ∉ K := fun h => by
      have h' : (0 : ℝ) < (t : ℂ).im := hK h
      simp at h'
    exact mem_nhdsWithin_of_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds htK)

/-- **The restricted Gaussian laws are equivalent**. -/
theorem field_equivalent {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {N : Nest} (hN : N.valid)
    (hI : N.outer.flat ⊆ d.I) :
    Equivalent ((gffLaw hWin u).map (restrictField N.middle.inside))
      ((d.word.field d.k).map (restrictField N.middle.inside)) := by
  have hk : 0 < d.k := hd.1.1
  have hmatch : (idCorridor N).matched d.k d.word u := by
    intro x hx
    obtain ⟨r, hr, hlim⟩ := tendsto_of_reflects hd.2.2.2.2.2.2.2 (hI (flat_of_contact hN hx))
    refine ⟨r, hr, fun t ht => ?_⟩
    refine (hlim t ht).congr fun z => ?_
    simp [idCorridor]
  have hflat : N4_1.FlatAt hWin N.middle.inside (fun z => z) := by
    intro x _
    exact ⟨1, one_pos, inter_subset_right, continuousOn_id, fun _ _ h => h, injOn_id _⟩
  have hcmp := N4_1.local_equiv_of_charts
    (O := hWin) (Ob := N.middle.inside) (σ := chi d.k)
    (M₁ := u) (M₂ := d.word.mean d.k)
    (f₁ := fun z => z) (f₂ := fun z => z) (a₁ := fun _ => 0) (a₂ := fun _ => 0)
    hd.2.2.2.2.2.2.1 (N2_2Integrand.mean_ext d.word d.k).1 subset_rfl (inside_le_hWin hN.2.1)
    (isCompact_closure_points hN.2.1) inter_subset_right (isConnected_points hN.2.1).nonempty
    differentiableOn_id (injOn_id _) (fun _ h => h) (lift_id _) hflat
    differentiableOn_id (injOn_id _) (fun _ h => h) (lift_id _) hflat (by
      intro x hx
      obtain ⟨r,hr,ht⟩ := hmatch x hx
      exact ⟨r,hr,fun t h => by simpa [idCorridor] using ht t h⟩)
  have e : coordField (idCorridor N).obs (idCorridor N).f (idCorridor N).a (chi d.k) =
      restrictField (U := hWin) N.middle.inside := by
    funext h
    show pullAdd N.middle.inside (fun z => z) (fun _ => -chi d.k * 0) h = _
    exact pullAdd_id (inside_le_hWin hN.2.1) _ (fun _ => by simp) h
  change coordField N.middle.inside (fun z => z) (fun _ => 0) (chi d.k) =
    restrictField (U := hWin) N.middle.inside at e
  rw [e] at hcmp
  exact hcmp

/-! ### Clause one from the core -/

/-- **The local property of clause one** from the agreement with an opening graph. -/
theorem local_of {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {G : HField → Stage} {N : Nest}
    (hN : N.valid) (hI : N.outer.flat ⊆ d.I) {f : Fld N.middle.inside → Curve}
    (hf : atOpening N d.k d.word f)
    (hcons : ∀ᵐ h ∂gffLaw hWin u, d.edge (G h) N.inner = f (restrictField N.middle.inside h)) :
    Equivalent (d.localLaw u G N) (d.reference N) ∧
      Recovers (d.reference N) Prod.snd Prod.fst := by
  refine ⟨?_, reference_recovers d hN hf⟩
  have hR := measurable_restrict_middle hN
  have hF : Measurable fun φ : Fld N.middle.inside => (f φ, φ) := hf.1.prodMk measurable_id
  have e1 : d.localLaw u G N =
      ((gffLaw hWin u).map (restrictField N.middle.inside)).map fun φ => (f φ, φ) := by
    unfold RootData.localLaw
    rw [Measure.map_map hF hR]
    refine Measure.map_congr ?_
    filter_upwards [hcons] with h hh
    simp only [Function.comp_apply, hh]
  have e2 : d.reference N =
      ((d.word.field d.k).map (restrictField N.middle.inside)).map fun φ => (f φ, φ) := by
    unfold RootData.reference
    rw [← paired_snd hd.1.1 (word_ready hd).1, Measure.map_map hR measurable_snd,
      Measure.map_map hF (hR.comp measurable_snd)]
    refine Measure.map_congr ?_
    filter_upwards [hf.2] with x hx
    simp only [Function.comp_apply, hx]
  rw [e1, e2]
  exact N25_2.equivalent_map hF (field_equivalent hd hN hI)

/-- The remaining construction of clause one: a measurable graph with the trace a.e., the
kernel at record stops, and on every nest the edge equal a.e. to an opening graph. -/
def Core (d : RootData) (u : ℂ → ℝ) : Prop :=
  ∃ G : HField → Stage, Measurable G ∧ (∀ᵐ h ∂gffLaw hWin u, d.trace (G h)) ∧ d.kernel u G ∧
    ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
      ∀ᵐ h ∂gffLaw hWin u, d.edge (G h) N.inner = f (restrictField N.middle.inside h)

/-- **Clause one of 37.3 from the core.** -/
theorem G1_of_core {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) (hC : Core d u) :
    d.graph u (d.version u) := by
  obtain ⟨G, hGm, htr, hker, hcons⟩ := hC
  have hG : d.graph u G := ⟨hGm, htr, hker, fun N hN hI => by
    obtain ⟨f, hf, hfc⟩ := hcons N hN hI
    exact local_of hd hN hI hf hfc⟩
  exact Classical.epsilon_spec (p := d.graph u) ⟨G, hG⟩

end IGBlueprint.Lib.N37_3
