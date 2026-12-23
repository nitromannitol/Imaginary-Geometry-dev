import IGBlueprint.Lib.N11_4TfgDefs
import IGBlueprint.Lib.N11_4AvgCap
import IGBlueprint.Lib.N11_4ArwNrm

/-! # Node 11.4, the middle comparison: the part of the half plane which three gates cut off

`cut g`: the closed lower half plane with the three arcs `g i '' transverse`. Each arc has both ends on the line and only one of them can be removed
by taking away a point, so `cut g` stays connected without any one point (`cut_punct`); it is locally connected (`cut_loc`). So the component `commOf g`
has a chart from `0` to a corner of the first gate, and every such chart is injective on the closed half plane (`exists_chart`, `chart_inj`). The chart may be
scaled at an inner point (`exists_normal`). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N11_4Arw (NormalI normalI_unique)

/-- The closed lower half plane with the three arcs. -/
def cut (g : Fin 3 → Gate) : Set Sph := halfᶜ ∪ ⋃ i, g i '' transverse

theorem cut_compl (g : Fin 3 → Gate) : (cut g)ᶜ = half \ ⋃ i, g i '' transverse := by
  rw [cut, compl_union, compl_compl, sdiff_eq]

theorem trans_eq : transverse = (fun s : ℝ => (s : ℂ) * Complex.I) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨⟨-, h⟩, h0⟩
    exact ⟨z.im, h, Complex.ext (by simp [h0]) (by simp)⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨by simp, by simpa using hs⟩, by simp⟩

theorem trans_sub : transverse ⊆ withRails := fun _ h => h.1

theorem trans_convex : Convex ℝ transverse := by
  have : transverse = {z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | z.im ≤ 1} ∩ {z : ℂ | z.re = 0} := by
    ext z; constructor
    · rintro ⟨⟨-, h1, h2⟩, h⟩; exact ⟨⟨h1, h2⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h : z.re = 0 := h
      exact ⟨⟨by rw [h]; norm_num, h1, h2⟩, h⟩
  rw [this]
  exact ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le 1)).inter (convex_hyperplane (f := Complex.reLm.toFun) Complex.reLm.isLinear 0)

theorem trans_compact : IsCompact transverse := by
  rw [trans_eq]
  exact isCompact_Icc.image (by fun_prop)

theorem arc_compact {g : Gate} (hg : ContinuousOn g withRails) : IsCompact (g '' transverse) :=
  trans_compact.image_of_continuousOn (hg.mono trans_sub)

theorem closed_cut {g : Fin 3 → Gate} (hg : ∀ i, ContinuousOn (g i) withRails) : IsClosed (cut g) :=
  N17_2Far.isOpen_half.isClosed_compl.union (isClosed_iUnion_of_finite fun i => (arc_compact (hg i)).isClosed)

/-! ### The arcs -/

variable {g : Fin 3 → Gate}

theorem pt_off (y : ℝ) : realPt y ∉ half := by
  rintro ⟨w, hw, e⟩
  have h : w = y := OnePoint.coe_injective e
  rw [h] at hw
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((y : ℝ) : ℂ).im from hw))

theorem corner {s : ℝ} (hs : s = 0 ∨ s = 1) : (s : ℂ) * Complex.I ∈ withRails \ rect := by
  refine ⟨⟨by simp, ?_⟩, fun k => ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · have := k.2
    rcases hs with rfl | rfl <;> simp at this

theorem corner_off (C : Cross3 g) (i : Fin 3) {s : ℝ} (hs : s = 0 ∨ s = 1) : g i ((s : ℂ) * Complex.I) ∉ half := by
  obtain ⟨t, y, -, e⟩ := C.rails i _ (corner hs)
  rw [e]; exact pt_off y

/-- A point of an arc other than `p` is joined to an end of the arc without `p`. -/
theorem arc_reach (C : Cross3 g) (i : Fin 3) (p : Sph) : Reach p (g i '' transverse) := by
  rintro _ ⟨w, hw, rfl⟩ hne
  rw [trans_eq] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  let σ : ℝ → Sph := fun r => g i ((r : ℂ) * Complex.I)
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * Complex.I ∈ transverse := fun r hr => by rw [trans_eq]; exact ⟨r, hr, rfl⟩
  have cσ : ContinuousOn σ (Icc 0 1) := (C.cont i).comp (by fun_prop) fun r hr => trans_sub (hm r hr)
  have iσ : InjOn σ (Icc 0 1) := fun a ha b hb e => by
    have h := C.inj i (trans_sub (hm a ha)) (trans_sub (hm b hb)) e
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  have key : ∀ S : Set ℝ, S ⊆ Icc 0 1 → IsPreconnected S → s ∈ S → (∃ r ∈ S, r = 0 ∨ r = 1) → (∀ r ∈ S, σ r ≠ p) →
      ∃ C' ⊆ (g i '' transverse) \ {p}, IsPreconnected C' ∧ σ s ∈ C' ∧ (C' \ half).Nonempty := by
    rintro S hS hc hs' ⟨r, hr, h01⟩ hp
    refine ⟨σ '' S, ?_, hc.image _ (cσ.mono hS), mem_image_of_mem _ hs', σ r, mem_image_of_mem _ hr, corner_off C i h01⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨mem_image_of_mem _ (hm r (hS hr)), hp r hr⟩
  by_cases hp : ∃ r ∈ Icc (0 : ℝ) 1, σ r = p
  · obtain ⟨r₀, hr₀, rfl⟩ := hp
    have hsr : s ≠ r₀ := fun e => hne (by rw [e])
    rcases hsr.lt_or_gt with h | h
    · exact key (Icc 0 s) (Icc_subset_Icc_right hs.2) isPreconnected_Icc ⟨hs.1, le_rfl⟩ ⟨0, ⟨le_rfl, hs.1⟩, Or.inl rfl⟩ fun r hr e =>
        absurd (iσ ⟨hr.1, hr.2.trans hs.2⟩ hr₀ e) (hr.2.trans_lt h).ne
    · exact key (Icc s 1) (Icc_subset_Icc_left hs.1) isPreconnected_Icc ⟨le_rfl, hs.2⟩ ⟨1, ⟨hs.2, le_rfl⟩, Or.inr rfl⟩ fun r hr e =>
        absurd (iσ ⟨hs.1.trans hr.1, hr.2⟩ hr₀ e) (h.trans_le hr.1).ne'
  · push Not at hp
    exact key (Icc 0 1) Subset.rfl isPreconnected_Icc hs ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩ hp

/-- **The cut without one point of the closed half plane is connected.** -/
theorem cut_punct (C : Cross3 g) {p : Sph} (hp : p ∈ closure half) : IsPreconnected (cut g \ {p}) := by
  refine punctured_preconnected (fun h => ?_) _ fun i => arc_reach C i p
  obtain ⟨q, ⟨y, hy, rfl⟩, w, hw, e⟩ := mem_closure_iff.1 hp _
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)) h
  obtain rfl := OnePoint.coe_injective e
  exact lt_asymm (show w.im < 0 from hy) hw

theorem cut_conn (C : Cross3 g) : IsConnected (cut g) := by
  refine ⟨⟨pole, Or.inl N17_2Comp.pole_not_mem_half⟩, ?_⟩
  have hb : g 0 ⟨-2, 1/2⟩ ∈ commOf g := (C.left 0 _ (by constructor <;> norm_num [abs_lt])).2 (by norm_num)
  have h := connectedComponentIn_subset _ _ hb
  have h1 : g 0 ⟨-2, 1/2⟩ ∉ cut g := by rw [← mem_compl_iff, cut_compl]; exact h
  have h2 := cut_punct C (subset_closure h.1)
  rwa [sdiff_singleton_eq_self h1] at h2

theorem cut_loc (C : Cross3 g) : LocConn (cut g) := by
  have h : ∀ i, LocConn (g i '' transverse) := fun i =>
    N11_4FrD.locConn_convex_image trans_convex trans_compact ((C.cont i).mono trans_sub)
  have c : ∀ i, IsClosed (g i '' transverse) := fun i => (arc_compact (C.cont i)).isClosed
  have e : cut g = ((halfᶜ ∪ g 0 '' transverse) ∪ g 1 '' transverse) ∪ g 2 '' transverse := by
    ext p
    simp only [cut, mem_union, mem_iUnion, Fin.exists_fin_succ, or_assoc]
    simp
  have hh := N17_2Far.isOpen_half.isClosed_compl
  rw [e]
  exact HydroTrack.locConn_union ((hh.union (c 0)).union (c 1)) (c 2)
    (HydroTrack.locConn_union (hh.union (c 0)) (c 1) (HydroTrack.locConn_union hh (c 0) N15_3Acc.locConn_compl_half (h 0)) (h 1)) (h 2)

/-! ### The common part -/

theorem base_mem (C : Cross3 g) : g 0 ⟨-2, 1/2⟩ ∈ commOf g :=
  (C.left 0 _ (by constructor <;> norm_num [abs_lt])).2 (by norm_num)

theorem comm_sub : commOf g ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset

theorem comm_comp (C : Cross3 g) : IsComp (cut g)ᶜ (commOf g) :=
  ⟨_, by rw [cut_compl]; exact connectedComponentIn_subset _ _ (base_mem C), by rw [cut_compl]; rfl⟩

/-- The corner of the first gate. -/
def tail (g : Fin 3 → Gate) : Sph := g 0 0

theorem tail_eq (C : Cross3 g) : ∃ y : ℝ, y ≠ 0 ∧ tail g = realPt y := by
  obtain ⟨t, y, hy, e⟩ := C.rails 0 0 (by simpa using corner (s := 0) (Or.inl rfl))
  refine ⟨y, ?_, e⟩
  rintro rfl
  have h : 0 < t.sign * (0 : ℝ) := hy
  simp at h

theorem tail_mem (C : Cross3 g) : tail g ∈ closure (commOf g) := by
  have h1 : ContinuousWithinAt (g 0) {z ∈ rect | z.re < 0} 0 :=
    ((C.cont 0) 0 ⟨by simp, by simp⟩).mono fun z hz => ⟨hz.1.1, Ioo_subset_Icc_self hz.1.2⟩
  refine h1.mem_closure ?_ fun z hz => (C.left 0 z hz.1).2 hz.2
  have h2 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ((-1 + Complex.I) / 2)) atTop (𝓝 (((0 : ℝ) : ℂ) * ((-1 + Complex.I) / 2))) :=
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rw [Complex.ofReal_zero, zero_mul] at h2
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  set e : ℝ := 1 / ((n : ℝ) + 1)
  have er : ((e : ℂ) * ((-1 + Complex.I) / 2)).re = -e / 2 := by rw [Complex.re_ofReal_mul]; simp; ring
  have ei : ((e : ℂ) * ((-1 + Complex.I) / 2)).im = e / 2 := by rw [Complex.im_ofReal_mul]; simp; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [er, abs_lt]; constructor <;> linarith
  · rw [ei]; linarith
  · rw [ei]; linarith
  · rw [er]; linarith

theorem zero_off : pt 0 ∉ half := by simpa [realPt] using pt_off 0

/-- A chart of the common part with boundary ends is injective on the closed half plane. -/
theorem chart_inj (C : Cross3 g) {f : SphereMap} {a b : Sph} (hf : ChordChart f (commOf g) a b) (hb : b ∉ half) : InjOn f (closure half) := by
  have hpp : pole ∉ commOf g := fun h => N17_2Comp.pole_not_mem_half (comm_sub h)
  have hcl : ∀ u ∈ closure half, f u ∈ closure half := fun u hu => closure_mono comm_sub ((N77_3Fin.closure_eq hf.1) ▸ mem_image_of_mem _ hu)
  intro u hu v hv e
  by_cases h : f u ∈ commOf g
  · have h1 : ∀ w ∈ closure half, f w ∈ commOf g → w ∈ half := fun w hw k =>
      by_contra fun k' => N77_3Fin.chart_out hpp hf (fun h => hb (comm_sub h)) hw k' k
    exact hf.1.1.2.2.1.injOn (h1 u hu h) (h1 v hv (e ▸ h)) e
  · by_cases h2 : f u ∈ cut g
    · exact preimage_unique (closed_cut C.cont) (comm_comp C) hf.1 h2 (cut_punct C (hcl u hu)) hu hv rfl e.symm
    · -- a point of the closure of a component off the cut is in the component
      exfalso
      have h3 : f u ∈ closure (commOf g) := (N77_3Fin.closure_eq hf.1) ▸ mem_image_of_mem _ hu
      have hO : IsOpen (connectedComponentIn (cut g)ᶜ (f u)) := (closed_cut C.cont).isOpen_compl.connectedComponentIn
      obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h3 _ hO (mem_connectedComponentIn h2)
      have hq' : q ∈ connectedComponentIn (cut g)ᶜ (g 0 ⟨-2, 1/2⟩) := by rw [cut_compl]; exact hq'
      apply h
      have h4 := (connectedComponentIn_eq hq).trans (connectedComponentIn_eq hq').symm
      have h5 : f u ∈ connectedComponentIn (cut g)ᶜ (g 0 ⟨-2, 1/2⟩) := h4 ▸ mem_connectedComponentIn h2
      rw [cut_compl] at h5; exact h5

/-- **A chart scaled at the inner point `u`.** -/
theorem exists_normal (C : Cross3 g) {u : ℂ} (hu : pt u ∈ commOf g) :
    ∃ f, NormalI (commOf g) u (pt 0) (tail g) f := by
  obtain ⟨y, hy, ey⟩ := tail_eq C
  have hto : tail g ∉ half := ey ▸ pt_off y
  obtain ⟨f, hf⟩ := N77_3Fin.exists_chordChart (closed_cut C.cont).isCompact (cut_conn C)
    ⟨pt 0, Or.inl zero_off, pole, Or.inl N17_2Comp.pole_not_mem_half, OnePoint.coe_ne_infty 0⟩ (cut_loc C) (comm_comp C)
    ⟨C.zero, fun h => zero_off (comm_sub h)⟩ ⟨tail_mem C, fun h => hto (comm_sub h)⟩
    (fun e => hy (Complex.ofReal_injective (OnePoint.coe_injective (ey.symm.trans e.symm : realPt y = pt ((0 : ℝ) : ℂ)))))
  obtain ⟨_, ⟨z, hz, rfl⟩, hzu⟩ := hf.1.1.2.2.1.surjOn hu
  have hz : 0 < z.im := hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hz; simp at hz
  have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  refine ⟨f ∘ dilation ‖z‖, (N16_1Fin.mob_dilation hn).pre hf.1, ?_, hf.2.2, ((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_, ?_⟩
  · show f (pt (((‖z‖ : ℝ) : ℂ) * 0)) = pt 0
    rw [mul_zero]; exact hf.2.1
  · rw [Complex.im_ofReal_mul]; positivity
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
  · show f (pt (((‖z‖ : ℝ) : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z))) = pt u
    rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hn', one_mul]; exact hzu

/-- Two such charts agree on the closed half plane. -/
theorem normal_unique (C : Cross3 g) {u : ℂ} {f f' : SphereMap} (hf : NormalI (commOf g) u (pt 0) (tail g) f)
    (hf' : NormalI (commOf g) u (pt 0) (tail g) f') : EqOn f f' (closure half) := by
  obtain ⟨y, hy, ey⟩ := tail_eq C
  have hi := chart_inj C (f := f) ⟨hf.1, hf.2.1, hf.2.2.1⟩ (ey ▸ pt_off y)
  have l0 := localAt_of_unique hf.1 zero_mem_closure_half fun v hv e => hi hv zero_mem_closure_half e
  have l1 := localAt_of_unique hf.1 pole_mem_closure_half fun v hv e => hi hv pole_mem_closure_half e
  rw [hf.2.1] at l0
  rw [hf.2.2.1] at l1
  exact normalI_unique comm_sub hf hf' l0 l1

end IGBlueprint.Lib.N11_4Tfb
