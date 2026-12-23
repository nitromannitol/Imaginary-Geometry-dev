import IGBlueprint.Lib.Stm32_2
import IGBlueprint.Lib.N32_2FinDefs
import IGBlueprint.Lib.N32_1Fin
import IGBlueprint.Lib.N31_7FinFork
import IGBlueprint.Lib.N31_7FinPair

/-!
# Node 32.2: the assembly from the steps

`full_of`: deterministic, the contour through a countable set of seeds. `Full.realizes`: the frozen `Contour.realizes` for a list
of seeds. `good_ae`: almost surely the contour exists for every countable set. `n32_2_asm`: the frozen statement of 32.2 from the
steps of `N32_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_2Fin (Nets)
open IGBlueprint.Lib.N29_11Fin (sd_r)
open IGBlueprint.Lib.N31_7Fin (Fork tr path_ends)

section Det

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v : ℂ} {T : ℂ → ℝ} {η : ℝ → ℂ}

/-- The walk is in the traces of the four rays. -/
theorem wlk_sub (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    (wlk e e' u v).finiteTrace ⊆ (tr (pth e u) u ∪ tr (pth e v) v) ∪ (tr (pth e' v) v ∪ tr (pth e' u) u) := by
  obtain ⟨-, -, a1, a2, -⟩ := path_ends (W.ridge hu) (W.ridge hv) huv (W.neL u hu v hv huv) (W.neL v hv u hu huv.symm)
    (W.mL u hu v hv)
  obtain ⟨-, b1, -, b2, -⟩ := path_ends (W.sw.ridge hv) (W.sw.ridge hu) huv.symm (W.neR v hv u hu huv.symm)
    (W.neR u hu v hv huv) (W.mR v hv u hu)
  unfold wlk Curve.finiteTrace
  rw [N7_3Fin.trace_join (a1.trans b1.symm), preimage_union]
  exact union_subset_union a2 b2

theorem zero_mem_dy : (0 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 0, 0, by simp⟩

/-- A path which tends to infinity at both ends is a closed map. -/
theorem closed_map (hc : Continuous η) (hb : Tendsto η atBot (Bornology.cobounded ℂ))
    (ht : Tendsto η atTop (Bornology.cobounded ℂ)) : IsClosedMap η := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩).isClosedMap
  rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact (α := ℂ)]
  exact hb.sup ht

theorem tendsto_pole {l : Filter ℝ} (h : Tendsto η l (Bornology.cobounded ℂ)) : Tendsto (pt ∘ η) l (𝓝 pole) := by
  have h1 : Tendsto (fun z : ℂ => (z : OnePoint ℂ)) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact h1.comp h

/-- **The contour through a countable set of seeds.** -/
theorem full_of (h1 : GapStep) (h2 : LineStep) (h3 : FillStep) (h4 : ClockStep) (W : World k e e' S)
    (hS : dyadicSeeds ⊤ ⊆ S) (hSc : S.Countable) (nL : Nets (pth e)) (nR : Nets (pth e'))
    (hF : ∀ v ∈ S, Fork (pth e v) (pth e)) (h0 : ∀ u ∈ S, volume (tr (pth e u) u) = 0)
    (h0' : ∀ u ∈ S, volume (tr (pth e' u) u) = 0) (hA : volume (closure {u ∈ dyadicSeeds ⊤ | Lt e u 0}) = ⊤)
    (hA' : volume (closure {u ∈ dyadicSeeds ⊤ | Lt e 0 u}) = ⊤) : ∃ c T, Full e e' S c T := by
  have z0 : (0 : ℂ) ∈ S := hS zero_mem_dy
  have hd : Dense S := dense_dy.mono hS
  obtain ⟨T, η, hT⟩ := h2 S (Lt e) hSc ⟨0, z0⟩ (fun u hu v hv => antiStep k e e' S W u hu v hv) (fun u _ h => h.1 rfl)
    (transStep k e e' S W) (fun u hu v hv => betweenStep k e e' S W S Subset.rfl hd u hu v hv)
    (fun v hv => by
      obtain ⟨u, hu, w, hw, -, -, h5, h6⟩ := farStep k e e' S W S Subset.rfl hd v hv 0
      exact ⟨u, hu, w, hw, h5, h6⟩)
    (boundStep k e e' S W) (h1 k e e' S W hS nL hF)
  have hf := h3 k e e' S W hS nL nR T η hT
  have hcl := closed_map hT.cont hf.bot hf.top
  have hnull : volume {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} = 0 := by
    have h5 : {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} ⊆ ⋃ u ∈ S, (tr (pth e u) u ∪ tr (pth e' u) u) := by
      rintro p ⟨s, t, hst, rfl, h6⟩
      obtain ⟨u, hu, v, hv, h7, h8⟩ := hf.twice s t hst h6.symm
      rcases wlk_sub W hu hv h7.1 h8 with (h | h) | (h | h)
      · exact mem_iUnion₂.2 ⟨u, hu, Or.inl h⟩
      · exact mem_iUnion₂.2 ⟨v, hv, Or.inl h⟩
      · exact mem_iUnion₂.2 ⟨v, hv, Or.inr h⟩
      · exact mem_iUnion₂.2 ⟨u, hu, Or.inr h⟩
    exact measure_mono_null h5 ((measure_biUnion_null_iff hSc).2 fun u hu => measure_union_null (h0 u hu) (h0' u hu))
  obtain ⟨G, hG0, hG⟩ := h4 η hT.cont hf.solid hnull (T 0)
    (top_unique (hA ▸ measure_mono (closure_minimal (by
      rintro u ⟨hu, h⟩
      exact ⟨T u, ((hT.lt u (hS hu) 0 z0).1 h).le, hT.val u (hS hu)⟩) (hcl _ isClosed_Iic))))
    (top_unique (hA' ▸ measure_mono (closure_minimal (by
      rintro u ⟨hu, h⟩
      exact ⟨T u, ((hT.lt 0 z0 u (hS hu)).1 h).le, hT.val u (hS hu)⟩) (hcl _ isClosed_Ici))))
  have him : ∀ s t, (η ∘ G.symm) '' Icc s t = η '' Icc (G.symm s) (G.symm t) := fun s t => by
    rw [image_comp, OrderIso.image_Icc]
  refine ⟨⟨η ∘ G.symm⟩, G ∘ T, ⟨hT.cont.comp G.symm.continuous, ?_, fun u hu v hv => ?_, fun u hu => ?_⟩,
    ⟨⟨hT.cont.comp G.symm.continuous, tendsto_pole (hf.bot.comp G.symm.tendsto_atBot),
      tendsto_pole (hf.top.comp G.symm.tendsto_atTop)⟩, hf.surj.comp G.symm.surjective, fun s t hst => ?_⟩, hG0,
    fun u hu t ht => ?_, fun u hu v hv h => ?_⟩
  · rw [image_comp]
    exact G.surjective.denseRange.dense_image G.continuous hT.dense
  · exact (hT.lt u hu v hv).trans G.lt_iff_lt.symm
  · show η (G.symm (G (T u))) = u
    rw [G.symm_apply_apply]; exact hT.val u hu
  · show volume ((η ∘ G.symm) '' Icc s t) = _
    rw [him, hG _ _ (G.symm.monotone hst), G.apply_symm_apply, G.apply_symm_apply]
  · show t = G (T u)
    rw [← hf.once u hu _ ht, G.apply_symm_apply]
  · show Cell _ ((η ∘ G.symm) '' Icc (G (T u)) (G (T v)))
    rw [him, G.symm_apply_apply, G.symm_apply_apply]
    exact hf.cell u hu v hv h

/-- **The frozen `Contour.realizes`.** -/
theorem Full.realizes {c : Contour} {z : ℕ → ℂ} {L R : ℕ → Ray} {J J' : ℕ → ℤ} (h : Full e e' S c T) (hE : ExtStep)
    (W : World k e e' S) (hz : distinctDense z) (hrS : range z ⊆ S)
    (z0 : (0 : ℂ) ∈ S) (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence)
    (hR : ∀ i, R i = ((e' (z i)).addIndex (J' i)).sequence) : c.realizes k z L R := by
  have hm : ∀ i, z i ∈ S := fun i => hrS (mem_range_self i)
  have thr : ∀ u ∈ S, c.η ⁻¹' {u} = {T u} := fun u hu => by
    ext t
    exact ⟨fun ht => h.once u hu t ht, fun ht => by rw [mem_singleton_iff.1 ht]; exact h.thru.val u hu⟩
  have thr' : ∀ u ∈ S, c.through u = T u := fun u hu => by unfold Contour.through; rw [thr u hu, csInf_singleton]
  have hd : DenseRange fun i => T (z i) := by
    refine dense_iff_inter_open.2 fun O hO ⟨a, ha⟩ => ?_
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO a ha
    obtain ⟨_, ⟨u, hu, rfl⟩, h1⟩ := h.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show a - ε < a by linarith))
    obtain ⟨_, ⟨v, hv, rfl⟩, h2⟩ := h.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show a < a + ε by linarith))
    obtain ⟨_, ⟨i, rfl⟩, h3, h4⟩ := betweenStep k e e' S W (range z) hrS hz.1 u hu v hv
      ((h.thru.lt u hu v hv).2 (h1.2.trans h2.1))
    refine ⟨T (z i), hεO ?_, i, rfl⟩
    have h5 := (h.thru.lt u hu _ (hm i)).1 h3
    have h6 := (h.thru.lt _ (hm i) v hv).1 h4
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h2.2]
  have hord : c.ordered z (fun i j => Lt e (z i) (z j)) := by
    refine ⟨h.thru.cont, fun i => T (z i), hd, fun i j hij => ?_, fun i j => h.thru.lt _ (hm i) _ (hm j),
      fun i => h.thru.val _ (hm i)⟩
    have h1 := congrArg c.η hij
    simp only [h.thru.val _ (hm _)] at h1
    exact hz.2 h1
  unfold Contour.realizes
  rw [leftOrder_eq shiftStep W hz.2 hrS hL]
  refine ⟨h.area, (thr' 0 z0).trans h.zero, hE c z _ h.area.2.2 hord, fun i => ?_, fun i j hij => ?_⟩
  · show c.η ⁻¹' {z i} = {c.through (z i)}
    rw [thr _ (hm i), thr' _ (hm i)]
  · have hw : walkAround z L R i j = wlk e e' (z i) (z j) := by
      unfold walkAround treeJoin branches planeBranch wlk
      rw [hL i, hL j, hR i, hR j, (W.nL _ (hm i)).limitPath, (W.nL _ (hm j)).limitPath, (W.nR _ (hm i)).limitPath,
        (W.nR _ (hm j)).limitPath]
    unfold Contour.markedImage Contour.interval
    rw [hw, thr' _ (hm i), thr' _ (hm j)]
    exact h.cell _ (hm i) _ (hm j) hij

end Det

section Prob

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The rays do not depend on the representative of the field modulo the period. -/
theorem rays_rep (hk : flowing k) (θ : ℝ) (h : PlaneField) : rays F θ (reduceField (sd k).r h).rep = rays F θ h := by
  have hr := N21_2.seed_r_pos (good hk)
  funext u
  show F _ = F _
  congr 1
  obtain ⟨m, hm⟩ := rep_reduce_ex hr h
  rw [hm]
  have h1 : moveField (⊤ : Window) u (θ * (sd k).σ) (shift h (m * (sd k).r)) =
      shift (moveField ⊤ u (θ * (sd k).σ) h) (m * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top u), moveField_apply (maps_top u), N25_2Pin.shift_apply, mass_bk]
    ring
  show reduceField _ _ = reduceField _ _
  rw [h1, reduce_shift_int]

theorem reduce_law (hk : flowing k) : (plaw (sd k)).map (reduceField (sd k).r) = wpField (sd k).r := by
  have hr := N21_2.seed_r_pos (good hk)
  have h0 := N28_3.plane_background_law (good hk)
  unfold plaw
  rw [h0, Measure.map_map (N21_2.measurable_reduce _) (N21_2.measurable_rep hr)]
  have h3 : reduceField (U := ⊤) (sd k).r ∘ ModField.rep = id := funext fun H => N21_2.reduce_rep hr H
  rw [h3, Measure.map_id]

theorem rep_law (hk : flowing k) : (plaw (sd k)).map (fun h => (reduceField (sd k).r h).rep) = plaw (sd k) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 := Measure.map_map (μ := plaw (sd k)) (N21_2.measurable_rep hr) (N21_2.measurable_reduce (sd k).r)
  rw [reduce_law hk] at h1
  exact h1.symm.trans (N28_3.plane_background_law (good hk)).symm

/-- Almost surely the contour exists. -/
theorem good_ae (h1 : GapStep) (h2 : LineStep) (h3 : FillStep) (h4 : ClockStep) (h5 : NullStep) (h6 : AreaStep)
    (hk : flowing k) (hF : PlaneVersion (sd k) F) {S : Set ℂ} (hS : dyadicSeeds ⊤ ⊆ S) (hSc : S.Countable) :
    ∀ᵐ h ∂plaw (sd k), World k (rays F (π / 2) h) (rays F (-π / 2) h) S ∧
      ∃ c T, Full (rays F (π / 2) h) (rays F (-π / 2) h) S c T := by
  filter_upwards [worldStep hk hF S hSc, netsStep hk hF (π / 2), netsStep hk hF (-π / 2),
    (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (π / 2) u, (ae_ball_iff hSc).2 fun u _ => h5 hk hF (π / 2) u,
    (ae_ball_iff hSc).2 fun u _ => h5 hk hF (-π / 2) u, h6 hk hF] with h W nL nR hf n1 n2 ha
  exact ⟨W, full_of h1 h2 h3 h4 W hS hSc nL nR hf n1 n2 ha.1 ha.2⟩

open scoped Classical in
/-- The order code of the dyadic points. -/
def ordc (F : WPField (sd k).r → PlaneRay) (q : ℕ → ℂ) (h : PlaneField) (i j : ℕ) : Bool :=
  decide (Lt (rays F (π / 2) h) (q i) (q j))

open scoped Classical in
/-- **One function of the field for all lists of seeds.** -/
theorem exists_version (h1 : GapStep) (h2 : LineStep) (h3 : FillStep) (h4 : ClockStep) (h5 : NullStep) (h6 : AreaStep)
    (h7 : OrderStep) (h8 : ReadStep) (h9 : ExtStep) (hk : flowing k) : ∃ G : WPField (sd k).r → Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : SeedList) (h : Ω → PlaneField) (L R : Ω → Tree),
        WholeTrees k P z h L R → ∀ᵐ x ∂P, (G (reduceField (sd k).r (h x))).realizes k z (L x) (R x) := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hr := N21_2.seed_r_pos (good hk)
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  have hqm : ∀ i, q i ∈ dyadicSeeds ⊤ := fun i => by
    have : q i ∈ N31_2Fin.dy := hq ▸ mem_range_self i
    exact this
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact zero_mem_dy
  obtain ⟨Θ, hΘ, hread⟩ := h8 q i₀
  -- the curve read from a contour through a larger set of seeds
  have read : ∀ {S : Set ℂ} {h : PlaneField} {c : Contour} {T : ℂ → ℝ}, dyadicSeeds ⊤ ⊆ S →
      World k (rays F (π / 2) h) (rays F (-π / 2) h) S → Full (rays F (π / 2) h) (rays F (-π / 2) h) S c T →
      Θ (ordc F q h) = c.η := fun {S h c T} hS W hc => by
    refine hread _ c (fun i => T (q i)) hc.thru.cont hc.area.2.2 ?_ (fun i j => ?_) (fun i => hc.thru.val _ (hS (hqm i))) ?_
    · refine dense_iff_inter_open.2 fun O hO ⟨a, ha⟩ => ?_
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO a ha
      obtain ⟨_, ⟨u, hu, rfl⟩, k1⟩ := hc.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show a - ε < a by linarith))
      obtain ⟨_, ⟨v, hv, rfl⟩, k2⟩ := hc.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show a < a + ε by linarith))
      obtain ⟨w, hw, k3, k4⟩ := betweenStep k _ _ S W (dyadicSeeds ⊤) hS dense_dy u hu v hv
        ((hc.thru.lt u hu v hv).2 (k1.2.trans k2.1))
      obtain ⟨i, rfl⟩ : w ∈ range q := by rw [hq]; exact hw
      refine ⟨T (q i), hεO ?_, i, rfl⟩
      have k5 := (hc.thru.lt u hu _ (hS (hqm i))).1 k3
      have k6 := (hc.thru.lt _ (hS (hqm i)) v hv).1 k4
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [k1.1, k2.2]
    · unfold ordc
      rw [decide_eq_true_eq]
      exact hc.thru.lt _ (hS (hqm i)) _ (hS (hqm j))
    · show T (q i₀) = 0
      rw [hi₀]; exact hc.zero
  -- a measurable version of the code
  choose B hBm hB using fun i j => (h7 hk hF (q i) (hqm i) (q j) (hqm j))
  let g : PlaneField → ℕ → ℕ → Bool := fun h i j => decide (h ∈ B i j)
  have hg : Measurable g := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
    measurable_to_bool (by
      have : (fun h => decide (h ∈ B i j)) ⁻¹' {true} = B i j := by ext h; simp
      rw [this]; exact hBm i j)
  have hgc : ∀ᵐ h ∂plaw (sd k), g h = ordc F q h := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hB i j] with h hh
    funext i j
    exact decide_eq_decide.2 (iff_of_eq (hh i j).symm)
  -- a measurable set of good fields
  have hgood := (good_ae h1 h2 h3 h4 h5 h6 hk hF Subset.rfl N31_2Fin.dy_countable).and hgc
  obtain ⟨A, hAs, hAm, hA0⟩ : ∃ A : Set PlaneField, (∀ h ∈ A, Continuous (Θ (g h)) ∧ g h = ordc F q h) ∧ MeasurableSet A ∧
      ∀ᵐ h ∂plaw (sd k), h ∈ A := by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    refine ⟨Nᶜ, fun h hh => ?_, hNm.compl, measure_eq_zero_iff_ae_notMem.1 hN0⟩
    obtain ⟨⟨W, c, T, hc⟩, h10⟩ := not_not.1 fun h' => hh (hN h')
    refine ⟨?_, h10⟩
    rw [h10, read Subset.rfl W hc]
    exact hc.thru.cont
  let G : WPField (sd k).r → Contour := fun y => ⟨if y.rep ∈ A then Θ (g y.rep) else fun _ => 0⟩
  have hGc : ∀ y, Continuous (G y).η := fun y => by
    show Continuous (if y.rep ∈ A then Θ (g y.rep) else fun _ => 0)
    split_ifs with h10
    · exact (hAs _ h10).1
    · exact continuous_const
  have hGm : Measurable G := by
    refine measurable_comap_iff.2 (Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) ?_)
    · have h10 : (fun y : WPField (sd k).r => (G y).η t) = fun y => if y.rep ∈ A then Θ (g y.rep) t else 0 := by
        funext y
        show (if y.rep ∈ A then Θ (g y.rep) else fun _ => 0) t = _
        split_ifs <;> rfl
      rw [h10]
      exact Measurable.ite (N21_2.measurable_rep hr hAm) ((hΘ t).comp (hg.comp (N21_2.measurable_rep hr)))
        measurable_const
    · simp only [hGc, decide_true]
      exact measurable_const
  refine ⟨G, hGm, fun {Ω} _ P z h L R ⟨hz, hl, hr'⟩ => ?_⟩
  have hl' : SameField (.plane (sd k).r) k P z (fun _ => π / 2) h L := by rw [sd_r hk]; exact hl
  have hr2 : SameField (.plane (sd k).r) k P z (fun _ => -π / 2) h R := by rw [sd_r hk]; exact hr'
  have hh := hl'.2.2.2.1
  have hh' : P.map h = plaw (sd k) := hh.2
  have a1 := good_ae h1 h2 h3 h4 h5 h6 hk hF (S := range z ∪ dyadicSeeds ⊤) subset_union_right
    ((countable_range z).union N31_2Fin.dy_countable)
  have a2 : ∀ᵐ y ∂plaw (sd k), (reduceField (sd k).r y).rep ∈ A := by
    have := hA0
    rw [← rep_law hk] at this
    exact ae_of_ae_map ((N21_2.measurable_rep hr).comp (N21_2.measurable_reduce _)).aemeasurable this
  have a3 := a1.and a2
  rw [← hh'] at a3
  filter_upwards [ae_of_ae_map hh.1 a3, ae_all_iff.2 fun i => sample_ray hk hF hh (hl'.2.2.2.2 i),
    ae_all_iff.2 fun i => sample_ray hk hF hh (hr2.2.2.2.2 i)] with x ⟨⟨W, c, T, hc⟩, hxA⟩ eL eR
  choose J hJ using eL
  choose J' hJ' using eR
  have h10 : G (reduceField (sd k).r (h x)) = c := by
    have h11 : (G (reduceField (sd k).r (h x))).η = c.η := by
      show (if _ then Θ (g _) else _) = _
      rw [ite_eq_left hxA, (hAs _ hxA).2]
      have h12 : ordc F q (reduceField (sd k).r (h x)).rep = ordc F q (h x) := by
        unfold ordc; rw [rays_rep hk]
      rw [h12, read subset_union_right W hc]
    calc G (reduceField (sd k).r (h x)) = ⟨(G (reduceField (sd k).r (h x))).η⟩ := rfl
      _ = ⟨c.η⟩ := by rw [h11]
      _ = c := rfl
  rw [h10]
  exact hc.realizes h9 W hz subset_union_left (Or.inr zero_mem_dy) hJ hJ'

/-- There are two families of rays over one field. -/
theorem exists_trees (hk : flowing k) : ∃ (z : SeedList) (L R : PlaneField → Tree),
    WholeTrees k (plaw (sd k)) z id L R := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  choose L _ hL _ using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  refine ⟨q, fun h i => L i h, fun h i => R i h, ⟨?_, hqi⟩, fam _ L hL, fam _ R hR⟩
  show Dense (range q)
  rw [hq]; exact dense_dy

/-- **The frozen statement of 32.2 from the steps.** -/
theorem n32_2_asm (h1 : GapStep) (h2 : LineStep) (h3 : FillStep) (h4 : ClockStep) (h5 : NullStep) (h6 : AreaStep)
    (h7 : OrderStep) (h8 : ReadStep) (h9 : ExtStep) (h10 : LawStep) : IGBlueprint.Lib.Stm.n32_2 := by
  intro k hk
  have key : ContourVersion k (planeContour k) := by
    refine Classical.epsilon_spec (p := ContourVersion k) ?_
    have h11 := exists_version h1 h2 h3 h4 h5 h6 h7 h8 h9 hk
    rw [sd_r hk] at h11
    exact h11
  refine ⟨key, ?_⟩
  obtain ⟨z, L, R, ht⟩ := exists_trees hk
  have h12 := key.2 (plaw (sd k)) z id L R ht
  have h13 : (plaw (sd k)).map (reduceField (period k)) = wpField (period k) := by
    have := reduce_law hk
    rw [sd_r hk] at this
    exact this
  unfold contourLaw
  rw [ae_map_iff key.1.aemeasurable h10, ← h13]
  refine (ae_map_iff (N21_2.measurable_reduce _).aemeasurable (key.1 h10)).2 ?_
  filter_upwards [h12] with y hy using ⟨hy.1, hy.2.1⟩

end Prob

end IGBlueprint.Lib.N32_2Fin
