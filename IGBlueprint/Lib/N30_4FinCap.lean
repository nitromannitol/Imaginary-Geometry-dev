import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.RepJoint
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N5_2Ready

/-!
# Node 30.4: one measurable cap graph for all words and radii

`capExists : CapExists`. For a legal word and a radius `R` the path up to the circle of radius `R` is read
from the field of the half-disc of radius `2R` (`recovers_cap`, node 27.4 with any radius). The law of
(cut path, patch of the field) is a Borel probability kernel in the word and the radius
(`probKernelOn_cap`): the cut path is jointly Borel in the radius and the path (`measurable_throughOuter`),
and the patch is jointly Borel in the radius and the field (`measurable_capPatch`). The σ-field of patches
is countably generated, by the code of `N2_3Patch`. So `RepJointKer.exists_joint_graph` gives one graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_4FinCap

open IGBlueprint IGBlueprint.Lib.N2_3

/-! ### The cut at the circle, jointly in the radius -/

theorem outer_anti {q R : ℝ} (h : q ≤ R) : outerCircle R ⊆ outerCircle q :=
  compl_subset_compl.2 (image_mono (Metric.ball_subset_ball h))

theorem mem_outer_of_forall {x : Sph} {R : ℝ} (h : ∀ q : ℚ, (q : ℝ) < R → x ∈ outerCircle q) :
    x ∈ outerCircle R := by
  rintro ⟨z, hz, rfl⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_ball_zero_iff.1 hz)
  exact h q h2 ⟨z, mem_ball_zero_iff.2 h1, rfl⟩

/-- The first time at the circle of radius `R` is the supremum of those at the smaller rational radii. -/
theorem firstTime_outer_le_iff (c : Curve) (R a : ℝ) : c.firstTime (outerCircle R) ≤ a ↔
    ∀ q : ℚ, (q : ℝ) < R → c.firstTime (outerCircle q) ≤ a := by
  have key : ∀ S : ℝ, c.firstTime (outerCircle S) ≤ a ↔
      1 ≤ a ∨ ∃ t : unitInterval, (t : ℝ) ≤ a ∧ c.rep t ∈ outerCircle S := fun S =>
    N37_3.firstTime_le_iff (N24_1Fin.isClosed_outer S) c a
  simp only [key]
  constructor
  · rintro (h | ⟨t, ht, hm⟩) q hq
    exacts [Or.inl h, Or.inr ⟨t, ht, outer_anti hq.le hm⟩]
  · intro h
    by_cases ha : 1 ≤ a
    · exact Or.inl ha
    refine Or.inr ?_
    let K : {q : ℚ // (q : ℝ) < R} → Set unitInterval := fun q =>
      {t | (t : ℝ) ≤ a ∧ c.rep t ∈ outerCircle (q.1 : ℝ)}
    have hK : ∀ q, IsClosed (K q) := fun q =>
      (isClosed_le continuous_subtype_val continuous_const).inter
        ((N24_1Fin.isClosed_outer _).preimage c.rep.continuous)
    obtain ⟨q₀, hq₀⟩ := exists_rat_lt R
    have : Nonempty {q : ℚ // (q : ℝ) < R} := ⟨⟨q₀, hq₀⟩⟩
    have hne : (⋂ q, K q).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K ?_
        (fun q => (h q.1 q.2).resolve_left ha) (fun q => (hK q).isCompact) hK
      intro p q
      rcases le_total p.1 q.1 with hpq | hpq
      · exact ⟨q, fun t ht => ⟨ht.1, outer_anti (Rat.cast_le.2 hpq) ht.2⟩, subset_rfl⟩
      · exact ⟨p, subset_rfl, fun t ht => ⟨ht.1, outer_anti (Rat.cast_le.2 hpq) ht.2⟩⟩
    obtain ⟨t, ht⟩ := hne
    rw [mem_iInter] at ht
    exact ⟨t, (ht ⟨q₀, hq₀⟩).1, mem_outer_of_forall fun q hq => (ht ⟨q, hq⟩).2⟩

theorem measurable_firstOuter :
    Measurable fun x : ℝ × Curve => x.2.firstTime (outerCircle x.1) := by
  refine measurable_of_Iic fun a => ?_
  have e : (fun x : ℝ × Curve => x.2.firstTime (outerCircle x.1)) ⁻¹' Iic a =
      ⋂ q : ℚ, ({x : ℝ × Curve | x.1 ≤ q} ∪ {x | x.2.firstTime (outerCircle q) ≤ a}) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_union, Set.mem_ofPred_eq]
    rw [firstTime_outer_le_iff]
    exact forall_congr' fun q => by rw [imp_iff_not_or, not_lt]
  rw [e]
  exact MeasurableSet.iInter fun q => (measurableSet_le measurable_fst measurable_const).union
    (measurableSet_le ((N37_3.measurable_firstTime (N24_1Fin.isClosed_outer _)).comp measurable_snd)
      measurable_const)

/-- **The cut at the circle is jointly Borel** in the radius and the path. -/
theorem measurable_throughOuter :
    Measurable fun x : ℝ × Curve => x.2.through (outerCircle x.1) :=
  CurveMeas.measurable_part.comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_firstOuter))

/-! ### The patch of a cap, jointly in the radius -/

theorem hCap_mono {r s : ℝ} (h : r ≤ s) : hCap r ≤ hCap s := fun _ hz =>
  interior_mono (inter_subset_inter_right _ (Metric.ball_subset_ball h)) hz

theorem measurable_hCap : Measurable hCap := by
  refine measurable_generateFrom ?_
  rintro _ ⟨A, -, rfl⟩
  refine IsLowerSet.ordConnected (fun r s hsr hr => ?_) |>.measurableSet
  obtain ⟨z, hzA, hz⟩ := hr
  exact ⟨z, hzA, fun h => hz (hCap_mono hsr h)⟩

theorem measurable_mkPatch (U : Window) : Measurable fun h : Fld U => (⟨U, h⟩ : Patch) := by
  refine measurable_patch_iff.2 ⟨measurable_const, fun φ => ?_⟩
  by_cases hφ : tsupport φ ⊆ points U
  · have e : (fun h : Fld U => (⟨U, h⟩ : Patch).read φ) = fun h => h (asTest U φ) :=
      funext fun h => ite_eq_left hφ
    rw [e]
    exact LQGMetric.measurable_distOn_apply _
  · have e : (fun h : Fld U => (⟨U, h⟩ : Patch).read φ) = fun _ => 0 := funext fun h => ite_eq_right hφ
    rw [e]
    exact measurable_const

/-- The patch of the field in the half-disc of radius `2R`. -/
def capPatch (R : ℝ) (h : HField) : Patch := ⟨hCap (2*R), restrictField (hCap (2*R)) h⟩

theorem capPatch_eq (R : ℝ) (h : HField) : resP ⟨hWin, h⟩ (hCap (2*R)) = capPatch R h := by
  have e : hWin ⊓ hCap (2*R) = hCap (2*R) := inf_eq_right.2 (N24_1Fin.hCap_le_hWin _)
  show (⟨hWin ⊓ hCap (2*R), restrictField (hWin ⊓ hCap (2*R)) h⟩ : Patch) = _
  rw [e, capPatch]

/-- **The patch of a cap is jointly Borel** in the radius and the field. -/
theorem measurable_capPatch : Measurable fun x : ℝ × HField => capPatch x.1 x.2 := by
  simp only [← capPatch_eq]
  exact measurable_resP.comp (((measurable_mkPatch hWin).comp measurable_snd).prodMk
    (measurable_hCap.comp (measurable_fst.const_mul 2)))

/-- The σ-field of patches is countably generated. -/
theorem countablyGenerated_patch : MeasurableSpace.CountablyGenerated Patch := by
  have e : MeasurableSpace.comap pcode (inferInstance : MeasurableSpace PCode) =
      (inferInstance : MeasurableSpace Patch) := by
    refine le_antisymm measurable_pcode.comap_le fun S hS => ?_
    refine ⟨pdec ⁻¹' S, measurable_pdec hS, ?_⟩
    rw [← preimage_comp, show pdec ∘ pcode = id from funext pdec_pcode, preimage_id]
  have := standardBorelSpace_pcode
  exact (congrArg (@MeasurableSpace.CountablyGenerated Patch) e).mp
    (MeasurableSpace.CountablyGenerated.comap pcode)

/-- A Borel function of the field in a fixed window is a Borel function of the patch. -/
theorem exists_patch_read {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {U : Window}
    {G : Fld U → Z} (hG : Measurable G) : ∃ g : Patch → Z, Measurable g ∧ ∀ h, g ⟨U, h⟩ = G h := by
  have hle : (inferInstance : MeasurableSpace (Fld U)) ≤
      MeasurableSpace.comap (fun h : Fld U => (⟨U, h⟩ : Patch)) inferInstance := by
    have h : @Measurable (Fld U) (Fld U)
        (MeasurableSpace.comap (fun h : Fld U => (⟨U, h⟩ : Patch)) inferInstance) _ id := by
      refine (@N2_3R.measurable_fld_iff U (Fld U) (MeasurableSpace.comap _ inferInstance) id).2
        fun φ => ?_
      have hφ : tsupport ⇑(asTest ⊤ φ) ⊆ points U := by
        rw [coe_asTest φ (subset_univ _)]; exact φ.tsupport_subset
      have e : (fun h : Fld U => id h φ) =
          (fun P : Patch => P.read (asTest ⊤ φ)) ∘ fun h : Fld U => (⟨U, h⟩ : Patch) := by
        funext h
        refine Eq.trans ?_ (ite_eq_left hφ).symm
        refine congrArg h ?_
        exact ((congrArg (asTest U) (coe_asTest φ (subset_univ _))).trans (asTest_self φ)).symm
      rw [e]
      exact (measurable_patch_read _).comp (comap_measurable _)
    exact MeasurableSpace.comap_id.symm.le.trans h.comap_le
  obtain ⟨g, hg, e⟩ := (hG.mono hle le_rfl).exists_eq_measurable_comp
  exact ⟨g, hg, fun h => (congrFun e h).symm⟩

/-! ### The reading at one word and one radius -/

/-- **The path up to the circle of radius `R` is read from the patch of radius `2R`.** -/
theorem recovers_cap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {R : ℝ} (hR : 0 < R) :
    ∃ g : Patch → Curve, Measurable g ∧
      ∀ᵐ x ∂paired k w, g (capPatch R x.2) = x.1.through (outerCircle R) := by
  have hN := N5_2Fin.nst_valid hR (by linarith : R < 2*R) (by linarith : 2*R < 3*R)
  obtain ⟨G, hGm, hG⟩ := N37_3.exists_atOpening hk hw hN
  obtain ⟨g, hg, hgG⟩ := exists_patch_read (U := hCap (2*R)) (G := G) hGm
  refine ⟨g, hg, ?_⟩
  filter_upwards [hG, N37_3.ae_paired_geom hk hw.1] with x hx hx'
  rw [← N27_4Fin.through_outer hx'.1 hx'.2 hR]
  exact (hgG _).trans hx

/-! ### The kernel and the graph -/

/-- The law of (cut path, patch), Borel in the word and the radius. -/
theorem probKernelOn_cap {k : ℝ} (hk : 0 < k) :
    ProbKernelOn {p : Word × ℝ | p.1.ordered} fun p => (paired k p.1).map fun x =>
      (x.1.through (outerCircle p.2), capPatch p.2 x.2) := by
  refine N2_3Graph.probKernelOn_map (law := fun p : ℝ × Word => paired p.1 p.2)
    (π := fun p : Word × ℝ => (k, p.1)) RepJoint.probKernelOn_paired
    (measurable_const.prodMk measurable_fst) (fun p hp => ⟨hk, hp⟩)
    (F := fun p (x : Curve × HField) => (x.1.through (outerCircle p.2), capPatch p.2 x.2)) ?_
  exact (measurable_throughOuter.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk
    (measurable_capPatch.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))

/-- One measurable cap graph for all words and radii, for any `k > 0`. -/
theorem exists_capVersion {k : ℝ} (hk : 0 < k) : ∃ G, CapVersion k G := by
  have := countablyGenerated_patch
  obtain ⟨S, hS, h⟩ := RepJointKer.exists_joint_graph (probKernelOn_cap hk)
  refine ⟨fun x => S ((x.1, x.2.1), x.2.2), hS.comp ((measurable_fst.prodMk
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)),
    fun w hw R hR => ?_⟩
  have hm : Measurable fun x : Curve × HField =>
      (x.1.through (outerCircle R), capPatch R x.2) :=
    (measurable_throughOuter.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_capPatch.comp (measurable_const.prodMk measurable_snd))
  obtain ⟨g, hg, hgG⟩ := recovers_cap hk (N5_2.ready_of_legal hw) hR
  have h1 := h (w, R) hw.1 ⟨g, hg, (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)).2 hgG⟩
  exact ae_of_ae_map hm.aemeasurable h1

/-- The chosen cap graph is a version. -/
theorem capVersion_capGraph {k : ℝ} (hk : 0 < k) : CapVersion k (capGraph k) :=
  Classical.epsilon_spec (exists_capVersion hk)

end IGBlueprint.Lib.N30_4FinCap

namespace IGBlueprint.Lib.N30_4Fin

/-- **One measurable cap graph for all words and radii.** -/
theorem capExists : CapExists := fun _ hk => N30_4FinCap.exists_capVersion hk.1

end IGBlueprint.Lib.N30_4Fin
