import IGBlueprint.Lib.N27_5TravelFixed
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N27_5SignalsDefs
import IGBlueprint.Lib.N27_4_MapArc

/-!
# A recorded curve stays recorded at a fixed seed after a univalent change of coordinates
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

/-- Two Markov kernels agree on a measurable set of base points. -/
theorem measurableSet_kernel_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (κ η : Kernel X Y) [IsMarkovKernel κ]
    [IsMarkovKernel η] : MeasurableSet {x | κ x = η x} := by
  set C := MeasurableSpace.countableGeneratingSet Y with hCdef
  set S0 : Set (Set Y) := (fun F : Set (Set Y) => ⋂₀ F) '' {F | F.Finite ∧ F ⊆ C} with hS0
  have hCc : C.Countable := MeasurableSpace.countable_countableGeneratingSet
  have hSc : S0.Countable := (Set.countable_setOf_finite_subset hCc).image _
  have hpi : IsPiSystem S0 := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ _
    exact ⟨F ∪ G, ⟨hF.1.union hG.1, union_subset hF.2 hG.2⟩, sInter_union F G⟩
  have hm : ∀ s ∈ S0, MeasurableSet s := by
    rintro _ ⟨F, hF, rfl⟩
    exact MeasurableSet.sInter hF.1.countable fun s hs =>
      MeasurableSpace.measurableSet_countableGeneratingSet (hF.2 hs)
  have hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom S0 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hm)
    conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Y)]
    refine MeasurableSpace.generateFrom_mono fun s hs => ?_
    exact ⟨{s}, ⟨finite_singleton s, singleton_subset_iff.2 hs⟩, sInter_singleton s⟩
  have e : {x | κ x = η x} = ⋂ s ∈ S0, {x | κ x s = η x s} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h s _ => by rw [h], fun h => ?_⟩
    exact ext_of_generate_finite S0 hgen hpi h (by rw [measure_univ, measure_univ])
  rw [e]
  exact MeasurableSet.biInter hSc fun s hs =>
    measurableSet_eq_fun (Kernel.measurable_coe κ (hm s hs)) (Kernel.measurable_coe η (hm s hs))

/-- Translating a field on a buffer disk commutes with restriction to a smaller window. -/
theorem restrict_moveField {E W : Window} (hEW : E ≤ W) (z : ℂ) (h : Fld W) :
    restrictField (U := around W z) (around E z) (moveField (around W z) z 0 h)
      = moveField (around E z) z 0 (restrictField E h) := by
  have hle : around E z ≤ around W z := fun w hw =>
    points_around_iff.2 (hEW (points_around_iff.1 hw))
  have hmW : MapsTo (fun w : ℂ => w + z) (points (around W z)) (points W) := fun w hw =>
    points_around_iff.1 hw
  have hmE : MapsTo (fun w : ℂ => w + z) (points (around E z)) (points E) := fun w hw =>
    points_around_iff.1 hw
  have hsh : ∀ V : Window, DifferentiableOn ℂ (fun w : ℂ => w + z) (points V) := fun V =>
    differentiableOn_id.add (differentiableOn_const z)
  have hinj : ∀ V : Window, InjOn (fun w : ℂ => w + z) (points V) :=
    fun _ _ _ _ _ h => add_right_cancel h
  rw [← pullAdd_id_restrict hle]
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp (f := fun w : ℂ => w + z) (a := fun _ => (0 : ℝ))
      (g := id) (b := fun _ => (0 : ℝ)) (hsh _) (hinj _) hmW continuousOn_const
      differentiableOn_id (injOn_id _) hle continuousOn_const,
    pullAdd_restrict_left hEW (hsh _) (hinj _) hmE continuousOn_const]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => rfl) (fun w _ => ?_)
  show (0 : ℝ) + 0 = 0
  rw [add_zero]

/-- The chart at a seed: the centred change of coordinates and its image domain. -/
theorem seed_chart {U E W B : Window} (hU : Disk U) (hUB : insideCompactly U B) (hEW : E ≤ W)
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hf : DifferentiableOn ℂ f (points B)) (hfi : InjOn f (points B))
    (hfm : MapsTo f (points B) (points E)) (hl : Lift (points B) f α) {z : ℂ}
    (hz : z ∈ points U) :
    ∃ (T : Window) (g : ℂ → ℂ),
      (InteriorChart.mk T (around U z) g (fun w => f (w + z) - f z) (fun w => α (w + z))).good ∧
      points T = (fun w => f (w + z) - f z) '' points (around U z) ∧
      DifferentiableOn ℂ (fun w => f (w + z) - f z) (points (around U z)) ∧
      InjOn (fun w => f (w + z) - f z) (points (around U z)) ∧
      ContinuousOn (fun w => α (w + z)) (points (around U z)) ∧
      T ≤ around W (f z) ∧ properData T (fun _ => 0) := by
  have hUBs : points U ⊆ points B := fun w hw => hUB.2 (subset_closure hw)
  have hzB : z ∈ points B := hUBs hz
  have hU'B : ∀ w ∈ points (around U z), w + z ∈ points B := fun w hw =>
    hUBs (points_around_iff.1 hw)
  set F : ℂ → ℂ := fun w => f (w + z) - f z with hFdef
  set a : ℂ → ℝ := fun w => α (w + z) with hadef
  have hshift : DifferentiableOn ℂ (fun w : ℂ => w + z) (points (around U z)) :=
    differentiableOn_id.add (differentiableOn_const z)
  have hFd : DifferentiableOn ℂ F (points (around U z)) :=
    (hf.comp hshift hU'B).sub_const _
  have hFi : InjOn F (points (around U z)) := fun x hx y hy h => by
    have h' : f (x + z) = f (y + z) := sub_left_injective h
    exact add_right_cancel (hfi (hU'B x hx) (hU'B y hy) h')
  have hac' : ContinuousOn a (points (around U z)) :=
    hl.1.comp hshift.continuousOn hU'B
  have hderiv : ∀ w, deriv F w = deriv f (w + z) := fun w => by
    rw [hFdef, deriv_sub_const, deriv_comp_add_const f z w]
  have hFo : IsOpen (F '' points (around U z)) := by
    have h1 : IsConformalBijection F (points (around U z)) (F '' points (around U z)) :=
      ⟨hFd, hFi.bijOn_image⟩
    exact (QuantumZipper.CA.univalentOPH (around U z).isOpen h1.1 h1.2.injOn).open_target
  set T : Window := win (F '' points (around U z)) with hTdef
  have hTp : points T = F '' points (around U z) := by
    show interior _ = _
    exact hFo.interior_eq
  have hFb : BijOn F (points (around U z)) (points T) := hTp ▸ hFi.bijOn_image
  have hFcb : IsConformalBijection F (points (around U z)) (points T) := ⟨hFd, hFb⟩
  set g : ℂ → ℂ := Function.invFunOn F (points (around U z)) with hgdef
  have hgcb : IsConformalBijection g (points T) (points (around U z)) :=
    InteractingSLE.isConformalBijection_invFunOn (around U z).isOpen hFcb
  have hinv : InvOn F g (points T) (points (around U z)) :=
    ⟨fun w hw => by
      obtain ⟨x, hx, rfl⟩ := hFb.surjOn hw
      rw [hgdef, hFi.leftInvOn_invFunOn hx],
     fun x hx => hFi.leftInvOn_invFunOn hx⟩
  have hU' := disk_around hU z
  have h0U : (0 : ℂ) ∈ points (around U z) := points_around_iff.2 (by rwa [zero_add])
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hg0 : g 0 = 0 := by
    have := hinv.2 h0U
    rwa [hF0] at this
  have hTbdd : Bornology.IsBounded (points T) := by
    have hKU : closure (points (around U z)) ⊆ (fun w => w + z) ⁻¹' closure (points U) :=
      closure_minimal (fun w hw => subset_closure (points_around_iff.1 hw))
        (isClosed_closure.preimage (continuous_id.add continuous_const))
    have hcont : ContinuousOn F (closure (points (around U z))) :=
      ((hf.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (fun w hw => hUB.2 (hKU hw))).sub continuousOn_const)
    rw [hTp]
    exact (((disk_compact_closure hU').image_of_continuousOn hcont).isBounded).subset
      (image_mono subset_closure)
  have hTne : (points T).Nonempty := ⟨F 0, hFb.mapsTo h0U⟩
  have hTconn : IsConnected (points T) := by
    rw [← hFb.image_eq]
    exact (disk_facts hU').2.2.image _ hFd.continuousOn
  have hTtop : T ≠ ⊤ := by
    intro h
    have h1 : points T = univ := by rw [h]; rfl
    rw [h1] at hTbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hTbdd
  have hTad : ZBAdmissible T := zbAdmissible_of_isBounded hTbdd
  have hscT : scDomain T := scDomain_of_conformal hU' hFb hFd
  have hscU : scDomain (around U z) :=
    scDomain_of_conformal hU' (bijOn_id _) differentiableOn_id
  refine ⟨T, g, ?_, hTp, hFd, hFi, hac', ?_, ?_⟩
  · refine ⟨hscT, hscU, hg0, hgcb.1, hgcb.2, hinv, hac', fun w hw => ?_⟩
    have h1 := hl.2 (w + z) (hU'B w hw)
    rw [← hderiv w] at h1
    exact h1
  · intro w hw
    have hw' : w ∈ F '' points (around U z) := hTp ▸ hw
    obtain ⟨x, hx, rfl⟩ := hw'
    refine points_around_iff.2 (hEW ?_)
    rw [hFdef, sub_add_cancel]
    exact hfm (hU'B x hx)
  · exact ⟨⟨hTne, hTad⟩, hTconn, hF0 ▸ hFb.mapsTo h0U, hTtop,
      fun x _ => InnerProductSpace.harmonicAt_const 0⟩

/-- The pulled field at a seed is the centred pull of the translated field. -/
theorem seed_comp {A E W B : Window} (hEW : E ≤ W) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points B)) (hfi : InjOn f (points B))
    (hfm : MapsTo f (points B) (points E)) (hl : Lift (points B) f α) {z : ℂ}
    (hAB : points A ⊆ points B) (V : Window)
    (hFAm : MapsTo (fun w => f (w + z) - f z) (points (around A z)) (points V))
    (hVW : V ≤ around W (f z)) (χ : ℝ) (h : Fld W) :
    moveField (around A z) z 0 (coordField A f α χ (restrictField E h))
      = coordField (around A z) (fun w => f (w + z) - f z) (fun w => α (w + z)) χ
          (restrictField V (moveField (around W (f z)) (f z) 0 h)) := by
  set fz : ℂ := f z with hfz
  have hsz : MapsTo (fun w : ℂ => w + z) (points (around A z)) (points A) := fun w hw =>
    points_around_iff.1 hw
  have hshiftA : DifferentiableOn ℂ (fun w : ℂ => w + z) (points (around A z)) :=
    differentiableOn_id.add (differentiableOn_const z)
  have hfA : DifferentiableOn ℂ f (points A) := hf.mono hAB
  have hfAm : MapsTo f (points A) (points E) := fun w hw => hfm (hAB hw)
  have hfAa : ContinuousOn (fun w => -χ * α w) (points A) :=
    continuousOn_const.mul (hl.1.mono hAB)
  have hFAd : DifferentiableOn ℂ (fun w => f (w + z) - fz) (points (around A z)) :=
    (hfA.comp hshiftA hsz).sub_const _
  have hFAi : InjOn (fun w => f (w + z) - fz) (points (around A z)) := fun x hx y hy hxy => by
    have h' : f (x + z) = f (y + z) := sub_left_injective hxy
    exact add_right_cancel (hfi (hAB (hsz hx)) (hAB (hsz hy)) h')
  have hχa : ContinuousOn (fun w => -χ * α (w + z)) (points (around A z)) :=
    hfAa.comp hshiftA.continuousOn hsz
  have hmW : MapsTo (fun w : ℂ => w + fz) (points (around W fz)) (points W) := fun w hw =>
    points_around_iff.1 hw
  have hshiftW : DifferentiableOn ℂ (fun w : ℂ => w + fz) (points (around W fz)) :=
    differentiableOn_id.add (differentiableOn_const fz)
  have hVtW : MapsTo (fun w => f (w + z) - fz) (points (around A z)) (points (around W fz)) :=
    fun w hw => hVW (hFAm hw)
  have L : moveField (around A z) z 0 (coordField A f α χ (restrictField E h))
      = pullAdd (around A z) (f ∘ fun w => w + z) (fun w => -χ * α (w + z) + 0) h := by
    unfold moveField coordField
    rw [N4_6FieldCompose.pullAdd_comp hfA (hfi.mono hAB) hfAm hfAa hshiftA
      (fun _ _ _ _ h => add_right_cancel h) hsz continuousOn_const]
    exact pullAdd_restrict_left hEW
      (hfA.comp hshiftA hsz) ((hfi.mono hAB).comp
        (fun _ _ _ _ h => add_right_cancel h) hsz) (hfAm.comp hsz)
      ((hfAa.comp hshiftA.continuousOn hsz).add continuousOn_const) h
  have R' : coordField (around A z) (fun w => f (w + z) - fz) (fun w => α (w + z)) χ
        (restrictField V (moveField (around W fz) fz 0 h))
      = pullAdd (around A z) ((fun w => w + fz) ∘ fun w => f (w + z) - fz)
          (fun w => 0 + -χ * α (w + z)) h := by
    unfold coordField
    rw [pullAdd_restrict_left hVW hFAd hFAi hFAm hχa]
    unfold moveField
    rw [N4_6FieldCompose.pullAdd_comp hshiftW (fun _ _ _ _ h => add_right_cancel h) hmW
      continuousOn_const hFAd hFAi hVtW hχa]
  rw [L, R']
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => ?_) (fun w _ => ?_)
  · show f (w + z) = (f (w + z) - fz) + fz
    rw [sub_add_cancel]
  · show -χ * α (w + z) + 0 = 0 + -χ * α (w + z)
    ring

/-- Pulling through an image window and then restricting is pulling on the smaller window. -/
theorem seed_write_restrict {A U T V : Window} (hAU : A ≤ U) {F : ℂ → ℂ} {a : ℂ → ℝ}
    (hFd : DifferentiableOn ℂ F (points U)) (hFi : InjOn F (points U))
    (hFU : MapsTo F (points U) (points T)) (ha : ContinuousOn a (points U))
    (hFV : MapsTo F (points A) (points V)) (hVT : V ≤ T) (χ : ℝ) (x : Fld T) :
    coordField A F a χ (restrictField V x) = restrictField A (coordField U F a χ x) := by
  have hFAd : DifferentiableOn ℂ F (points A) := hFd.mono hAU
  have hFAi : InjOn F (points A) := hFi.mono hAU
  have haU : ContinuousOn (fun w => -χ * a w) (points U) := continuousOn_const.mul ha
  have hχa : ContinuousOn (fun w => -χ * a w) (points A) := haU.mono hAU
  have L : coordField A F a χ (restrictField V x) = pullAdd A F (fun w => -χ * a w) x :=
    pullAdd_restrict_left hVT hFAd hFAi hFV hχa x
  have R' : restrictField A (coordField U F a χ x)
      = pullAdd A (F ∘ id) (fun w => -χ * a (id w) + 0) x := by
    show restrictField A (pullAdd U F (fun w => -χ * a w) x) = _
    rw [← pullAdd_id_restrict hAU, N4_6FieldCompose.pullAdd_comp hFd hFi hFU haU
      differentiableOn_id (injOn_id _) hAU continuousOn_const]
  rw [L, R']
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => rfl) (fun w _ => ?_)
  show -χ * a w = -χ * a w + 0
  rw [add_zero]

end IGBlueprint.Lib.N27_5
