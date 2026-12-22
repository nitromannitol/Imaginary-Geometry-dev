import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_4_CutRead
import IGBlueprint.Lib.N27_4_CutCongr
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N37_3
import QuantumZipper.Proofs.Thm11.CharFunRhs

/-! The chart field of a shore record, read through the chart of the incoming
line, is the incoming line's own field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N27_3
open InteractingSLE LocalExt

/-- The stage read from the receiver field has a continuous driver from `0`. -/
theorem shore_stage {k : ℝ} (hk : 0 < k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, Continuous (recStage k g h).W ∧ (recStage k g h).W 0 = 0 := by
  have hw : (recWord k g).ordered := N5_2.word_ordered g.steps k g.x g.α
  have hgen : ∀ᵐ p ∂coupled k (recWord k g), p.1 ∈ N4_6Gen.Gen :=
    N4_6Gen.ae_gen_of_coupled (Classical.epsilon_spec (n2_3.1 k hk _ hw).1.exists)
  have h1 : ∀ᵐ p ∂coupled k (recWord k g),
      N62_4.uniformStageGraph ((k, recWord k g), p.2) ∈ N4_6Gen.Gen := by
    filter_upwards [hgen, N62_4.uniformStageGraph_spec hk hw] with p hp he
    rwa [he]
  have hm : Measurable fun f : HField => N62_4.uniformStageGraph ((k, recWord k g), f) :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have h2 : ∀ᵐ f ∂(recWord k g).field k,
      N62_4.uniformStageGraph ((k, recWord k g), f) ∈ N4_6Gen.Gen := by
    rw [← N4_1.coupled_snd' hk hw, ae_map_iff measurable_snd.aemeasurable
      (N4_6Gen.measurableSet_gen.preimage hm)]
    exact h1
  have hT : Measurable (InteractingSLE.Exist.flowField g.x (g.α * chi k)) :=
    InteractingSLE.Exist.measurable_flowField g.x _
  have h3 := N42_1WordField.word_flow_field_law hg.1 hk g.x g.α
  change g.steps.law.map (InteractingSLE.Exist.flowField g.x (g.α * chi k)) =
    (recWord k g).field k at h3
  rw [← h3] at h2
  filter_upwards [ae_of_ae_map hT.aemeasurable h2] with h hh
  have e : startField k g.x g.α h = InteractingSLE.Exist.flowField g.x (g.α * chi k) h :=
    N42_1Translation.pullAdd_translate g.x (g.α * chi k) h
  have hmem : recStage k g h ∈ N4_6Gen.Gen := by
    unfold recStage
    rw [e]
    exact hh
  exact ⟨hmem.1.1.1, hmem.1.2.1⟩

/-- The active field of the record is the stage's active field at the capacity. -/
theorem keyAct_eq {k : ℝ} (g : GatePair) {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (q : ℝ≥0) (h : HField) :
    keyAct (shoreKey k g a q) h = a.active k (startField k g.x g.α h) q := by
  rw [← N62_4.activeCode_eq (k := k) (h := startField k g.x g.α h) (t := q) hW h0]
  rfl

theorem keyDrv_eqOn {k : ℝ} (g : GatePair) {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (q : ℝ≥0) :
    Continuous (keyDrv (shoreKey k g a q)) ∧
      EqOn (keyDrv (shoreKey k g a q)) a.toDrive.realDriver (Icc 0 (q : ℝ)) := by
  have e1 : ∀ s : ℚ≥0, ((shoreKey k g a q).1.2 s).1 = a.W (min (s : ℝ≥0) q) := fun s => by
    change StageLaw.reg a.W (min (s : ℝ≥0) q) = _
    rw [StageLaw.reg_eq hW]
  have hr : keyDrv (shoreKey k g a q) = fun s : ℝ => a.W (min s.toNNReal q) := by
    funext s
    exact histDrv_eq_of_continuousOn hW.continuousOn e1 h0 _
  rw [hr]
  refine ⟨hW.comp (continuous_real_toNNReal.min continuous_const), fun s hs => ?_⟩
  change a.W (min s.toNNReal q) = a.W s.toNNReal
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

/-- Piece 6: the chart field read through the chart is the incoming field. -/
theorem shore_identity {k : ℝ} (hk : 0 < k) (g : GatePair) (hg : g.valid k) (q : ℝ≥0) :
    ∀ᵐ h ∂g.steps.law, Alive k g q h →
      let K := shoreKey k g (recStage k g h) q
      ∀ M : Nest, M.valid → (chartLaunch K).valid M → Inverts k g (recStage k g h) K M →
        (chartLaunch K).localField M k (chartField K h) =
          restrictField M.middle.inside (startField k g.y g.β h) := by
  filter_upwards [shore_stage hk g hg] with h ⟨hW, h0⟩
  intro _ K M hM hA hInv
  set a := recStage k g h with ha
  have hKt : keyTime K = q := rfl
  have hW' : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0' : a.toDrive.realDriver 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  obtain ⟨hdrv, heq⟩ := keyDrv_eqOn (k := k) g hW h0 q
  have hlog : QuantumZipper.logDerivFwd (keyDrv K) (keyTime K) =
      QuantumZipper.logDerivFwd a.toDrive.realDriver q :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn q.2 heq
  -- the unzip map and its correction
  obtain ⟨hud, hum, hui, huc⟩ := N27_4.unzip_facts hW h0 q
  set V := M.middle.inside with hV
  have hVH : V ≤ hWin := N37_3.inside_le_hWin hM.2.1
  have hsub : points V ⊆ points M.outer.inside := N4_1.middle_subset_outer hM
  set F : ℂ → ℂ := chartExt K with hF
  have hFc : localCoord (chartLaunch K).embed = F := rfl
  have hFd : DifferentiableOn ℂ F (points V) := hA.2.2.2.2.2.2.1.mono hsub
  have hFi : InjOn F (points V) := fun z hz w hw he => by
    have hmem : ∀ z ∈ points V, pt z ∈ closure (onSphere M.outer.inside) := fun z hz =>
      subset_closure ⟨z, hsub hz, rfl⟩
    have h1 := hA.2.2.2.1 (hmem z hz) (hmem w hw) (show (chartLaunch K).embed (pt z) =
      (chartLaunch K).embed (pt w) from congrArg pt he)
    exact congrArg value h1
  have hFm : MapsTo F (points V) (points hWin) := fun z hz => by
    have h1 := hA.2.2.2.2.1 (show pt z ∈ onSphere M.outer.inside from ⟨z, hsub hz, rfl⟩)
    obtain ⟨w, hw, he⟩ := h1
    have : w = F z := congrArg value he
    exact this ▸ hw
  set arg : ℂ → ℝ := (chartLaunch K).arg with harg
  have hargc : ContinuousOn arg (points V) := hA.2.2.2.2.2.2.2.1.1.mono hsub
  have hreal (x : ℝ) : MapsTo (fun z => z + (x : ℂ)) (points hWin) (points hWin) := fun z hz => by
    change 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  have htd (x : ℝ) (U : Window) : DifferentiableOn ℂ (fun z => z + (x : ℂ)) (points U) :=
    differentiableOn_id.add_const _
  have hti (x : ℝ) (U : Window) : InjOn (fun z => z + (x : ℂ)) (points U) :=
    fun _ _ _ _ h => add_right_cancel h
  have hH : points hWin = QuantumZipper.H := rfl
  have hHI : IGBlueprint.H = QuantumZipper.H := rfl
  set a1 : ℂ → ℝ := fun z => chi k *
    (QuantumZipper.logDerivFwd a.toDrive.realDriver q (a.unzip q z)).im with ha1
  have ha1c : ContinuousOn a1 (points hWin) := by
    rw [hH, ← hHI]
    refine (huc.neg.const_smul (chi k)).congr fun z _ => ?_
    simp [ha1]
  have hud' : DifferentiableOn ℂ (a.unzip q) (points hWin) := by rw [hH, ← hHI]; exact hud
  have hui' : InjOn (a.unzip q) (points hWin) := by rw [hH, ← hHI]; exact hui
  have hum' : MapsTo (a.unzip q) (points hWin) (points hWin) := by rw [hH, ← hHI]; exact hum
  set s := keyShift K with hs
  set F0 := startField k g.x g.α h with hF0
  have h2 : chartField K h = pullAdd hWin (fun z => a.unzip q (z + (s : ℂ)))
      (fun z => a1 (z + (s : ℂ)) + tilt k g) F0 := by
    unfold chartField
    rw [keyAct_eq g hW h0 q h]
    exact N4_6FieldCompose.pullAdd_comp hud' hui' hum' ha1c (htd s hWin) (hti s hWin) (hreal s)
      continuousOn_const F0
  have hcd : DifferentiableOn ℂ (fun z => a.unzip q (z + (s : ℂ))) (points hWin) :=
    hud'.comp (htd s hWin) (hreal s)
  have hci : InjOn (fun z => a.unzip q (z + (s : ℂ))) (points hWin) :=
    hui'.comp (hti s hWin) (hreal s)
  have hcm : MapsTo (fun z => a.unzip q (z + (s : ℂ))) (points hWin) (points hWin) :=
    hum'.comp (hreal s)
  have hcc : ContinuousOn (fun z => a1 (z + (s : ℂ)) + tilt k g) (points hWin) :=
    (ha1c.comp (htd s hWin).continuousOn (hreal s)).add continuousOn_const
  have h3 : (chartLaunch K).localField M k (chartField K h) =
      pullAdd V (fun z => a.unzip q (F z + (s : ℂ)))
        (fun z => a1 (F z + (s : ℂ)) + tilt k g + -chi k * arg z) F0 := by
    change pullAdd V F (fun z => -chi k * arg z) (chartField K h) = _
    rw [h2]
    exact N4_6FieldCompose.pullAdd_comp hcd hci hcm hcc hFd hFi hFm
      (hargc.const_smul (-chi k)) F0
  have h4 : pullAdd V (fun z => a.unzip q (F z + (s : ℂ)))
        (fun z => a1 (F z + (s : ℂ)) + tilt k g + -chi k * arg z) F0 =
      pullAdd V (fun z => z + ((g.y - g.x : ℝ) : ℂ)) (fun _ => tilt k g) F0 := by
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      exact hInv z hz
    · intro z hz
      have h5 : a.unzip q (F z + (s : ℂ)) = z + ((g.y - g.x : ℝ) : ℂ) := hInv z hz
      have h6 : arg z = (QuantumZipper.logDerivFwd a.toDrive.realDriver q
          (z + ((g.y - g.x : ℝ) : ℂ))).im := by
        change (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K) _).im = _
        rw [hlog]
      simp only [ha1, h5, h6]
      ring
  have hzm : MapsTo (fun z => z + ((g.y - g.x : ℝ) : ℂ)) (points V) (points hWin) :=
    (hreal _).mono_left hVH
  have h7 : pullAdd V (fun z => z + ((g.y - g.x : ℝ) : ℂ)) (fun _ => tilt k g) F0 =
      pullAdd V (fun z => z + (g.y : ℂ)) (fun _ => g.β * chi k) h := by
    rw [hF0]
    unfold startField
    rw [N4_6FieldCompose.pullAdd_comp (htd g.x hWin) (hti g.x hWin) (hreal g.x)
      continuousOn_const (htd _ V) (hti _ V) hzm continuousOn_const h]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z _
      change z + ((g.y - g.x : ℝ) : ℂ) + (g.x : ℂ) = z + (g.y : ℂ)
      push_cast
      ring
    · intro z _
      simp only [tilt]
      ring
  rw [h3, h4, h7]
  unfold startField
  exact (N21_2.restrictField_pullAdd hVH (htd g.y hWin) (hti g.y hWin) (hreal g.y)
    continuousOn_const h).symm

end IGBlueprint.Lib.N27_3
