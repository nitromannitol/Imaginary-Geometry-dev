import IGBlueprint.Lib.N27_1Q11See
import IGBlueprint.Lib.N27_1Q11Mod

/-!
# Node 27.1, piece Q11: the model event read in a chart

`reader_chart`: let `Λ` be the conditional law of the coded model ray given the field on `A`, and `T` a Borel set of
codes of rays of `S`. For a ray from `f i` in `U` which is read from the field by the kernels `rayKer` in the windows
of the image of `A`, the conditional probability that it is the image of a ray of `S` is at least the measure of `T`
under `Λ` at the field read in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q11

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode Adm Good)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around cutRay)
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_2Fin (GivenL)
open IGBlueprint.Lib.N27_1Q4 (rayKer)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_moveField walks_of_rg)
open IGBlueprint.Lib.N27_5FinLR (seen unseen)
open IGBlueprint.Lib.N27_1Fin (Sees)

/-- The cut of a code. -/
def cutC (W : Window) (y : RayPath) : RayPath := rayCode (cutRay W (rayDecode y))

theorem measurable_cutC (W : Window) : Measurable (cutC W) :=
  N22_1Fin.measurable_rayCode.comp ((N25_1Fin.measurable_cutRay W).comp N22_1Fin.measurable_rayDecode)

theorem cutC_eq {W : Window} {e : PlaneRay} (h : e ∈ Good) : cutC W (rayCode e) = rayCode (e.exitRay W) := by
  unfold cutC; rw [N22_1Fin.rayDecode_rayCode h, N25_1Fin.cutRay_eq h]

section Image

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O C₂ O₂ : Set ℂ} {h h₂ : ℝ} {C' O' C₂' O₂' : Set ℂ} {h' h₂' : ℝ}
  {B B₂ : Window} {p : Seed} {H₀ : Window} {t : RayStd}

/-- The code of the image of the stopped ray. -/
def imgC (X : Ctx U V f g a C O h C' O' h' B) (H₀ : Window) (t : RayStd) : RayPath :=
  rayCode (imgM X (rayDecode (stopC H₀ B t)))

theorem measurable_imgC (X : Ctx U V f g a C O h C' O' h' B) (H₀ : Window) : Measurable (imgC X H₀) :=
  N22_1Fin.measurable_rayCode.comp ((imgM_meas X).comp (N22_1Fin.measurable_rayDecode.comp (measurable_stopC H₀ B)))

theorem imgC_eq (X : Ctx U V f g a C O h C' O' h' B) (hB : insideCompactly B H₀) (ht : Rg p H₀ (decR t)) :
    imgC X H₀ t = rayCode (imgE f a h B (Ray.stop H₀ B (decR t))) ∧
      imgE f a h B (Ray.stop H₀ B (decR t)) ∈ Good := by
  have hA := ht.adm_stop X.exB.1 hB
  refine ⟨?_, (adm_ray X hA).good⟩
  show rayCode (imgM X (rayDecode (rayCode _))) = _
  rw [N22_1Fin.rayDecode_rayCode (stop_good _ _ _), imgM_eq X hA]

/-- The codes of the images are consistent. -/
theorem imgC_cut (X : Ctx U V f g a C O h C' O' h' B) (X₂ : Ctx U V f g a C₂ O₂ h₂ C₂' O₂' h₂' B₂)
    (hBB : points B ⊆ points B₂) (hB : insideCompactly B₂ H₀) (ht : Rg p H₀ (decR t)) :
    cutC (win (f '' points B)) (imgC X₂ H₀ t) = imgC X H₀ t := by
  have hB' : insideCompactly B H₀ := ⟨hB.1.of_isClosed_subset isClosed_closure (closure_mono hBB),
    (closure_mono hBB).trans hB.2⟩
  obtain ⟨h1, h2⟩ := imgC_eq X₂ hB ht
  rw [h1, cutC_eq h2, img_cut X X₂ hBB (ht.adm_stop X₂.exB.1 hB), ht.stop_stop X.exB.1 hB hBB, (imgC_eq X hB' ht).1]

end Image

/-- **The model event read in a chart.** -/
theorem reader_chart {k : ℝ} (hk : flowing k) (hp : (Seed.flow k 0 0).good) (c : ℝ) {A : Window} (hA : A ≤ hWin)
    (hAI : Complex.I ∈ points A) (hAs : IsSimplyConnected (points A)) (hAb : Bornology.IsBounded (points A))
    {S : Set Ray} (hSF : ∀ g ∈ S, Fine (around hWin Complex.I) g) {T : Set RayStd} (hT : MeasurableSet T)
    (hTS : ∀ t ∈ T, ∃ g ∈ S, decR t = g ∧ Rg (.flow k 0 0) (around hWin Complex.I) g)
    {Λ : Kernel (Fld A) RayStd} [IsMarkovKernel Λ]
    (hΛ : GivenL (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c) (seenA A) (fun x => encR x.1) Λ)
    {U : Window} {θ : ℝ} {f : ℂ → ℂ} {α : ℂ → ℝ} (hfd : DifferentiableOn ℂ f (points A))
    (hfi : InjOn f (points A)) (hfm : MapsTo f (points A) (points U)) (hα : Lift (points A) f α)
    {μ : Measure (Fld U)} {K : Kernel (Fld U) RayStd} [IsMarkovKernel K]
    (hKF : ∀ᵐ u ∂μ, ∀ᵐ s ∂K u, Fine (around U (f Complex.I)) (decR s))
    (hKl : ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
      (∀ w ∈ closure (points (cw b)), w + f Complex.I ∈ f '' points A) →
      ∀ᵐ u ∂μ, (K u).map (fun s => rayCode (Ray.stop (around U (f Complex.I)) (cw a) (decR s))) =
        rayKer hp (cw a) (cw b) (moveField (cw b) (f Complex.I) (θ * chi k) u))
    (hac : μ.map (coordField A f (fun w => α w - θ) (chi k)) ≪ (gffLaw hWin fun _ => c).map (restrictField A)) :
    ∀ᵐ u ∂μ, Λ (coordField A f (fun w => α w - θ) (chi k) u) T ≤
      K u {s | ∃ g ∈ S, Sees k U (f Complex.I) θ A f α g (decR s)} := by
  have hF := flat_flow hk.1
  have := polish_std
  have hPp : PolishSpace RayPath := by
    have h1 : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
    have h2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
    infer_instance
  -- the chart
  set F := seen f Complex.I with hFdef
  set g := unseen A f Complex.I with hgdef
  set a : ℂ → ℝ := fun w => -α (g w + Complex.I) with hadef
  have c₀ : Ch (points (around A Complex.I)) (points (around (N27_5Fin.img f A) (f Complex.I))) F g a :=
    (N27_5FinLR.chart_at hAs hAb hfd hfi hα hAI).symm
  set A₀ := around A Complex.I with hA₀
  set V₀ := around (N27_5Fin.img f A) (f Complex.I) with hV₀
  set H₀ := around hWin Complex.I with hH₀
  have hAH : A₀ ≤ H₀ := fun w hw => mem_around.2 (hA (mem_around.1 hw))
  have hV₀f : ∀ w ∈ points V₀, w + f Complex.I ∈ f '' points A := fun w hw => by
    have := mem_around.1 hw
    rwa [N27_5FinLR.points_img hfd hfi le_rfl] at this
  have hm₀ : properData A₀ fun _ => (0 : ℝ) := by
    have hG : Greenian A := ⟨⟨_, hAI⟩, LQGMetric.zbAdmissible_of_isBounded hAb⟩
    have h1 := N30_2Around.properData_around (m := fun _ => (0 : ℝ)) (z := Complex.I) 0 hG (fun h => ?_)
      hAs.isPathConnected.isConnected (fun _ _ => InnerProductSpace.harmonicAt_const 0) hAI
    · simpa using h1
    · refine NormedSpace.unbounded_univ ℝ ℂ (?_ : Bornology.IsBounded (univ : Set ℂ))
      have h1 : points A = univ := by rw [h]; rfl
      rwa [← h1]
  -- the windows
  obtain ⟨s, hs⟩ := exists_windows c₀
  have hWV : ∀ m, cw (s m) ≤ V₀ := fun m => le_of_inside (hs.sub m)
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Window, ∀ m, B m = win (g '' points (cw (s m))) := ⟨_, fun _ => rfl⟩
  have hBe : ∀ m, win (F '' points (B m)) = cw (s m) := fun m => by rw [hB]; exact win_back c₀ (hWV m)
  have hBx : ∀ m, exitWindow (B m) A₀ := fun m => by
    rw [hB]; exact img_exit c₀.symm ⟨hs.zero m, hs.conn m, hs.sub m⟩
  have hBB : ∀ m, insideCompactly (B m) (B (m + 1)) := fun m => by
    rw [hB, hB]; exact img_inside c₀.symm (hs.succ m) (hWV (m + 1))
  have hBH : ∀ m, insideCompactly (B m) H₀ := fun m => ⟨(hBx m).2.2.1, (hBx m).2.2.2.trans hAH⟩
  have hBs : ∀ m, points (B m) ⊆ points (B (m + 1)) := fun m => le_of_inside (hBB m)
  have hX : ∀ m, ∃ C O h C' O' h', Ctx A₀ V₀ F g a C O h C' O' h' (B m) := fun m => by
    obtain ⟨C, O, h, C', O', h', h1, h2, h3⟩ := N24_3Fin.exists_setup c₀ (hBx m).2.2.1 (hBx m).2.2.2
    exact ⟨C, O, h, C', O', h', h1, hBx m, h2, h3⟩
  choose C O h C' O' h' X using hX
  -- the sequences of codes
  let Y : RayStd → ℕ → RayPath := fun t m => imgC (X m) H₀ t
  let Z : RayStd → ℕ → RayPath := fun r m => stopC (around U (f Complex.I)) (cw (s m)) r
  have hY : Measurable Y := measurable_pi_iff.2 fun m => measurable_imgC (X m) H₀
  have hZ : Measurable Z := measurable_pi_iff.2 fun m => measurable_stopC _ _
  -- the model side
  have m1 : ∀ᵐ v ∂(gffLaw hWin fun _ => c).map (restrictField A), ∀ m,
      (Λ v).map (stopC H₀ (B m)) = rayKer hp (B m) (B (m + 1)) (moveField (B (m + 1)) Complex.I 0 v) :=
    ae_all_iff.2 fun m => mod_level hp c hA hΛ (hBx m).1 (hBx m).2.1 (hBB m) (hBx (m + 1)).2.2
  have m2 : ∀ᵐ v ∂(gffLaw hWin fun _ => c).map (restrictField A), ∀ m,
      rayKer hp (cw (s m)) (cw (s (m + 1))) (pullAdd (cw (s (m + 1))) g (fun z => -chi k * a z)
          (moveField (B (m + 1)) Complex.I 0 v)) =
        (rayKer hp (B m) (B (m + 1)) (moveField (B (m + 1)) Complex.I 0 v)).map fun y =>
          rayCode (imgM (X m) (rayDecode y)) := by
    refine ae_all_iff.2 fun m => ?_
    have h1 := ker_img (X m) hp hF hm₀ (hBx (m + 1)) (hBB m)
    rw [hBe m, hBe (m + 1)] at h1
    have hM : Measurable (moveField (B (m + 1)) Complex.I 0 : Fld A → Fld (B (m + 1))) :=
      measurable_moveField fun w hw => mem_around.1 ((hBx (m + 1)).2.2.2 (subset_closure hw))
    exact ae_of_ae_map hM.aemeasurable ((mod_ac hp c hA hAI (hBx (m + 1)).2.2).ae_le h1)
  have m3 : ∀ᵐ v ∂(gffLaw hWin fun _ => c).map (restrictField A), ∀ᵐ t ∂Λ v,
      Rg (.flow k 0 0) H₀ (decR t) := by
    have hP : IsProbabilityMeasure (maximal (.flow k 0 0) H₀ fun _ => c) := (laws_half hp c).max.1
    rw [← law_seenA hp c hA]
    refine Measure.ae_ae_of_ae_compProd (p := fun q => Rg (.flow k 0 0) H₀ (decR q.2)) ?_
    rw [← hΛ.map_eq]
    refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable
      (p := fun t => Rg (.flow k 0 0) H₀ (decR t)) ?_
    have hm := (measurable_seenA hA).prodMk (N28_2Fin.measurable_encR.comp
      (measurable_fst (α := Ray) (β := Fld (around hWin Complex.I))))
    have h1 := Measure.map_map (μ := maximal (.flow k 0 0) H₀ fun _ => c) measurable_snd hm
    exact (h1.trans rfl).symm ▸ mod_rg hp c
  -- the field read in the chart
  have hfield : Measurable (coordField A f (fun w => α w - θ) (chi k) : Fld U → Fld A) :=
    N27_1Q8.meas_pull hfd hfi hfm (continuousOn_const.mul (hα.1.sub continuousOn_const))
  have hread : ∀ m u, pullAdd (cw (s (m + 1))) g (fun z => -chi k * a z) (moveField (B (m + 1)) Complex.I 0
      (coordField A f (fun w => α w - θ) (chi k) u)) =
        moveField (cw (s (m + 1))) (f Complex.I) (θ * chi k) (u : Fld U) := fun m u => by
    refine pull_shift hfd hfi hfm hα.1 (fun w hw => mem_around.1 ((hBx (m + 1)).2.2.2 (subset_closure hw)))
      (c₀.gd.mono (hWV _)) (c₀.gbij.injOn.mono (hWV _)) (fun w hw => ?_) (c₀.acont.mono (hWV _))
      (fun w _ => rfl) (fun w hw => ?_) θ (chi k) u
    · rw [hB, img_points c₀.symm (hWV _)]; exact ⟨w, hw, rfl⟩
    · exact sub_eq_iff_eq_add.1 (c₀.fg (hWV _ hw) : f (g w + Complex.I) - f Complex.I = w)
  have k1 : ∀ᵐ u ∂μ, ∀ m, (K u).map (fun r => Z r m) =
      rayKer hp (cw (s m)) (cw (s (m + 1))) (moveField (cw (s (m + 1))) (f Complex.I) (θ * chi k) u) :=
    ae_all_iff.2 fun m => hKl _ _ (hs.zero m) (hs.conn m) (hs.succ m) fun w hw =>
      hV₀f w ((hs.sub (m + 1)).2 hw)
  have hWU : ∀ m, insideCompactly (cw (s m)) (around U (f Complex.I)) := fun m =>
    ⟨(hs.sub m).1, fun w hw => mem_around.2 (by
      obtain ⟨y, hy, he⟩ := hV₀f w ((hs.sub m).2 hw)
      rw [← he]; exact hfm hy)⟩
  filter_upwards [ae_of_ae_map hfield.aemeasurable (hac.ae_le m1), ae_of_ae_map hfield.aemeasurable (hac.ae_le m2),
    ae_of_ae_map hfield.aemeasurable (hac.ae_le m3), k1, hKF] with u u1 u2 u3 u4 u5
  set v := coordField A f (fun w => α w - θ) (chi k) u with hv
  -- the two sequences have the same law
  have hlaw : (Λ v).map Y = (K u).map Z := by
    refine seq_law hY hZ (κ := fun m => cutC (cw (s m))) (fun m => measurable_cutC _) ?_ ?_ fun m => ?_
    · filter_upwards [u3] with t ht m
      show cutC (cw (s m)) (imgC (X (m + 1)) H₀ t) = imgC (X m) H₀ t
      rw [← hBe m]
      exact imgC_cut (X m) (X (m + 1)) (hBs m) (hBH (m + 1)) ht
    · filter_upwards [u5] with r hr m
      show cutC (cw (s m)) (rayCode _) = rayCode _
      rw [cutC_eq (stop_good _ _ _), stop_stop hr.walks hr.cover (hs.zero m) (hWU (m + 1)) (le_of_inside (hs.succ m))]
    · have hi : Measurable fun y : RayPath => rayCode (imgM (X m) (rayDecode y)) :=
        N22_1Fin.measurable_rayCode.comp ((imgM_meas (X m)).comp N22_1Fin.measurable_rayDecode)
      rw [u4 m, ← hread m u, u2 m, ← u1 m, Measure.map_map hi (measurable_stopC _ _)]
      rfl
  have han : AnalyticSet (Y '' T) := hT.analyticSet_image hY
  have hnull : NullMeasurableSet (Y '' T) ((K u).map Z) := InteractingSLE.analyticSet_nullMeasurableSet han _
  calc Λ v T ≤ Λ v (Y ⁻¹' (Y '' T)) := measure_mono (subset_preimage_image _ _)
    _ ≤ (Λ v).map Y (Y '' T) := Measure.le_map_apply hY.aemeasurable _
    _ = K u (Z ⁻¹' (Y '' T)) := by rw [hlaw, Measure.map_apply₀ hZ.aemeasurable hnull]
    _ ≤ _ := measure_mono_ae ?_
  filter_upwards [u5] with r hr hrT
  obtain ⟨t, ht, hYZ⟩ := hrT
  obtain ⟨g', hg', hdec, hrg⟩ := hTS t ht
  refine ⟨g', hg', sees_of hAs hAI hfd hfi hα ?_ X ?_ hBH (fun m => ?_) hrg (hSF g' hg') hr fun m => ?_⟩
  · show -α (g 0 + Complex.I) = _
    rw [show g 0 = 0 from c₀.g0, zero_add]
  · intro L hL hLc h0 hLA
    obtain ⟨m, hm⟩ := hs.cover L hL hLc h0 fun w hw => mem_around.2 (hLA w hw)
    exact ⟨m, by rw [hB]; exact hm⟩
  · rw [hBe]; exact hWU m
  · obtain ⟨h1, h2⟩ := imgC_eq (X m) (hBH m) (hdec.symm ▸ hrg)
    rw [hdec] at h1 h2
    have h3 : imgC (X m) H₀ t = rayCode (Ray.stop (around U (f Complex.I)) (cw (s m)) (decR r)) := congrFun hYZ m
    rw [hBe]
    exact code_inj (stop_good _ _ _) h2 (h3.symm.trans h1)

end IGBlueprint.Lib.N27_1Q11
