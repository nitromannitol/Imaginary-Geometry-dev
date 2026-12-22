import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3StartFlank
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1_InitialGeometry
import IGBlueprint.Lib.RadSewC

/-!
The launch data of a panel: at each start of the joint chart the ray of the arm has a separated
opening, calibrated boundary lifts, and boundary values off the other arm and off the frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
  IGBlueprint.Lib.N27_1.Q025.Items.Transfer

/-- Stages of a regular ray have the same history up to the earlier exit, and the exits are
ordered. -/
theorem stage_history {U : Window} {z : ℂ} {γ : Ray} (hreg : Transfer.regular U z γ) :
    Monotone (Ray.endTime (around U z) γ) ∧ ∀ n m, n ≤ m → ∀ t ≤ Ray.endTime (around U z) γ n,
      (γ m).absolute t = (γ n).absolute t := by
  have hE := hreg.1
  have hc := hreg.2.1
  have hV : ∀ n, points (exhauster (around U z) n) ⊆
      points (exhauster (around U z) (n + 1)) :=
    fun n w hw => (hE.1 n).2.2 (subset_closure hw)
  have hmono : Monotone (Ray.endTime (around U z) γ) :=
    monotone_nat_of_le_succ (fun n => exitTime_mono_of_consistent hc hV n)
  refine ⟨hmono, fun n m hnm t ht => ?_⟩
  have habs : ∀ (a : PlaneRay) {s t : ℝ}, t ≤ s → (a.absolute s).absolute t = a.absolute t := by
    intro a s t h
    unfold PlaneRay.absolute
    congr 1 <;> funext x <;>
      exact congrArg _ (min_eq_right ((min_le_left _ _).trans h))
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h1 : t ≤ (γ (m + 1)).exitTime (exhauster (around U z) m) :=
      (ht.trans (hmono hm)).trans (step_of_consistent hc m).1
    rw [← ih, ← (hc m).2]
    exact (habs _ h1).symm

/-- A point of an open set in the closure of a component belongs to the component. -/
theorem mem_component_of_mem_closure {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {F : Set X} (hF : IsOpen F) {x y : X} (hx : x ∈ closure (connectedComponentIn F y))
    (hxF : x ∈ F) : x ∈ connectedComponentIn F y := by
  have ho : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ ho (mem_connectedComponentIn hxF)
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn hxF

theorem norm_startMob_upper {c τ u : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.im) (hu : 0 ≤ u.im) :
    ‖startMob c τ u‖ ≤ 1 ∧ (u.im = 0 → ‖startMob c τ u‖ = 1) := by
  have hne : u - conj τ ≠ 0 := sub_conj_ne_zero hτ hu
  have h : Complex.normSq (u - conj τ) = Complex.normSq (u - τ) + 4 * u.im * τ.im := by
    simp [Complex.normSq_apply]
    ring
  have hn : ‖startMob c τ u‖ = ‖u - τ‖ / ‖u - conj τ‖ := by
    unfold startMob
    rw [norm_div, norm_mul, hc, one_mul]
  have hp : 0 < ‖u - conj τ‖ := norm_pos_iff.2 hne
  rw [hn]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [div_le_one hp, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [h]
    nlinarith [mul_nonneg hu hτ.le]
  · rw [div_eq_one_iff_eq hp.ne', Complex.norm_def, Complex.norm_def, h, h0]
    simp

/-- The launch data depend only on the history of the ray up to the launch time. -/
theorem launchFlank_congr {b b' : PlaneRay} {s k : ℝ} {f : ℂ → ℂ} {g : ℂ → ℝ} {j : ℤ} {ρ : ℝ}
    (hη : ∀ r ≤ s, b'.η r = b.η r) (hU : b'.U s = b.U s) (hX : b'.X s = b.X s)
    (h : LaunchFlank b' s k f g j ρ) : LaunchFlank b s k f g j ρ := by
  have ht : b'.trace s = b.trace s := by
    unfold PlaneRay.trace
    exact congrArg (insert 0) (image_congr fun r hr => hη r hr)
  have he : b'.exterior s = b.exterior s := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [ht]
  have hi : b'.inv s = b.inv s := by
    unfold PlaneRay.inv
    rw [ht]
  have hjj : b'.j s = b.j s := by
    unfold PlaneRay.j
    rw [hi]
  have hjc : b'.jCoord s = b.jCoord s := by
    unfold PlaneRay.jCoord
    rw [hjj]
  have hV : b'.V s = b.V s := by
    unfold PlaneRay.V
    rw [hU, hX]
  have hl : ∀ q, b'.lifted q s = b.lifted q s := by
    intro q
    unfold PlaneRay.lifted
    rw [hU, hV]
  have hQ : ∀ F, b'.extLog s F = b.extLog s F := by
    intro F
    unfold PlaneRay.extLog
    rw [he]
  have hext : ∀ p z, b'.extMean p s z = b.extMean p s z := by
    intro p z
    simp only [PlaneRay.extMean, PlaneRay.chartTerm, hl, hjc, hQ]
  have hph : ∀ z, exteriorPhase b' s z = exteriorPhase b s z := by
    intro z
    simp only [exteriorPhase, hjc, hQ]
  obtain ⟨h1, h2, h3, h4, h5, h6, o, o1, o2, o3, o4, o5, δ, θ, d1, d2, d3, d4, d5, d6, d7⟩ := h
  have hΦ : (fun w => exteriorPhase b' s (f w) - 2 * δ w + θ w) =
      fun w => exteriorPhase b s (f w) - 2 * δ w + θ w := by
    funext w
    rw [hph]
  refine ⟨h1, h2, h3, h4, he ▸ h5, ht ▸ h6, o, o1.trans (hl _), o2, o3, ht ▸ hi ▸ o4,
    hjc ▸ o5, δ, θ, d1, hjc ▸ d2, hU ▸ d3, hU ▸ d4, hΦ ▸ d5, fun w hw => (d6 w hw).trans ?_,
    fun t htt ht0 => ?_⟩
  · rw [hph]
  · refine (d7 t htt ht0).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hm' : f w ∈ b'.exterior s := h5 hw
    have hm : f w ∈ b.exterior s := he ▸ hm'
    simp only [PlaneRay.mean, if_pos hm, if_pos hm', hext, hph]

variable {k : ℝ}

/-- Part B: the launch data at the two starts. -/
theorem gateData (hk : flowing k) (d : Background) (z : Fin 2 → ℂ) (y : Fin 2 → Ray)
    (hreg : ∀ i, Transfer.regular d.U (z i) (y i))
    (hgeo : ∀ i n, (y i n).geometricTo (Ray.endTime (around d.U (z i)) (y i) n))
    (θ : Fin 2 → ℝ) (c : CutCode)
    (hc : ∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (y i) (c i).2)
    (hX : ∀ i, (y i (c i).2).X ((c i).1 : ℝ) ∈ Ioo 0 fullTurn)
    (U' : Window) (a : ℂ) (ρ : ℝ)
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ)
    (hpole : ‖pole‖ = 1) (K : HalfSheet S sw pole) (M : Fld d.U)
    (hR : cutReport d.U z c y M ∈ TipReports z c U' a)
    (e : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℂ)
    (hp : ∀ i, PreTrack H (fun w => K.m (cutReport d.U z c y M, w)) (spot sw i)
      (Passage.ray d.U (z i) (y i) k (θ i)) ((c i).1 : ℝ) (e i) (p i)) :
    ∃ (j : Fin 2 → ℤ) (ρ' : Fin 2 → ℝ), ∀ i,
      LaunchFlank (y i (c i).2) ((c i).1 : ℝ) k
          (fun w => K.m (cutReport d.U z c y M, (spot sw i : ℂ) + w) - z i)
          (fun w => K.arg (cutReport d.U z c y M, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
        ClearNear (fun w => K.m (cutReport d.U z c y M, (spot sw i : ℂ) + w))
          (past z c (1 - i) (cutReport d.U z c y M) ∪ (points U')ᶜ) (ρ' i) := by
  suffices h : ∀ i, ∃ (j : ℤ) (ρ' : ℝ),
      LaunchFlank (y i (c i).2) ((c i).1 : ℝ) k
          (fun w => K.m (cutReport d.U z c y M, (spot sw i : ℂ) + w) - z i)
          (fun w => K.arg (cutReport d.U z c y M, (spot sw i : ℂ) + w)) j ρ' ∧
        ClearNear (fun w => K.m (cutReport d.U z c y M, (spot sw i : ℂ) + w))
          (past z c (1 - i) (cutReport d.U z c y M) ∪ (points U')ᶜ) ρ' by
    choose j ρ' h using h
    exact ⟨j, ρ', h⟩
  intro i
  obtain ⟨R, hRd⟩ : ∃ R, R = cutReport d.U z c y M := ⟨_, rfl⟩
  have hpast : past z c i R =
      (Passage.ray d.U (z i) (y i) k (θ i)).earlier ((c i).1 : ℝ) := by
    rw [hRd]
    exact past_cutReport hreg hc i k (θ i)
  have htipR : tip z c i R = (Passage.ray d.U (z i) (y i) k (θ i)).pos ((c i).1 : ℝ) := by
    rw [hRd]
    exact tip_cutReport hreg hc i k (θ i)
  have hp' := hp
  rw [← hRd] at hR hp' ⊢
  obtain ⟨hsu, hpc, -, hps, hI, hpm, hpf, -⟩ := hp' i
  obtain ⟨n', hn'⟩ : e i ∈ (Passage.ray d.U (z i) (y i) k (θ i)).I :=
    hI (right_mem_Icc.2 hsu.le)
  obtain ⟨hmono, hhist⟩ := stage_history (hreg i)
  obtain ⟨N, hN⟩ : ∃ N, N = max (c i).2 n' := ⟨_, rfl⟩
  have hnN : (c i).2 ≤ N := hN ▸ le_max_left _ _
  have heN : e i ≤ Ray.endTime (around d.U (z i)) (y i) N :=
    hn'.trans (hmono (hN ▸ le_max_right _ _))
  have hsN : ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (y i) N := hsu.le.trans heN
  have hab : (y i N).absolute ((c i).1 : ℝ) = (y i (c i).2).absolute ((c i).1 : ℝ) :=
    hhist _ _ hnN _ (hc i)
  have hη : ∀ r ≤ ((c i).1 : ℝ), (y i N).η r = (y i (c i).2).η r := fun r hr => by
    have := congrArg (fun q : PlaneRay => q.η r) hab
    simpa [PlaneRay.absolute, min_eq_right hr] using this
  have hUe : (y i N).U ((c i).1 : ℝ) = (y i (c i).2).U ((c i).1 : ℝ) := by
    have := congrArg (fun q : PlaneRay => q.U ((c i).1 : ℝ)) hab
    simpa [PlaneRay.absolute] using this
  have hXe : (y i N).X ((c i).1 : ℝ) = (y i (c i).2).X ((c i).1 : ℝ) := by
    have := congrArg (fun q : PlaneRay => q.X ((c i).1 : ℝ)) hab
    simpa [PlaneRay.absolute] using this
  have hreg' := (hreg i).2.2.1 N
  have hUc : Continuous (y i N).U := hreg'.1.1.1
  have hηc : Continuous (y i N).η := hreg'.1.1.2
  have hgT : (y i N).geometricTo (e i) := (N27_1.InitialGeometry (hgeo i N) heN).1
  have hpos : ∀ t ≤ Ray.endTime (around d.U (z i)) (y i) N,
      (Passage.ray d.U (z i) (y i) k (θ i)).pos t = (y i N).η t + z i := by
    intro t ht
    have htI : t ∈ (Passage.ray d.U (z i) (y i) k (θ i)).I := ⟨N, ht⟩
    rw [passage_pos (hreg i) htI]
    exact atPoint_stage (hreg i) ht
  -- the chart at the start
  have hch := K.chart R
  have hshift : MapsTo (fun w => (spot sw i : ℂ) + w) H H := fun w hw => by
    show 0 < ((spot sw i : ℂ) + w).im
    simpa [Complex.add_im] using (show 0 < w.im from hw)
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => K.m (R, (spot sw i : ℂ) + w) - z i := ⟨_, rfl⟩
  have hfa : ∀ w, f w = K.m (R, (spot sw i : ℂ) + w) - z i := fun w => by rw [hf]
  rw [← hf]
  have hfd : DifferentiableOn ℂ f H := by
    rw [hf]
    exact (hch.1.comp (differentiable_id.const_add _).differentiableOn hshift).sub_const _
  have hfi : InjOn f H := by
    intro w hw w' hw' h
    rw [hfa, hfa] at h
    exact add_left_cancel (hch.2.1.injOn (hshift hw) (hshift hw') (sub_left_inj.1 h))
  have hdom : reportDomain z c U' a ρ R =
      connectedComponentIn (points U' \ (past z c 0 R ∪ past z c 1 R)) a := if_pos hR.1
  have hsubp : past z c i R ⊆ past z c 0 R ∪ past z c 1 R := by
    intro q hq
    rcases (show i = 0 ∨ i = 1 by omega) with h | h
    · exact Or.inl (h ▸ hq)
    · exact Or.inr (h ▸ hq)
  have htr : ∀ q ∈ (y i N).trace ((c i).1 : ℝ), q + z i ∈ past z c i R := by
    rintro q (rfl | ⟨r, hr, rfl⟩)
    · rw [zero_add, hpast]
      exact anchor_mem_earlier hreg hc i k (θ i) le_rfl
    · rw [hpast]
      have hr' : r ≤ ((c i).1 : ℝ) := hr
      rw [← hpos r (hr'.trans hsN)]
      exact subset_closure (mem_image_of_mem _ ⟨time_mem hreg hc i k (θ i) hr', hr'⟩)
  have hav : ∀ w ∈ H, f w ∉ (y i N).trace ((c i).1 : ℝ) := by
    intro w hw h
    have h1 := hsubp (htr _ h)
    have h2 : f w + z i ∈ reportDomain z c U' a ρ R := by
      rw [hfa, sub_add_cancel]
      exact hch.2.1.mapsTo (hshift hw)
    rw [hdom] at h2
    exact (connectedComponentIn_subset _ _ h2).2 h1
  have hvH : ∀ t ∈ Ioc ((c i).1 : ℝ) (e i), p i t - (spot sw i : ℂ) ∈ H := fun t ht => by
    show 0 < (p i t - (spot sw i : ℂ)).im
    simpa [Complex.sub_im] using (show 0 < (p i t).im from hpm ht)
  have hmp : ∀ t ∈ Ioc ((c i).1 : ℝ) (e i), K.m (R, p i t) = (y i N).η t + z i := by
    intro t ht
    have h : K.m (R, p i t) = (Passage.ray d.U (z i) (y i) k (θ i)).pos t := hpf t ht
    rw [h]
    exact hpos t (ht.2.trans heN)
  have hfv : ∀ t ∈ Ioc ((c i).1 : ℝ) (e i), f (p i t - (spot sw i : ℂ)) = (y i N).η t := by
    intro t ht
    rw [hfa, add_sub_cancel, hmp t ht, add_sub_cancel_right]
  have hcl : IsCompact ((y i N).trace ((c i).1 : ℝ)) :=
    isCompact_insert_image_Iic hηc hreg'.2 _
  have hopen : IsOpen (pt '' (y i N).trace ((c i).1 : ℝ))ᶜ :=
    (hcl.image (show Continuous pt from OnePoint.continuous_coe)).isClosed.isOpen_compl
  have hpt : ∀ q, q ∉ (y i N).trace ((c i).1 : ℝ) →
      pt q ∈ (pt '' (y i N).trace ((c i).1 : ℝ))ᶜ := by
    rintro q hq ⟨r, hr, h⟩
    exact hq (OnePoint.coe_injective h ▸ hr)
  -- the future of the arm lies in the exterior
  have hext : ∀ t ∈ Ioo ((c i).1 : ℝ) (e i),
      (y i N).η t ∈ (y i N).exterior ((c i).1 : ℝ) := by
    intro t ht
    have ht' : t ∈ Ioc ((c i).1 : ℝ) (e i) := ⟨ht.1, ht.2.le⟩
    have hnt : (y i N).η t ∉ (y i N).trace ((c i).1 : ℝ) := hfv t ht' ▸ hav _ (hvH t ht')
    obtain ⟨-, hat, -, hst⟩ := (hgeo i N).2.2.2 _ hsN
    have hτ0 : (0 : ℝ) ≤ t - ((c i).1 : ℝ) := by linarith [ht.1]
    have hτt : ((c i).1 : ℝ) + ((t - ((c i).1 : ℝ)).toNNReal : ℝ) = t := by
      rw [Real.coe_toNNReal _ hτ0]
      ring
    have hstep := hst (t - ((c i).1 : ℝ)).toNNReal (by rw [hτt]; exact ht.2.le.trans heN)
    have hWc : Continuous ((y i N).inward ((c i).1 : ℝ)).W := by
      unfold PlaneRay.inward
      exact continuous_const.sub
        ((hUc.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have htip := IGBlueprint.Lib.RadSew.tip_mem_closure hWc hstep.1
    have hq := hstep.2.1
    rw [hτt] at hq
    have hcon : ContinuousOn ((y i N).inv ((c i).1 : ℝ)) (closure disc) := hat.1.1.2
    have hmap : MapsTo ((y i N).inv ((c i).1 : ℝ)) disc
        (unboundedComp ((y i N).trace ((c i).1 : ℝ))) := hat.1.1.1.2.2.1.mapsTo
    have h1 := image_closure_subset_closure_image (show Continuous pt from
      OnePoint.continuous_coe) (mem_image_of_mem pt htip)
    have h2 : pt ((y i N).η t) ∈
        closure (unboundedComp ((y i N).trace ((c i).1 : ℝ))) := by
      rw [← hq]
      exact closure_mono hmap.image_subset (hcon.image_closure (mem_image_of_mem _ h1))
    exact mem_component_of_mem_closure hopen h2 (hpt _ hnt)
  have hfm : MapsTo f H ((y i N).exterior ((c i).1 : ℝ)) := by
    have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    have him : IsPreconnected ((fun w => pt (f w)) '' H) :=
      hHc.image _ ((show Continuous pt from OnePoint.continuous_coe).comp_continuousOn
        hfd.continuousOn)
    have hsub : (fun w => pt (f w)) '' H ⊆ (pt '' (y i N).trace ((c i).1 : ℝ))ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hpt _ (hav w hw)
    have ht0 : (((c i).1 : ℝ) + e i) / 2 ∈ Ioo ((c i).1 : ℝ) (e i) :=
      ⟨by linarith, by linarith⟩
    have ht0' : (((c i).1 : ℝ) + e i) / 2 ∈ Ioc ((c i).1 : ℝ) (e i) := ⟨ht0.1, ht0.2.le⟩
    have hx0 : pt (f (p i ((((c i).1 : ℝ) + e i) / 2) - (spot sw i : ℂ))) ∈
        connectedComponentIn (pt '' (y i N).trace ((c i).1 : ℝ))ᶜ IGBlueprint.pole := by
      rw [hfv _ ht0']
      exact hext _ ht0
    have h := him.subset_connectedComponentIn
      (mem_image_of_mem (fun w => pt (f w)) (hvH _ ht0')) hsub
    rw [← connectedComponentIn_eq hx0] at h
    exact fun w hw => h (mem_image_of_mem (fun w => pt (f w)) hw)
  -- boundary values
  obtain ⟨hGc, hGe, hGfr, -, -, -⟩ := S.ends R hR
  have hτ : 0 < (S.tau sw pole R).im := startTau_im_pos _ _ _
  have hshift0 : MapsTo (fun w => (spot sw i : ℂ) + w) {w : ℂ | 0 ≤ w.im} {w : ℂ | 0 ≤ w.im} :=
    fun w hw => by
      show 0 ≤ ((spot sw i : ℂ) + w).im
      simpa [Complex.add_im] using (show 0 ≤ w.im from hw)
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w =>
      extendFrom D (S.F R) (startMob pole (S.tau sw pole R) ((spot sw i : ℂ) + w)) := ⟨_, rfl⟩
  have hgc : ContinuousOn g {w : ℂ | 0 ≤ w.im} := by
    rw [hg]
    refine hGc.comp ((continuousOn_startMob hτ).comp
      (continuous_const.add continuous_id).continuousOn hshift0) fun w hw => ?_
    exact mem_closedBall_zero_iff.2 (norm_startMob_upper hpole hτ (hshift0 hw)).1
  have hgf : ∀ w ∈ H, K.m (R, (spot sw i : ℂ) + w) = g w := by
    intro w hw
    rw [K.eq, hg]
    exact (hGe ((bijOn_startMob hpole hτ).mapsTo (hshift hw))).symm
  have hlim : ∀ t : ℝ,
      Tendsto (fun w => K.m (R, (spot sw i : ℂ) + w)) (𝓝[H] (t : ℂ)) (𝓝 (g t)) := by
    intro t
    have h : ContinuousWithinAt g {w : ℂ | 0 ≤ w.im} t := hgc t (by simp)
    exact (h.mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => le_of_lt hw)).congr'
      (eventually_nhdsWithin_of_forall fun w hw => (hgf w hw).symm)
  have hnb : ∀ t : ℝ, (𝓝[H] (t : ℂ)).NeBot := by
    intro t
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h : closure H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOf_lt_im 0
    rw [h]
    simp
  have hev : ∀ᶠ t in 𝓝[>] ((c i).1 : ℝ), t ∈ Ioc ((c i).1 : ℝ) (e i) := Ioc_mem_nhdsGT hsu
  have hv0 : Tendsto (fun t => p i t - (spot sw i : ℂ)) (𝓝[>] ((c i).1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (p i) (𝓝[>] ((c i).1 : ℝ)) (𝓝 (p i ((c i).1 : ℝ))) := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hsu]
      exact (hpc _ (left_mem_Icc.2 hsu.le)).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have h' := h.sub_const (spot sw i : ℂ)
    rwa [hps, sub_self] at h'
  have hg0 : g 0 = tip z c i R := by
    have h1 : Tendsto (fun t => g (p i t - (spot sw i : ℂ))) (𝓝[>] ((c i).1 : ℝ))
        (𝓝 (g 0)) := by
      have h : ContinuousWithinAt g {w : ℂ | 0 ≤ w.im} 0 := hgc 0 (by simp)
      refine h.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv0, hev.mono fun t ht => ?_⟩)
      exact le_of_lt (show 0 < (p i t - (spot sw i : ℂ)).im from hvH t ht)
    have h2 : Tendsto (fun t => g (p i t - (spot sw i : ℂ))) (𝓝[>] ((c i).1 : ℝ))
        (𝓝 ((y i N).η ((c i).1 : ℝ) + z i)) := by
      refine (((hηc.add continuous_const).tendsto ((c i).1 : ℝ)).mono_left
        nhdsWithin_le_nhds).congr' (hev.mono fun t ht => ?_)
      show (y i N).η t + z i = g (p i t - (spot sw i : ℂ))
      rw [← hgf _ (hvH t ht), add_sub_cancel, hmp t ht]
    rw [htipR, hpos _ hsN]
    exact tendsto_nhds_unique h1 h2
  have hpclosed : IsClosed (past z c (1 - i) R) := isClosed_closure
  have hgR : Continuous fun t : ℝ => g t :=
    hgc.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ points U' \ past z c (1 - i) R := by
    refine hgR.continuousAt.preimage_mem_nhds ((U'.isOpen.sdiff hpclosed).mem_nhds ?_)
    rw [Complex.ofReal_zero, hg0]
    exact ⟨(hR.2 i).1, (hR.2 i).2.1⟩
  have hbd : ∀ t : ℝ, g t ∈ points U' \ past z c (1 - i) R → g t ∈ past z c i R := by
    intro t ht
    by_contra hni
    have hsph : startMob pole (S.tau sw pole R) ((spot sw i : ℂ) + t) ∈ sphere (0 : ℂ) 1 := by
      refine mem_sphere_zero_iff_norm.2 ((norm_startMob_upper hpole hτ (hshift0 ?_)).2 ?_)
      · simp
      · simp
    have hfr := hGfr hsph
    have hgt : g t = extendFrom D (S.F R)
        (startMob pole (S.tau sw pole R) ((spot sw i : ℂ) + t)) := by rw [hg]
    rw [← hgt, hdom] at hfr
    have hW : IsOpen (points U' \ (past z c 0 R ∪ past z c 1 R)) :=
      U'.isOpen.sdiff (isClosed_closure.union isClosed_closure)
    have hgW : g t ∈ points U' \ (past z c 0 R ∪ past z c 1 R) := by
      refine ⟨ht.1, ?_⟩
      have h2 := ht.2
      rcases (show i = 0 ∨ i = 1 by omega) with h | h <;> subst h
      · rintro (h | h)
        exacts [hni h, h2 h]
      · rintro (h | h)
        exacts [h2 h, hni h]
    have hmem := mem_component_of_mem_closure hW hfr.1 hgW
    exact hfr.2 (hW.connectedComponentIn.subset_interior_iff.2 Subset.rfl hmem)
  have htr' : past z c i R ⊆ (fun x => x + z i) '' (y i N).trace ((c i).1 : ℝ) := by
    rw [hpast]
    refine closure_minimal ?_ (hcl.image (continuous_id.add continuous_const)).isClosed
    rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
    have hr' : r ≤ ((c i).1 : ℝ) := hr
    exact ⟨(y i N).η r, Or.inr ⟨r, hr', rfl⟩, (hpos r (hr'.trans hsN)).symm⟩
  have htip : ∀ᶠ t : ℝ in 𝓝 0, ∃ q ∈ (y i N).trace ((c i).1 : ℝ),
      Tendsto f (𝓝[H] (t : ℂ)) (𝓝 q) := by
    refine hnear.mono fun t ht => ?_
    obtain ⟨q, hq, h⟩ := htr' (hbd t ht)
    refine ⟨q, hq, ?_⟩
    have h' := (hlim t).sub_const (z i)
    rw [← h, add_sub_cancel_right] at h'
    rw [hf]
    exact h'
  have hv : Tendsto (fun t => p i t - (spot sw i : ℂ)) (𝓝[>] ((c i).1 : ℝ)) (𝓝[H] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hv0, hev.mono fun t ht => hvH t ht⟩
  obtain ⟨o, ho1, hov, hou, -, hrd, hjt, δ, Θ, hδc, hδa, hδt, hθt, hlift, htail⟩ :=
    start_flank (b := y i N) (s := ((c i).1 : ℝ)) (T := e i) (k := k) hk hgT hUc hsu
      (hXe ▸ hX i) hfd hfi hfm htip hext hv (hev.mono hfv)
  have hA : Lift H f (fun w => K.arg (R, (spot sw i : ℂ) + w)) := by
    refine ⟨hch.2.2.1.1.comp (continuous_const.add continuous_id).continuousOn hshift,
      fun w hw => ?_⟩
    have hd : deriv f w = deriv (fun w => K.m (R, w)) ((spot sw i : ℂ) + w) := by
      rw [hf, deriv_sub_const]
      exact deriv_comp_const_add (fun w => K.m (R, w)) (spot sw i : ℂ) w
    rw [hd]
    exact hch.2.2.1.2 _ (hshift hw)
  obtain ⟨j, hj⟩ := exists_turns (fun _ _ => rfl) hA hlift
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 (hnear.and (htip.and htail))
  have hr' : ∀ t ∈ Ioo (-min r (1 / 4)) (min r (1 / 4)), dist t 0 < r := by
    intro t ht
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h := min_le_left r (1 / 4)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨-j, min r (1 / 4), ?_, ?_⟩
  · refine launchFlank_congr hη hUe hXe ?_
    refine ⟨lt_min hr0 (by norm_num), min_le_right _ _, hfd, hfi, hfm,
      fun t ht => (hr (hr' t ht)).2.1, o, ho1, hov, hou, hrd, hjt, δ, Θ, hδc, hδa, hδt, hθt,
      hlift, fun w hw => ?_, fun t ht ht0 => (hr (hr' t ht)).2.2 ht0⟩
    have h := hj w hw
    push_cast
    linear_combination h
  · intro t ht q hq
    have := hnb t
    have h := (hr (hr' t ht)).1
    rw [tendsto_nhds_unique hq (hlim t)]
    rintro (h1 | h1)
    exacts [h.2 h1, h1 h.1]

end IGBlueprint.Lib.N27_3
