import IGBlueprint.Lib.N79_1ConMeetWeak
import IGBlueprint.Lib.N79_1ConMeetHalf
import IGBlueprint.Lib.N79_1ConEdgeSample
import IGBlueprint.Lib.N79_1HitHitMovedRoot
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N62_4ChartUniform

/-! # Node 79.1: `HitMoved`, the case in which line 1 moved the force mark: root over four stated lemmas (igx-s4)

`HitMoved` gives s3's `StartHit` and `StartHitStopped` (`StartForceRoot`).  The stopped tail `H` of line 2 and the edge
line `E` of `J` from its force mark are two usual samples of one opening word, whose fields differ by a conformal change
of coordinates near the common root; `half_start_extends` (igx-s3) then gives a common initial arc.

Stated lemmas: `EdgeSample` (E is a sample), `ArcTouch` and `PocketSample` (line 1 closed the mark on the old edge),
`SelfSample` (line 1 closed it by touching itself).  Route: ig-max, `ig-79.1-contact-with-line-1`.

Test at `r < q λ/2`: line 1 touches the old edge beyond the force mark (weight `r/λ-2 ∈ (-2, q/2-2)`) on a perfect set,
so the mark it cuts off is a limit of earlier contacts. In the same range it can touch its own translate by `2πi`
(angle gap `r/χ` below the critical one), so `SelfSample` is not empty there. For `r ≥ q λ/2` neither contact occurs
and the hypotheses of `ArcTouch`, `PocketSample`, `SelfSample` are null. Near weight `-2` (small `r`) the contacts are
dense; nothing changes. Lines touch the boundary only at new records, which `SimpleStage` allows.

Proof hints. `EdgeSample`: the word is legal (`eword_legal`), so `N79_1Usual.ae_usual_steps` (igx-s3) gives the usual
sample with `b.line = a.path.map (translate x)`; `Steps.line` is by definition the translate of the graph path of
`pullAdd hWin (z ↦ z + x) (θ χ)` of the field; `edgeLine` is that line up to its first exit from the half disc; `edge_ae`
moves any predicate from `b.law` to `J.gaussian`. `SelfSample`: cut line 1 at an earlier time, the point is then on the
old edge of the intermediate piece.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory
open Set Topology Filter Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate ComplexOrder
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity
open QuantumZipper (H Hbar)

/-- The rotated value map `x ↦ -i·x` is continuous on the finite points of the sphere. -/
theorem rot_continuousOn : ContinuousOn (fun x : Sph => pt (-Complex.I * value x)) (range pt) := by
  have hI : (-Complex.I) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hR : Continuous (atInfinity fun z : ℂ => -Complex.I * z) :=
    (Homeomorph.mulLeft₀ (-Complex.I) hI).onePointCongr.continuous
  refine hR.continuousOn.congr ?_
  rintro _ ⟨z, rfl⟩
  rfl

/-- A beginning of a curve which misses `E` is a beginning of the curve cut at its first visit
to `E`. -/
theorem prefix_through' {B c : Curve} {E : Set Sph} (hB : B.Prefix c) (hd : Disjoint B.trace E) :
    B.Prefix (c.through E) := by
  obtain ⟨τ, hτ, rfl⟩ := hB
  refine StrongMarkov.prefix_part hτ (N4_1.firstTime_mem c E) (not_lt.1 fun h => ?_)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
  rcases ht with rfl | ⟨ht, htE⟩
  · exact absurd hτ.2 (not_le.2 hlt)
  · refine disjoint_left.1 hd ?_ htE
    rw [N15_1.trace_part c le_rfl hτ.1 hτ.2]
    exact ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩

/-- A curve cut at its first visit to `E` stays in a closed set `F` that contains the
complement of `E`, provided it does not start in `E`. -/
theorem through_trace_sub_es {c : Curve} {E F : Set Sph} (hF : IsClosed F) (hEF : Eᶜ ⊆ F)
    (h0 : c.run 0 ∉ E) : (c.through E).trace ⊆ F := by
  intro q hq
  obtain ⟨s, hs, rfl⟩ := N4_1.trace_through_subset c E hq
  obtain ⟨hT0, hT1⟩ := N4_1.firstTime_mem c E
  have hlt : ∀ u ∈ Ico (0:ℝ) (c.firstTime E), c.run u ∈ F := fun u hu => hEF fun huE =>
    absurd (N4_1.firstTime_le ⟨hu.1, hu.2.le.trans hT1⟩ huE) (not_le.2 hu.2)
  rcases hs.2.lt_or_eq with h | h
  · exact hlt s ⟨hs.1, h⟩
  · rcases hT0.eq_or_lt with hz | hz
    · rw [h, ← hz]
      exact hEF h0
    · have hcl : c.firstTime E ∈ closure (Ico 0 (c.firstTime E)) := by
        rw [closure_Ico hz.ne]
        exact ⟨hz.le, le_rfl⟩
      have hm := (N17_2Window.continuous_run c).continuousWithinAt.mem_closure_image hcl
      rw [h]
      exact closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact hlt u hu) hF hm

/-- If two points of `S` have different images, a curve whose initial piece up to time `v`
traces the image of `S` has `v > 0`. -/
theorem pos_of_image {L : Curve} {f : ℂ → Sph} {S : Set ℂ} {z₁ z₂ : ℂ} (h₁ : z₁ ∈ S) (h₂ : z₂ ∈ S)
    (hne : f z₁ ≠ f z₂) {v : ℝ} (hv : 0 ≤ v) (h : L.run '' Icc 0 v = f '' S) : 0 < v := by
  rcases hv.eq_or_lt with h0 | h0
  · rw [← h0, Icc_self, image_singleton] at h
    have m₁ : f z₁ ∈ ({L.run 0} : Set Sph) := h ▸ mem_image_of_mem f h₁
    have m₂ : f z₂ ∈ ({L.run 0} : Set Sph) := h ▸ mem_image_of_mem f h₂
    exact absurd ((mem_singleton_iff.1 m₁).trans (mem_singleton_iff.1 m₂).symm) hne
  · exact h0

/-- Near its root, the cut and rotated line of a usual stage starts with the chart image of
every piece of track that stays in the ball of radius `ρ`. -/
theorem track_image (a : Stage) (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : a.life = ⊤) (hs : N2_8.SimpleStage a) (y c ε ρ : ℝ) (hρε : ρ + |y - c| ≤ ε)
    (t : ℝ≥0) (ht : 0 < t) (hsub : a.track t ⊆ ball (0:ℂ) ρ) :
    ∃ v ∈ Ioc (0 : ℝ) 1, (((a.path.map (translate ((-y : ℝ) : ℂ))).through
        (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε})ᶜ).map
          (fun x => pt (-Complex.I * value x))).run '' Icc 0 v =
      (fun z => pt (-Complex.I * (z - (y : ℂ)))) '' a.track t := by
  have hL := clock_raw_pos_alive hg hW hW0 (by simp [hl])
  have hTc : Continuous (translate ((-y : ℝ) : ℂ)) :=
    (Homeomorph.addRight (((-y : ℝ) : ℂ))).onePointCongr.continuous
  have hseg := segment_prefix_path_alive hg hL t
  have htr := trace_segment_generated hg t
  have hP1 : ((a.segment t).map (translate ((-y : ℝ) : ℂ))).Prefix
      (a.path.map (translate ((-y : ℝ) : ℂ))) := N42_2.map_prefix hTc.continuousOn hseg
  have htr1 : ((a.segment t).map (translate ((-y : ℝ) : ℂ))).trace =
      translate ((-y : ℝ) : ℂ) '' (pt '' a.track t) := by
    rw [N62_6Fin.trace_map' hTc.continuousOn, htr]
  -- Every point of the moved track lies in the closed half disc of center `-c` and radius `ε`.
  have hin : ∀ z ∈ a.track t, z + ((-y : ℝ) : ℂ) ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε} := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hz : ‖a.η s‖ < ρ := mem_ball_zero_iff.1 (hsub ⟨s, hs, rfl⟩)
    have him : 0 ≤ (a.η s).im := hg.2.1 s (by rw [hl]; exact le_top)
    refine ⟨by simpa using him, ?_⟩
    have e : a.η s + ((-y : ℝ) : ℂ) + (c : ℂ) = a.η s + ((c - y : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    calc ‖a.η s + ((c - y : ℝ) : ℂ)‖ ≤ ‖a.η s‖ + ‖((c - y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖a.η s‖ + |y - c| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      _ < ε := by linarith
  have hdisj : Disjoint ((a.segment t).map (translate ((-y : ℝ) : ℂ))).trace
      (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε})ᶜ := by
    rw [htr1, Set.disjoint_compl_right_iff_subset]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, hin z hz, rfl⟩
  have hP2 := prefix_through' hP1 hdisj
  have hrun0 : (a.path.map (translate ((-y : ℝ) : ℂ))).run 0 ∉
      (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε})ᶜ := by
    obtain ⟨v₁, hv₁, e₁⟩ := hP1
    have hm : (a.path.map (translate ((-y : ℝ) : ℂ))).run 0 ∈
        ((a.segment t).map (translate ((-y : ℝ) : ℂ))).trace := by
      rw [← e₁, N15_1.trace_part _ le_rfl hv₁.1 hv₁.2]
      exact ⟨0, ⟨le_rfl, hv₁.1⟩, rfl⟩
    exact disjoint_left.1 hdisj hm
  have hK : IsClosed (pt '' closedBall (-(c : ℂ)) ε) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hthr := through_trace_sub_es hK (by
      intro q hq
      rw [compl_compl] at hq
      obtain ⟨ζ, hζ, rfl⟩ := hq
      refine ⟨ζ, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hζ.2.le) hrun0
  have hsubpt : ((a.path.map (translate ((-y : ℝ) : ℂ))).through
      (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε})ᶜ).trace ⊆ range pt := fun q hq => by
    obtain ⟨ζ, -, rfl⟩ := hthr hq
    exact ⟨ζ, rfl⟩
  obtain ⟨v, hv, ev⟩ := N42_2.map_prefix (rot_continuousOn.mono hsubpt) hP2
  have htr2 : (((a.segment t).map (translate ((-y : ℝ) : ℂ))).map
      (fun x => pt (-Complex.I * value x))).trace = (fun x : Sph => pt (-Complex.I * value x)) ''
        (translate ((-y : ℝ) : ℂ) '' (pt '' a.track t)) := by
    rw [N62_6Fin.trace_map' (rot_continuousOn.mono ?_), htr1]
    rw [htr1]
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact ⟨_, rfl⟩
  have himg' : (((a.path.map (translate ((-y : ℝ) : ℂ))).through
      (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε})ᶜ).map
        (fun x => pt (-Complex.I * value x))).run '' Icc 0 v =
      (fun z => pt (-Complex.I * (z - (y : ℂ)))) '' a.track t := by
    rw [← N15_1.trace_part _ le_rfl hv.1 hv.2, ev, htr2, image_image, image_image]
    refine image_congr fun z _ => ?_
    show pt (-Complex.I * (z + ((-y : ℝ) : ℂ))) = pt (-Complex.I * (z - (y : ℂ)))
    congr 2
    push_cast
    ring
  have hne : pt (-Complex.I * (a.η 0 - (y : ℂ))) ≠ pt (-Complex.I * (a.η t - (y : ℂ))) := by
    intro e
    have e1 : -Complex.I * (a.η 0 - (y : ℂ)) = -Complex.I * (a.η t - (y : ℂ)) :=
      OnePoint.coe_injective e
    have e2 : a.η 0 = a.η t :=
      sub_left_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e1)
    have e3 : (0 : ℝ≥0) = t := hs.1 (by simp [hl]) (by simp [hl]) e2
    exact ht.ne e3
  exact ⟨v, ⟨pos_of_image (f := fun z => pt (-Complex.I * (z - (y : ℂ)))) (S := a.track t)
    ⟨0, left_mem_Icc.2 bot_le, rfl⟩ ⟨t, right_mem_Icc.2 bot_le, rfl⟩ hne hv.1 himg', hv.2⟩,
    himg'⟩

/-- Restricting the moved field to `VW ρ` only reads the field on the half disc. -/
theorem field_eq (y c ε ρ θ : ℝ) (hρε : ρ + |y - c| ≤ ε) (g : HField) :
    restrictField (VW ρ) (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => θ) g) =
      pullAdd (VW ρ) (fun z => z - (y : ℂ)) (fun _ => θ) (restrictField (halfDisc c ε) g) := by
  have e : (fun z : ℂ => z + ((-y : ℝ) : ℂ)) = fun z => z - (y : ℂ) := by
    funext z
    push_cast
    ring
  rw [e]
  have hd : DifferentiableOn ℂ (fun z : ℂ => z - (y : ℂ)) (points (VW ρ)) :=
    (differentiable_id.sub_const _).differentiableOn
  have hi : InjOn (fun z : ℂ => z - (y : ℂ)) (points (VW ρ)) :=
    fun _ _ _ _ h => sub_left_injective h
  have hVW : VW ρ ≤ hWin := fun z hz => hz.2
  have hmapH : MapsTo (fun z : ℂ => z - (y : ℂ)) (points hWin) (points hWin) := by
    intro z hz
    have hz' : 0 < z.im := hz
    show 0 < (z - (y : ℂ)).im
    simpa using hz'
  have hSo : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  have hD : AnnularCut.halfDisc c ε ≤ hWin := fun z hz =>
    (interior_subset (s := {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε}) hz).1
  have hmapD : MapsTo (fun z : ℂ => z - (y : ℂ)) (points (VW ρ))
      (points (AnnularCut.halfDisc c ε)) := by
    intro z hz
    show z - (y : ℂ) ∈ interior {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε}
    rw [hSo.interior_eq]
    have hz1 : ‖z‖ < ρ := mem_ball_zero_iff.1 hz.1
    have hz2 : 0 < z.im := hz.2
    refine ⟨by simpa using hz2, ?_⟩
    have e2 : z - (y : ℂ) + (c : ℂ) = z + ((c - y : ℝ) : ℂ) := by push_cast; ring
    rw [e2]
    calc ‖z + ((c - y : ℝ) : ℂ)‖ ≤ ‖z‖ + ‖((c - y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + |y - c| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      _ < ε := by linarith
  have hdH : DifferentiableOn ℂ (fun z : ℂ => z - (y : ℂ)) (points hWin) :=
    (differentiable_id.sub_const _).differentiableOn
  have hiH : InjOn (fun z : ℂ => z - (y : ℂ)) (points hWin) :=
    fun _ _ _ _ h => sub_left_injective h
  rw [N21_2.restrictField_pullAdd hVW hdH hiH hmapH continuousOn_const,
    N27_1.pullAdd_restrict_input hD hd hi hmapD continuousOn_const]

/-- Under the law of the steps, the moved field and its graph path lie almost surely in
every set that is full for the paired law of the word. -/
theorem ae_mem_steps {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    {U : Set (Word × (Curve × HField))}
    (hU : ∀ᵐ z ∂paired k (b.word k x θ), (b.word k x θ, z) ∈ U) :
    ∀ᵐ h ∂b.law, (b.word k x θ, (graphPath k (b.word k x θ)
      (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h),
        pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)) ∈ U := by
  have hw := N5_2.word_ordered b k x θ
  have := N42_1Fin.prob_law hk hb
  obtain ⟨η, ζ, hF⟩ :=
    N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  -- Under the paired law the path is the graph path of the field.
  have hG : ∀ᵐ z ∂paired k (b.word k x θ),
      (b.word k x θ, (graphPath k (b.word k x θ) z.2, z.2)) ∈ U := by
    filter_upwards [hU, (N15_6.fieldGraph_graphPath hk.1 hw).2] with z h1 h2
    rw [h2]
    exact h1
  rw [← hP.2] at hG
  filter_upwards [ae_of_ae_map hP.1 hG] with ω hω
  have e : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) ω = h' ω :=
    N27_4Fin.translate_eq (hT ω)
  rw [e]
  exact hω

/-- For fixed rational `c, ε`, almost surely the edge line at the force mark comes from a usual
sample whose path and moved field lie in `U`. -/
theorem ae_sample (p : PairParameters) (hp : p.good) (J : AnnularCut) (hm : J.marked)
    {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U)
    (hfull : ∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) (c ε : ℚ)
    (ok : EdgeOk p J true (c,ε,J.force)) :
    ∀ᵐ X ∂J.gaussian p, ∃ a g, N79_1.EdgeSample p J true c ε J.force U X a g ∧
      (eword p J c ε, (a.path, pullAdd hWin (fun z => z + ((-J.force : ℝ) : ℂ))
        (fun _ => pathAngle p true * chi p.q) g)) ∈ U := by
  have hk : flowing p.q := hp.1
  have hl := eword_legal p hp J hm c ε ok
  obtain ⟨hε₀, hsmall₀, -, -, hready⟩ := id ok
  have hε : (0 : ℝ) < ε := by exact_mod_cast hε₀
  have hsmall : 2 * (ε : ℝ) < min π J.modulus := by exact_mod_cast hsmall₀
  obtain ⟨hb, hval⟩ := edgeSteps_spec p J (c : ℝ) hε
  have hEV : EdgeVersion p J true (c : ℝ) (ε : ℝ) J.force
      (Classical.epsilon (EdgeVersion p J true (c : ℝ) (ε : ℝ) J.force)) :=
    Classical.epsilon_spec ((edgeWords p J hp true).member c ε J.force ok)
  have h1 := ae_usual_steps hk hb (-J.force) (pathAngle p true) hready hl hU hfull
  have h2 := ae_mem_steps hk hb (-J.force) (pathAngle p true) (hfull _ hready)
  have hQ := edge_ae p J (edgeFacts_marked p J hm) (m := (c : ℝ)) (R := (ε : ℝ))
    (ρ := 2 * (ε : ℝ)) hε (by linarith) hsmall.le _ hb (Finset.finite_toSet _)
    (fun t ht htc => by
      obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
      rw [hval t htc, min_eq_right (by linarith), max_eq_right (by linarith)])
    (Q := fun k => ∃ h : HField, restrictField (AnnularCut.halfDisc (c : ℝ) (ε : ℝ)) h = k ∧
      ∃ a, N79_1.Usual p.q (eword p J c ε) U a
          (pullAdd hWin (fun z => z + ((-J.force : ℝ) : ℂ))
            (fun _ => pathAngle p true * chi p.q) h) ∧
        Classical.epsilon (EdgeVersion p J true (c : ℝ) (ε : ℝ) J.force) k =
          (a.path.map (translate ((-J.force : ℝ) : ℂ))).through
            (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < (ε : ℝ)})ᶜ ∧
        (eword p J c ε, (a.path, pullAdd hWin (fun z => z + ((-J.force : ℝ) : ℂ))
          (fun _ => pathAngle p true * chi p.q) h)) ∈ U)
    (by
      filter_upwards [h1, h2, hEV.2] with h ⟨a, hua, hline⟩ e2 e3
      refine ⟨h, rfl, a, hua, e3.trans (by rw [hline]), ?_⟩
      rw [← hua.line]
      exact e2)
  filter_upwards [hQ] with X ⟨h, hres, a, hua, hlin, hmem⟩
  exact ⟨a, h, ⟨hua, hres, hlin⟩, hmem⟩

theorem edgeSample (p : PairParameters) (hp : p.good) : EdgeSample p := by
  intro U hU hfull J hm _
  have h1 : ∀ c ε : ℚ, ∀ᵐ X ∂J.gaussian p, EdgeOk p J true (c,ε,J.force) →
      ∃ a g, N79_1.EdgeSample p J true c ε J.force U X a g ∧
        (eword p J c ε, (a.path, pullAdd hWin (fun z => z + ((-J.force : ℝ) : ℂ))
          (fun _ => pathAngle p true * chi p.q) g)) ∈ U := by
    intro c ε
    by_cases hok : EdgeOk p J true (c,ε,J.force)
    · filter_upwards [ae_sample p hp J hm hU hfull c ε hok] with X hX _
      exact hX
    · exact ae_of_all _ fun _ h => absurd h hok
  have h2 : ∀ᵐ X ∂J.gaussian p, ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      ∃ a g, N79_1.EdgeSample p J true c ε J.force U X a g ∧
        (eword p J c ε, (a.path, pullAdd hWin (fun z => z + ((-J.force : ℝ) : ℂ))
          (fun _ => pathAngle p true * chi p.q) g)) ∈ U := by
    rw [ae_all_iff]
    intro c
    rw [ae_all_iff]
    exact h1 c
  filter_upwards [h2] with X hX c ε hok ρ _ hρε
  obtain ⟨a, g, hS, hmem⟩ := hX c ε hok
  refine ⟨a, _, ⟨hS.usual.gen, hS.usual.cont, hS.usual.zero, hS.usual.top, hS.usual.stage, hmem⟩,
    ?_, ?_⟩
  · rw [field_eq J.force c ε ρ _ hρε, hS.field]
    rfl
  · intro t ht hsub
    have e : forceLine p J X c ε = (rawLine p J true c ε J.force X).map
        (fun x => pt (-Complex.I * value x)) := rfl
    rw [e, hS.line]
    exact track_image a hS.usual.gen hS.usual.cont hS.usual.zero hS.usual.top hS.usual.stage
      J.force c ε ρ hρε t ht hsub

end IGBlueprint.Root79Line2

