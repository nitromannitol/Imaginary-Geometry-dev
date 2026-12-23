import IGBlueprint.Lib.N47_4FinVSim

/-!
# Node 47.4: single hits are dense in time

`US G`: the map `G` of the half-plane is uniformly continuous in the metric of the sphere; this has a continuous extension to the closed half-plane
(`US.ext`, `US.of_ext`) and is a measurable condition (`measurable_US`). `emb_logG`: the chart read from any log is an embedding. `hit_dense`: the first
hits of the rational balls by a regular strand are dense in time, in every such chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {F : SphereMap} {D : HitBook} {L : WordLog} {G : HP → Sph} {Γ : SphereMap}

/-! ### The extension -/

theorem cont_pt : Continuous fun z : HP => pt z := OnePoint.continuous_coe.comp continuous_subtype_val

/-- Uniform continuity in the metric of the sphere, read at a dense sequence. -/
def US (G : HP → Sph) : Prop := ∀ n : ℕ, ∃ m : ℕ, ∀ i j : ℕ, dist (pt (dz i)) (pt (dz j)) < 1 / ((m : ℝ) + 1) →
  dist (G (dz i)) (G (dz j)) ≤ 1 / ((n : ℝ) + 1)

theorem US.all (h : US G) (hG : Continuous G) (n : ℕ) : ∃ δ > 0, ∀ z z' : HP, dist (pt z) (pt z') < δ → dist (G z) (G z') ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := h n
  refine ⟨1 / (m + 1), Nat.one_div_pos_of_nat, fun z z' hd => ?_⟩
  have hdz : DenseRange dz := TopologicalSpace.denseRange_denseSeq HP
  have ho : IsOpen {p : HP × HP | dist (pt p.1) (pt p.2) < 1 / ((m : ℝ) + 1)} :=
    isOpen_lt ((cont_pt.comp continuous_fst).dist (cont_pt.comp continuous_snd)) continuous_const
  have hc : IsClosed {p : HP × HP | dist (G p.1) (G p.2) ≤ 1 / ((n : ℝ) + 1)} :=
    isClosed_le ((hG.comp continuous_fst).dist (hG.comp continuous_snd)) continuous_const
  by_contra hn
  obtain ⟨⟨i, j⟩, h1, h2⟩ := (hdz.prodMap hdz).exists_mem_open (ho.inter hc.isOpen_compl) ⟨(z, z'), hd, hn⟩
  exact h2 (hm i j h1)

theorem US.of_ext (hΓ : ContinuousOn Γ (closure half)) (hG : ∀ z : HP, G z = Γ (pt z)) : US G := by
  intro n
  have hu := (isClosed_closure (s := half)).isCompact.uniformContinuousOn_of_continuous hΓ
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨m, hm⟩ := exists_one_div hδ
  refine ⟨m, fun i j hd => ?_⟩
  rw [hG, hG]
  exact (h _ (subset_closure ⟨_, (dz i).2, rfl⟩) _ (subset_closure ⟨_, (dz j).2, rfl⟩) (hd.trans hm)).le

/-- **The extension to the closed half-plane.** -/
theorem US.ext (h : US G) (hG : Continuous G) : ∃ Γ : SphereMap, ContinuousOn Γ (closure half) ∧ ∀ z : HP, G z = Γ (pt z) := by
  classical
  have hc : CompleteSpace Sph := inferInstance
  set g : SphereMap := fun p => if hp : value p ∈ IGBlueprint.H then G ⟨value p, hp⟩ else pole with hg
  have hv : ∀ z : ℂ, value (pt z) = z := fun z => rfl
  have ge : ∀ z : HP, g (pt z) = G z := fun z => by
    show (if hp : value (pt (z : ℂ)) ∈ IGBlueprint.H then G ⟨_, hp⟩ else pole) = _
    rw [dif_pos (show value (pt (z : ℂ)) ∈ IGBlueprint.H from z.2)]; rfl
  have hall : ∀ n : ℕ, ∃ δ > 0, ∀ p ∈ half, ∀ p' ∈ half, dist p p' < δ → dist (g p) (g p') ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨δ, hδ, h1⟩ := h.all hG n
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hd
    rw [ge ⟨z, hz⟩, ge ⟨z', hz'⟩]
    exact h1 ⟨z, hz⟩ ⟨z', hz'⟩ hd
  have hlim : ∀ x ∈ closure half, ∃ y, Tendsto g (𝓝[half] x) (𝓝 y) := by
    intro x hx
    have : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨n, hn⟩ := exists_one_div hε
    obtain ⟨δ, hδ, h1⟩ := hall n
    refine ⟨g '' (Metric.ball x (δ / 2) ∩ half), image_mem_map (inter_comm _ _ ▸ inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (half_pos hδ))), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
    refine (h1 p hp.2 p' hp'.2 ?_).trans_lt hn
    have a1 : dist p x < δ / 2 := hp.1
    have a2 : dist p' x < δ / 2 := hp'.1
    linarith [dist_triangle_right p p' x]
  refine ⟨extendFrom half g, continuousOn_extendFrom subset_rfl hlim, fun z => ?_⟩
  have hz : pt (z : ℂ) ∈ half := ⟨_, z.2, rfl⟩
  refine (extendFrom_eq (subset_closure hz) ?_).symm
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_one_div hε
  obtain ⟨δ, hδ, h1⟩ := hall n
  refine ⟨δ, hδ, fun {p} hp hd => ?_⟩
  rw [← ge z]
  exact (h1 p hp (pt z) hz hd).trans_lt hn

theorem measurable_US (hF : ContinuousOn F half) : MeasurableSet {l : WordLog | US (logG F l)} := by
  unfold US
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((measurable_logG hF _).dist (measurable_logG hF _)) measurable_const

/-! ### The chart of a log is an embedding -/

theorem inducing_of {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {g : Y → X} (hf : Continuous f) (hgf : ∀ x, g (f x) = x)
    (hg : ∀ x, ContinuousAt g (f x)) : IsEmbedding f := by
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (hf.tendsto x).le_comap ?_, fun a b hab => by rw [← hgf a, hab, hgf]⟩
  have h1 : Tendsto g (𝓝 (f x)) (𝓝 x) := by have := (hg x).tendsto; rwa [hgf] at this
  calc comap f (𝓝 (f x)) ≤ comap f (comap g (𝓝 x)) := comap_mono h1.le_comap
    _ = 𝓝 x := by rw [comap_comap, show g ∘ f = id from funext hgf, comap_id]

theorem emb_evMap (e : WordEvent) : IsEmbedding (evMap e) := by
  suffices h : IsEmbedding fun z : HP => (evMap e z : ℂ) from
    h.of_comp (continuous_evMap e) continuous_subtype_val
  by_cases hd : e.direction = none
  · have he : (fun z : HP => (evMap e z : ℂ)) = (fun w : ℂ => QuantumZipper.fwdMapInv (fixS (evR e).1).toDrive.realDriver e.duration.toNNReal w) ∘ Subtype.val := by
      funext z; unfold evMap; rw [ite_eq_left hd]; rfl
    obtain ⟨hW, hW0⟩ := fix_driver (evR e).1
    have ht := e.duration.toNNReal.coe_nonneg
    set g : ℂ → ℂ := QuantumZipper.fwdMap (fixS (evR e).1).toDrive.realDriver e.duration.toNNReal with hg
    have hmap : ∀ z : HP, g (evMap e z) = z := fun z => by
      have := congrFun he z
      rw [show (evMap e z : ℂ) = _ from this]
      exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht z.2
    have hcg : ∀ z : HP, ContinuousAt g (evMap e z) := fun z => by
      have := congrFun he z
      rw [show (evMap e z : ℂ) = _ from this]
      exact QuantumZipper.RS.continuousAt_fwdMap_of_mem_complHull hW ht (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht z.2)
    have hc : Continuous fun z : HP => (evMap e z : ℂ) := continuous_subtype_val.comp (continuous_evMap e)
    refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (hc.tendsto x).le_comap ?_, fun a b hab => ?_⟩
    · have h1 : Tendsto g (𝓝 (evMap e x : ℂ)) (𝓝 (x : ℂ)) := by have := (hcg x).tendsto; rwa [hmap] at this
      calc comap (fun z : HP => (evMap e z : ℂ)) (𝓝 (evMap e x : ℂ)) ≤ comap (fun z : HP => (evMap e z : ℂ)) (comap g (𝓝 (x : ℂ))) :=
            comap_mono h1.le_comap
        _ = 𝓝 x := by
            rw [comap_comap, show g ∘ (fun z : HP => (evMap e z : ℂ)) = Subtype.val from funext hmap, nhds_subtype_eq_comap]
    · refine Subtype.ext ?_
      rw [← hmap a, ← hmap b]
      exact congrArg g hab
  · have he : (fun z : HP => (evMap e z : ℂ)) = (Homeomorph.addRight ((slide e : ℝ) : ℂ)) ∘ Subtype.val := by
      funext z; unfold evMap; rw [ite_eq_right hd]; rfl
    rw [he]
    exact (Homeomorph.isEmbedding _).comp IsEmbedding.subtypeVal

theorem emb_mv (l : WordLog) : IsEmbedding (mv l) := by
  induction l with
  | nil => exact IsEmbedding.id
  | cons e l ih => exact (emb_evMap e).comp ih

theorem emb_logG (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (l : WordLog) : IsEmbedding (logG F l) := by
  have h1 : IsEmbedding ((closure half).domRestrict F) := by
    have : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    exact (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hF) (injOn_iff_injective.1 hi)).isEmbedding
  have hm : ∀ z : HP, pt (z : ℂ) ∈ closure half := fun z => subset_closure ⟨_, z.2, rfl⟩
  have h2 : IsEmbedding fun z : HP => (⟨pt (z : ℂ), hm z⟩ : (closure half : Set Sph)) := by
    refine IsEmbedding.of_comp (cont_pt.subtype_mk _) continuous_subtype_val ?_
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding).comp IsEmbedding.subtypeVal
  exact (h1.comp h2).comp (emb_mv l)

/-! ### Single hits -/

/-- A real boundary point of the half-plane is not over a point of the image of the half-plane. -/
theorem bd_ne (hΓ : ContinuousOn Γ (closure half)) (hG : ∀ z : HP, G z = Γ (pt z)) (hE : IsEmbedding G) {x : ℂ} (hx : pt x ∈ closure half)
    (hn : x ∉ IGBlueprint.H) (z : HP) : Γ (pt x) ≠ G z := by
  intro he
  have : (𝓝[half] (pt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto Γ (𝓝[half] (pt x)) (𝓝 (G z)) := he ▸ ((hΓ _ hx).mono_left (nhdsWithin_mono _ subset_closure))
  have hr : range (fun z : HP => pt (z : ℂ)) = half := by
    ext p; constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  have h2 : (comap (fun z : HP => pt (z : ℂ)) (𝓝[half] (pt x))).NeBot := by
    refine NeBot.comap_of_range_mem this ?_
    rw [hr]; exact self_mem_nhdsWithin
  have h3 : Tendsto G (comap (fun z : HP => pt (z : ℂ)) (𝓝[half] (pt x))) (𝓝 (G z)) := by
    have := h1.comp (tendsto_comap (f := fun z : HP => pt (z : ℂ)) (x := 𝓝[half] (pt x)))
    exact this.congr fun w => (hG w).symm
  have h4 : comap (fun z : HP => pt (z : ℂ)) (𝓝[half] (pt x)) ≤ 𝓝 z := by
    rw [hE.isInducing.nhds_eq_comap]; exact h3.le_comap
  have h5 : Tendsto (fun z : HP => pt (z : ℂ)) (comap (fun z : HP => pt (z : ℂ)) (𝓝[half] (pt x))) (𝓝 (pt x)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have h6 := tendsto_nhds_unique h5 ((cont_pt.tendsto z).mono_left h4)
  exact hn (OnePoint.coe_injective h6 ▸ z.2)

/-- The first hit of a closed set which is met. -/
theorem firstHit_spec {A : Set Sph} {X : ℝ≥0 → Sph} (hA : IsClosed A) (hX : Continuous X) {t₀ : ℝ≥0} (h0 : X t₀ ∈ A) :
    ∃ s ≤ t₀, X s ∈ A ∧ HitProgram.firstHit A X = s ∧ ∀ t < s, X t ∉ A := by
  have hS : IsClosed {t | X t ∈ A} := hA.preimage hX
  have hne : {t | X t ∈ A}.Nonempty := ⟨t₀, h0⟩
  refine ⟨sInf {t | X t ∈ A}, csInf_le' h0, hS.csInf_mem hne (OrderBot.bddBelow _), ?_, fun t ht h1 => (csInf_le' (show t ∈ {t | X t ∈ A} from h1)).not_gt ht⟩
  unfold HitProgram.firstHit
  rw [ENNReal.coe_sInf hne, sInf_image]

/-- A small rational ball around a point of the disc, off a compact set. -/
theorem ball_off (D : HitBook) {x : ℂ} (hx : ‖x‖ < 1) {C : Set Sph} (hC : IsClosed C) (hxC : pt x ∉ C) :
    ∃ q : ℚ × ℚ × ℚ, pt x ∈ pt '' D.tests (.inl q) ∧ Disjoint C (pt '' D.tests (.inl q)) := by
  have hO : IsOpen {z : ℂ | pt z ∉ C ∧ ‖z‖ < 1} := (hC.isOpen_compl.preimage OnePoint.continuous_coe).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x ⟨hxC, hx⟩
  obtain ⟨q₁, h1, h1'⟩ := exists_rat_btwn (show x.re - ε / 16 < x.re by linarith)
  obtain ⟨q₂, h2, h2'⟩ := exists_rat_btwn (show x.im - ε / 16 < x.im by linarith)
  obtain ⟨r, h3, h3'⟩ := exists_rat_btwn (show ε / 8 < ε / 4 by linarith)
  set y : ℂ := (q₁ : ℂ) + (q₂ : ℂ) * Complex.I with hy
  have hd : dist x y ≤ ε / 8 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (x - y).re = x.re - q₁ := by simp [hy]
    have e2 : (x - y).im = x.im - q₂ := by simp [hy]
    rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  have hsub : Metric.closedBall y r ⊆ Metric.ball x (ε / 2) := fun z hz => by
    have h4 : dist z y ≤ r := hz
    show dist z x < ε / 2
    linarith [dist_triangle_right z x y]
  have hr : (0 : ℝ) < r := by linarith
  have hin : ‖y‖ + (r : ℝ) < 1 := by
    -- the point of the ball farthest from the origin
    have key : ∀ z ∈ Metric.closedBall y (r : ℝ), ‖z‖ < 1 := fun z hz => (hb (show dist z x < ε from (show dist z x < ε / 2 from hsub hz).trans (by linarith))).2
    by_cases hy0 : y = 0
    · have := key (y + (r : ℝ)) (by simp [abs_of_pos hr])
      rw [hy0, zero_add, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
      rw [hy0, norm_zero, zero_add]; exact this
    · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have := key (y + ((r / ‖y‖ : ℝ) : ℂ) * y) (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (div_mul_cancel₀ _ hn.ne').le)
      have e : y + ((r / ‖y‖ : ℝ) : ℂ) * y = ((1 + r / ‖y‖ : ℝ) : ℂ) * y := by push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      have e2 : (1 + (r : ℝ) / ‖y‖) * ‖y‖ = ‖y‖ + r := by field_simp
      rwa [e2] at this
  have ht : D.tests (.inl (q₁, q₂, r)) = Metric.closedBall y r := ite_eq_left ⟨by exact_mod_cast hr, hin⟩
  refine ⟨(q₁, q₂, r), ⟨x, by rw [ht]; exact hd.trans h3.le, rfl⟩, disjoint_left.2 ?_⟩
  rintro _ hz ⟨z, hz', rfl⟩
  rw [ht] at hz'
  exact (hb (show dist z x < ε from (show dist z x < ε / 2 from hsub hz').trans (by linarith))).1 hz

/-- **The first hits of the balls are dense in the time of a strand.** -/
theorem hit_dense {w : Word} {a : Stage} (ha : Reg w a) (hΓ : ContinuousOn Γ (closure half)) (hG : ∀ z : HP, G z = Γ (pt z)) (hE : IsEmbedding G)
    (hd : ∀ z : HP, G z ∈ disc) {u v : ℝ≥0∞} (huv : u < v) (hv : v ≤ a.life) :
    ∃ q : ℚ × ℚ × ℚ, ∃ s : ℝ≥0, HitProgram.firstHit (pt '' D.tests (.inl q)) (fun t => Γ (pt (a.η t))) = s ∧ (s : ℝ≥0∞) ∈ Ioo u v ∧ a.η s ∈ IGBlueprint.H := by
  obtain ⟨r₁, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 huv
  obtain ⟨r₂, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  obtain ⟨t₀, ht, hH⟩ := N42_4Fin.strand_int ha (ENNReal.coe_lt_coe.1 h3) (h4.le.trans hv)
  have hη := ha.cont
  have hX : Continuous fun t => Γ (pt (a.η t)) := hΓ.comp_continuous (OnePoint.continuous_coe.comp hη) fun t => mem_cl (eta_im ha t)
  -- a time before, with a path inside
  obtain ⟨t₁, ht1, hin⟩ : ∃ t₁ ∈ Ico r₁ t₀, ∀ t ∈ Ioc t₁ t₀, a.η t ∈ IGBlueprint.H := by
    have hO : {t | a.η t ∈ IGBlueprint.H} ∈ 𝓝 t₀ := (QuantumZipper.isOpen_H.preimage hη).mem_nhds hH
    obtain ⟨m, hm, hm'⟩ := exists_Ioc_subset_of_mem_nhds hO ⟨r₁, ht.1⟩
    exact ⟨max m r₁, ⟨le_max_right _ _, max_lt hm ht.1⟩, fun t h5 => hm' ⟨(le_max_left _ _).trans_lt h5.1, h5.2⟩⟩
  have hlt : ∀ t ≤ t₀, (t : ℝ≥0∞) ≤ a.life := fun t h5 => (ENNReal.coe_le_coe.2 (h5.trans ht.2.le)).trans (h4.le.trans hv)
  obtain ⟨x, hx, hx'⟩ := hd ⟨_, hH⟩
  have hx0 : Γ (pt (a.η t₀)) = pt x := by rw [← hG ⟨_, hH⟩]; exact hx'.symm
  set C := (fun t => Γ (pt (a.η t))) '' Icc 0 t₁ with hC
  have hCc : IsClosed C := (isCompact_Icc.image hX).isClosed
  have hxC : pt x ∉ C := by
    rintro ⟨t, h5, h6⟩
    simp only at h6
    rw [hx'] at h6
    by_cases h7 : a.η t ∈ IGBlueprint.H
    · rw [← hG ⟨_, h7⟩] at h6
      have h8 := congrArg Subtype.val (hE.injective h6)
      have h9 := ha.inj (hlt t (h5.2.trans ht1.2.le)) (hlt t₀ le_rfl) h8
      exact absurd h9 (h5.2.trans_lt ht1.2).ne
    · exact bd_ne hΓ hG hE (mem_cl (eta_im ha t)) h7 _ h6
  obtain ⟨q, hq1, hq2⟩ := ball_off D (by simpa [IGBlueprint.D] using hx) hCc hxC
  obtain ⟨s, h5, h6, h7, h8⟩ := firstHit_spec (X := fun t => Γ (pt (a.η t)))
    (((tests_compact D (.inl q)).image OnePoint.continuous_coe).isClosed) hX (t₀ := t₀) (by rw [hx0]; exact hq1)
  have h9 : t₁ < s := by
    by_contra hle
    exact disjoint_left.1 hq2 ⟨s, ⟨bot_le, not_lt.1 hle⟩, rfl⟩ h6
  refine ⟨q, s, h7, ⟨h1.trans_le (ENNReal.coe_le_coe.2 (ht1.1.trans h9.le)), (ENNReal.coe_le_coe.2 (h5.trans ht.2.le)).trans_lt h4⟩, hin s ⟨h9, h5⟩⟩

end IGBlueprint.Lib.N47_4Fin
