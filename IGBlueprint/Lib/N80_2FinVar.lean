import IGBlueprint.Lib.N80_2FinVarB

/-!
# Node 80.2: `pieceVar`, part 3: the map of a marked cut, and the end

The proofs are those of the other group (`80.2/P26_pieceVar.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-- A point of the sphere other than the pole is the point of its value. -/
theorem pv_pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

/-- An injective holomorphic map of an open set is conformal onto its image. -/
theorem pv_conf_mk {f : ℂ → ℂ} {A B : Set ℂ} (hA : IsOpen A) (hd : DifferentiableOn ℂ f A)
    (hinj : InjOn f A) (himg : f '' A = B) : QuantumZipper.K3.IsConformalOnto f A B :=
  ⟨hA, hd, hinj, himg, fun _ hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hA hd hinj hz⟩

/-- Conformal maps compose. -/
theorem pv_conf_comp {f g : ℂ → ℂ} {A B C : Set ℂ} (hg : QuantumZipper.K3.IsConformalOnto g B C)
    (hf : QuantumZipper.K3.IsConformalOnto f A B) : QuantumZipper.K3.IsConformalOnto (g ∘ f) A C := by
  have hmt : MapsTo f A B := fun z hz => by rw [← hf.image_eq]; exact mem_image_of_mem f hz
  exact pv_conf_mk hf.isOpen (hg.diffOn.comp hf.diffOn hmt) (hg.injOn.comp hf.injOn hmt)
    (by rw [image_comp, hf.image_eq, hg.image_eq])

/-- The local coordinate of a uniformization of an open plane set onto a region avoiding the pole is
conformal onto the plane points of the region. -/
theorem pv_lc {f : SphereMap} {A : Set ℂ} {V : Set Sph} (hA : IsOpen A)
    (hf : IsUniformization f (pt '' A) V) (hp : pole ∉ V) :
    QuantumZipper.K3.IsConformalOnto (localCoord f) A (pt ⁻¹' V) ∧
      ∀ z ∈ A, pt (localCoord f z) = f (pt z) := by
  obtain ⟨-, -, hbij, -, hdiff⟩ := hf
  have hne : ∀ z ∈ A, f (pt z) ≠ pole := fun z hz e => hp (by rw [← e]; exact hbij.mapsTo ⟨z, hz, rfl⟩)
  have hval : ∀ z ∈ A, pt (localCoord f z) = f (pt z) := fun z hz => pv_pt_value (hne z hz)
  have hd : DifferentiableOn ℂ (localCoord f) A := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ (hne z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord f) A := by
    intro x hx y hy e
    have e' : f (pt x) = f (pt y) := by rw [← hval x hx, ← hval y hy, e]
    exact OnePoint.coe_injective (hbij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e')
  refine ⟨pv_conf_mk hA hd hinj ?_, hval⟩
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, hval z hz]; exact hbij.mapsTo ⟨z, hz, rfl⟩
  · intro w hw
    rw [mem_preimage] at hw
    obtain ⟨_, ⟨z, hz, rfl⟩, hx⟩ := hbij.surjOn hw
    refine ⟨z, hz, ?_⟩
    show value (f (pt z)) = w
    rw [hx]; rfl

/-- An extended uniformization sends limit points of its domain into the closure of its region, and
boundary points outside the region. -/
theorem pv_edge {f : SphereMap} {A : Set ℂ} {V : Set Sph} (hA : IsOpen A)
    (hf : Extended f (pt '' A) V) (hp : pole ∉ V) {x : ℂ} (hx : x ∈ closure A) :
    f (pt x) ∈ closure V ∧ (x ∉ A → f (pt x) ∉ V) := by
  obtain ⟨hc, hval⟩ := pv_lc hA hf.1 hp
  have hcl : pt x ∈ closure (pt '' A) :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, hx, rfl⟩
  have himg : f '' (pt '' A) = V := hf.1.2.2.1.image_eq
  refine ⟨by rw [← himg]; exact hf.2.image_closure ⟨pt x, hcl, rfl⟩, fun hxA hV => hxA ?_⟩
  obtain ⟨a, haA, hax⟩ := mem_closure_iff_seq_limit.1 hx
  have hlim : Tendsto (fun n => f (pt (a n))) atTop (𝓝 (f (pt x))) :=
    (hf.2 (pt x) hcl).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto x).comp hax,
        Eventually.of_forall fun n => subset_closure ⟨a n, haA n, rfl⟩⟩)
  have hv : pt (value (f (pt x))) = f (pt x) := pv_pt_value fun e => hp (e ▸ hV)
  have hl : Tendsto (fun n => localCoord f (a n)) atTop (𝓝 (value (f (pt x)))) := by
    have h2 : Tendsto (fun n => pt (localCoord f (a n))) atTop (𝓝 (pt (value (f (pt x))))) := by
      rw [hv]; exact hlim.congr fun n => (hval _ (haA n)).symm
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2
  have hvA : value (f (pt x)) ∈ localCoord f '' A := by
    rw [hc.image_eq, mem_preimage, hv]; exact hV
  obtain ⟨x', hx'A, hx'v⟩ := hvA
  have h3 := ((QuantumZipper.CA.univalentOPH hc.isOpen hc.diffOn hc.injOn).continuousAt_symm
    (by rw [QuantumZipper.CA.univalentOPH_target]; exact ⟨x', hx'A, hx'v⟩)).tendsto.comp hl
  have h4 : Tendsto a atTop (𝓝 x') := by
    rw [← hx'v, QuantumZipper.CA.univalentOPH_symm_apply_apply hc.isOpen hc.diffOn hc.injOn hx'A] at h3
    exact h3.congr fun n =>
      QuantumZipper.CA.univalentOPH_symm_apply_apply hc.isOpen hc.diffOn hc.injOn (haA n)
  rw [tendsto_nhds_unique hax h4]; exact hx'A

/-- The open ring is open. -/
theorem pv_ring_open (s : ℝ) : IsOpen (AnnularCut.ring s) := by
  have h : IsOpen ({w : ℂ | Real.exp (-s) < ‖w‖} ∩ {w : ℂ | ‖w‖ < 1}) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  exact h

/-- The closed annulus is compact. -/
theorem pv_K_compact (s : ℝ) : IsCompact {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
  have h : IsClosed ({w : ℂ | Real.exp (-s) ≤ ‖w‖} ∩ {w : ℂ | ‖w‖ ≤ 1}) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset h fun w hw => mem_closedBall_zero_iff.2 hw.2

/-- The closed annulus lies in the closure of the open ring. -/
theorem pv_K_closure {s : ℝ} (hs : 0 < s) {w : ℂ} (h1 : Real.exp (-s) ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) :
    w ∈ closure (AnnularCut.ring s) := by
  have he0 : 0 < Real.exp (-s) := Real.exp_pos _
  have he : Real.exp (-s) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hn : 0 < ‖w‖ := he0.trans_le h1
  have hab : Real.exp (-s) / ‖w‖ < 1 / ‖w‖ := div_lt_div_of_pos_right he hn
  have hcl : (1:ℝ) ∈ closure (Ioo (Real.exp (-s) / ‖w‖) (1 / ‖w‖)) := by
    rw [closure_Ioo hab.ne]
    exact ⟨(div_le_one hn).2 h1, (one_le_div hn).2 h2⟩
  have hne := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : Continuous fun t : ℝ => (t : ℂ) * w := Complex.continuous_ofReal.mul continuous_const
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[Ioo (Real.exp (-s) / ‖w‖) (1 / ‖w‖)] 1) (𝓝 w) := by
    have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (Real.exp (-s) / ‖w‖) (1 / ‖w‖)))
    simpa using h
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := (div_pos he0 hn).trans ht.1
  show Real.exp (-s) < ‖(t : ℂ) * w‖ ∧ ‖(t : ℂ) * w‖ < 1
  rw [norm_mul, Complex.norm_of_nonneg ht0.le]
  exact ⟨(div_lt_iff₀ hn).1 ht.1, (lt_div_iff₀ hn).1 ht.2⟩

/-- An extended map of the ring is continuous on the closed annulus. -/
theorem pv_muK {μ : SphereMap} {s : ℝ} (hs : 0 < s) {V : Set Sph}
    (hμ : Extended μ (pt '' AnnularCut.ring s) V) :
    ContinuousOn (fun w => μ (pt w)) {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
  hμ.2.comp OnePoint.continuous_coe.continuousOn fun w hw =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, pv_K_closure hs hw.1 hw.2, rfl⟩

/-- Boundary behaviour of a map onto the ring that is read through a boundary map continuous on the
closed annulus. -/
theorem pv_bd {U : Set ℂ} {s : ℝ} {O R : Set Sph} {c B : ℂ → Sph} {Φ : ℂ → ℂ}
    (hR : R ⊆ O) (hU : ∀ z, z ∈ U ↔ z ∈ D ∧ c z ∈ R)
    (hc : ContinuousOn c (closedBall 0 1)) (hcD : ∀ z ∈ D, c z ∈ O)
    (hc1 : ∀ x : ℂ, ‖x‖ = 1 → c x ∉ O)
    (hB : ContinuousOn B {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    (hBr : ∀ w ∈ AnnularCut.ring s, B w ∈ R) (hBi : ∀ w : ℂ, ‖w‖ = Real.exp (-s) → B w ∈ O)
    (hBo : ∀ w : ℂ, ‖w‖ = 1 → B w ∉ O)
    (hΦ : ∀ z ∈ U, Φ z ∈ AnnularCut.ring s) (hΦB : ∀ z ∈ U, B (Φ z) = c z) :
    (∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ r > Real.exp (-s), ∀ᶠ z in 𝓝 x, z ∈ U → ‖Φ z‖ < r) ∧
      (∀ x : ℂ, ‖x‖ = 1 → ∀ r < 1, ∀ᶠ z in 𝓝 x, z ∈ U → r < ‖Φ z‖) := by
  have key : ∀ x : ℂ, ‖x‖ ≤ 1 → ∀ z : ℕ → ℂ, (∀ n, z n ∈ U) → Tendsto z atTop (𝓝 x) →
      ∃ w, (Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1) ∧ B w = c x ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => Φ (z (φ n))) atTop (𝓝 w) := by
    intro x hx z hzU hz
    have hzK : ∀ n, Φ (z n) ∈ {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
      fun n => ⟨(hΦ _ (hzU n)).1.le, (hΦ _ (hzU n)).2.le⟩
    have hzB : ∀ n, z n ∈ closedBall (0:ℂ) 1 :=
      fun n => mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 ((hU _).1 (hzU n)).1).le
    obtain ⟨w, hw, φ, hφ, hlim⟩ := (pv_K_compact s).tendsto_subseq hzK
    refine ⟨w, hw, ?_, φ, hφ, hlim⟩
    have h1 : Tendsto (fun n => B (Φ (z (φ n)))) atTop (𝓝 (B w)) :=
      (hB w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hzK (φ n)⟩)
    have h2 : Tendsto (fun n => c (z (φ n))) atTop (𝓝 (c x)) :=
      (hc x (mem_closedBall_zero_iff.2 hx)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hz.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hzB (φ n)⟩)
    exact tendsto_nhds_unique (h1.congr fun n => hΦB (z (φ n)) (hzU (φ n))) h2
  refine ⟨fun x hx hxU r hr => ?_, fun x hx r hr => ?_⟩
  · by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨z, hz, hzp⟩ := exists_seq_forall_of_frequently hne
    have hzU : ∀ n, z n ∈ U := fun n => (not_imp.1 (hzp n)).1
    have hzr : ∀ n, r ≤ ‖Φ (z n)‖ := fun n => not_lt.1 (not_imp.1 (hzp n)).2
    obtain ⟨w, hw, hBw, φ, hφ, hlim⟩ := key x hx.le z hzU hz
    have hrw : r ≤ ‖w‖ := ge_of_tendsto' ((continuous_norm.tendsto w).comp hlim) fun n => hzr _
    have hxD : x ∈ D := mem_ball_zero_iff.2 hx
    have hcx : c x ∉ R := fun h => hxU ((hU x).2 ⟨hxD, h⟩)
    rcases hw.2.lt_or_eq with h1 | h1
    · exact hcx (by rw [← hBw]; exact hBr w ⟨lt_of_lt_of_le hr hrw, h1⟩)
    · exact hBo w h1 (by rw [hBw]; exact hcD x hxD)
  · by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨z, hz, hzp⟩ := exists_seq_forall_of_frequently hne
    have hzU : ∀ n, z n ∈ U := fun n => (not_imp.1 (hzp n)).1
    have hzr : ∀ n, ‖Φ (z n)‖ ≤ r := fun n => not_lt.1 (not_imp.1 (hzp n)).2
    obtain ⟨w, hw, hBw, φ, hφ, hlim⟩ := key x hx.le z hzU hz
    have hrw : ‖w‖ ≤ r := le_of_tendsto' ((continuous_norm.tendsto w).comp hlim) fun n => hzr _
    rcases hw.1.lt_or_eq with h1 | h1
    · exact hc1 x hx (by rw [← hBw]; exact hR (hBr w ⟨h1, lt_of_le_of_lt hrw hr⟩))
    · exact hc1 x hx (by rw [← hBw]; exact hBi w h1.symm)

/-- The two boundary circles of the ring go one into the outer region and the other outside it. -/
theorem pv_orient {μ : SphereMap} {s : ℝ} (hs : 0 < s) {O F : Set Sph}
    (hO : IsPreconnected O) (hOo : IsOpen O) (hFO : F ⊆ O) (hFc : IsClosed F) (hFn : F.Nonempty)
    (hμ : Extended μ (pt '' AnnularCut.ring s) (O \ F)) (hp : pole ∉ O)
    (hy : ∃ y ∈ closure (O \ F), y ∉ O) :
    ((∀ w : ℂ, ‖w‖ = Real.exp (-s) → μ (pt w) ∈ O) ∧ ∀ w : ℂ, ‖w‖ = 1 → μ (pt w) ∉ O) ∨
      ((∀ w : ℂ, ‖w‖ = Real.exp (-s) → μ (pt w) ∉ O) ∧ ∀ w : ℂ, ‖w‖ = 1 → μ (pt w) ∈ O) := by
  have hpR : pole ∉ O \ F := fun h => hp h.1
  have he1 : Real.exp (-s) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hfK := pv_muK hs hμ
  have hRo : IsOpen (O \ F) := hμ.1.2.1.1
  have hRimg : μ '' (pt '' AnnularCut.ring s) = O \ F := hμ.1.2.2.1.image_eq
  have hin : ∀ w ∈ AnnularCut.ring s, μ (pt w) ∈ O \ F :=
    fun w hw => hμ.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hcirc : ∀ w : ℂ, Real.exp (-s) ≤ ‖w‖ → ‖w‖ ≤ 1 → w ∉ AnnularCut.ring s →
      ‖w‖ = Real.exp (-s) ∨ ‖w‖ = 1 := by
    intro w h1 h2 hw
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (hw ⟨h1, h2⟩).elim
      · exact Or.inr h2
    · exact Or.inl h1.symm
  have hbd : ∀ w : ℂ, Real.exp (-s) ≤ ‖w‖ → ‖w‖ ≤ 1 → w ∉ AnnularCut.ring s → μ (pt w) ∉ O \ F :=
    fun w h1 h2 hw => (pv_edge (pv_ring_open s) hμ hpR (pv_K_closure hs h1 h2)).2 hw
  have hdich : ∀ t : ℝ, t = Real.exp (-s) ∨ t = 1 →
      (∀ w : ℂ, ‖w‖ = t → μ (pt w) ∈ F) ∨ (∀ w : ℂ, ‖w‖ = t → μ (pt w) ∉ O) := by
    intro t ht
    have hle : ∀ w : ℂ, ‖w‖ = t → Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1 ∧ w ∉ AnnularCut.ring s := by
      intro w hw
      rcases ht with rfl | rfl
      · exact ⟨hw.ge, hw.le.trans he1.le, fun h => h.1.ne' hw⟩
      · exact ⟨by rw [hw]; exact he1.le, hw.le, fun h => h.2.ne hw⟩
    have hsub : (fun w => μ (pt w)) '' sphere (0:ℂ) t ⊆ F ∪ Oᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hle w (mem_sphere_zero_iff_norm.1 hw)
      by_cases hO' : μ (pt w) ∈ O
      · exact Or.inl (Classical.byContradiction fun hF => hbd w h1 h2 h3 ⟨hO', hF⟩)
      · exact Or.inr hO'
    have hS : IsPreconnected ((fun w => μ (pt w)) '' sphere (0:ℂ) t) :=
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
        (0:ℂ) t).image _ (hfK.mono fun w hw =>
          ⟨(hle w (mem_sphere_zero_iff_norm.1 hw)).1, (hle w (mem_sphere_zero_iff_norm.1 hw)).2.1⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS F Oᶜ hFc hOo.isClosed_compl hsub
        (subset_empty_iff.1 fun y hy => hy.2.2 (hFO hy.2.1)) with h | h
    · exact Or.inl fun w hw => h ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
    · exact Or.inr fun w hw => h ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
  have hclR : closure (O \ F) ⊆
      (fun w => μ (pt w)) '' {w : ℂ | Real.exp (-s) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    refine closure_minimal ?_ ((pv_K_compact s).image_of_continuousOn hfK).isClosed
    rw [← hRimg]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩
  have hFR : ∃ y ∈ F, y ∈ closure (O \ F) := by
    by_contra hne
    have hsub : O ⊆ (O \ F) ∪ (closure (O \ F))ᶜ := by
      intro y hy
      by_cases hyF : y ∈ F
      · exact Or.inr fun hc => hne ⟨y, hyF, hc⟩
      · exact Or.inl ⟨hy, hyF⟩
    rcases hO.subset_or_subset hRo isClosed_closure.isOpen_compl
        (Set.disjoint_left.2 fun y h1 h2 => h2 (subset_closure h1)) hsub with h | h
    · obtain ⟨y, hy⟩ := hFn
      exact (h (hFO hy)).2 hy
    · obtain ⟨y, hy⟩ := hμ.1.2.1.2.nonempty
      exact h hy.1 (subset_closure hy)
  obtain ⟨y₁, hy₁F, hy₁c⟩ := hFR
  obtain ⟨w₁, hw₁, rfl⟩ := hclR hy₁c
  have hw₁' : w₁ ∉ AnnularCut.ring s := fun h => (hin w₁ h).2 hy₁F
  obtain ⟨y₂, hy₂c, hy₂O⟩ := hy
  obtain ⟨w₂, hw₂, rfl⟩ := hclR hy₂c
  have hw₂' : w₂ ∉ AnnularCut.ring s := fun h => hy₂O (hin w₂ h).1
  have c₁ := hcirc w₁ hw₁.1 hw₁.2 hw₁'
  have c₂ := hcirc w₂ hw₂.1 hw₂.2 hw₂'
  rcases hdich _ (Or.inl rfl) with hA | hA <;> rcases hdich _ (Or.inr rfl) with hB | hB
  · exact absurd (hFO (c₂.elim (hA w₂) (hB w₂))) hy₂O
  · exact Or.inl ⟨fun w hw => hFO (hA w hw), hB⟩
  · exact Or.inr ⟨hA, fun w hw => hFO (hB w hw)⟩
  · exact absurd (hFO hy₁F) (c₁.elim (hA w₁) (hB w₁))

/-- The inversion of the ring that exchanges its two circles. -/
theorem pv_inv {s : ℝ} (w : ℂ) :
    ‖(Real.exp (-s) : ℂ) / w‖ = Real.exp (-s) / ‖w‖ ∧
      (Real.exp (-s) : ℂ) / ((Real.exp (-s) : ℂ) / w) = w := by
  have he : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  exact ⟨by rw [norm_div, Complex.norm_of_nonneg (Real.exp_pos _).le], div_div_cancel₀ he⟩

/-- The inversion maps the ring into itself. -/
theorem pv_inv_ring {s : ℝ} {w : ℂ} (hw : w ∈ AnnularCut.ring s) :
    (Real.exp (-s) : ℂ) / w ∈ AnnularCut.ring s := by
  have he := Real.exp_pos (-s)
  have hn : 0 < ‖w‖ := he.trans hw.1
  show Real.exp (-s) < ‖(Real.exp (-s) : ℂ) / w‖ ∧ ‖(Real.exp (-s) : ℂ) / w‖ < 1
  rw [(pv_inv (s := s) w).1]
  exact ⟨(lt_div_iff₀ hn).2 (mul_lt_of_lt_one_right he hw.2), (div_lt_one hn).2 hw.1⟩

/-- The inversion is a conformal map of the ring onto itself. -/
theorem pv_inv_conf (s : ℝ) : QuantumZipper.K3.IsConformalOnto (fun w : ℂ => (Real.exp (-s) : ℂ) / w)
    (AnnularCut.ring s) (AnnularCut.ring s) := by
  have hne : ∀ w ∈ AnnularCut.ring s, w ≠ 0 := fun w hw h =>
    lt_asymm (Real.exp_pos (-s)) (by have := hw.1; rwa [h, norm_zero] at this)
  refine pv_conf_mk (pv_ring_open s) (fun w hw =>
    ((differentiableAt_const _).div differentiableAt_id (hne w hw)).differentiableWithinAt) ?_ ?_
  · intro a ha b hb h
    have h' : (Real.exp (-s) : ℂ) / a = (Real.exp (-s) : ℂ) / b := h
    rw [← (pv_inv (s := s) a).2, h', (pv_inv (s := s) b).2]
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩; exact pv_inv_ring hw
    · intro w hw; exact ⟨_, pv_inv_ring hw, (pv_inv (s := s) w).2⟩

/-- The disk window of a marked cut is conformally a round annulus of the cut's modulus, with the
hole going to the inner circle and the unit circle to the outer circle. -/
theorem pv_Jmap (J : AnnularCut) (hJ : J.marked) :
    ∃ Φ : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto Φ (diskWin J : Set ℂ) (AnnularCut.ring J.modulus) ∧
      (∀ x : ℂ, ‖x‖ < 1 → x ∉ (diskWin J : Set ℂ) → ∀ r > Real.exp (-J.modulus),
        ∀ᶠ z in 𝓝 x, z ∈ (diskWin J : Set ℂ) → ‖Φ z‖ < r) ∧
      (∀ x : ℂ, ‖x‖ = 1 → ∀ r < 1, ∀ᶠ z in 𝓝 x, z ∈ (diskWin J : Set ℂ) → r < ‖Φ z‖) := by
  obtain ⟨hmem, -, -, -⟩ := pvChart J hJ
  obtain ⟨⟨hp1, -, -, hext, -⟩, hFO, hFc, hs, hmap, -⟩ := hJ
  have hpole : pole ∉ J.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hp1⟩)
  have hRO : J.region ⊆ J.outer.region := sdiff_subset
  have hpR : pole ∉ J.region := fun h => hpole (hRO h)
  have hDo : IsOpen D := Metric.isOpen_ball
  have hcl1 : closure D = closedBall (0:ℂ) 1 := closure_ball (0:ℂ) one_ne_zero
  obtain ⟨hχ, hvχ⟩ := pv_lc (A := D) hDo hext.1 hpole
  obtain ⟨hm, hvm⟩ := pv_lc (pv_ring_open J.modulus) hmap.1 hpR
  have hUD : ∀ z ∈ (diskWin J : Set ℂ), z ∈ D := fun z hz => ((hmem z).1 hz).1
  have hψ : QuantumZipper.K3.IsConformalOnto (localCoord J.outer.diskChart) (diskWin J : Set ℂ)
      (pt ⁻¹' J.region) := by
    refine pv_conf_mk (diskWin J).isOpen (hχ.diffOn.mono hUD) (hχ.injOn.mono hUD) ?_
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hvχ z (hUD z hz)]; exact ((hmem z).1 hz).2
    · intro v hv
      rw [mem_preimage] at hv
      have hv' : v ∈ localCoord J.outer.diskChart '' D := by
        rw [hχ.image_eq]; exact hRO hv
      obtain ⟨z, hz, rfl⟩ := hv'
      refine ⟨z, (hmem z).2 ⟨hz, ?_⟩, rfl⟩
      rw [← hvχ z hz]; exact hv
  obtain ⟨Φ₀, hΦ₀, hid⟩ : ∃ Φ₀ : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto Φ₀ (diskWin J : Set ℂ)
      (AnnularCut.ring J.modulus) ∧
      ∀ z ∈ (diskWin J : Set ℂ), J.map (pt (Φ₀ z)) = J.outer.diskChart (pt z) := by
    have hc := pv_conf_comp (QuantumZipper.K3.isConformalOnto_symm hm) hψ
    refine ⟨_, hc, fun z hz => ?_⟩
    have hr : ((QuantumZipper.CA.univalentOPH hm.isOpen hm.diffOn hm.injOn).symm ∘
        localCoord J.outer.diskChart) z ∈ AnnularCut.ring J.modulus := by
      have h0 := mem_image_of_mem ((QuantumZipper.CA.univalentOPH hm.isOpen hm.diffOn
        hm.injOn).symm ∘ localCoord J.outer.diskChart) hz
      rw [hc.image_eq] at h0
      exact h0
    rw [← hvm _ hr, ← hvχ z (hUD z hz)]
    congr 1
    exact QuantumZipper.CA.univalentOPH_apply_symm_apply hm.isOpen hm.diffOn hm.injOn
      (by rw [hm.image_eq, ← hψ.image_eq]; exact mem_image_of_mem _ hz)
  have hΦr : ∀ z ∈ (diskWin J : Set ℂ), Φ₀ z ∈ AnnularCut.ring J.modulus :=
    fun z hz => by rw [← hΦ₀.image_eq]; exact mem_image_of_mem _ hz
  have hc : ContinuousOn (fun z => J.outer.diskChart (pt z)) (closedBall 0 1) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    have h := image_closure_subset_closure_image (s := D) OnePoint.continuous_coe
      ⟨z, (show z ∈ closure D by rw [hcl1]; exact hz), rfl⟩
    exact h
  have hcD : ∀ z ∈ D, J.outer.diskChart (pt z) ∈ J.outer.region :=
    fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hc1 : ∀ x : ℂ, ‖x‖ = 1 → J.outer.diskChart (pt x) ∉ J.outer.region := fun x hx =>
    (pv_edge (A := D) (x := x) hDo hext hpole
      (by rw [hcl1]; exact mem_closedBall_zero_iff.2 hx.le)).2 fun h => (mem_ball_zero_iff.1 h).ne hx
  have hy : ∃ y ∈ closure J.region, y ∉ J.outer.region := by
    have h1 := (pv_edge (A := D) (x := 1) hDo hext hpole
      (by rw [hcl1]; exact mem_closedBall_zero_iff.2 (by simp))).1
    have h1O := hc1 1 (by simp)
    refine ⟨_, ?_, h1O⟩
    have h2 : closure J.outer.region ⊆ closure J.region ∪ J.fill := by
      calc closure J.outer.region ⊆ closure (J.region ∪ J.fill) := closure_mono (by
            intro y hy
            by_cases hF : y ∈ J.fill
            · exact Or.inr hF
            · exact Or.inl ⟨hy, hF⟩)
        _ = closure J.region ∪ J.fill := by rw [closure_union, hFc.isClosed.closure_eq]
    rcases h2 h1 with h | h
    · exact h
    · exact absurd (hFO h) h1O
  have hFn : J.fill.Nonempty :=
    ⟨J.stub.run 0, fun h => connectedComponentIn_subset _ _ h ⟨0, unitInterval.zero_mem, rfl⟩⟩
  have hor := pv_orient (O := J.outer.region) (F := J.fill) hs hext.1.2.1.2.isPreconnected
    hext.1.2.1.1 hFO hFc.isClosed hFn hmap hpole hy
  have hμK := pv_muK hs hmap
  have hBr : ∀ w ∈ AnnularCut.ring J.modulus, J.map (pt w) ∈ J.region :=
    fun w hw => hmap.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  rcases hor with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · exact ⟨Φ₀, hΦ₀, pv_bd (U := (diskWin J : Set ℂ)) (c := fun z => J.outer.diskChart (pt z))
      (B := fun w => J.map (pt w)) hRO hmem hc hcD hc1 hμK hBr hi ho hΦr hid⟩
  · have he := Real.exp_pos (-J.modulus)
    have hB : ContinuousOn (fun w : ℂ => J.map (pt ((Real.exp (-J.modulus) : ℂ) / w)))
        {w : ℂ | Real.exp (-J.modulus) ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
      refine hμK.comp (continuousOn_const.div continuousOn_id fun w hw h => ?_) fun w hw => ?_
      · have := hw.1
        rw [show w = 0 from h, norm_zero] at this
        exact absurd this (not_le.2 he)
      · have hn : 0 < ‖w‖ := he.trans_le hw.1
        show Real.exp (-J.modulus) ≤ ‖(Real.exp (-J.modulus) : ℂ) / w‖ ∧
          ‖(Real.exp (-J.modulus) : ℂ) / w‖ ≤ 1
        rw [(pv_inv (s := J.modulus) w).1]
        exact ⟨(le_div_iff₀ hn).2 (mul_le_of_le_one_right he.le hw.2), (div_le_one hn).2 hw.1⟩
    refine ⟨(fun w : ℂ => (Real.exp (-J.modulus) : ℂ) / w) ∘ Φ₀,
      pv_conf_comp (pv_inv_conf J.modulus) hΦ₀,
      pv_bd (U := (diskWin J : Set ℂ)) (c := fun z => J.outer.diskChart (pt z))
        (B := fun w : ℂ => J.map (pt ((Real.exp (-J.modulus) : ℂ) / w)))
        (Φ := (fun w : ℂ => (Real.exp (-J.modulus) : ℂ) / w) ∘ Φ₀) hRO hmem hc hcD hc1 hB
        (fun w hw => hBr _ (pv_inv_ring hw)) (fun w hw => ho _ ?_) (fun w hw => hi _ ?_)
        (fun z hz => pv_inv_ring (hΦr z hz)) fun z hz => ?_⟩
    · rw [(pv_inv (s := J.modulus) w).1, hw, div_self he.ne']
    · rw [(pv_inv (s := J.modulus) w).1, hw, div_one]
    · show J.map (pt ((Real.exp (-J.modulus) : ℂ) / ((Real.exp (-J.modulus) : ℂ) / Φ₀ z))) =
        J.outer.diskChart (pt z)
      rw [(pv_inv (s := J.modulus) (Φ₀ z)).2]; exact hid z hz

/-- The harmonic measure of the hole gives a vector orthogonal to the features, of squared norm `1/s`,
that corrects the truncated logarithm into the closure of the features. -/
theorem pv_Qex (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (ht : testCircle J a) :
    ∃ Q : QuantumZipper.K3.GradSpace (diskWin J : Set ℂ), ‖Q‖ ^ 2 = 1 / J.modulus ∧
      (∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g) Q = 0) ∧
      -QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a) -
          Real.log a⁻¹ • Q ∈
        QuantumZipper.K3.gradClosure (diskWin J : Set ℂ) (QuantumZipper.zeroSpace (diskWin J : Set ℂ)) := by
  obtain ⟨Φ, hΦ, hin, hout⟩ := pv_Jmap J hJ
  obtain ⟨hgD, hgA⟩ := pv_geom J hJ ha ht
  exact pv_Qgen (diskWin J).isOpen (fun z hz => mem_ball_zero_iff.1 (hgD z hz)) ha
    (fun z hz hzU => hgA z (mem_ball_zero_iff.2 hz) hzU) hJ.2.2.2.1 hΦ hin hout

/-- The mollified circle tests pair with smooth functions like the circle average, uniformly against
the energy. -/
theorem pv_test_bound (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
      |(∫ x, g x * circleTest (U := diskWin J) 0 a n x) - ∫ w, g w ∂QuantumZipper.circleUnif 0 a| ≤
        η * ‖QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g‖ := by
  intro η hη
  have hU := pvBounded J hJ
  obtain ⟨δ, hδ, hF⟩ := pv_feat_cont (U := (diskWin J : Set ℂ)) hU ha.1 η hη
  have hsph := pvSphere J hJ ha ht
  filter_upwards [pvScaleLim.eventually (Iio_mem_nhds hδ), pvCircleApply (diskWin J) ha.1 hsph]
    with n hn happ g hg
  have ht0 : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  set t : ℝ := ((n:ℝ)+1)⁻¹ with htdef
  have hV := QuantumZipper.K3.isDNSpace_zeroSpace (diskWin J : Set ℂ)
  have hg1 : ContDiff ℝ 1 g := hV.smooth g hg
  have hgc : Continuous g := hg1.continuous
  have hgm : Measurable g := hgc.measurable
  obtain ⟨C, hC⟩ := hg.2.1.exists_bound_of_continuous hgc
  have hcirc : ∀ c : ℂ, ∫ v, g (c + a • v) ∂QuantumZipper.circleUnif 0 1 =
      ∫ w, g w ∂QuantumZipper.circleUnif c a := by
    intro c
    rw [← circle_map c a,
      integral_map (φ := fun v : ℂ => c + a • v) (by fun_prop) hgm.aestronglyMeasurable]
  have hint : Integrable (fun p : ℂ × ℂ => g (0 + t • p.1 + a • p.2)) base :=
    Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have hint0 : Integrable (fun p : ℂ × ℂ => g (0 + a • p.2)) base :=
    Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have h1 : (∫ x, g x * circleTest (U := diskWin J) 0 a n x) =
      ∫ p, g (0 + t • p.1 + a • p.2) ∂base := by
    rw [← integral_kernel_mul ht0 0 a hgm]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [happ w, mul_comm]
  have h2 : ∫ w, g w ∂QuantumZipper.circleUnif 0 a = ∫ p, g (0 + a • p.2) ∂base := by
    rw [base_eq, integral_fun_snd (fun v : ℂ => g (0 + a • v)), probReal_univ, one_smul, hcirc 0]
  have hintd : Integrable (fun p : ℂ × ℂ => g (0 + t • p.1 + a • p.2) - g (0 + a • p.2)) base :=
    hint.sub hint0
  rw [base_eq] at hintd
  have hbd : ∀ᵐ u ∂IGBlueprint.Lib.N76_1Fin.beta,
      ‖∫ v, (g (0 + t • u + a • v) - g (0 + a • v)) ∂QuantumZipper.circleUnif 0 1‖ ≤
        η * ‖QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g‖ := by
    filter_upwards [IGBlueprint.Lib.N76_1BumpScale.unit_bump_ae] with u hu
    have i1 : Integrable (fun v : ℂ => g (0 + t • u + a • v)) (QuantumZipper.circleUnif 0 1) :=
      Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
    have i2 : Integrable (fun v : ℂ => g (0 + a • v)) (QuantumZipper.circleUnif 0 1) :=
      Integrable.of_bound (hgc.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
    have e : ∫ v, (g (0 + t • u + a • v) - g (0 + a • v)) ∂QuantumZipper.circleUnif 0 1 =
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g)
          (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a) -
            QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog (0 + t • u) a)) := by
      rw [integral_sub i1 i2, hcirc, hcirc, inner_sub_right,
        pv_trunc_pair (U := (diskWin J : Set ℂ)) hU ha.1 hg,
        pv_trunc_pair (U := (diskWin J : Set ℂ)) hU ha.1 hg]
      ring
    rw [e, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_sub_rev]
    refine hF _ ?_
    rw [zero_add, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖u‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hu ht0.le
      _ = t := mul_one t
      _ < δ := hn
  rw [h1, h2, ← integral_sub hint hint0, base_eq, integral_prod _ hintd, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const hbd).trans (le_of_eq ?_)
  rw [probReal_univ, mul_one]

/-- The two vectors of the variance computation. -/
theorem pv_vectors (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    ∃ F Q : QuantumZipper.K3.GradSpace (diskWin J : Set ℂ),
      ‖F‖ ^ 2 = Real.log a⁻¹ ∧ ‖Q‖ ^ 2 = 1 / J.modulus ∧
      (∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g) Q = 0) ∧
      F - Real.log a⁻¹ • Q ∈
        QuantumZipper.K3.gradClosure (diskWin J : Set ℂ) (QuantumZipper.zeroSpace (diskWin J : Set ℂ)) ∧
      ∀ g ∈ QuantumZipper.zeroSpace (diskWin J : Set ℂ),
        inner ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) g) F =
          ∫ w, g w ∂QuantumZipper.circleUnif 0 a := by
  obtain ⟨Q, hQn, hQ, hP⟩ := pv_Qex J hJ ha ht
  refine ⟨-QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) (QuantumZipper.K3.truncLog 0 a), Q,
    ?_, hQn, hQ, hP, fun g hg => ?_⟩
  · rw [norm_neg]; exact pv_trunc_norm J hJ ha ht
  · rw [inner_neg_right, pv_trunc_pair (U := (diskWin J : Set ℂ)) (c := 0) (pvBounded J hJ) ha.1 hg,
      neg_neg]

/-- The variance piece for one cut and one radius. -/
theorem pv_main (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) :
    Tendsto (fun n => zeroGFFTestCov (diskWin J) (circleTest (U := diskWin J) 0 a n)
        (circleTest (U := diskWin J) 0 a n)) atTop
      (𝓝 (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus)) := by
  have hadm := pvAdm J hJ
  have hsph := pvSphere J hJ ha ht
  have hne : (points (diskWin J)).Nonempty :=
    ⟨(a:ℂ), hsph (by rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ha.1.le])⟩
  have hpos := QuantumZipper.K3.exists_pos_energy_zeroSpace_m7d (diskWin J).isOpen hne
  obtain ⟨F, Q, hF, hQn, hQ, hP, hpair⟩ := pv_vectors J hJ ha ht
  have hV := QuantumZipper.K3.isDNSpace_zeroSpace (diskWin J : Set ℂ)
  have key := pv_hilbert (Submodule.span ℝ (QuantumZipper.K3.gradFeat (diskWin J : Set ℂ) ''
      QuantumZipper.zeroSpace (diskWin J : Set ℂ)))
    (fun n => zbRiesz (diskWin J) (circleTest (U := diskWin J) 0 a n)) F Q (Real.log a⁻¹) J.modulus
    (fun n => zbRiesz_mem _) ?_ hP hF hQn ?_
  · refine (tendsto_congr (fun n => ?_)).2 key
    rw [LQGMetric.zeroGFFTestCov_eq_inner hadm, real_inner_self_eq_norm_sq]
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := QuantumZipper.K3.mem_image_of_mem_span hV hx
    exact hQ g hg
  · intro η hη
    filter_upwards [pv_test_bound J hJ ha ht η hη] with n hn x hx
    obtain ⟨g, hg, rfl⟩ := QuantumZipper.K3.mem_image_of_mem_span hV hx
    rw [inner_zbRiesz_gradFeat hadm hpos _ hg, real_inner_comm (QuantumZipper.K3.gradFeat _ g) F,
      hpair g hg]
    exact hn g hg

theorem pieceVar : PieceVar := by
  intro J hJ a ha ht
  exact pv_main J hJ ha ht

end IGBlueprint.Root802
