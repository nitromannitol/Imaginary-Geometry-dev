import IGBlueprint.Lib.N30_2FinAccess
import IGBlueprint.Lib.N30_2FinCond
import IGBlueprint.S25Bank

/-! The bank comparison of 25.5 at every point of every collar of the first marked wall
(Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N30_2Fin

/-- The frozen statement of node 25.5, used as an input. -/
def Input25_5 : Prop :=
  ∀ {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (h M₁ M : Ω → Fld b.U) (A B : Ω → Window)
    (f : Ω → ℂ → ℂ) (r : ℝ)
    (_hp : IsProbabilityMeasure P) (_hg : G₁ ≤ G) (_ha : G ≤ mΩ)
    (_hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (_hm₁ : SplitMean b P G₁ h A M₁) (_hm : SplitMean b P G h B M)
    (_hc : Recorded P G₁ f) (_hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)),
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x)

instance : Countable ChartIdx :=
  Function.Injective.countable (f := fun j : ChartIdx => (j.big, j.small, j.centre, j.angle, j.radius))
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl)

theorem oddAcross_congr {r : ℝ} {f g : ℂ → ℝ} (h : EqOn f g (halfDisk r)) (hf : oddAcross r f) :
    oddAcross r g := by
  obtain ⟨u, h1, h2, h3⟩ := hf
  exact ⟨u, h1, h2.trans h, h3⟩

/-- An admissible chart is a half disc of prime ends of the open complement of the wall. -/
theorem bankChart_of_ok {U K A : Set ℂ} (hK : IsClosed K) (hA : A = U \ K) {Gs : ℕ → ℕ → ℂ → ℂ}
    (hGs : CellMaps K Gs) {j : ChartIdx} (hj : j.ok U K Gs) : bankChart A j.radius (j.map Gs) := by
  obtain ⟨hr, hU, hsb, hc, hout, hm⟩ := hj
  have hG := hGs _ _ hc hout
  have hr' : (0:ℝ) < j.radius := by exact_mod_cast hr
  have hD : MapsTo (discChart j.angle) (halfDisk j.radius) (ball 0 1) := fun w hw => mapsTo_discChart _ hw.1
  refine ⟨hr', hG.1.comp ((differentiableOn_discChart _).mono inter_subset_left) hD,
    hG.2.injOn.comp ((injOn_discChart _).mono inter_subset_left) hD, fun w hw => ?_, fun x hx L hL hLc => ?_⟩
  · rw [hA]
    exact ⟨hU (hm hw), (cell_subset _ _ _ _ (hG.2.mapsTo (hD hw))).2⟩
  · set V := cell (ratDiscCenter j.big) (ratDiscRadius j.big) (ratDiscCenter j.centre) K with hV
    set L' := L ∩ closedBall (ratDiscCenter j.small) (ratDiscRadius j.small) ∩ closure V with hL'
    have hL'c : IsCompact L' := (hLc.inter_right isClosed_closedBall).inter_right isClosed_closure
    have hL'V : L' ⊆ V := fun z hz => mem_cell_of_mem_closure hK hz.2
      ⟨hsb hz.1.2, fun hzK => by
        have := hL hz.1.1
        rw [hA] at this
        exact this.2 hzK⟩
    have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
    have hC : IsCompact (invFunOn (Gs j.big j.centre) (ball 0 1) '' L') :=
      hL'c.image_of_continuousOn (hinv.1.continuousOn.mono hL'V)
    have hx1 : ‖discChart j.angle x‖ = 1 := by rw [discChart, norm_mul, norm_cis, one_mul, norm_cay_real]
    have hnot : discChart j.angle x ∉ invFunOn (Gs j.big j.centre) (ball 0 1) '' L' := by
      rintro ⟨z, hz, he⟩
      have := hinv.2.mapsTo (hL'V hz)
      rw [he, mem_ball, dist_zero_right, hx1] at this
      exact lt_irrefl _ this
    have hcont : ContinuousAt (discChart j.angle) (x:ℂ) :=
      ((differentiableAt_const _).mul (differentiableAt_cay (by simp))).continuousAt
    have hev : ∀ᶠ w in 𝓝[halfDisk j.radius] (x:ℂ), discChart j.angle w ∉ invFunOn (Gs j.big j.centre) (ball 0 1) '' L' :=
      nhdsWithin_le_nhds (hcont.eventually (hC.isClosed.isOpen_compl.mem_nhds hnot))
    filter_upwards [hev, self_mem_nhdsWithin] with w hw hwr hwL
    have hwV : j.map Gs w ∈ V := hG.2.mapsTo (hD hwr)
    refine hw ⟨j.map Gs w, ⟨⟨hwL, hm hwr⟩, subset_closure hwV⟩, ?_⟩
    exact hG.2.injOn.leftInvOn_invFunOn (hD hwr)

section Prob

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The chart with index `j`, extended by zero off its half disc. -/
def cutChart (Gs : ℕ → ℕ → ℂ → ℂ) (j : ChartIdx) : ℂ → ℂ :=
  (halfDisk j.radius).indicator (j.map Gs)

theorem cutChart_eqOn (Gs : ℕ → ℕ → ℂ → ℂ) (j : ChartIdx) :
    EqOn (cutChart Gs j) (j.map Gs) (halfDisk j.radius) := fun _ hw => indicator_of_mem hw _

theorem measurable_cutChart {X : Type*} [MeasurableSpace X] {Gs : X → ℕ → ℕ → ℂ → ℂ}
    (hGm : ∀ k c, ∀ z ∈ ball (0:ℂ) 1, Measurable fun x => Gs x k c z) (j : ChartIdx) (w : ℂ) :
    Measurable fun x => cutChart (Gs x) j w := by
  by_cases hw : w ∈ halfDisk j.radius
  · simp only [cutChart, indicator_of_mem hw]
    exact hGm _ _ _ (mapsTo_discChart _ hw.1)
  · simp only [cutChart, indicator_of_notMem hw]
    exact measurable_const

theorem mapsTo_of_dense {g : ℂ → ℂ} {S C : Set ℂ} (hg : ContinuousOn g S) (hC : IsClosed C)
    {T : Set S} (hT : Dense T) (h : ∀ w ∈ T, g w ∈ C) : MapsTo g S C := fun w hw => by
  have hcl : IsClosed (S.domRestrict g ⁻¹' C) := hC.preimage hg.domRestrict
  have hsub : closure T ⊆ S.domRestrict g ⁻¹' C := hcl.closure_subset_iff.2 fun v hv => h v hv
  exact hsub (hT ⟨w, hw⟩)

/-- Admissibility of one chart is an event of the first observation. -/
theorem measurableSet_ok {X : Type*} [MeasurableSpace X] {O : Set ℂ} {K : X → Set ℂ}
    {Gs : X → ℕ → ℕ → ℂ → ℂ} (hKcl : ∀ x, IsClosed (K x))
    (hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (hGm : ∀ k c, ∀ z ∈ ball (0:ℂ) 1, Measurable fun x => Gs x k c z)
    (hGs : ∀ x, CellMaps (K x) (Gs x)) (j : ChartIdx) :
    MeasurableSet {x | j.ok O (K x) (Gs x)} := by
  by_cases hdet : 0 < j.radius ∧ closedBall (ratDiscCenter j.small) (ratDiscRadius j.small) ⊆ O ∧
      closedBall (ratDiscCenter j.small) (ratDiscRadius j.small) ⊆ ball (ratDiscCenter j.big) (ratDiscRadius j.big)
  swap
  · convert MeasurableSet.empty
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hdet ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (halfDisk j.radius)
  have hOK := measurableSet_cellOK hKcl hKm (ratDiscCenter j.big) (ratDiscRadius j.big) (ratDiscCenter j.centre)
  have he : {x | j.ok O (K x) (Gs x)} =
      cellOK (ratDiscCenter j.big) (ratDiscRadius j.big) (ratDiscCenter j.centre) K ∩
        ⋂ w ∈ S, {x | cutChart (Gs x) j w ∈ closedBall (ratDiscCenter j.small) (ratDiscRadius j.small)} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨-, -, -, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun w _ => by rw [cutChart_eqOn _ j w.2]; exact h3 w.2⟩
    · rintro ⟨h1, h2⟩
      have hG := hGs x j.big j.centre h1.1 h1.2
      have hc : ContinuousOn (j.map (Gs x)) (halfDisk j.radius) :=
        hG.1.continuousOn.comp ((differentiableOn_discChart _).continuousOn.mono inter_subset_left)
          (fun v hv => mapsTo_discChart _ hv.1)
      refine ⟨hdet.1, hdet.2.1, hdet.2.2, h1.1, h1.2, mapsTo_of_dense hc isClosed_closedBall hSd fun w hw => ?_⟩
      rw [← cutChart_eqOn (Gs x) j w.2]
      exact h2 w hw
  rw [he]
  exact hOK.inter (MeasurableSet.biInter hSc fun w _ => measurable_cutChart hGm j w isClosed_closedBall.measurableSet)

/-- Node 25.5 in one chart, on the event that the chart is admissible. -/
theorem one_chart (H : Input25_5) [IsProbabilityMeasure P] (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window}
    (hh : AEMeasurable h P)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    {f : Ω → ℂ → ℂ} (hfm : ∀ w, Measurable[G₁] fun x => f x w) {r : ℝ} {E : Set Ω} (hE : MeasurableSet[G₁] E)
    (hchart : ∀ᵐ x ∂P, x ∈ E → bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, x ∈ E → MapsTo (f x) (halfDisk r) (points (B x)) →
        ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x) := by
  letI := mΩ
  have hEΩ : MeasurableSet[mΩ] E := (hg.trans ha) _ hE
  by_cases hP : P E = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP] with x hx hxE using absurd hxE hx
  have hprob := isProbability_cond (P := P) hP
  have hc0 : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc1 : (P E)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hP
  have hac : (P E)⁻¹ • P.restrict E ≪ P :=
    (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  have hfr : Measurable[G₁] f := by
    letI := G₁
    exact measurable_pi_iff.2 hfm
  have hrec : Recorded ((P E)⁻¹ • P.restrict E) G₁ f :=
    ⟨(hfr.mono (hg.trans ha) le_rfl).aemeasurable, fun C hC => ⟨_, hfr hC, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hchart' : ∀ᵐ x ∂(P E)⁻¹ • P.restrict E, bankChart (points (A x)) r (f x) :=
    (Measure.ae_ennreal_smul_measure_iff hc0).2 ((ae_restrict_iff' hEΩ).2 hchart)
  have h1 := splitMean_restrict (hg.trans ha) hh hm₁ hE hc0 hc1
  have h2 := splitMean_restrict ha hh hm (hg _ hE) hc0 hc1
  have := H G₁ G ((P E)⁻¹ • P.restrict E) b h M₁ M A B f r hprob hg ha (hac.ae_le hs) h1 h2 hrec hchart'
  exact (ae_restrict_iff' hEΩ).1 ((Measure.ae_ennreal_smul_measure_iff hc0).1 this)

/-- **Bank vanishing.** The mean after a union, minus the mean after the first wall, tends to zero
at every point of every open arc of that wall, from the side of every collar which the union leaves
open. The first wall is given by a version measurable at the first observation. -/
theorem bank_vanishing (H : Input25_5) [IsProbabilityMeasure P] (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window}
    (hh : AEMeasurable h P)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    {K : Ω → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet[G₁] {x | Disjoint (closedBall a t) (K x)})
    (hKA : ∀ᵐ x ∂P, b.wall (A x) = K x) :
    ∀ᵐ x ∂P, ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ K x →
      F '' (IGBlueprint.H ∩ D) ⊆ points (B x) → ∀ t ∈ Ioo (-1 : ℝ) 1,
        Tendsto (hvalue (M x - M₁ x)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0) := by
  have hex : ∀ k c : ℕ, ∃ F : Ω → ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Measurable[G₁] fun x => F x z) ∧
      ∀ x ∈ cellOK (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K,
        IsConformalBijection (F x) (ball 0 1) (cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (K x)) := by
    intro k c
    obtain ⟨F, h1, h2⟩ := @exists_cell_map Ω G₁ K hKcl hKc hKm (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c)
    exact ⟨F, h1, fun x hx => (h2 x hx).1⟩
  choose Fm hFm hFb using hex
  let Gs : Ω → ℕ → ℕ → ℂ → ℂ := fun x k c => Fm k c x
  have hGs : ∀ x, CellMaps (K x) (Gs x) := fun x k c h1 h2 => hFb k c x ⟨h1, h2⟩
  have hone : ∀ j : ChartIdx, ∀ᵐ x ∂P, j.ok (points b.U) (K x) (Gs x) →
      MapsTo (cutChart (Gs x) j) (halfDisk j.radius) (points (B x)) →
        ∀ u ∈ Ioo 0 (j.radius : ℝ), oddAcross u (hvalue (M x - M₁ x) ∘ cutChart (Gs x) j) := by
    intro j
    refine one_chart H hg ha hh hs hm₁ hm (@measurable_cutChart Ω G₁ Gs hFm j)
      (@measurableSet_ok Ω G₁ (points b.U) K Gs hKcl hKm hFm hGs j) ?_
    filter_upwards [hKA, hs] with x hxK hxs hx
    have hAeq : points (A x) = points b.U \ K x := by
      rw [← hxK, Background.wall, sdiff_sdiff_right_self]
      exact (inter_eq_self_of_subset_right hxs.2).symm
    obtain ⟨h1, h2, h3, h4, h5⟩ := bankChart_of_ok (hKcl x) hAeq (hGs x) hx
    have hfeq := cutChart_eqOn (Gs x) j
    refine ⟨h1, h2.congr hfeq, h3.congr hfeq.symm, h4.congr hfeq.symm, fun t ht L hL hLc => ?_⟩
    filter_upwards [h5 t ht L hL hLc, self_mem_nhdsWithin] with w hw hwr
    rwa [hfeq hwr]
  filter_upwards [ae_all_iff.2 hone, hKA, hs] with x hx hxK hxs F hF1 hF2 t ht
  refine tendsto_of_charts b.U.isOpen ?_ (hKcl x) (hGs x) hF1 hF2 ?_ (fun j hj hjB u hu => ?_) ht
  · rw [← hxK]; exact sdiff_subset
  · rw [← hxK, Set.disjoint_left]
    exact fun z hz hzK => hzK.2 (hxs.1 hz)
  · refine oddAcross_congr (fun w hw => ?_) (hx j hj (hjB.congr (cutChart_eqOn _ j).symm) u hu)
    change hvalue _ (cutChart (Gs x) j w) = hvalue _ (j.map (Gs x) w)
    rw [cutChart_eqOn _ j (halfDisk_mono hu.2.le hw)]

end Prob

end IGBlueprint.Lib.N30_2Fin
