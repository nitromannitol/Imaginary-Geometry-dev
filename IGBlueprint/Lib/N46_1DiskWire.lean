import IGBlueprint.Lib.N46_1DiskAt
import IGBlueprint.Lib.N46_1BandDefs
import IGBlueprint.Lib.N46_1ChartArg
import IGBlueprint.Lib.N46_1SectorChart
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N42_2_Kernel
import IGBlueprint.Lib.N34_3_PocketMap
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N21_2FinPull

/-! 44.3 read at the point of the lens chart over `u` (piece `disk_at` of node 46.1). The walls are independent
of the disk field (`highChordKernel`), so the point of the chart over `u`, a function of the walls, is independent
of the chart disk field, and `disk_at_law` applies to it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-! ### Words -/

/-- (a) 44.3 read at the point of the chart over `u`: two curves from it bound a disk (`ChartPicture`), which is
the past of the chart chord there. -/
def DiskAt (K : ℝ) (p : Seed) (u : ℂ) (h : PlaneField) : Prop :=
  (chartChord K p h).trace = closure half ∧
  ∀ z ∈ H, ((stripLens p h).chart ∘ exchange) (pt z) = packed u →
    ∃ L R : Curve, ChartPicture z (chartChord K p h) L R

/-! ### A disintegration read on sets of the product -/

private theorem measure_pair_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) (E : Set (X × Y)) (hE : MeasurableSet E) :
    P ((fun ω => (F ω, G ω)) ⁻¹' E) = ∫⁻ x, K x (Prod.mk x ⁻¹' E) ∂P.map F := by
  obtain ⟨hF, hG, hK, hprob, hrect⟩ := h
  have hm := hK.measurable_mk
  let κ : Kernel X Y := ⟨fun x => if (hK.mk K) x univ ≤ 1 then (hK.mk K) x else 0,
    Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm)
      measurable_const) hm measurable_const⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun x => by
    change (if (hK.mk K) x univ ≤ 1 then (hK.mk K) x else 0) univ ≤ 1
    split_ifs with hx
    · exact hx
    · simp⟩⟩
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hK.ae_eq_mk, hprob] with x hx hp
    change (if (hK.mk K) x univ ≤ 1 then (hK.mk K) x else 0) = K x
    rw [← hx, if_pos (le_of_eq hp.measure_univ)]
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (F ω, G ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hF.prodMk hG)).2 inferInstance
  have heq : (P.map fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
    refine Measure.ext_prod (fun {A} {B} hA hB => ?_)
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB),
      Measure.compProd_apply_prod hA hB]
    change P {ω | F ω ∈ A ∧ G ω ∈ B} = _
    rw [hrect A B hA hB]
    have h1 : ∫⁻ x in A, κ x B ∂P.map F = ∫⁻ x in A, (hK.mk K) x B ∂P.map F := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae, hK.ae_eq_mk] with x h1 h2
      rw [h1, h2]
    rw [h1, Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (f := fun x => (hK.mk K) x B)
        ((Measure.measurable_coe hB).comp hm).aemeasurable hF.restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF hK.ae_eq_mk] with ω hω
    rw [hω]
  rw [← Measure.map_apply_of_aemeasurable (hF.prodMk hG) hE, heq, Measure.compProd_apply hE]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-! ### The point over `u` as a measurable function of the chart -/

private theorem isOpen_halfPlane : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

private theorem I_mem_H : Complex.I ∈ H := by
  change 0 < Complex.I.im
  simp

/-- A measurable family of univalent maps of `H` has a measurable inverse point over `u`. -/
private theorem exists_measurable_preimage {Ω : Type*} [MeasurableSpace Ω] (f g : Ω → ℂ → ℂ)
    (hf : ∀ ω, DifferentiableOn ℂ (f ω) H) (hi : ∀ ω, InjOn (f ω) H)
    (hgm : ∀ z, Measurable fun ω => g ω z) (hg : ∀ ω, EqOn (f ω) (g ω) H) (u : ℂ) :
    ∃ w : Ω → ℂ, Measurable w ∧ (∀ ω, w ω ∈ H) ∧ ∀ ω, ∀ w0 ∈ H, f ω w0 = u → w ω = w0 := by
  classical
  have : Nonempty H := ⟨⟨Complex.I, I_mem_H⟩⟩
  let q : ℕ → H := TopologicalSpace.denseSeq H
  let good : ℕ → Ω → ℕ → Prop := fun n ω j => ‖g ω (q j) - u‖ < 1 / ((n : ℝ) + 1)
  let pr : ℕ → Ω → ℕ → Prop := fun n ω j => good n ω j ∨ ∀ i, ¬ good n ω i
  have hex : ∀ n ω, ∃ j, pr n ω j := by
    intro n ω
    by_cases h : ∃ j, good n ω j
    · exact h.imp fun j hj => Or.inl hj
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hgood : ∀ n j, MeasurableSet {ω | good n ω j} := fun n j =>
    measurableSet_lt ((hgm _).sub_const u).norm measurable_const
  have hk : ∀ n, Measurable fun ω => Nat.find (hex n ω) := by
    intro n
    refine measurable_find (hex n) fun j => ?_
    have : {ω | pr n ω j} = {ω | good n ω j} ∪ ⋂ i, {ω | good n ω i}ᶜ := by
      ext ω
      simp [pr]
    rw [this]
    exact (hgood n j).union (MeasurableSet.iInter fun i => (hgood n i).compl)
  let y : ℕ → Ω → ℂ := fun n ω => (q (Nat.find (hex n ω)) : ℂ)
  have hy : ∀ n, Measurable (y n) := fun n =>
    (measurable_from_nat (f := fun j => (q j : ℂ))).comp (hk n)
  let w : Ω → ℂ := fun ω => limUnder atTop (fun n => y n ω)
  have hw : Measurable w :=
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hy n).stronglyMeasurable).measurable
  refine ⟨fun ω => if w ω ∈ H then w ω else Complex.I,
    Measurable.ite (isOpen_halfPlane.measurableSet.preimage hw) hw measurable_const, ?_, ?_⟩
  · intro ω
    dsimp only
    split_ifs with h
    · exact h
    · exact I_mem_H
  intro ω w0 hw0 hu
  have hlim : Tendsto (fun n => y n ω) atTop (𝓝 w0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr, hrH⟩ := Metric.isOpen_iff.1 isOpen_halfPlane w0 hw0
    have hsub : ball w0 (min r ε) ⊆ H := (ball_subset_ball (min_le_left _ _)).trans hrH
    have hopen : IsOpen (f ω '' ball w0 (min r ε)) := by
      have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
      rcases ((hf ω).analyticOnNhd isOpen_halfPlane).is_constant_or_isOpen hpre with ⟨c, hc⟩ | h
      · have h2 : (2 * Complex.I) ∈ H := by
          change 0 < (2 * Complex.I).im
          simp
        have := hi ω I_mem_H h2 ((hc _ I_mem_H).trans (hc _ h2).symm)
        exact absurd (congrArg Complex.im this) (by norm_num)
      · exact h _ hsub isOpen_ball
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen u
      ⟨w0, mem_ball_self (lt_min hr hε), hu⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hex' : ∃ j, good n ω j := by
      have ho : IsOpen {x : H | ‖f ω x - u‖ < 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (((hf ω).continuousOn.restrict).sub continuous_const).norm continuous_const
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_mem_open ho
        ⟨⟨w0, hw0⟩, by
          change ‖f ω w0 - u‖ < _
          rw [hu, sub_self, norm_zero]
          exact hpos⟩
      refine ⟨j, ?_⟩
      change ‖g ω (q j) - u‖ < _
      rw [← hg ω (q j).2]
      exact hj
    have hspec : good n ω (Nat.find (hex n ω)) := by
      rcases Nat.find_spec (hex n ω) with h | h
      · exact h
      · obtain ⟨j, hj⟩ := hex'
        exact absurd hj (h j)
    have hyH : y n ω ∈ H := (q (Nat.find (hex n ω))).2
    have hmem : f ω (y n ω) ∈ ball u δ := by
      rw [Metric.mem_ball, dist_eq_norm, hg ω hyH]
      exact (lt_of_lt_of_le hspec hle).trans hN
    obtain ⟨b, hb, hbe⟩ := hball hmem
    have : b = y n ω := hi ω (hsub hb) hyH hbe
    exact this ▸ lt_of_lt_of_le (mem_ball.1 hb) (min_le_right _ _)
  have hwe : w ω = w0 := hlim.limUnder_eq
  dsimp only
  rw [hwe, if_pos hw0]

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  have h1 : invert (pt z) = pt z⁻¹ := by
    change (if z = 0 then pole else pt z⁻¹) = _
    rw [if_neg hz]
  change dilation (-1) (invert (pt z)) = _
  rw [h1]
  change pt (((-1 : ℝ) : ℂ) * z⁻¹) = _
  simp

/-! ### The chart disk field as a measurable function of the walls and the field -/

/-- The disk field of the lens chart of the sector with walls `d`. -/
def sectorDisk (K : ℝ) (p : Seed) (d : Walls) (h : PlaneField) : HField :=
  signedIn (dual K) (shift ((occupiedStrip p d).field p 0 h) (π * chi (dual K)))

/-- On a measurable set of good walls, the lift of the lens chart has a version measurable in the walls, and the
disk field of the chart is jointly measurable in the walls and the field. -/
theorem exists_measurable_chartDisk (K : ℝ) (hK : 8 ≤ K) (p : Seed)
    (G : Set Ray) (Λ : ℝ → Ray → ℂ) (hΛ : ∀ t, Measurable (Λ t))
    (hΛG : ∀ a ∈ G, ∀ t, Λ t a = Ray.logPath ⊤ a t)
    (M : Set Walls) (hM : MeasurableSet M)
    (hgoodM : ∀ d ∈ M, (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧
      (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled ∧
      points (occupiedStrip p d).dom = sectorInterior p d) :
    ∃ g : M → ℂ → ℂ, (∀ z, Measurable fun d => g d z) ∧
      (∀ d : M, BijOn (occupiedStrip p d.1).liftMap H (points (occupiedStrip p d.1).dom) ∧
        DifferentiableOn ℂ (occupiedStrip p d.1).liftMap H ∧
        (∀ z ∈ H, (occupiedStrip p d.1).chart (pt z) = packed ((occupiedStrip p d.1).liftMap z)) ∧
        EqOn (occupiedStrip p d.1).liftMap (g d) H) ∧
      Measurable fun q : M × PlaneField => sectorDisk K p q.1.1 q.2 := by
  unfold sectorDisk
  let D := {d : Walls // d ∈ M}
  have hD : ∀ d : D, (d.1.1 ∈ G ∧ d.1.2 ∈ G) ∧ sectorShape K p d.1 ∧
      (occupiedStrip p d.1).occupied p d.1 ∧ (occupiedStrip p d.1).scaled ∧
      points (occupiedStrip p d.1).dom = sectorInterior p d.1 := fun d => hgoodM d.1 d.2
  -- the lines and the lens of good walls
  let a : D → Passage := fun d => (wallLines p d.1).1
  let c : D → Passage := fun d => (wallLines p d.1).2
  let l : D → Lens := fun d => occupiedStrip p d.1
  have hshapeD : ∀ d : D, sectorShape K p d.1 := fun d => (hD d).2.1
  have hocc : ∀ d : D, (l d).occupied p d.1 := fun d => (hD d).2.2.1
  have hsc : ∀ d : D, (l d).scaled := fun d => (hD d).2.2.2.1
  have hpts : ∀ d : D, points (l d).dom = sectorInterior p d.1 := fun d => (hD d).2.2.2.2
  have hv : ∀ d : D, (l d).valid := fun d => (hocc d).1.1
  have hla : ∀ d : D, (a d).line := fun d => (hshapeD d).1
  have hlc : ∀ d : D, (c d).line := fun d => (hshapeD d).2.1
  have ha : ∀ d : D, N34_3.ProperLine (a d) := fun d =>
    ⟨(hla d).2.1, (hla d).2.2.1, (hla d).2.2.2.1, (hla d).2.2.2.2⟩
  have hc : ∀ d : D, N34_3.ProperLine (c d) := fun d =>
    ⟨(hlc d).2.1, (hlc d).2.2.1, (hlc d).2.2.2.1, (hlc d).2.2.2.2⟩
  have hdeck : ∀ w : ℂ, deck 0 w = w := fun w => by simp [deck]
  have ham : ∀ t, Measurable fun d : D => (a d).pos t := by
    intro t
    have : (fun d : D => (a d).pos t) = fun d : D => Λ t d.1.1 := by
      funext d
      rw [hΛG _ (hD d).1.1]
      exact hdeck _
    rw [this]
    exact (hΛ t).comp (measurable_fst.comp measurable_subtype_coe)
  have hcm : ∀ t, Measurable fun d : D => (c d).pos t := by
    intro t
    have : (fun d : D => (c d).pos t) = fun d : D => Λ t d.1.2 := by
      funext d
      rw [hΛG _ (hD d).1.2]
      exact hdeck _
    rw [this]
    exact (hΛ t).comp (measurable_snd.comp measurable_subtype_coe)
  have hcon : ∀ d : D, IsConnected ((a d).gapRegion (c d)) := fun d =>
    ((hshapeD d).2.2.2.2.2.1 hK).2
  have hinj : ∀ d : D, InjOn Complex.exp ((a d).gapRegion (c d)) := fun d => (hshapeD d).2.2.2.1
  have hdisj : ∀ d : D, Disjoint (range (a d).pos) (range (c d).pos) := fun d =>
    disjoint_iff_inter_eq_empty.2 ((hshapeD d).2.2.2.2.2.1 hK).1
  have hends : ∀ d : D, (l d).entry = pt (-1) ∧ (l d).exit = pt 1 := fun d =>
    N34_3.incident_ends (ha d) (hc d) (hdisj d) (hocc d).1
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_sectorChart a c ha hc ham hcm hcon hinj
    fun d => ⟨l d, hv d, hpts d, (hends d).1, (hends d).2, hsc d⟩
  have hg : ∀ d : D, EqOn (l d).liftMap (g d) H := fun d =>
    hgeq d (l d) (hv d) (hpts d) (hends d).1 (hends d).2 (hsc d)
  have haI : ∀ d : D, (a d).I = univ := fun d => (hla d).1
  have harg : ∀ d : D, (a d).arg = logSecants univ (a d).pos := by
    intro d
    change logSecants (a d).I (a d).pos = _
    rw [haI d]
  have hspec : ∀ d : D, liftedSecants univ (a d).pos (logSecants univ (a d).pos) ∧
      ∀ t : ℝ, ∀ᶠ s in atBot, logSecants univ (a d).pos s t = ((a d).pos t - (a d).pos s).arg :=
    fun d => N29_1.logSecants_spec ⟨(ha d).cont, (ha d).inj, (ha d).bot, (ha d).top⟩
  have hagr : ∀ z ∈ H, Measurable fun d : D => (l d).argument z :=
    measurable_lens_argument a c ha hc hdisj ham haI
      (fun d => by rw [harg d]; exact (hspec d).1)
      (fun d t => by rw [harg d]; exact (hspec d).2 t)
      l (fun d => (hocc d).1) (fun d => (hocc d).2.1) g hgm hg
  -- the chart disk field is measurable in the walls and the field
  have hhalf := fun d : D => N34_3.lens_half (hv d)
  have hbij : ∀ d : D, BijOn (l d).liftMap H (points (l d).dom) := fun d => (hhalf d).1
  have hdiff : ∀ d : D, DifferentiableOn ℂ (l d).liftMap H := fun d => (hhalf d).2.1
  have hmz : ∀ z ∈ H, Measurable fun d : D => (l d).liftMap z := by
    intro z hz
    have : (fun d : D => (l d).liftMap z) = fun d => g d z := funext fun d => hg d hz
    rw [this]
    exact hgm z
  let wt : D → ℂ → ℝ := fun d z => 0 * p.σ - (p.A + p.σ) * ((l d).liftMap z).im -
    p.b * ((l d).liftMap z).re - p.σ * (l d).argument z
  have hpull : Measurable fun q : PlaneField × D => pullAdd hWin (l q.2).project (wt q.2) q.1 := by
    refine N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := hWin)
      (fun d => (l d).project) wt (fun d => ?_) (fun d => ?_) (fun d => ?_) (fun z hz => ?_)
      (fun d => ?_) (fun z hz => ?_)
    · change DifferentiableOn ℂ (Complex.exp ∘ (l d).liftMap) H
      exact (hdiff d).cexp
    · change InjOn (Complex.exp ∘ (l d).liftMap) H
      intro x hx y hy h
      refine (hbij d).injOn hx hy ((hshapeD d).2.2.2.1 ?_ ?_ h)
      · rw [← hpts d]
        exact (hbij d).mapsTo hx
      · rw [← hpts d]
        exact (hbij d).mapsTo hy
    · exact fun _ _ => trivial
    · exact Complex.measurable_exp.comp (hmz z hz)
    · change ContinuousOn (wt d) H
      have h1 := (hdiff d).continuousOn
      have h2 := N29_8.continuousOn_argument (hv d)
      exact ((continuousOn_const.sub (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn h1))).sub (continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul h2)
    · exact ((measurable_const.sub (measurable_const.mul
        (Complex.measurable_im.comp (hmz z hz)))).sub (measurable_const.mul
        (Complex.measurable_re.comp (hmz z hz)))).sub (measurable_const.mul (hagr z hz))
  refine ⟨g, hgm, fun d => ⟨hbij d, hdiff d, (hhalf d).2.2.1, hg d⟩, ?_⟩
  have hGt : Measurable fun q : D × PlaneField => signedIn (dual K)
      (shift ((l q.1).field p 0 q.2) (π * chi (dual K))) := by
    have h1 := (N42_2.measurable_signed_shift (dual K)).comp
      (measurable_const (a := -π).prodMk (hpull.comp measurable_swap))
    refine (congrArg Measurable ?_).mp h1
    funext q
    change signedIn (dual K) (shift ((l q.1).field p 0 q.2) (-(-π) * chi (dual K))) = _
    rw [neg_neg]
  exact hGt

attribute [local irreducible] sectorDisk

/-- The chart chord as a measurable function of the walls and the field: on walls of `M` it is the graph path of
the chart disk field, so `chartChord K p h = F (sectorWalls p h, h)` when `sectorWalls p h ∈ M`. -/
theorem exists_chartReader (K : ℝ) (hK : 8 ≤ K) (p : Seed)
    (G : Set Ray) (Λ : ℝ → Ray → ℂ) (hΛ : ∀ t, Measurable (Λ t))
    (hΛG : ∀ a ∈ G, ∀ t, Λ t a = Ray.logPath ⊤ a t)
    (M : Set Walls) (hM : MeasurableSet M)
    (hgoodM : ∀ d ∈ M, (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧
      (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled ∧
      points (occupiedStrip p d).dom = sectorInterior p d) :
    ∃ F : Walls × PlaneField → Curve, Measurable F ∧ ∀ d ∈ M, ∀ h : PlaneField,
      F (d, h) = graphPath K (criticalPair K) (sectorDisk K p d h) := by
  obtain ⟨-, -, -, hGt⟩ := exists_measurable_chartDisk K hK p G Λ hΛ hΛG M hM hgoodM
  have hgr : Measurable (graphPath K (criticalPair K)) :=
    (N5_4.fieldGraph_graphPath (by linarith) (N3_2.ordered_adj _ _)).1
  have hS : MeasurableSet {q : Walls × PlaneField | q.1 ∈ M} := hM.preimage measurable_fst
  refine ⟨fun q => if h : q.1 ∈ M then graphPath K (criticalPair K) (sectorDisk K p q.1 q.2)
    else graphPath K (criticalPair K) 0, ?_, fun d hd h => dif_pos hd⟩
  refine Measurable.dite (s := {q : Walls × PlaneField | q.1 ∈ M})
    (f := fun q => graphPath K (criticalPair K) (sectorDisk K p q.1.1 q.1.2))
    (g := fun _ => graphPath K (criticalPair K) 0) ?_ measurable_const hS
  have hm : Measurable fun q : {q : Walls × PlaneField | q.1 ∈ M} =>
      ((⟨q.1.1, q.2⟩ : M), q.1.2) :=
    (Measurable.subtype_mk (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  exact hgr.comp (hGt.comp hm)

/-! ### The disk picture at the point over `u` -/

/-- A property of the disk field that holds at every independent point holds at the point of the chart over `u`. -/
theorem at_walls (K : ℝ) (hK : 8 ≤ K) (p : Seed) (hpg : p.good) (u : ℂ)
    (G : Set Ray) (Λ : ℝ → Ray → ℂ) (hΛ : ∀ t, Measurable (Λ t))
    (hΛG : ∀ a ∈ G, ∀ t, Λ t a = Ray.logPath ⊤ a t)
    (hmem : ∀ᵐ d ∂(wpField p.r).map (sectorWalls p ∘ sectorField p), d.1 ∈ G ∧ d.2 ∈ G)
    (hshape : ∀ᵐ d ∂(wpField p.r).map (sectorWalls p ∘ sectorField p), sectorShape K p d)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p)
      (highChordKernel K p))
    (Φ : ℂ → HField → Prop)
    (hΦ : ∀ (g : WPField p.r → HField) (z : WPField p.r → ℂ), Measurable g → Measurable z →
      (wpField p.r).map g = (criticalPair K).field K → IndepFun z g (wpField p.r) →
      ∀ᵐ x ∂wpField p.r, z x ∈ H → Φ (z x) (g x)) :
    ∀ᵐ x ∂wpField p.r, ∃ z0 ∈ H,
      Φ z0 (sectorDisk K p (sectorWalls p (sectorField p x)) (sectorField p x)) ∧
      ∀ z ∈ H, ((stripLens p (sectorField p x)).chart ∘ exchange) (pt z) = packed u → z = z0 := by
  obtain ⟨κ, hgiv, hκ⟩ := hc2
  set P := wpField p.r with hP
  have hPp : IsProbabilityMeasure P := hP ▸ (N21_2.wpField_isWP p hpg).1
  set F : WPField p.r → Walls := sectorWalls p ∘ sectorField p with hFdef
  set Gf : WPField p.r → PlaneField := sectorField p with hGfdef
  have hF : AEMeasurable F P := hgiv.1
  have hGf : AEMeasurable Gf P := hgiv.2.1
  set ν := P.map F with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  -- the good walls
  let Good : Walls → Prop := fun d =>
    (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧ highChordKernel K p d (κ d)
  have hgoodae : ∀ᵐ d ∂ν, Good d := by
    filter_upwards [hmem, hshape, hκ] with d h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set N := toMeasurable ν {d | ¬ Good d} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hgoodae
  let D := {d : Walls // d ∈ Nᶜ}
  have hD : ∀ d : D, Good d.1 := fun d => by
    by_contra h
    exact d.2 (subset_toMeasurable _ _ h)
  obtain ⟨g, hgm, hfacts, hGt⟩ := exists_measurable_chartDisk K hK p G Λ hΛ hΛG Nᶜ hNm.compl
    fun d hd => by
      have h := hD ⟨d, hd⟩
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  let l : D → Lens := fun d => occupiedStrip p d.1
  have hbij : ∀ d : D, BijOn (l d).liftMap H (points (l d).dom) := fun d => (hfacts d).1
  have hdiff : ∀ d : D, DifferentiableOn ℂ (l d).liftMap H := fun d => (hfacts d).2.1
  have hg : ∀ d : D, EqOn (l d).liftMap (g d) H := fun d => (hfacts d).2.2.2
  let Gt : D → PlaneField → HField := fun d h => sectorDisk K p d.1 h
  -- the point of the chart over `u`
  obtain ⟨w, hwm, hwH, hwu⟩ := exists_measurable_preimage (fun d => (l d).liftMap) g hdiff
    (fun d => (hbij d).injOn) hgm hg u
  let zD : D → ℂ := fun d => -(w d)⁻¹
  have hzD : Measurable zD := hwm.inv.neg
  have hzH : ∀ d, zD d ∈ H := by
    intro d
    have h0 : 0 < (w d).im := hwH d
    have hne : w d ≠ 0 := by
      intro h
      rw [h] at h0
      simp at h0
    change 0 < (-(w d)⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h0 (Complex.normSq_pos.2 hne)
  -- totalise over the sample space
  set F0 := hF.mk F with hF0
  set G0 := hGf.mk Gf with hG0
  have hF0m : Measurable F0 := hF.measurable_mk
  have hG0m : Measurable G0 := hGf.measurable_mk
  have hSm : MeasurableSet {x | F0 x ∈ Nᶜ} := hNm.compl.preimage hF0m
  let zx : WPField p.r → ℂ := fun x => if h : F0 x ∈ Nᶜ then zD ⟨F0 x, h⟩ else Complex.I
  let gx : WPField p.r → HField := fun x => if h : F0 x ∈ Nᶜ then Gt ⟨F0 x, h⟩ (G0 x) else 0
  have hzx : Measurable zx := by
    refine Measurable.dite (s := {x | F0 x ∈ Nᶜ}) (f := fun x => zD ⟨F0 x.1, x.2⟩)
      (g := fun _ => Complex.I) ?_ measurable_const hSm
    exact hzD.comp (Measurable.subtype_mk (hF0m.comp measurable_subtype_coe))
  have hgx : Measurable gx := by
    refine Measurable.dite (s := {x | F0 x ∈ Nᶜ}) (f := fun x => Gt ⟨F0 x.1, x.2⟩ (G0 x.1))
      (g := fun _ => 0) ?_ measurable_const hSm
    exact hGt.comp ((Measurable.subtype_mk (hF0m.comp measurable_subtype_coe)).prodMk
      (hG0m.comp measurable_subtype_coe))
  have hae : ∀ᵐ x ∂P, F x = F0 x ∧ Gf x = G0 x ∧ F x ∈ Nᶜ := by
    have h1 : ∀ᵐ d ∂ν, d ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [hF.ae_eq_mk, hGf.ae_eq_mk, ae_of_ae_map hF h1] with x h2 h3 h4
    exact ⟨h2, h3, h4⟩
  have hvals : ∀ x, F x = F0 x → Gf x = G0 x → ∀ h : F x ∈ Nᶜ,
      zx x = zD ⟨F x, h⟩ ∧ gx x = Gt ⟨F x, h⟩ (Gf x) := by
    intro x h1 h2 h
    have h' : F0 x ∈ Nᶜ := h1 ▸ h
    have e : (⟨F0 x, h'⟩ : D) = ⟨F x, h⟩ := Subtype.ext h1.symm
    constructor
    · change (if h : F0 x ∈ Nᶜ then zD ⟨F0 x, h⟩ else Complex.I) = _
      rw [dif_pos h', e]
    · change (if h : F0 x ∈ Nᶜ then Gt ⟨F0 x, h⟩ (G0 x) else 0) = _
      rw [dif_pos h', e, h2]
  set μ := (criticalPair K).field K with hμ
  have hmap : ∀ d : D, ∀ C : Set HField, MeasurableSet C → κ d.1 (Gt d ⁻¹' C) = μ C := by
    intro d C hC
    have hk := (hD d).2.2.2.2.2.1
    have hGd : AEMeasurable (Gt d) (κ d.1) :=
      (hGt.comp measurable_prodMk_left).aemeasurable
    have hlaw : (κ d.1).map (Gt d) = μ := by
      have h1 : (κ d.1).map (Gt d) = (paired K (criticalPair K)).map Prod.snd := by
        unfold Gt sectorDisk
        rw [← hk.2]
        exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hk.1).symm
      rw [h1]
      exact N37_3.paired_snd (by linarith) (N3_2.ordered_adj _ _)
    rw [← hlaw, Measure.map_apply_of_aemeasurable hGd hC]
  -- the joint law
  have hjoint : ∀ (A : Set ℂ) (C : Set HField), MeasurableSet A → MeasurableSet C →
      P (zx ⁻¹' A ∩ gx ⁻¹' C) = P (zx ⁻¹' A) * μ C := by
    intro A C hA hC
    have hval : MeasurableEmbedding (Subtype.val : D → Walls) :=
      MeasurableEmbedding.subtype_coe hNm.compl
    set AW : Set Walls := Subtype.val '' {d : D | zD d ∈ A} with hAW
    have hAWm : MeasurableSet AW := hval.measurableSet_image.2 (hzD hA)
    set E : Set (Walls × PlaneField) :=
      Prod.map (Subtype.val : D → Walls) id '' {q : D × PlaneField | zD q.1 ∈ A ∧ Gt q.1 q.2 ∈ C}
      with hE
    have hEm : MeasurableSet E :=
      (hval.prodMap MeasurableEmbedding.id).measurableSet_image.2
        (((hzD.comp measurable_fst) hA).inter (hGt hC))
    have h1 : P (zx ⁻¹' A ∩ gx ⁻¹' C) = P ((fun x => (F x, Gf x)) ⁻¹' E) := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      obtain ⟨h1, h2, h3⟩ := hx
      obtain ⟨e1, e2⟩ := hvals x h1 h2 h3
      refine propext ?_
      change (zx x ∈ A ∧ gx x ∈ C) ↔ (F x, Gf x) ∈ E
      rw [e1, e2]
      constructor
      · intro h
        exact ⟨(⟨F x, h3⟩, Gf x), h, rfl⟩
      · rintro ⟨⟨d, h⟩, hq, he⟩
        have he1 : d.1 = F x := congrArg Prod.fst he
        have he2 : h = Gf x := congrArg Prod.snd he
        have hd : d = ⟨F x, h3⟩ := Subtype.ext he1
        rw [hd, he2] at hq
        exact hq
    have h2 : P (zx ⁻¹' A) = ν AW := by
      rw [hν, Measure.map_apply_of_aemeasurable hF hAWm]
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      obtain ⟨h1, h2, h3⟩ := hx
      obtain ⟨e1, -⟩ := hvals x h1 h2 h3
      refine propext ?_
      change zx x ∈ A ↔ F x ∈ AW
      rw [e1]
      constructor
      · intro h
        exact ⟨⟨F x, h3⟩, h, rfl⟩
      · rintro ⟨d, hd, he⟩
        have : d = ⟨F x, h3⟩ := Subtype.ext he
        rw [this] at hd
        exact hd
    have h3 : ∀ᵐ d ∂ν, κ d (Prod.mk d ⁻¹' E) = AW.indicator (fun _ => μ C) d := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with d hd
      by_cases h : d ∈ AW
      · rw [indicator_of_mem h]
        obtain ⟨d', hd', he⟩ := h
        have : Prod.mk d ⁻¹' E = Gt d' ⁻¹' C := by
          ext y
          constructor
          · rintro ⟨⟨d'', y'⟩, hq, he'⟩
            have he1 : d''.1 = d := congrArg Prod.fst he'
            have he2 : y' = y := congrArg Prod.snd he'
            have : d'' = d' := Subtype.ext (he1.trans he.symm)
            rw [this, he2] at hq
            exact hq.2
          · intro hy
            exact ⟨(d', y), ⟨hd', hy⟩, Prod.ext he rfl⟩
        rw [this, ← he]
        exact hmap d' C hC
      · rw [indicator_of_notMem h]
        have : Prod.mk d ⁻¹' E = ∅ := by
          ext y
          refine iff_of_false ?_ (notMem_empty _)
          rintro ⟨⟨d'', y'⟩, hq, he'⟩
          exact h ⟨d'', hq.1, congrArg Prod.fst he'⟩
        rw [this, measure_empty]
    rw [h1, measure_pair_of_given P hgiv E hEm, ← hν, lintegral_congr_ae h3,
      lintegral_indicator_const hAWm, h2, mul_comm]
  have hlaw : P.map gx = μ := by
    refine Measure.ext fun C hC => ?_
    rw [Measure.map_apply hgx hC]
    have h1 := hjoint univ C MeasurableSet.univ hC
    rwa [preimage_univ, univ_inter, measure_univ, one_mul] at h1
  have hind : IndepFun zx gx P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A C hA hC
    rw [hjoint A C hA hC, ← hlaw, Measure.map_apply hgx hC]
  have hdisk := hΦ gx zx hgx hzx hlaw hind
  filter_upwards [hdisk, hae] with x hx h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨e1, e2⟩ := hvals x h1 h2 h3
  set d : D := ⟨F x, h3⟩ with hd
  have hzxH : zx x ∈ H := by
    rw [e1]
    exact hzH d
  have hg' : gx x = sectorDisk K p (sectorWalls p (sectorField p x)) (sectorField p x) := by
    rw [e2]
    rfl
  refine ⟨zx x, hzxH, hg' ▸ hx hzxH, fun z hz he => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    exact lt_irrefl (0 : ℝ) (by simpa [H, QuantumZipper.H] using hz)
  have hzH' : -z⁻¹ ∈ H := by
    change 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  have hlu : (l d).liftMap (-z⁻¹) = u := by
    change (l d).chart (exchange (pt z)) = packed u at he
    rw [exchange_pt hz0, (hfacts d).2.2.1 _ hzH'] at he
    exact N34_3.packed_injective he
  symm
  rw [e1]
  change -(w d)⁻¹ = z
  rw [hwu d _ hzH' hlu, inv_neg, neg_neg, inv_inv]

end IGBlueprint.Lib.N46_1
