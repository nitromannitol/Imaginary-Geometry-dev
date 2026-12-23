import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr12
import IGBlueprint.Lib.N79_1Dkr24
import IGBlueprint.Lib.N79_1Dkr28

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 33877 to 34540. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P36_cutWordMeas

/-! ## The exterior map of the stub, read measurably -/
section File_CutExterior

namespace IGBlueprint.CutPoint
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib
  IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
open scoped NNReal ENNReal Real Classical Topology
attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- The inverted stub: it cuts off the image of the exterior domain. -/
def flipStub (J : AnnularCut) : Curve := J.stub.map invert

theorem measurable_flipStub : Measurable flipStub := by
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  exact (IGBlueprint.Lib.N61_1.measurable_cmap IGBlueprint.Lib.SphereTopology.continuous_invert).comp h1.snd.fst

/-- The disk coordinate of a point of the exterior of the stub is a measurable function of the cut and the point. -/
theorem exists_exterior_code : ∃ Θ : AnnularCut × ℂ → ℂ, Measurable Θ ∧
    ∀ (J : AnnularCut) (f : Maps) (u z : ℂ), pole ∈ cut flipStub flipStub J → DiskGood flipStub flipStub J f →
      ‖u‖ < 1 → f (ret u) = invert (pt z) → Θ (J, z) = u := by
  have := cut_standard
  have := maps_standard
  set G : Set (AnnularCut × Maps × ℂ × ℂ) := {q | (pole ∈ cut flipStub flipStub q.1 ∧
    DiskGood flipStub flipStub q.1 q.2.1) ∧ ‖q.2.2.2‖ < 1 ∧ q.2.1 (ret q.2.2.2) = invert (pt q.2.2.1)} with hGdef
  have hG : MeasurableSet G := by
    have h1 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | pole ∈ cut flipStub flipStub q.1 ∧
        DiskGood flipStub flipStub q.1 q.2.1} :=
      (show Measurable fun q : AnnularCut × Maps × ℂ × ℂ => (q.1, q.2.1) from
        measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (measurableSet_good measurable_flipStub measurable_flipStub)
    have h2 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | ‖q.2.2.2‖ < 1} :=
      measurableSet_lt (measurable_snd.comp (measurable_snd.comp measurable_snd)).norm measurable_const
    have hf : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => q.2.1 := measurable_fst.comp measurable_snd
    have hu : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => ret q.2.2.2 :=
      continuous_ret.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hev : Measurable fun p : Maps × N79_1Disk.Ball => p.1 p.2 := continuous_eval.measurable
    have h3 : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => q.2.1 (ret q.2.2.2) := hev.comp (hf.prodMk hu)
    have h4 : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => invert (pt q.2.2.1) :=
      (IGBlueprint.Lib.SphereTopology.continuous_invert.comp continuous_pt).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have h5 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | q.2.1 (ret q.2.2.2) = invert (pt q.2.2.1)} :=
      (h3.prodMk h4) isClosed_diagonal.measurableSet
    exact h1.inter (h2.inter h5)
  have : StandardBorelSpace G := hG.standardBorel
  have hinj : Function.Injective fun q : G => (q.1.1, q.1.2.2.1) := by
    rintro ⟨⟨J, f, z, u⟩, h⟩ ⟨⟨J', f', z', u'⟩, h'⟩ he
    obtain ⟨hJ, hz⟩ := Prod.mk.inj he
    dsimp only at hJ hz
    subst hJ
    subst hz
    have hf : f = f' := diskGood_unique h.1.1 h.1.2 h'.1.2
    subst hf
    have hu : ‖u‖ < 1 := h.2.1
    have hu' : ‖u'‖ < 1 := h'.2.1
    have h1 : f (ret u) = f (ret u') := h.2.2.trans h'.2.2.symm
    have h2 := h.1.2.inj (ret u) (ret u') (by rw [ret_of_mem hu.le]; exact hu)
      (by rw [ret_of_mem hu'.le]; exact hu') h1
    have h3 : u = u' := by
      have := congrArg (fun v : N79_1Disk.Ball => (v : ℂ)) h2
      simpa only [ret_of_mem hu.le, ret_of_mem hu'.le] using this
    subst h3
    rfl
  have hemb : MeasurableEmbedding fun q : G => (q.1.1, q.1.2.2.1) :=
    ((measurable_fst.comp measurable_subtype_coe).prodMk (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_subtype_coe)))).measurableEmbedding hinj
  have hE : Measurable fun q : G => q.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  refine ⟨Function.extend (fun q : G => (q.1.1, q.1.2.2.1)) (fun q => q.1.2.2.2) (fun _ => 0),
    hemb.measurable_extend hE measurable_const, fun J f u z hp hf hu he => ?_⟩
  exact hemb.injective.extend_apply _ _ ⟨(J, f, z, u), ⟨hp, hf⟩, hu, he⟩

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    show value (pt 0) = (0 : ℂ)⁻¹
    rw [inv_zero]
    rfl
  | coe w =>
    show value (invert (pt w)) = w⁻¹
    by_cases hw : w = 0
    · rw [hw, IGBlueprint.Lib.SphereTopology.invert_pt_zero, inv_zero]
      rfl
    · rw [IGBlueprint.Lib.SphereTopology.invert_pt_of_ne hw]
      rfl

theorem disc_eq_ball : disc = pt '' ball (0 : ℂ) 1 := by
  unfold disc
  congr 1

/-- A generated ray, seen from the cut whose stub is its prefix: the inverted exterior map is a normalized disk chart
of the region cut off by the inverted stub. -/
theorem exterior_disk (J : AnnularCut) (e : PlaneRay) (he : e.generated) (hs : J.stub = e.prefixTo J.time) :
    pole ∈ cut flipStub flipStub J ∧ J.stub.trace = pt '' e.trace J.time ∧
    BijOn (e.inv J.time) disc (unboundedComp (e.trace J.time)) ∧
    DifferentiableOn ℂ (localCoord (invert ∘ e.inv J.time)) (ball (0 : ℂ) 1) ∧
    ∃ f : Maps, DiskGood flipStub flipStub J f ∧
      ∀ u : ℂ, ‖u‖ < 1 → f (ret u) = invert (e.inv J.time (pt u)) := by
  set K := e.trace J.time with hK
  set F := e.inv J.time with hF
  have hrec : reciprocalDisk K J.time F := ((he J.time).2.2.2 J.time le_rfl).2.1.1
  obtain ⟨⟨⟨hU, hV, hbij, hFc, hFd⟩, hFcl⟩, hF0, hFder⟩ := hrec
  have htr : J.stub.trace = pt '' K := by
    rw [hs]
    exact IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo he _
  have h0K : (0 : ℂ) ∈ K := mem_insert _ _
  have hflip : (flipStub J).trace = invert '' (pt '' K) := by
    rw [flipStub, IGBlueprint.Lib.N7_1C.trace_map _ IGBlueprint.Lib.SphereTopology.continuous_invert, htr]
  have hcut : cut flipStub flipStub J = invert '' (pt '' K) := by
    show (flipStub J).trace ∪ (flipStub J).trace = _
    rw [union_self, hflip]
  have hpole : pole ∈ cut flipStub flipStub J := by
    rw [hcut]
    exact ⟨pt 0, mem_image_of_mem pt h0K, IGBlueprint.Lib.SphereTopology.invert_pt_zero⟩
  have hreg : region flipStub flipStub J = invert '' unboundedComp K := by
    have hx : pole ∈ (pt '' K)ᶜ := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    have hc : (invert '' (pt '' K))ᶜ = IGBlueprint.Lib.SphereTopology.invertHomeo '' (pt '' K)ᶜ :=
      (IGBlueprint.Lib.SphereTopology.invertHomeo.image_compl _).symm
    show connectedComponentIn (cut flipStub flipStub J)ᶜ (pt 0) = invert '' connectedComponentIn (pt '' K)ᶜ pole
    rw [hcut, hc]
    exact (IGBlueprint.Lib.SphereTopology.invertHomeo.image_connectedComponentIn hx).symm
  have hne : ∀ w ∈ ball (0 : ℂ) 1, F (pt w) ≠ pt 0 := by
    intro w hw h
    have hm : F (pt w) ∈ unboundedComp K := hbij.mapsTo (disc_eq_ball ▸ mem_image_of_mem pt hw)
    exact (connectedComponentIn_subset _ _ hm) (h ▸ mem_image_of_mem pt h0K)
  have hlc : localCoord (invert ∘ F) = fun w => (localCoord F w)⁻¹ := funext fun w => value_invert _
  have hmemD : ∀ w ∈ ball (0 : ℂ) 1, pt w ∈ disc := fun w hw => disc_eq_ball ▸ mem_image_of_mem pt hw
  have hDc : ContinuousOn (invert ∘ F) disc :=
    IGBlueprint.Lib.SphereTopology.continuous_invert.comp_continuousOn hFc
  have hoff : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → DifferentiableAt ℂ (localCoord (invert ∘ F)) w := by
    intro w hw hw0
    have hp : F (pt w) ≠ pole := by
      intro h
      have h0 : pt w = pt 0 := hbij.injOn (hmemD w hw) (hmemD 0 (mem_ball_self one_pos)) (h.trans hF0.symm)
      exact hw0 (OnePoint.coe_injective h0)
    have hv : localCoord F w ≠ 0 := by
      intro h
      apply hne w hw
      have h' : value (F (pt w)) = 0 := h
      have : ∀ q : Sph, q ≠ pole → value q = 0 → q = pt 0 := by
        intro q hq hq0
        induction q using OnePoint.rec with
        | infty => exact (hq rfl).elim
        | coe z =>
          have hz : z = 0 := hq0
          rw [hz]
          rfl
      exact this _ hp h'
    rw [hlc]
    exact (hFd w (hmemD w hw) hp).inv hv
  have hdiff : DifferentiableOn ℂ (localCoord (invert ∘ F)) (ball (0 : ℂ) 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1 ⟨fun w hw => ?_, ?_⟩
    · exact (hoff w hw.1 hw.2).differentiableWithinAt
    · have hopen : IsOpen disc := hU.1
      have h1 : ContinuousAt (invert ∘ F) (pt 0) :=
        hDc.continuousAt (hopen.mem_nhds (hmemD 0 (mem_ball_self one_pos)))
      have h2 : ContinuousAt (fun w : ℂ => (invert ∘ F) (pt w)) 0 :=
        ContinuousAt.comp (g := invert ∘ F) (f := pt) h1 continuous_pt.continuousAt
      have h3 : (invert ∘ F) (pt 0) = pt 0 := by
        show invert (F (pt 0)) = pt 0
        rw [hF0]
        rfl
      have h4 : ContinuousAt value (pt 0) :=
        (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) 0 from continuousAt_id))
      exact ContinuousAt.comp (g := value) (f := fun w : ℂ => (invert ∘ F) (pt w)) (by rw [h3]; exact h4) h2
  have hD : Extended (invert ∘ F) disc (region flipStub flipStub J) := by
    rw [hreg]
    refine ⟨⟨hU, ⟨IGBlueprint.Lib.SphereTopology.invertHomeo.isOpenMap _ hV.1,
      hV.2.image _ IGBlueprint.Lib.SphereTopology.continuous_invert.continuousOn⟩, ?_, hDc, ?_⟩,
      IGBlueprint.Lib.SphereTopology.continuous_invert.comp_continuousOn hFcl⟩
    · exact (IGBlueprint.Lib.SphereTopology.invertHomeo.injective.injOn.bijOn_image).comp hbij
    · intro z hz _
      rw [disc_eq_ball] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      have hwz' : w = z := OnePoint.coe_injective hwz
      exact hdiff.differentiableAt (isOpen_ball.mem_nhds (hwz' ▸ hw))
  have hD0 : (invert ∘ F) (pt 0) = pt 0 := by
    show invert (F (pt 0)) = pt 0
    rw [hF0]
    rfl
  have hre : 0 < (deriv (localCoord (invert ∘ F)) 0).re := by
    rw [hFder, Complex.ofReal_re]
    exact Real.exp_pos _
  have him : (deriv (localCoord (invert ∘ F)) 0).im = 0 := by
    rw [hFder, Complex.ofReal_im]
  obtain ⟨f, hf, hfv⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_disk_code flipStub flipStub J (invert ∘ F) hpole
    hD0 hD hre him
  refine ⟨hpole, htr, hbij, hdiff, f, hf, fun u hu => ?_⟩
  rw [hfv, ret_of_mem hu.le]
  rfl

end

end IGBlueprint.CutPoint

end File_CutExterior

/-! ## The reference word of a cut -/
section File_CutWord
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical
attribute [local instance] IGBlueprint.Lib.N79_1Cross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### new words -/
namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines

theorem exists_argument {m : ℝ} {g : ℂ → ℂ} (hg : ContinuousOn g {w : ℂ | w.re ∈ Ioo 0 m}) (hm : 0 < m)
    (h0 : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 m}, g w ≠ 0) (y x : ℝ)
    (ht : Tendsto g (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)) (𝓝 (cis x))) :
    ∃ a : ℂ → ℝ, ContinuousOn a {w : ℂ | w.re ∈ Ioo 0 m} ∧ (∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 m}, ArgOf (a w) (g w)) ∧
      Tendsto a (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)) (𝓝 x) := by
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 m} with hS
  have hSc : Convex ℝ S := (convex_Ioo 0 m).linear_preimage Complex.reLm
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSne : S.Nonempty := ⟨((m / 2 : ℝ) : ℂ), by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace S := hSc.contractibleSpace hSne
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  -- the point of the circle
  have hn : ∀ w : S, ‖g w‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (h0 w w.2)
  have hunit : ∀ w : S, g w / (‖g w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro w
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (hn w)]
  have hgS : Continuous fun w : S => g w := continuousOn_iff_continuous_restrict.1 hg
  let h : C(S, Circle) := ⟨fun w => ⟨g w / (‖g w‖ : ℂ), hunit w⟩, by
    refine Continuous.subtype_mk (hgS.div (Complex.continuous_ofReal.comp hgS.norm) fun w => ?_) _
    exact Complex.ofReal_ne_zero.2 (hn w)⟩
  obtain ⟨w0, hw0⟩ := hSne
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective (h ⟨w0, hw0⟩)
  obtain ⟨A, ⟨-, hA⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h ⟨w0, hw0⟩ t0 ht0
  have hAexp : ∀ w : S, cis (A w) = g w / (‖g w‖ : ℂ) := by
    intro w
    have := congrArg (fun z : Circle => (z : ℂ)) (congrFun hA w)
    exact this
  -- near the boundary point
  set p : ℂ := (y : ℂ) * Complex.I with hp
  have hx1 : cis x ≠ 0 := Complex.exp_ne_zero _
  set θ : ℂ → ℝ := fun w => Complex.arg (g w * cis (-x)) with hθ
  have hunit' : cis x * cis (-x) = 1 := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    rw [show (x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hmul : Tendsto (fun w => g w * cis (-x)) (𝓝[S] p) (𝓝 1) := by
    have := ht.mul_const (cis (-x))
    rwa [hunit'] at this
  have hθt : Tendsto θ (𝓝[S] p) (𝓝 0) := by
    have h1 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    have := h1.tendsto.comp hmul
    rwa [Complex.arg_one] at this
  have hnear : ∀ᶠ w in 𝓝[S] p, 0 < (g w * cis (-x)).re := by
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact hmul.eventually h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set T : Set ℂ := ball p δ ∩ S with hT
  have hTc : Convex ℝ T := (convex_ball p δ).inter hSc
  have hTne : T.Nonempty := by
    have hpc : p ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set t : ℝ := min (ε / 2) (m / 2) with htd
      have ht0' : 0 < t := lt_min (half_pos hε) (half_pos hm)
      have htm : t < m := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hm)
      have hre : (p + (t : ℂ)).re = t := by simp [hp]
      refine ⟨p + (t : ℂ), ?_, ?_⟩
      · show (p + (t : ℂ)).re ∈ Ioo 0 m
        rw [hre]
        exact ⟨ht0', htm⟩
      · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht0'.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    obtain ⟨w, hwS, hwd⟩ := Metric.mem_closure_iff.1 hpc δ hδ
    exact ⟨w, by rwa [mem_ball, dist_comm], hwS⟩
  have hθc : ContinuousOn θ T := by
    intro w hw
    have hs : g w * cis (-x) ∈ Complex.slitPlane := Or.inl (hball hw)
    have h1 : ContinuousWithinAt (fun z => g z * cis (-x)) T w :=
      ((hg w hw.2).mono inter_subset_right).mul continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => g z * cis (-x))
      (Complex.continuousAt_arg hs) h1
  have hθcis : ∀ w ∈ S, cis (x + θ w) = g w / (‖g w‖ : ℂ) := by
    intro w hw
    have hnw : (‖g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn ⟨w, hw⟩)
    have h1 := Complex.norm_mul_exp_arg_mul_I (g w * cis (-x))
    have h2 : ‖cis (-x)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, h2, mul_one] at h1
    have h3 : cis (x + θ w) = cis x * cis (θ w) := by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have h4 : (‖g w‖ : ℂ) * cis (θ w) = g w * cis (-x) := h1
    rw [h3, eq_div_iff hnw]
    linear_combination cis x * h4 + g w * hunit'
  -- the difference of the two arguments is a whole number of turns, and the same everywhere
  set A' : ℂ → ℝ := fun w => if hw : w ∈ S then A ⟨w, hw⟩ else 0 with hA'
  have hA'S : ∀ w (hw : w ∈ S), A' w = A ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hA'c : ContinuousOn A' S := by
    refine continuousOn_iff_continuous_restrict.2 (A.continuous.congr fun w => ?_)
    exact (hA'S w.1 w.2).symm
  set d : ℂ → ℝ := fun w => A' w - (x + θ w) with hd
  have hdc : ContinuousOn d T := (hA'c.mono inter_subset_right).sub (continuousOn_const.add hθc)
  have hdk : ∀ w ∈ T, ∃ k : ℤ, d w = k * (2 * π) := by
    intro w hw
    have h1 : cis (A' w) = cis (x + θ w) := by
      rw [hA'S w hw.2, hAexp ⟨w, hw.2⟩, hθcis w hw.2]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 := congrArg Complex.im hk
    have h3 : A' w = x + θ w + k * (2 * π) := by simpa using h2
    show A' w - (x + θ w) = k * (2 * π)
    linarith
  obtain ⟨w1, hw1⟩ := hTne
  obtain ⟨k, hk⟩ := hdk w1 hw1
  have hconst : ∀ w ∈ T, d w = k * (2 * π) := by
    intro w hw
    obtain ⟨l, hl⟩ := hdk w hw
    by_contra hne
    have hkl : l ≠ k := fun h => hne (by rw [hl, h])
    -- an intermediate value which is not a whole number of turns
    set c : ℝ := (min k l : ℤ) * (2 * π) + π with hc
    have hmin : (d w1 ≤ c ∧ c ≤ d w) ∨ (d w ≤ c ∧ c ≤ d w1) := by
      have hπ := Real.pi_pos
      rcases lt_or_gt_of_ne hkl with h | h
      · right
        have h1 : ((l : ℝ) + 1) ≤ k := by exact_mod_cast h
        rw [hc, min_eq_right h.le, hl, hk]
        constructor <;> nlinarith
      · left
        have h1 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast h
        rw [hc, min_eq_left h.le, hl, hk]
        constructor <;> nlinarith
    have hex : c ∈ d '' T := by
      rcases hmin with h | h
      · exact hTc.isPreconnected.intermediate_value hw1 hw hdc ⟨h.1, h.2⟩
      · exact hTc.isPreconnected.intermediate_value hw hw1 hdc ⟨h.1, h.2⟩
    obtain ⟨v, hv, hvc⟩ := hex
    obtain ⟨j, hj⟩ := hdk v hv
    have h1 : (2 * (j : ℝ)) * π = (2 * ((min k l : ℤ) : ℝ) + 1) * π := by
      have := hj.symm.trans hvc
      rw [hc] at this
      linear_combination this
    have h2 := mul_right_cancel₀ Real.pi_ne_zero h1
    have h3 : 2 * j = 2 * min k l + 1 := by exact_mod_cast h2
    omega
  refine ⟨fun w => A' w - k * (2 * π), hA'c.sub continuousOn_const, fun w hw => ?_, ?_⟩
  · refine ⟨h0 w hw, ?_⟩
    have h1 : cis (A' w - k * (2 * π)) = cis (A' w) := by
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-k, by push_cast; ring⟩
    show g w = (‖g w‖ : ℂ) * cis (A' w - k * (2 * π))
    rw [h1, hA'S w hw, hAexp ⟨w, hw⟩]
    have hnw : (‖g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn ⟨w, hw⟩)
    field_simp
  · have h1 : Tendsto (fun w => x + θ w) (𝓝[S] p) (𝓝 x) := by
      have := (tendsto_const_nhds (x := x)).add hθt
      rwa [add_zero] at this
    refine h1.congr' ?_
    have hmem : T ∈ 𝓝[S] p := by
      rw [hT]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)) self_mem_nhdsWithin
    filter_upwards [hmem] with w hw
    have := hconst w hw
    simp only [hd] at this
    linarith

/-- The increment of a continuous argument along a segment, read from the values of the function only. -/
def turnAlong (g : ℂ → ℂ) (p q : ℂ) : ℝ :=
  limUnder atTop fun N : ℕ => ∑ k ∈ Finset.range N,
    Complex.arg (g (p + ((((k + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) * (q - p)) / g (p + (((k : ℝ) / N : ℝ) : ℂ) * (q - p)))

theorem turnAlong_eq {S : Set ℂ} (hS : Convex ℝ S) {g : ℂ → ℂ} {a : ℂ → ℝ} (ha : ContinuousOn a S)
    (hg : ∀ w ∈ S, ArgOf (a w) (g w)) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) : turnAlong g p q = a q - a p := by
  set γ : ℝ → ℂ := fun t => p + (t : ℂ) * (q - p) with hγ
  have hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have := hS.add_smul_sub_mem hp hq ht
    simpa [hγ, Complex.real_smul] using this
  have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have huc : UniformContinuousOn (fun t => a (γ t)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (ha.comp hγc.continuousOn hγS)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  have hev : ∀ᶠ N : ℕ in atTop, (∑ k ∈ Finset.range N,
      Complex.arg (g (γ (((k + 1 : ℕ) : ℝ) / N)) / g (γ ((k : ℝ) / N)))) = a q - a p := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1N : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 / δ < (N : ℝ) := hN0.trans_le (by exact_mod_cast (show N0 ≤ N by omega))
      rw [div_lt_iff₀ hδ] at h1
      linarith
    have hterm : ∀ k ∈ Finset.range N, Complex.arg (g (γ (((k + 1 : ℕ) : ℝ) / N)) / g (γ ((k : ℝ) / N)))
        = a (γ (((k + 1 : ℕ) : ℝ) / N)) - a (γ ((k : ℝ) / N)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : (((k + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast (show k + 1 ≤ N by omega))⟩
      have hk0 : ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hk.le)⟩
      set u := γ (((k + 1 : ℕ) : ℝ) / N) with hu
      set v := γ ((k : ℝ) / N) with hv
      have huS : u ∈ S := hγS _ hk1
      have hvS : v ∈ S := hγS _ hk0
      have hsmall : |a u - a v| < π := by
        have := h _ hk1 _ hk0 (by
          rw [Real.dist_eq, show (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N by push_cast; ring,
            abs_of_pos (by positivity)]
          exact h1N)
        rwa [Real.dist_eq] at this
      obtain ⟨hu0, hue⟩ := hg u huS
      obtain ⟨hv0, hve⟩ := hg v hvS
      have hun : (0 : ℝ) < ‖g u‖ := norm_pos_iff.2 hu0
      have hvn : (0 : ℝ) < ‖g v‖ := norm_pos_iff.2 hv0
      have hquot : g u / g v = ((‖g u‖ / ‖g v‖ : ℝ) : ℂ) * cis (a u - a v) := by
        have h1 : cis (a u - a v) = cis (a u) / cis (a v) := by
          unfold cis
          rw [← Complex.exp_sub]
          push_cast
          ring_nf
        conv_lhs => rw [hue, hve]
        rw [h1, Complex.ofReal_div]
        exact mul_div_mul_comm _ _ _ _
      rw [hquot, Complex.arg_real_mul _ (div_pos hun hvn)]
      have hIoc : a u - a v ∈ Ioc (-π) π := ⟨(abs_lt.1 hsmall).1, (abs_lt.1 hsmall).2.le⟩
      unfold cis
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨hIoc.1, by linarith [hIoc.2]⟩
    rw [Finset.sum_congr rfl hterm]
    have htel := Finset.sum_range_sub (fun k : ℕ => a (γ ((k : ℝ) / N))) N
    rw [htel]
    have h1 : ((N : ℝ) / N) = 1 := div_self hNpos.ne'
    have h2 : γ 1 = q := by simp [hγ]
    have h3 : γ 0 = p := by simp [hγ]
    rw [h1, Nat.cast_zero, zero_div, h2, h3]
  exact (tendsto_const_nhds.congr' (hev.mono fun N hN => hN.symm)).limUnder_eq

theorem measurable_turnAlong {α : Type*} [MeasurableSpace α] {G : α × ℂ → ℂ} (hG : Measurable G) {P Q : α → ℂ}
    (hP : Measurable P) (hQ : Measurable Q) : Measurable fun x => turnAlong (fun w => G (x, w)) (P x) (Q x) := by
  refine StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun N => ?_)
  refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun k _ => ?_)
  refine Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  · exact hG.comp (measurable_id.prodMk (hP.add (measurable_const.mul (hQ.sub hP))))
  · exact hG.comp (measurable_id.prodMk (hP.add (measurable_const.mul (hQ.sub hP))))

/-- The limit of a function at a boundary point, when there is one, is detected on a dense sequence. -/
theorem exists_limit_iff {S : Set ℂ} (hS : IsOpen S) {a : ℂ → ℝ} (ha : ContinuousOn a S) {p : ℂ}
    (hp : p ∈ closure S) :
    (∃ L, Tendsto a (𝓝[S] p) (𝓝 L)) ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, denseSeq ℂ i ∈ S → denseSeq ℂ j ∈ S → ‖denseSeq ℂ i - p‖ < 1 / (m + 1) →
        ‖denseSeq ℂ j - p‖ < 1 / (m + 1) → |a (denseSeq ℂ j) - a (denseSeq ℂ i)| ≤ 1 / (k + 1) := by
  have hne : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  constructor
  · rintro ⟨L, hL⟩ k
    have hk : (0 : ℝ) < 1 / (k + 1) / 2 := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL _ hk
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun i j hi hj hip hjp => ?_⟩
    have h1 := h hi (by rw [dist_eq_norm]; exact hip.trans hm)
    have h2 := h hj (by rw [dist_eq_norm]; exact hjp.trans hm)
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (a (denseSeq ℂ j)) L (a (denseSeq ℂ i))
    rw [abs_sub_comm L] at h3
    linarith
  · intro h
    have hc : Cauchy (map a (𝓝[S] p)) := by
      refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h k
      set U : Set ℂ := S ∩ ball p (1 / (m + 1)) with hU
      have hUo : IsOpen U := hS.inter isOpen_ball
      refine ⟨a '' U, ?_, ?_⟩
      · refine image_mem_map ?_
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by positivity)))
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have happ : ∀ z ∈ U, ∀ η > 0, ∃ i, denseSeq ℂ i ∈ U ∧ |a (denseSeq ℂ i) - a z| < η := by
        intro z hz η hη
        have hcz : ContinuousAt a z := ha.continuousAt (hS.mem_nhds hz.1)
        have h1 : U ∩ a ⁻¹' ball (a z) η ∈ 𝓝 z :=
          inter_mem (hUo.mem_nhds hz) (hcz.preimage_mem_nhds (ball_mem_nhds _ hη))
        obtain ⟨V, hVs, hVo, hzV⟩ := _root_.mem_nhds_iff.1 h1
        obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open hVo ⟨z, hzV⟩
        refine ⟨i, (hVs hi).1, ?_⟩
        have := (hVs hi).2
        rwa [mem_preimage, mem_ball, Real.dist_eq] at this
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_forall_pos_le_add fun η hη => ?_) hk
      obtain ⟨i, hiU, hi⟩ := happ x hx (η / 2) (half_pos hη)
      obtain ⟨j, hjU, hj⟩ := happ y hy (η / 2) (half_pos hη)
      have hd : ∀ z ∈ U, ‖z - p‖ < 1 / (m + 1) := fun z hz => by
        rw [← dist_eq_norm]
        exact hz.2
      have h1 := hm j i hjU.1 hiU.1 (hd _ hjU) (hd _ hiU)
      have h2 := abs_sub_le (a x) (a (denseSeq ℂ i)) (a y)
      have h3 := abs_sub_le (a (denseSeq ℂ i)) (a (denseSeq ℂ j)) (a y)
      rw [abs_sub_comm (a x) (a (denseSeq ℂ i))] at h2
      linarith
    obtain ⟨L, hL⟩ := CompleteSpace.complete hc
    exact ⟨L, hL⟩

/-- The stub map of a marked cut: a measurable function of the pair (cut, point), continuous and without zeros on the
strip. -/
theorem stubMap_read : ∃ G : AnnularCut × ℂ → ℂ, Measurable G ∧ ∀ J : AnnularCut, J.marked →
    (∀ w ∈ J.openStrip, stubMap J w = G (J, w)) ∧ ContinuousOn (stubMap J) J.openStrip ∧
      (∀ w ∈ J.openStrip, stubMap J w ≠ 0) ∧
      Tendsto (stubMap J) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (cis ((refRay J).w J.time))) := by
  obtain ⟨Λ, hΛ, hΛe⟩ := IGBlueprint.CutPoint.logPoint_measurable
  obtain ⟨Θ, hΘ, hΘe⟩ := IGBlueprint.CutPoint.exists_exterior_code
  refine ⟨fun x => Θ (x.1, Λ x), hΘ.comp (measurable_fst.prodMk hΛ), fun J hJ => ?_⟩
  have hex : ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ ReadsTip J e := by
    obtain ⟨e, h1, h2, h3⟩ := hJ.2.2.2.2.2.2.2.1
    exact ⟨e, h1, h2, h3⟩
  have href : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time ∧ ReadsTip J (refRay J) :=
    Classical.epsilon_spec hex
  obtain ⟨hgen, hstub, htip⟩ := href
  set e := refRay J with he
  obtain ⟨hpole, htr, hbij, hdiff, f, hf, hfu⟩ := IGBlueprint.CutPoint.exterior_disk J e hgen hstub
  set F := e.inv J.time with hF
  set g : ℂ → ℂ := localCoord (invert ∘ F) with hg
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgi
  have hmemD : ∀ u ∈ ball (0 : ℂ) 1, pt u ∈ disc := fun u hu =>
    IGBlueprint.CutPoint.disc_eq_ball ▸ mem_image_of_mem pt hu
  have h0K : (0 : ℂ) ∈ e.trace J.time := mem_insert _ _
  have hfin : ∀ q ∈ unboundedComp (e.trace J.time), q ≠ pt 0 := by
    intro q hq h
    exact (connectedComponentIn_subset _ _ hq) (h ▸ mem_image_of_mem pt h0K)
  have hgv : ∀ u : ℂ, g u = (value (F (pt u)))⁻¹ := fun u => IGBlueprint.CutPoint.value_invert _
  have hinj : InjOn g (ball (0 : ℂ) 1) := by
    intro u hu v hv h
    rw [hgv, hgv, inv_inj] at h
    have hq : ∀ q r : Sph, q ≠ pt 0 → r ≠ pt 0 → value q = value r → q = r := by
      intro q r hq hr hqr
      induction q using OnePoint.rec with
      | infty =>
        induction r using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have hz : z = 0 := hqr.symm
          exact (hr (by rw [hz]; rfl)).elim
      | coe z =>
        induction r using OnePoint.rec with
        | infty =>
          have hz : z = 0 := hqr
          exact (hq (by rw [hz]; rfl)).elim
        | coe z' =>
          have hz : z = z' := hqr
          rw [hz]
    have h1 := hq _ _ (hfin _ (hbij.mapsTo (hmemD u hu))) (hfin _ (hbij.mapsTo (hmemD v hv))) h
    exact OnePoint.coe_injective (hbij.injOn (hmemD u hu) (hmemD v hv) h1)
  have hgic : ContinuousOn gi (g '' ball 0 1) :=
    (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn isOpen_ball hdiff hinj).continuousOn
  -- a point of the strip
  have key : ∀ w ∈ J.openStrip, ∃ u ∈ ball (0 : ℂ) 1, J.logPoint w = pt (value (J.logPoint w)) ∧
      F (pt u) = J.logPoint w ∧ stubMap J w = u ∧ g u = (value (J.logPoint w))⁻¹ := by
    intro w hw
    have hring : Complex.exp (w - (J.modulus : ℂ)) ∈ AnnularCut.ring J.modulus := by
      have hn : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨?_, ?_⟩
      · rw [hn]
        exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [hn]
        exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
    have hreg : J.logPoint w ∈ J.region := by
      have hm := hJ.2.2.2.2.1
      exact hm.1.2.2.1.mapsTo (mem_image_of_mem pt hring)
    have hy : J.logPoint w ∈ unboundedComp (e.trace J.time) := by
      have h1 : J.logPoint w ∈ connectedComponentIn J.stub.traceᶜ pole := by
        have h2 := hreg.2
        unfold AnnularCut.fill at h2
        rwa [mem_compl_iff, not_not] at h2
      rwa [htr] at h1
    have hypole : J.logPoint w ≠ pole := by
      intro h
      have h1 : J.logPoint w ∈ J.outer.region := hreg.1
      have hg1 := hJ.1.1
      exact (connectedComponentIn_subset _ _ h1) (h ▸ Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩)
    have hyv : J.logPoint w = pt (value (J.logPoint w)) := by
      have : ∀ q : Sph, q ≠ pole → q = pt (value q) := by
        intro q hq
        induction q using OnePoint.rec with
        | infty => exact (hq rfl).elim
        | coe z => rfl
      exact this _ hypole
    have hj : (e.j J.time (J.logPoint w)) ∈ disc ∧ F (e.j J.time (J.logPoint w)) = J.logPoint w :=
      Classical.epsilon_spec (p := fun x => x ∈ disc ∧ F x = J.logPoint w) (hbij.surjOn hy)
    obtain ⟨hj1, hj2⟩ := hj
    have hj3 := hj1
    rw [IGBlueprint.CutPoint.disc_eq_ball] at hj3
    obtain ⟨u, hu, hue⟩ := hj3
    have hFu : F (pt u) = J.logPoint w := by rw [hue]; exact hj2
    have hsm : stubMap J w = u := by
      show value (e.j J.time (J.logPoint w)) = u
      rw [← hue]
      rfl
    refine ⟨u, hu, hyv, hFu, hsm, ?_⟩
    rw [hgv, hFu]
  have hval : ∀ w ∈ J.openStrip, stubMap J w = Θ (J, Λ (J, w)) := by
    intro w hw
    obtain ⟨u, hu, hyv, hFu, hsm, -⟩ := key w hw
    rw [hsm, ← hΛe J hJ w hw]
    symm
    refine hΘe J f u _ hpole hf (mem_ball_zero_iff.1 hu) ?_
    rw [hfu u (mem_ball_zero_iff.1 hu), hFu, ← hyv]
  refine ⟨hval, ?_, ?_, htip⟩
  · have hlogc : ContinuousOn J.logPoint J.openStrip := by
      have hm : ContinuousOn J.map (pt '' AnnularCut.ring J.modulus) := hJ.2.2.2.2.1.1.2.2.2.1
      have h1 : Continuous fun w : ℂ => pt (Complex.exp (w - (J.modulus : ℂ))) :=
        IGBlueprint.Lib.N79_1Cross.continuous_pt.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
      refine hm.comp h1.continuousOn fun w hw => mem_image_of_mem pt ?_
      have hn : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨?_, ?_⟩
      · rw [hn]
        exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [hn]
        exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
    have hvc : ContinuousOn (fun w => value (J.logPoint w)) J.openStrip := by
      intro w hw
      obtain ⟨u, -, hyv, -⟩ := key w hw
      have h1 : ContinuousAt value (J.logPoint w) := by
        rw [hyv]
        exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) _ from continuousAt_id))
      exact h1.comp_continuousWithinAt (hlogc w hw)
    have hne : ∀ w ∈ J.openStrip, value (J.logPoint w) ≠ 0 := by
      intro w hw h
      obtain ⟨u, hu, hyv, hFu, -, -⟩ := key w hw
      have h1 : J.logPoint w ≠ pt 0 := hfin _ (hFu ▸ hbij.mapsTo (hmemD u hu))
      exact h1 (hyv.trans (by rw [h]))
    have hcomp : ContinuousOn (fun w => gi (value (J.logPoint w))⁻¹) J.openStrip := by
      refine hgic.comp (hvc.inv₀ hne) fun w hw => ?_
      obtain ⟨u, hu, -, -, -, hgu⟩ := key w hw
      exact ⟨u, hu, hgu⟩
    refine hcomp.congr fun w hw => ?_
    obtain ⟨u, hu, -, -, hsm, hgu⟩ := key w hw
    show stubMap J w = gi (value (J.logPoint w))⁻¹
    rw [hsm, ← hgu]
    exact (hinj.leftInvOn_invFunOn hu).symm
  · intro w hw h
    obtain ⟨u, hu, hyv, hFu, hsm, hgu⟩ := key w hw
    have hu0 : u = 0 := hsm.symm.trans h
    have h1 : F (pt u) = pole := by
      rw [hu0]
      have hrec : reciprocalDisk (e.trace J.time) J.time F := ((hgen J.time).2.2.2 J.time le_rfl).2.1.1
      exact hrec.2.1
    have h2 : J.logPoint w = pole := hFu.symm.trans h1
    rw [h2] at hyv
    exact OnePoint.infty_ne_coe _ hyv

end IGBlueprint.CutRoute

end

end File_CutWord

end Part_P36_cutWordMeas

end
