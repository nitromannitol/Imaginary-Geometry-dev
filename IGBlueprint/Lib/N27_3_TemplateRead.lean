import IGBlueprint.Lib.N27_3_CutStop
import IGBlueprint.Lib.N27_3_CandRep
import IGBlueprint.Lib.N27_1CapOpening
import IGBlueprint.Lib.N27_1CoverGeom
import IGBlueprint.Lib.N25_6OpeningBranches
import IGBlueprint.Lib.N25_6BranchAgreement
import IGBlueprint.Lib.N25_6OpeningTube

/-! Node 27.3, `ownTests`: the read of a cap opening with a fixed, arbitrary template is
measurable on a measurable set of cut histories which contains all the admissible ones.

The window term of a general template is not given by the small-template lift formula. Its two
continuous argument branches differ from those of one usable reference opening by the tip angle. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1
open QuantumZipper (Hbar)

local instance : BorelSpace Sph := ⟨rfl⟩

theorem argOf_rotate {x β : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x + β) (cis β * z) := by
  have hn : ∀ u : ℝ, ‖cis u‖ = 1 := fun u => Complex.norm_exp_ofReal_mul_I u
  have hadd : cis (x + β) = cis β * cis x := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) h.1, ?_⟩
  rw [norm_mul, hn, one_mul, hadd]
  conv_lhs => rw [h.2]
  ring

/-- The window term of every template opening, from two fixed branches. -/
theorem windowTerm_template {N : Nest} (hN : N.valid) {T : CapOpening.Template} {ρ : ℝ}
    {y0 : ℝ × PlaneRay} (hu : (CapOpening.opening ρ T y0).usable N) (q b : ℝ) :
    ∃ l0 l1 : ℂ → ℝ, ContinuousOn l0 (closure (points N.outer.inside)) ∧
      ContinuousOn l1 (closure (points N.outer.inside)) ∧
      ∀ (y : ℝ × PlaneRay), ∀ z ∈ closure (points N.outer.inside),
        (CapOpening.opening ρ T y).windowTerm N q b z =
          (CapOpening.opening ρ T y).a.strength q * ((CapOpening.opening ρ T y).a.w + l0 z) +
          b * Real.log ‖(CapOpening.opening ρ T y).f z‖ -
          chi q * ((CapOpening.opening ρ T y).a.w + l1 z) := by
  set o0 := CapOpening.opening ρ T y0 with ho0
  set K := closure (points N.outer.inside) with hK
  set g : ℂ → ℂ := fun w => star T.z / T.z * ((w - T.z) / (w - star T.z)) with hg
  have hf : ∀ y, (CapOpening.opening ρ T y).f =
      fun w => cis (CapOpening.opening ρ T y).a.w * g w := by
    intro y
    funext w
    unfold Opening.f Opening.poleImage
    show cis (CapOpening.opening ρ T y).a.w * star T.z / T.z * (w - T.z) / (w - star T.z) = _
    simp only [hg]
    ring
  have hrot : ∀ u v : ℝ, ∀ z : ℂ, ArgOf u (cis v * z) → ArgOf (u - v) z := by
    intro u v z h
    have h' := argOf_rotate (β := -v) h
    rw [← sub_eq_add_neg, ← mul_assoc] at h'
    have : cis (-v) * cis v = 1 := by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      rw [show -(v : ℂ) * Complex.I + (v : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
    rwa [this, one_mul] at h'
  have hspec := N25_6.opening_sameBranch_specs o0 N hu
  obtain ⟨⟨hc0, h00, ha0⟩, ⟨hc1, h10, ha1⟩⟩ := hspec
  set a0 := o0.a.w with ha0d
  refine ⟨fun z => Opening.sameBranch N o0.f a0 z - a0,
    fun z => Opening.sameBranch N (deriv o0.f) (a0 + π / 2) z - a0,
    hc0.sub continuousOn_const, hc1.sub continuousOn_const, fun y z hz => ?_⟩
  set w := (CapOpening.opening ρ T y).a.w with hw
  have hd : ∀ y', deriv (CapOpening.opening ρ T y').f =
      fun z => cis (CapOpening.opening ρ T y').a.w * deriv g z := by
    intro y'
    funext z
    rw [hf y', deriv_const_mul_field]
  have e0 : Opening.sameBranch N (CapOpening.opening ρ T y).f w z =
      w + (Opening.sameBranch N o0.f a0 z - a0) := by
    refine N25_6.sameBranch_eq_of_candidate (a := fun z => w + (Opening.sameBranch N o0.f a0 z - a0))
      hN (continuousOn_const.add (hc0.sub continuousOn_const)) ?_ (fun z hz => ?_) hz
    · show w + (Opening.sameBranch N o0.f a0 0 - a0) = w
      rw [h00, sub_self, add_zero]
    · have h1 := ha0 z hz
      rw [hf y0] at h1
      have h2 := argOf_rotate (β := w) (hrot _ a0 _ h1)
      rw [hf y]
      rw [hf y0]
      show ArgOf (w + (Opening.sameBranch N (fun w => cis a0 * g w) a0 z - a0)) (cis w * g z)
      rwa [add_comm]
  have e1 : Opening.sameBranch N (deriv (CapOpening.opening ρ T y).f) (w + π / 2) z =
      w + (Opening.sameBranch N (deriv o0.f) (a0 + π / 2) z - a0) := by
    refine N25_6.sameBranch_eq_of_candidate
      (a := fun z => w + (Opening.sameBranch N (deriv o0.f) (a0 + π / 2) z - a0))
      hN (continuousOn_const.add (hc1.sub continuousOn_const)) ?_ (fun z hz => ?_) hz
    · show w + (Opening.sameBranch N (deriv o0.f) (a0 + π / 2) 0 - a0) = w + π / 2
      rw [h10]
      ring
    · have h1 := ha1 z hz
      have h1' : ArgOf (Opening.sameBranch N (deriv o0.f) (a0 + π / 2) z)
          (cis a0 * deriv g z) := by
        have := congrFun (hd y0) z
        rwa [this] at h1
      have h2 := argOf_rotate (β := w) (hrot _ a0 _ h1')
      rw [congrFun (hd y) z]
      rwa [add_comm]
  show (CapOpening.opening ρ T y).a.strength q *
      Opening.sameBranch N (CapOpening.opening ρ T y).f w z +
      b * Real.log ‖(CapOpening.opening ρ T y).f z‖ -
      chi q * Opening.sameBranch N (deriv (CapOpening.opening ρ T y).f) (w + π / 2) z = _
  rw [e0, e1]

/-- **The measurable read.** For a fixed template with one usable opening there is a measurable set
of cut histories, containing every regular history whose opening maps the outer cap into the
window `V_j`, on which the stopped read at level `j + 1` is a.e.-measurable. -/
theorem exists_template_read {p : Seed} (hp : p.good) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m) {V : ℕ → Window} (hEx : Exhausts U V) (j : ℕ) {N : Nest} (hN : N.valid)
    (T : CapOpening.Template) {y0 : ℝ × PlaneRay}
    (hu : (CapOpening.opening p.ρ T y0).usable N) (s : ℝ) :
    ∃ A : Set (ℝ × PlaneRay), MeasurableSet A ∧
      (∀ y, RadCap.Reg y → MapsTo (localCoord (y.2.inv y.1) ∘ (CapOpening.opening p.ρ T y).f)
        (closure (points N.outer.inside)) (points (V j)) → y ∈ A) ∧
      ∀ c0 : Curve × Fld N.middle.inside,
        AEMeasurable
          (fun z : (ℝ × PlaneRay) × ExitPair U =>
            readOn A (CapOpening.opening p.ρ T) N p c0 z.1 z.2)
          ((exitJoint p m (V (j + 1)) U).map
            fun y => (stopData (cutStop (V (j + 1)) s) y, id y)) := by
  have hz : 0 < T.z.im := by
    have h1 : 0 < T.R := hu.1.2.1
    have h2 : 8 * T.R < T.z.im := hu.1.2.2.1
    linarith
  have hzN : T.z ∉ closure (points N.outer.inside) := hu.2.2
  have hW : exitWindow (V (j + 1)) U := (hEx.1 (j + 1)).1
  have hV0 : (0 : ℂ) ∈ points (V (j + 1)) := hW.1
  have hbd : ∀ i, Bornology.IsBounded (points (V i)) := fun i =>
    (hEx.1 i).1.2.2.1.isBounded.subset subset_closure
  have hjj : closure (points (V j)) ⊆ points (V (j + 1)) := (hEx.1 j).2.2
  obtain ⟨Gc, hGcm, hGc⟩ := FieldRead.exists_prefixChartRead
  obtain ⟨Dd, hDs, hDc, hDd⟩ := TopologicalSpace.IsSeparable.exists_countable_dense_subset
    (TopologicalSpace.IsSeparable.of_separableSpace (closure (points N.outer.inside)))
  set o := CapOpening.opening p.ρ T with ho
  have hι : Measurable fun _ : ℝ × PlaneRay => (0 : ℕ) := measurable_const
  have hfm : ∀ w, Measurable fun y => (o y).f w := fun w =>
    CapOpening.measurable_f (ρ := p.ρ) (T := fun _ => T) hι w
  have hinvm : Measurable fun q : (ℝ × PlaneRay) × ℂ => (o q.1).inv q.2 :=
    CapOpening.measurable_inv (ρ := p.ρ) (T := fun _ => T) hι
  have hwm : Measurable fun y => (o y).a.w := CapOpening.measurable_w p.ρ (fun _ => T)
    (ι := fun _ => 0)
  have hsm : Measurable fun y => (o y).a.strength p.q :=
    CapOpening.measurable_strength (ρ := p.ρ) (T := fun _ => T) (ι := fun _ => 0) p.q
  have hlen : Measurable (RadCap.capLen o N) :=
    CapOpening.measurable_capLen (ρ := p.ρ) (T := fun _ => T) hι N
  set S : Set Sph := pt '' closure (points (V j)) ∪ {pole} with hS
  have hScl : IsClosed S :=
    (((hbd j).isCompact_closure.image OnePoint.continuous_coe).isClosed).union isClosed_singleton
  set A : Set (ℝ × PlaneRay) := {y | y.2 ∈ N20_0.planeCont ∧
    ∀ d ∈ Dd, Gc (N22_1.prefixRead y, (o y).f d) ∈ S} with hA
  have hAm : MeasurableSet A := by
    have h1 : MeasurableSet {y : ℝ × PlaneRay | y.2 ∈ N20_0.planeCont} :=
      N20_0.measurableSet_planeCont.preimage measurable_snd
    have h2 : MeasurableSet {y : ℝ × PlaneRay |
        ∀ d ∈ Dd, Gc (N22_1.prefixRead y, (o y).f d) ∈ S} := by
      rw [show {y : ℝ × PlaneRay | ∀ d ∈ Dd, Gc (N22_1.prefixRead y, (o y).f d) ∈ S} =
        ⋂ d ∈ Dd, (fun y => Gc (N22_1.prefixRead y, (o y).f d)) ⁻¹' S by
          ext y; simp only [mem_setOf_eq, mem_iInter, mem_preimage]]
      exact MeasurableSet.biInter hDc fun d _ =>
        (hGcm.comp (N22_1.measurable_prefixRead.prodMk (hfm d))) hScl.measurableSet
    exact h1.inter h2
  have hHbar : closure (points N.outer.inside) ⊆ Hbar := N25_6.cap_closure_Hbar hN.2.2.1
  have hfle : ∀ y, ∀ d ∈ closure (points N.outer.inside), (o y).f d ∈ closure D := by
    intro y d hd
    have h1 : ‖(o y).f d‖ ≤ 1 := OpeningLift.norm_f_le_one (o y) hz (hHbar hd)
    rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff]
    exact h1
  have hread : ∀ y, RadCap.Reg y → ∀ w ∈ closure D,
      Gc (N22_1.prefixRead y, w) = y.2.inv y.1 (pt w) := by
    rintro ⟨t, a⟩ ⟨e, hg, hc, h⟩ w hw
    change a = e.absolute t at h
    subst h
    exact FrozenRead.chart_absolute hGc hg hc (le_refl t) w hw
  have hmid : points N.middle.inside ⊆ closure (points N.outer.inside) := fun w hw =>
    subset_closure (points_subset_of_within hN.2.2.2.2 hw)
  have hinn : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
    closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2))
  have hmaps : ∀ y ∈ A, RadCap.Reg y →
      MapsTo (localCoord (y.2.inv y.1) ∘ (o y).f) (closure (points N.outer.inside))
        (points (V (j + 1))) := by
    intro y hy hreg d hd
    have hcont : ContinuousOn (fun w => y.2.inv y.1 (pt ((o y).f w)))
        (closure (points N.outer.inside)) := by
      have hfc : ContinuousOn (o y).f (closure (points N.outer.inside)) := by
        unfold Opening.f
        refine (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
          (continuousOn_id.sub continuousOn_const) fun w hw h => ?_
        have h1 : 0 ≤ w.im := hHbar hw
        have h2 := congrArg Complex.im (sub_eq_zero.1 h)
        have h3 : (star (o y).z).im = -T.z.im := rfl
        rw [h3] at h2
        linarith
      refine (CoverGeom.continuousOn_inv_of_reg hreg).comp
        (OnePoint.continuous_coe.comp_continuousOn hfc) fun w hw => ?_
      exact image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem _ (hfle y w hw))
    have hall : ∀ w ∈ closure (points N.outer.inside), y.2.inv y.1 (pt ((o y).f w)) ∈ S := by
      intro w hw
      have h1 : MapsTo (fun w => y.2.inv y.1 (pt ((o y).f w))) Dd S := by
        intro d hd
        show y.2.inv y.1 (pt ((o y).f d)) ∈ S
        rw [← hread y hreg _ (hfle y d (hDs hd))]
        exact hy.2 d hd
      have h2 := h1.closure_of_continuousOn (hcont.mono (closure_minimal hDs isClosed_closure))
      rw [hScl.closure_eq] at h2
      exact h2 (hDd hw)
    show value (y.2.inv y.1 (pt ((o y).f d))) ∈ points (V (j + 1))
    rcases hall d hd with ⟨u, hu', he⟩ | he
    · rw [← he]
      exact hjj hu'
    · rw [mem_singleton_iff.1 he]
      exact hV0
  refine ⟨A, hAm, fun y hreg hy => ?_, fun c0 => ?_⟩
  · have hyc : y.2 ∈ N20_0.planeCont := by
      obtain ⟨e, hg, hc, h⟩ := hreg
      rw [h]
      exact CodedAE.cont_absolute hc y.1
    refine ⟨hyc, fun d hd => ?_⟩
    rw [hread y hreg _ (hfle y d (hDs hd))]
    have h1 : value (y.2.inv y.1 (pt ((o y).f d))) ∈ points (V j) := hy (hDs hd)
    generalize y.2.inv y.1 (pt ((o y).f d)) = v at h1 ⊢
    induction v using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe u => exact Or.inl ⟨u, subset_closure h1, rfl⟩
  · have hrep : ExitPassive.CandidateRep p m (V (j + 1)) U := candidateRep_exit hp hU hW
    have hrule : RadCap.CapRule o N p.ρ (V (j + 1)) A := by
      intro y hy hreg
      have hyc : y.2 ∈ N20_0.planeCont := hy.1
      exact ⟨hz, fun h => hzN (hinn h), CapOpening.opening_a hyc,
        (hmaps y hy hreg).mono_left hinn⟩
    obtain ⟨l0, l1, hl0, hl1, hW'⟩ := windowTerm_template hN hu p.q p.b
    have hfr : CapHPhi.FieldRule o N p U A := by
      intro y hy hreg
      have haway : ∀ w ∈ points N.middle.inside, 0 < w.im ∧ w ≠ (o y).z := by
        intro w hw
        refine ⟨N27_1.im_pos_of_mem hN.2.1 hw, fun h => hzN ?_⟩
        have : w = T.z := h
        exact this ▸ hmid hw
      refine ⟨haway, fun w hw => ?_, ?_⟩
      · exact hW.2.2.2 (subset_closure (hmaps y hy hreg (hmid hw)))
      · have hfc : ContinuousOn (o y).f (points N.middle.inside) := by
          unfold Opening.f
          refine (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
            (continuousOn_id.sub continuousOn_const) fun w hw h => ?_
          have h1 := (haway w hw).1
          have h2 := congrArg Complex.im (sub_eq_zero.1 h)
          have h3 : (star (o y).z).im = -T.z.im := rfl
          rw [h3] at h2
          linarith
        have hfne : ∀ w ∈ points N.middle.inside, (o y).f w ≠ 0 := by
          intro w hw
          have h1 := (haway w hw).1
          have hz0 : (o y).z ≠ 0 := by
            intro h
            have : T.z = 0 := h
            rw [this, Complex.zero_im] at hz
            exact lt_irrefl _ hz
          unfold Opening.f Opening.poleImage
          refine div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
            (star_ne_zero.2 hz0)) hz0) (sub_ne_zero.2 (haway w hw).2)) fun h => ?_
          have h2 := congrArg Complex.im (sub_eq_zero.1 h)
          have h3 : (star (o y).z).im = -T.z.im := rfl
          rw [h3] at h2
          linarith
        refine ContinuousOn.congr ?_ fun w hw => hW' y w (hmid hw)
        exact ((continuousOn_const.mul (continuousOn_const.add (hl0.mono hmid))).add
          (continuousOn_const.mul (hfc.norm.log fun w hw => norm_ne_zero_iff.2 (hfne w hw)))).sub
          (continuousOn_const.mul (continuousOn_const.add (hl1.mono hmid)))
    have hOw : ∀ w ∈ points N.middle.inside,
        Measurable fun y => (o y).windowTerm N p.q p.b w := by
      intro w hw
      rw [funext fun y => hW' y w (hmid hw)]
      exact ((hsm.mul (hwm.add_const _)).add
        (measurable_const.mul (Real.measurable_log.comp (hfm w).norm))).sub
        (measurable_const.mul (hwm.add_const _))
    obtain ⟨hσ0, h0⟩ := chainStop_cut (P := (exitJoint p m (V (j + 1)) U).map Prod.fst) s hV0
      (hbd (j + 1)) (RayMarginal.ae_marginal_generated hp hrep)
    exact CapHPhi.hφ_capSeq hp hrep hrule hfr hN.1 hV0 (hbd (j + 1)) hAm hinvm hlen
      (fun w _ => hfm w) hOw hσ0 h0 0 c0

end IGBlueprint.Lib.N27_3
