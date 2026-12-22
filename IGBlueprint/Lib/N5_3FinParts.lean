import IGBlueprint.Lib.N5_3FinDraw
import IGBlueprint.Lib.N5_3FinJoint

/-! A test off the first curve is a finite sum of tests, one in each pocket it meets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

variable {σ : Side} {c y : Curve} {p q : Pocket} {k e b : ℝ} {w w₁ w₂ v : Word}

/-- All disks of the first curve: those on the side `σ` and the others. -/
abbrev Both (σ : Side) (c : Curve) := Disks σ c ⊕ Disks σ.opp c

def rep : Both σ c → Pocket := Sum.elim representative representative

theorem rep_chord (x : Both σ c) : (rep x).ofChord c := by
  cases x
  exacts [(rep_info _).1, (rep_info _).1]

theorem rep_inj : Function.Injective (Pocket.dom ∘ (rep : Both σ c → Pocket)) := by
  have hs : ∀ (i : Disks σ c) (j : Disks σ.opp c), (representative i).dom ≠ (representative j).dom :=
    fun i j h => by
      have := side_of_near (rep_info i).1 (rep_info j).1 h
      rw [(rep_info i).2.1, (rep_info j).2.1] at this
      exact side_ne σ this
  rintro (i | i) (j | j) h
  · exact congrArg _ (Subtype.ext ((rep_info i).2.2.symm.trans (h.trans (rep_info j).2.2)))
  · exact (hs i j h).elim
  · exact (hs j i h.symm).elim
  · exact congrArg _ (Subtype.ext ((rep_info i).2.2.symm.trans (h.trans (rep_info j).2.2)))

theorem rep_of (hp : p.ofChord c) : ∃ x : Both σ c, (rep x).dom = p.dom := by
  by_cases h : p.side = σ
  · exact ⟨Sum.inl (diskOf hp h), (rep_info _).2.2⟩
  · exact ⟨Sum.inr (diskOf hp (ne_opp h)), (rep_info _).2.2⟩

theorem indep_rep {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    {select : Pocket → Prop} {obs : Pocket → Ω → Y} (h : Across P select obs)
    (hsel : ∀ p : Pocket, p.ofChord c → select p) :
    iIndepFun (fun x : Both σ c => obs (rep x)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  have e := (s.equivFin).symm
  have h' := h s.card (fun j => rep (e j).1) (fun j => hsel _ (rep_chord _)) fun i j hij =>
    e.injective (Subtype.ext (rep_inj hij))
  exact iIndepFun.of_precomp (g := e) e.surjective h'

theorem mem_dom_iff {z : ℂ} : z ∈ points p.dom ↔ pt z ∈ onSphere p.dom :=
  ⟨fun h => mem_image_of_mem _ h, fun ⟨_, hw, e⟩ => OnePoint.coe_injective e ▸ hw⟩

theorem rep_disjoint {x x' : Both σ c} (h : x ≠ x') :
    Disjoint (points (rep x).dom) (points (rep x').dom) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact h (rep_inj (dom_meet (rep_chord x) (rep_chord x') (mem_image_of_mem _ hz)
    (mem_image_of_mem _ hz')))

theorem exists_rep (hc : Good c) {z : ℂ} (hz : z ∈ (offTr c : Set ℂ)) :
    ∃ x : Both σ c, z ∈ points (rep x).dom := by
  obtain ⟨p, hp, h⟩ := exists_pocket_at hc (z := pt z) ⟨N4_5.pt_mem_half hz.1, hz.2⟩
  obtain ⟨x, hx⟩ := rep_of (σ := σ) hp
  exact ⟨x, hx ▸ mem_dom_iff.2 h⟩

theorem dom_offTr (hp : p.ofChord c) : points p.dom ⊆ (offTr c : Set ℂ) := fun z hz => by
  have h := dom_in hp (mem_image_of_mem _ hz : pt z ∈ onSphere p.dom)
  obtain ⟨w, hw, he⟩ := h.1
  exact ⟨OnePoint.coe_injective he ▸ hw, h.2⟩

/-- **The parts of a test.** -/
theorem exists_parts (hc : Good c) (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ offTr c) :
    ∃ (T : Finset (Both σ c)) (Ψ : Both σ c → HTest),
      (∀ x, tsupport (Ψ x : ℂ → ℝ) ⊆ tsupport (Φ : ℂ → ℝ) ∩ points (rep x).dom) ∧
        Φ = ∑ x ∈ T, Ψ x := by
  have hop (x : Both σ c) : IsOpen ((offTr c : Set ℂ) \ points (rep x).dom) :=
    isOpen_diff_comp (offTr c).isOpen (rep_chord x).2.2.2.1
  have hex (x : Both σ c) : ∃ ψ : HTest, (ψ : ℂ → ℝ) = (points (rep x).dom).indicator Φ := by
    have h1 := InteractingSLE.LocalSets.indicator_mem_zeroSpace (rep x).dom.isOpen (hop x)
      ⟨Φ.contDiff, Φ.hasCompactSupport, hΦ⟩
    exact ⟨⟨_, h1.1, h1.2.1, (closure_mono InteractingSLE.LocalSets.support_indicator_subset').trans
      Φ.tsupport_subset⟩, rfl⟩
  choose Ψ hΨ using hex
  obtain ⟨T, hT⟩ := Φ.hasCompactSupport.isCompact.elim_finite_subcover
    (fun x : Both σ c => points (rep x).dom) (fun x => (rep x).dom.isOpen)
    fun z hz => mem_iUnion.2 (exists_rep hc (hΦ hz))
  refine ⟨T, Ψ, fun x => ?_, ?_⟩
  · rw [hΨ x]
    refine subset_inter (closure_mono InteractingSLE.LocalSets.support_indicator_subset') ?_
    exact InteractingSLE.LocalSets.tsupport_indicator_subset (rep x).dom.isOpen (hop x) hΦ
  · ext z
    have ev : ∀ S : Finset (Both σ c), (∑ x ∈ S, Ψ x : HTest) z = ∑ x ∈ S, Ψ x z := fun S => by
      refine Finset.induction_on S (by simp) ?_
      intro U e hU ih
      rw [Finset.sum_insert hU, Finset.sum_insert hU, ← ih]; rfl
    rw [ev]
    by_cases hz : z ∈ tsupport (Φ : ℂ → ℝ)
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hT hz)
      rw [Finset.sum_eq_single_of_mem x hx, hΨ x, indicator_of_mem hzx]
      intro x' _ hne
      rw [hΨ x', indicator_of_notMem fun h => Set.disjoint_left.1 (rep_disjoint hne) h hzx]
    · have h0 := image_eq_zero_of_notMem_tsupport hz
      rw [h0]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [hΨ x]
      by_cases h : z ∈ points (rep x).dom
      · rw [indicator_of_mem h, h0]
      · exact indicator_of_notMem h _

/-- A test whose transport is supported in `U` is supported in the preimage of `U`. -/
theorem tsupport_pull {C : InteractingSLE.Chart} (hC : C.IsConformal) {φ : HTest} {U : Set ℂ}
    (h : tsupport (InteractingSLE.Chart.pushTest hC φ : ℂ → ℝ) ⊆ U) :
    tsupport (φ : ℂ → ℝ) ⊆ InteractingSLE.Restart.MarkovChart.chartPre C U := by
  intro z hz
  have hzH : z ∈ QuantumZipper.H := φ.tsupport_subset hz
  refine ⟨hzH, h ?_⟩
  have h1 : ContinuousWithinAt C.2.1 (Function.support (φ : ℂ → ℝ)) z :=
    (hC.1.continuousOn z hzH).mono fun x hx => φ.tsupport_subset (subset_tsupport _ hx)
  refine closure_mono ?_ (h1.mem_closure_image hz)
  rintro _ ⟨x, hx, rfl⟩
  have hxH : x ∈ QuantumZipper.H := φ.tsupport_subset (subset_tsupport _ hx)
  have hx' : C.2.1 x ∈ C.dom := hC.inv_mem_dom hxH
  show InteractingSLE.Chart.pushTest hC φ (C.2.1 x) ≠ 0
  rw [InteractingSLE.Chart.pushTest_apply_of_mem hC _ hx', hC.2.2 x hxH]
  refine mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 fun h0 => ?_)) hx
  have := hC.deriv_inv_fwd_mul_deriv_fwd hx'
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- The two-curve mean is continuous off the curves. -/
theorem joint_continuous {m : ℂ → ℝ} (h : Joint k w₁ w₂ e c y σ m) (D : Duo c y σ)
    (hw : w₂.legal) (hb : -2 < b) (he : e = -(σ.sign * lam k * (2 + b))) :
    ContinuousOn m (off2 (c, y)) := by
  have hloc : ∀ z ∈ (off2 (c, y) : Set ℂ), ContinuousAt m z := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := exists_pocket_at D.good (z := pt z)
      ⟨N4_5.pt_mem_half hz.1, fun a => hz.2 (Or.inl a)⟩
    have hzp := mem_dom_iff.2 hzp
    by_cases hs : p.side = σ
    · obtain ⟨v, hv, hr⟩ := pocket_word hp hw hb
      have hC := pc_conformal hp
      rw [← coe_pc_dom hp] at hzp
      set ζ := (pc p).1 z with hζe
      have hζ : ζ ∈ QuantumZipper.H := hC.fwd_mem hzp
      have hzζ : localCoord p.chart ζ = z := hC.inv_fwd hzp
      have hζ' : ζ ∈ (offTr (p.branch y) : Set ℂ) := by
        rw [← chartPre_off D.good D.fwd hp hs]
        exact ⟨hζ, by show localCoord p.chart ζ ∈ _; rw [hzζ]; exact hz⟩
      obtain ⟨q, hq, hzq⟩ := exists_pocket_at (branch_good D.fwd hp hs) (z := pt ζ)
        ⟨N4_5.pt_mem_half hζ, hζ'.2⟩
      have hzq := mem_dom_iff.2 hzq
      have h1 := N4_5PointMean.continuousOn_pointMean hq (h.restrict D hw.1 he hp hs hr hq)
      have h2 : ContinuousAt (fun x => m (localCoord p.chart x) + e - chi k * p.arg x) ζ :=
        h1.continuousAt (q.dom.isOpen.mem_nhds hzq)
      have h3 : ContinuousAt (fun x => chi k * p.arg x) ζ :=
        ((pocket_facts hp).2.2.2.2.continuousAt (QuantumZipper.isOpen_H.mem_nhds hζ)).const_mul _
      have h4 : ContinuousAt (fun x => m (localCoord p.chart x)) ζ :=
        ((h2.add h3).sub (continuousAt_const (y := e))).congr (Eventually.of_forall fun x => by
          show m (localCoord p.chart x) + e - chi k * p.arg x + chi k * p.arg x - e = _
          ring)
      have h5 : ContinuousAt (pc p).1 z :=
        hC.differentiableOn_fwd.continuousOn.continuousAt ((pc p).dom.isOpen.mem_nhds hzp)
      refine (ContinuousAt.comp (f := (pc p).1) h4 h5).congr ?_
      filter_upwards [(pc p).dom.isOpen.mem_nhds hzp] with x hx
      exact congrArg m (hC.inv_fwd hx)
    · exact (N4_5PointMean.continuousOn_pointMean hp (h.near p hp (ne_opp hs))).continuousAt
        (p.dom.isOpen.mem_nhds hzp)
  exact fun z hz => (hloc z hz).continuousWithinAt

end IGBlueprint.Lib.N5_3Fin
