import IGBlueprint.Lib.N27_4FinPock
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.N6_6Compose

/-!
# Node 27.4: the pocket chart as a plate

`pocket_map`: if the receiving line misses the open ray on side `e`, its pocket on that side is the
whole side, and the marked chart has all the properties of `PocketMap`. `mark_trace`: the branch in
the marked chart runs along the second line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N5_3Fin
open QuantumZipper (Hbar)

variable {e : Side} {c : Curve} {p : Pocket}

/-- The pocket of a line that misses the ray is the whole side. -/
theorem pocket_ends (hc : N5_3Fin.Good c) (hp : p.ofChord c) (hs : p.side = e)
    (hm : ∀ x ∈ e.ray, realPt x ∉ c.trace) : c.run p.first = pt 0 ∧ c.run p.last = pole := by
  have h0 : c.run 0 = pt 0 := hc.2.1
  have h1 : c.run 1 = pole := hc.2.2.1
  obtain ⟨hl1, hl2⟩ := limits hp
  have hlt : p.first < p.last := hp.2.1
  have ht1 : p.first ∈ unitInterval := ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩
  have ht2 : p.last ∈ unitInterval := ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩
  have key : ∀ t ∈ unitInterval, c.run t ∈ closure p.side.physicalRay → t = 0 ∨ t = 1 := by
    intro t ht h
    rcases N14_1.closure_physicalRay _ h with h2 | ⟨x, hx, h2⟩
    · exact Or.inr (hc.1 ht ⟨zero_le_one, le_rfl⟩ (h2.trans h1.symm))
    · by_cases h3 : x = 0
      · subst h3
        exact Or.inl (hc.1 ht ⟨le_rfl, zero_le_one⟩ (h2.symm.trans h0.symm))
      · refine absurd ⟨t, ht, h2.symm⟩ (hm x ?_)
        rw [← hs]
        exact lt_of_le_of_ne hx (Ne.symm (mul_ne_zero (side_ne _) h3))
  rcases key _ ht1 hl1 with h2 | h2 <;> rcases key _ ht2 hl2 with h3 | h3
  · exact absurd (h2.trans h3.symm) hlt.ne
  · exact ⟨by rw [h2, h0], by rw [h3, h1]⟩
  · exact absurd hlt (by rw [h2, h3]; norm_num)
  · exact absurd (h2.trans h3.symm) hlt.ne

theorem pocket_map (hc : c ∈ Clear e) (hm : ∀ x ∈ e.ray, realPt x ∉ c.trace) :
    PocketMap e (markCoord e c) (markArg e c) c.finiteTrace := by
  obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket hc
  obtain ⟨he0, he1⟩ := pocket_ends hc.1 hp hs hm
  obtain ⟨hd, hmH, hi, hdom, -⟩ := N4_5J.pocket_facts hp
  have hcal := hp.2.2.2.2.2.2.2.2.2
  have hinj : InjOn p.chart (closure half) := hp.2.2.2.2.1.2
  have hcont : ContinuousOn p.chart (closure half) := chart_cont hp
  have hz0 : p.chart (pt 0) = pt 0 := (chart_zero hp).trans he0
  have hz1 : p.chart pole = pole := (chart_pole hp).trans he1
  have key : ∀ z ∈ Hbar, markCoord e c z = localCoord p.chart z := fun z hz => markCoord_eq hF hz
  have hsub : ∀ z ∈ QuantumZipper.H, z ∈ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hfin : ∀ z ∈ Hbar, p.chart (pt z) ≠ pole := fun z hz h =>
    OnePoint.coe_ne_infty z (hinj (pt_bar hz) N4_5.pole_mem_closure_half (h.trans hz1.symm))
  have hpt : ∀ z ∈ Hbar, pt (markCoord e c z) = p.chart (pt z) := fun z hz => by
    rw [key z hz]
    show pt (value (p.chart (pt z))) = _
    induction h2 : p.chart (pt z) using OnePoint.rec with
    | infty => exact absurd h2 (hfin z hz)
    | coe y => rfl
  have hbase : ∀ t > 0, ∃ y > 0, markCoord e c ((e.sign * t : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ) := by
    intro t ht
    have h1 : p.chart (realPt (e.sign * t)) ∈ p.side.physicalRay :=
      hp.2.2.2.2.2.1 ⟨_, ⟨_, hs.symm ▸ ray_of ht, rfl⟩, rfl⟩
    rw [hs] at h1
    obtain ⟨x, hx, h2⟩ := h1
    obtain ⟨y, hy, rfl, -⟩ := mem_ray hx
    exact ⟨y, hy, OnePoint.coe_injective ((hpt _ (real_mem_Hbar _)).trans h2.symm)⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hbase, ?_⟩
  · intro z hz
    have h1 : ContinuousWithinAt (fun z => p.chart (pt z)) Hbar z :=
      (hcont _ (pt_bar hz)).comp OnePoint.continuous_coe.continuousWithinAt fun u hu => pt_bar hu
    have h2 : ContinuousWithinAt (fun z => value (p.chart (pt z))) Hbar z :=
      ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => p.chart (pt z))
        (N4_5.continuousAt_value (hfin z hz)) h1
    exact h2.congr (fun u hu => key u hu) (key z hz)
  · exact hd.congr fun z hz => key z (hsub z hz)
  · intro z hz z' hz' h
    rw [key z (hsub z hz), key z' (hsub z' hz')] at h
    exact hi hz hz' h
  · intro z hz
    rw [key z (hsub z hz)]; exact hmH hz
  · have h1 : Tendsto (fun z : ℂ => p.chart (pt z)) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (𝓝 pole) := by
      have h2 : Tendsto p.chart (𝓝[closure half] pole) (𝓝 pole) := by
        have h3 := (hcont pole N4_5.pole_mem_closure_half).tendsto
        rwa [hz1] at h3
      exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨pole_of_far.mono_left inf_le_left,
        Filter.mem_inf_of_right fun z hz => pt_bar hz⟩)
    exact norm_of_pole (h1.congr' (Filter.eventually_inf_principal.2
      (Eventually.of_forall fun z hz => (hpt z hz).symm)))
  · refine ⟨hcal.1.1.congr fun z hz => markArg_eq hp hs hF hz, fun z hz => ?_⟩
    have h1 : deriv (markCoord e c) z = deriv (localCoord p.chart) z :=
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (QuantumZipper.isOpen_H.mem_nhds hz)
        fun u hu => key u (hsub u hu))
    rw [h1, markArg_eq hp hs hF hz]
    exact hcal.1.2 z hz
  · intro z hz h
    have h1 : localCoord p.chart z ∈ points p.dom := hdom ▸ mem_image_of_mem _ hz
    obtain ⟨u, -, hu⟩ := hp.2.2.2.1
    rw [hu] at h1
    exact (connectedComponentIn_subset _ _ h1).2 (key z (hsub z hz) ▸ h)
  · have h1 := hpt 0 (by simpa using real_mem_Hbar 0)
    rw [hz0] at h1
    exact OnePoint.coe_injective h1
  · intro t ht
    have h1 : p.chart (realPt (-(e.sign * t))) ∈ bank p.chart p.side.opp :=
      ⟨_, ⟨_, hs.symm ▸ opp_ray_of ht, rfl⟩, rfl⟩
    rw [hp.2.2.2.2.2.2.2.1] at h1
    show pt _ ∈ c.trace
    rw [hpt _ (real_mem_Hbar _)]
    obtain ⟨s, hsI, hs'⟩ := h1
    have h3 : (p.arc c).trace ⊆ c.trace := by
      rw [show p.arc c = c.part p.first p.last from rfl, N4_5B.part_eq, N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      exact N9_8.run_mem_trace c _
    exact h3 ⟨s, ⟨hsI.1.le, hsI.2.le⟩, hs'⟩
  · intro δ hδ
    refine ⟨0, fun t ht => ⟨?_, ?_⟩⟩
    · have h1 : ∀ᶠ x : ℝ in 𝓝 (e.sign * t), 0 < e.sign * x := by
        refine (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds ?_)
        show 0 < e.sign * (e.sign * t)
        rw [← mul_assoc, side_sq, one_mul]; exact ht
      filter_upwards [h1] with x hx
      obtain ⟨s, hs, rfl, -⟩ := mem_ray (e := e) hx
      obtain ⟨y, -, h2⟩ := hbase s hs
      rw [h2, Complex.ofReal_im]
    · have h1 := hcal.2 (e.sign * t) (hs.symm ▸ ray_of ht)
      have h2 : ∀ᶠ z in 𝓝[QuantumZipper.H] ((e.sign * t : ℝ) : ℂ), |p.arg z| < δ := by
        have := h1.eventually (Metric.ball_mem_nhds 0 hδ)
        filter_upwards [this] with z hz
        simpa using hz
      filter_upwards [h2, self_mem_nhdsWithin] with z hz hzH
      rwa [markArg_eq hp hs hF hzH]

/-- The branch in the marked chart runs along the second line. -/
theorem mark_trace {y : Curve} (hc : c ∈ Clear e) (hy : Pasted c y e) {z : ℂ}
    (hm : ∀ x ∈ e.ray, realPt x ∉ c.trace) (hz : pt z ∈ (markPath e (c, y)).trace) (hzb : z ∈ Hbar) :
    markCoord e c z ∈ y.finiteTrace := by
  obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket hc
  have hy' : N5_3Fin.Good y := ⟨hy.2.1, hy.1⟩
  rw [markPath_eq hy' hp hs hF hy] at hz
  have h1 := N6_6Compose.map_branch hp hy.2.1 (hy.2.2.2.1 p hp hs) hz
  show pt _ ∈ y.trace
  rw [markCoord_eq hF hzb]
  show pt (value (p.chart (pt z))) ∈ y.trace
  have hfin : p.chart (pt z) ≠ pole := fun h => by
    have h2 := (chart_pole hp).trans (pocket_ends hc.1 hp hs hm).2
    exact OnePoint.coe_ne_infty z
      (hp.2.2.2.2.1.2 (pt_bar hzb) N4_5.pole_mem_closure_half (h.trans h2.symm))
  induction h2 : p.chart (pt z) using OnePoint.rec with
  | infty => exact absurd h2 hfin
  | coe u => rw [h2] at h1; exact h1

end IGBlueprint.Lib.N27_4Fin
