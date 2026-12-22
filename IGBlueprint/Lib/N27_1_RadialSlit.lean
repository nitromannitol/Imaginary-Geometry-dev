import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.RadialHolo
import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.N20_2Acc
import QuantumZipper.Proofs.Complex.TopoJaniszewski
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

/-- 7.05: the reciprocal picture of a clean window is a simple radial slit. -/
theorem radialSlit (h : ExitReg U b T) (hc : CleanSlit b T s d q) :
    let γ := (b.inward d).tip
    let S := (q-d).toNNReal
    ContinuousOn γ (Icc 0 S) ∧ InjOn γ (Icc 0 S) ∧
    γ 0 = cis (b.w d) ∧ MapsTo γ (Ioc 0 S) D ∧
    ∀ u ∈ Icc 0 S, (b.inward d).dom u = D \ γ '' Icc 0 u := by
  intro γ S
  obtain ⟨hds, hsq, hqT, hinj, -, -, hext, -, -⟩ := hc
  have hdq : d < q := hds.trans hsq
  have hdT : d ≤ T := (hdq.trans hqT).le
  have hgeo := h.1.1
  obtain ⟨-, hAtTip, htipc, hstep⟩ := hgeo.2.2.2 d hdT
  have hS : (S : ℝ) = q - d := Real.coe_toNNReal _ (by linarith)
  have hmem : ∀ t : ℝ≥0, t ≤ S → d + (t : ℝ) ≤ q := by
    intro t ht
    have : (t : ℝ) ≤ S := NNReal.coe_le_coe.2 ht
    linarith
  have hmemT : ∀ t : ℝ≥0, t ≤ S → d + (t : ℝ) ≤ T :=
    fun t ht => (hmem t ht).trans hqT.le
  have hgc : ContinuousOn γ (Icc 0 S) := htipc.mono fun t ht => hmemT t ht.2
  have hgi : InjOn γ (Icc 0 S) := by
    intro t ht t' ht' e
    have h1 := (hstep t (hmemT t ht.2)).2.1
    have h2 := (hstep t' (hmemT t' ht'.2)).2.1
    have e' : (b.inward d).tip t = (b.inward d).tip t' := e
    rw [e', h2] at h1
    have h3 := hinj ⟨le_add_of_nonneg_right t'.2, hmem t' ht'.2⟩
      ⟨le_add_of_nonneg_right t.2, hmem t ht.2⟩ (OnePoint.coe_injective h1)
    exact NNReal.coe_injective (add_left_cancel h3).symm
  have hcisD : ∀ x : ℝ, cis x ∈ closure D := by
    intro x
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact (norm_cis x).le
  have h0 : γ 0 = cis (b.w d) := by
    have hg0 := (hstep 0 (by simpa using hdT)).1
    have hW : (b.inward d).W 0 = b.w d := by simp [PlaneRay.inward]
    change radialInv (b.inward d).W 0 (cis ((b.inward d).W 0)) = cis (b.w d)
    rw [IGBlueprint.Lib.N20_2.radialInv_time_zero hg0 (hcisD _), hW]
  have h0n : ‖γ 0‖ = 1 := by rw [h0]; exact norm_cis _
  have hlt : ∀ t : ℝ≥0, 0 < t → t ≤ S → ‖γ t‖ < 1 := by
    intro t ht0 ht
    obtain ⟨hg, himg, -⟩ := hstep t (hmemT t ht)
    obtain ⟨hcont, -, hbij, -⟩ := hg
    have hcl : γ t ∈ closure D := by
      have h1 := hcont.image_closure (mem_image_of_mem _ (hcisD ((b.inward d).W t)))
      exact closure_minimal (hbij.mapsTo.image_subset.trans
        (IGBlueprint.Lib.N20_1.radialDomain_subset.trans subset_closure)) isClosed_closure h1
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff] at hcl
    refine lt_of_le_of_ne hcl fun e => ?_
    have hfr := IGBlueprint.Lib.ArcNonconstancy.mapsTo_frontier hAtTip.1.1
      (show pt (γ t) ∈ unitCircle from ⟨γ t, by simpa [circle] using e, rfl⟩)
    have himg' : b.inv d (pt (γ t)) = pt (b.η (d + t)) := himg
    rw [himg'] at hfr
    have hin : pt (b.η (d + t)) ∈ b.domain d :=
      hext (d + t) ⟨lt_add_of_pos_right _ (NNReal.coe_pos.2 ht0), hmem t ht⟩
    have hopen : IsOpen (b.domain d) := hAtTip.1.1.1.2.1.1
    exact hfr.2 (by change _ ∈ interior (b.domain d); rw [hopen.interior_eq]; exact hin)
  refine ⟨hgc, hgi, h0, fun t ht => ?_, fun u hu => ?_⟩
  · rw [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff]
    exact hlt t ht.1 ht.2
  have hsubS : Icc 0 u ⊆ Icc 0 S := Icc_subset_Icc_right hu.2
  have huT := hmemT u hu.2
  obtain ⟨-, -, hbij, -, -, hcomp⟩ := (hstep u huT).1
  have hW : ContinuousOn (fun r : ℝ => (b.inward d).W r.toNNReal) (Icc 0 (u : ℝ)) := by
    have hU : ContinuousOn b.U (Iic T) := hgeo.2.1
    have h1 : ContinuousOn (fun r : ℝ => b.U (d + (r.toNNReal : ℝ))) (Icc 0 (u : ℝ)) := by
      refine hU.comp (by fun_prop) fun r hr => ?_
      have : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hr.2
      exact hmemT _ (this.trans hu.2)
    exact continuousOn_const.sub (h1.sub continuousOn_const)
  have h0U : (0 : ℂ) ∈ radialDomain (b.inward d).W u := by
    have := hbij.mapsTo (show (0 : ℂ) ∈ D from mem_ball_self one_pos)
    rwa [IGBlueprint.Lib.radialInv_zero hW] at this
  have h0F : (0 : ℂ) ∈ D \ γ '' Icc 0 u := by
    have h1 := h0U
    rw [hcomp] at h1
    exact connectedComponentIn_nonempty_iff.1 ⟨0, h1⟩
  have hpre : IsPreconnected (D \ γ '' Icc 0 u) := by
    have hD : D = ball (0 : ℂ) 1 := rfl
    rcases eq_or_lt_of_le hu.1 with h00 | hupos
    · have : D \ γ '' Icc 0 u = D := by
        rw [← h00, Icc_self, image_singleton]
        refine sdiff_singleton_eq_self fun hm => ?_
        rw [hD, mem_ball_zero_iff, h0n] at hm
        exact lt_irrefl _ hm
      rw [this, hD]
      exact (convex_ball _ _).isPreconnected
    have hur : (0 : ℝ) < u := NNReal.coe_pos.2 hupos
    let w : ℝ → ℂ := fun x => γ (x * u).toNNReal
    have hwm : ∀ x ∈ Icc (0 : ℝ) 1, (x * u).toNNReal ∈ Icc 0 u := by
      intro x hx
      refine ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ?_⟩
      exact mul_le_of_le_one_left hur.le hx.2
    have hwc : ContinuousOn w (Icc 0 1) :=
      (hgc.mono hsubS).comp (by fun_prop) hwm
    have hwi : InjOn w (Icc 0 1) := by
      intro x hx y hy e
      have h1 := hgi (hsubS (hwm x hx)) (hsubS (hwm y hy)) e
      have h2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h1
      rw [Real.coe_toNNReal _ (mul_nonneg hx.1 hur.le),
        Real.coe_toNNReal _ (mul_nonneg hy.1 hur.le)] at h2
      exact mul_right_cancel₀ hur.ne' h2
    have himw : w '' Icc 0 1 = γ '' Icc 0 u := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact mem_image_of_mem _ (hwm x hx)
      · rintro _ ⟨t, ht, rfl⟩
        have ht' : (t : ℝ) ≤ u := NNReal.coe_le_coe.2 ht.2
        refine ⟨t / u, ⟨div_nonneg t.2 hur.le, (div_le_one hur).2 ht'⟩, ?_⟩
        change γ ((t:ℝ) / u * u).toNNReal = γ t
        rw [div_mul_cancel₀ _ hur.ne', Real.toNNReal_coe]
    have hKc : IsCompact (γ '' Icc 0 u) := isCompact_Icc.image_of_continuousOn (hgc.mono hsubS)
    have hcompl : IsConnected (γ '' Icc 0 u)ᶜ := by
      rw [← himw]
      exact InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hwc hwi
    have hAB : IsPreconnected (γ '' Icc 0 u ∩ sphere (0 : ℂ) 1) := by
      refine (subsingleton_singleton (a := γ 0)).anti ?_ |>.isPreconnected
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; rfl
      · rw [mem_sphere_zero_iff_norm] at hz
        exact absurd hz (hlt t h (ht.2.trans hu.2)).ne
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hsph : ∀ z ∈ ball (0 : ℂ) 1, z ∉ sphere (0 : ℂ) 1 := by
      intro z hz hz'
      rw [mem_ball_zero_iff] at hz
      rw [mem_sphere_zero_iff_norm] at hz'
      exact hz.ne hz'
    rw [hD] at hx hy ⊢
    have hxn : x ∉ γ '' Icc 0 u ∪ sphere (0 : ℂ) 1 := fun h => h.elim hx.2 (hsph x hx.1)
    have hyn : y ∉ γ '' Icc 0 u ∪ sphere (0 : ℂ) 1 := fun h => h.elim hy.2 (hsph y hy.1)
    have h1 : y ∈ connectedComponentIn (γ '' Icc 0 u)ᶜ x := by
      rw [hcompl.isPreconnected.connectedComponentIn hx.2]
      exact hy.2
    have h2 : y ∈ connectedComponentIn (sphere (0 : ℂ) 1)ᶜ x :=
      (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn hx.1 hsph hy.1
    have h3 := QuantumZipper.CA.Topo.janiszewski hKc (isCompact_sphere _ _) hAB hxn hyn h1 h2
    set C := connectedComponentIn (γ '' Icc 0 u ∪ sphere (0 : ℂ) 1)ᶜ x
    have hxC : x ∈ C := mem_connectedComponentIn hxn
    have hCsub : C ⊆ (γ '' Icc 0 u ∪ sphere (0 : ℂ) 1)ᶜ := connectedComponentIn_subset _ _
    have hCball : C ⊆ ball (0 : ℂ) 1 := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
        (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).isOpen_compl
        (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => ?_) ⟨x, hxC, hx.1⟩
      rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact absurd (Or.inr (mem_sphere_zero_iff_norm.2 h)) (hCsub hz)
      · exact Or.inr fun h' => (mem_closedBall_zero_iff.1 h').not_gt h
    exact ⟨C, fun z hz => ⟨hCball hz, fun h => hCsub hz (Or.inl h)⟩, hxC, h3,
      isPreconnected_connectedComponentIn⟩
  change radialDomain (b.inward d).W u = D \ γ '' Icc 0 u
  rw [hcomp]
  exact hpre.connectedComponentIn h0F

end Items

end IGBlueprint.Lib.N27_1.Q025
