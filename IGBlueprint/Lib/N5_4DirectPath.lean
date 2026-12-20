import IGBlueprint.Lib.N5_4FirstVisit
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_4Restart

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N5_4

open IGBlueprint
open N4_3Rep

local notation "I" => unitInterval

/-- A physical first landing with no earlier real visit gives a direct
landing for the canonical clock-speed curve, with its initial point
excluded from the open arc. -/
theorem direct_landing_path {a : Stage} (hg : a.generated) {J : Set ℝ}
    {T U : Region} {τ : ℝ≥0} {y : ℝ} (hyJ : y ∈ J) (hy0 : y ≠ 0) (he : a.η τ = y)
    (hT : ∀ t ≤ τ, pt (a.η t) ∈ T)
    (hH : ∀ t : ℝ≥0, 0 < t → t < τ → pt (a.η t) ∈ half) :
    ConfinedLanding a.path J T U True := by
  let p := PathMeasurable.raw a
  have hgood := PathMeasurable.good_of_generated hg
  have hp (u : I) : p u = a.fromTime u := by
    change PathMeasurable.raw a u = a.fromTime u
    rw [PathMeasurable.raw_apply,if_pos hgood]
  have hpath : a.path = Curve.ofRaw p := PathMeasurable.path_eq_raw hgood
  let σ : I := ⟨(τ:ℝ)/(1+τ),div_nonneg τ.coe_nonneg (by positivity),
    (N15_1.phi_lt_one τ.coe_nonneg).le⟩
  have hσ1 : (σ : ℝ) < 1 := N15_1.phi_lt_one τ.coe_nonneg
  have hσ : p σ = realPt y := by
    rw [hp,show (σ:ℝ) = (τ:ℝ)/(1+τ) from rfl,N15_1.fromTime_phi,he]
    rfl
  have hp0 : p 0 = pt 0 := by
    rw [hp,N6_2.fromTime_of_lt (show ((0:I):ℝ) < 1 by norm_num)]
    simp [hg.1.1]
  have hne : p σ ≠ p 0 := by
    rw [hσ,hp0]
    intro h
    exact hy0 (by exact_mod_cast OnePoint.coe_injective h)
  have hL : 0 < Curve.clock p 1 := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) (clock_nonneg p 1)
    have hσz := le_antisymm ((clock_mono p (show σ ≤ 1 from σ.2.2)).trans (le_of_eq hz)) (clock_nonneg p σ)
    exact hne ((eq_of_clock_eq p (show 0 ≤ σ from σ.2.1) (by rw [clock_zero,hσz])).symm)
  let s := Phi p σ
  have hs0 : 0 < (s:ℝ) := by
    by_contra hn
    have hs : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) s.2.1)
    exact hne (eq_of_Phi_eq p hL ((show Phi p σ = 0 from hs).trans (Phi_zero p hL).symm))
  have hrep (u : I) : a.path.rep (Phi p u) = p u := by rw [hpath,N1_1.rep_ofRaw_Phi hL]
  have htσ : N15_1.tau σ = τ := NNReal.eq (by rw [N15_1.coe_tau σ.2.1 hσ1]; exact N15_1.tau_inv τ.coe_nonneg)
  have hpu (u : I) (hu : u < σ) : p u = pt (a.η (N15_1.tau u)) := by
    rw [hp,N6_2.fromTime_of_lt ((show (u:ℝ) < (σ:ℝ) from hu).trans hσ1)]
    rfl
  have earlier {v : ℝ} (hv : v ∈ Ioo 0 (s:ℝ)) : a.path.run v ∈ half := by
    let vI : I := ⟨v,hv.1.le,hv.2.le.trans s.2.2⟩
    obtain ⟨u,hu⟩ := Phi_surj p hL vI
    have huσ : u < σ := by
      by_contra hn
      have h := Phi_mono p (le_of_not_gt hn)
      rw [hu] at h
      exact hv.2.not_ge h
    have hu0 : 0 < (u:ℝ) := by
      by_contra hn
      have he0 : u = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) u.2.1)
      rw [he0,Phi_zero p hL] at hu
      exact hv.1.ne' (congrArg Subtype.val hu).symm
    have ht0 : 0 < N15_1.tau u := Real.toNNReal_pos.2 (div_pos hu0 (by linarith [((show (u:ℝ) < (σ:ℝ) from huσ).trans hσ1)]))
    have htτ : N15_1.tau u < τ := by
      rw [← htσ]
      exact N15_1.tau_lt u.2.1 huσ hσ1
    rw [N1_2.run_eq_rep a.path vI,← hu,hrep,hpu u huσ]
    exact hH _ ht0 htτ
  refine ⟨(s:ℝ),⟨hs0,s.2.2⟩,?_,?_,?_,?_⟩
  · rw [N1_2.run_eq_rep a.path s,hrep,hσ]
    exact ⟨y,hyJ,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    rcases hv.2.lt_or_eq with hl | heq
    · let vI : I := ⟨v,hv.1,hv.2.trans s.2.2⟩
      obtain ⟨u,hu⟩ := Phi_surj p hL vI
      have huσ : u < σ := by
        by_contra hn
        have h := Phi_mono p (le_of_not_gt hn)
        rw [hu] at h
        exact hl.not_ge h
      have htτ : N15_1.tau u ≤ τ := by
        rw [← htσ]
        exact N15_1.tau_le u.2.1 huσ.le hσ1
      rw [N1_2.run_eq_rep a.path vI,← hu,hrep,hpu u huσ]
      exact hT _ htτ
    · rw [heq,N1_2.run_eq_rep a.path s,hrep,hσ]
      change pt (y : ℂ) ∈ T
      rw [← he]
      exact hT τ le_rfl
  · intro v hv hnot
    exact (hnot (earlier hv)).elim
  · intro _
    rintro _ ⟨v,hv,rfl⟩
    exact earlier hv

/-- The reference chord has positive probability of a direct first
landing inside any open interval beyond the mark. -/
theorem reference_direct_positive {k r x : ℝ} (hk : flowing k) (hx : 0 < x)
    (hr : r ∈ Ioo (crit k) (avoid k)) {J : Set ℝ}
    (hJ : IsOpen J) (hJn : J.Nonempty) (hJx : J ⊆ Ioi x) :
    Positive (chordal k (.one .right x r))
      {c | ConfinedLanding c J univ ∅ True} := by
  let w := Word.one .right x r
  let μ := stageLaw k w
  obtain ⟨y,hy⟩ := hJn
  obtain ⟨ε,hε,hεJ⟩ := Metric.isOpen_iff.1 hJ y hy
  let L := Ioo (y-ε/2) (y+ε/2)
  let K := realPt '' Icc (y-ε/2) (y+ε/2)
  have hKJ : Icc (y-ε/2) (y+ε/2) ⊆ J := by
    intro z hz
    apply hεJ
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  have hLJ : L ⊆ J := Ioo_subset_Icc_self.trans hKJ
  have hLn : L.Nonempty := ⟨y,by constructor <;> linarith⟩
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKn : K.Nonempty := ⟨realPt y,y,by constructor <;> linarith,rfl⟩
  let A : Set Curve := {c | CLQ K univ ∅ c}
  have hAm : MeasurableSet A := measurableSet_CLQ K univ ∅ isClosed_univ
  have hA : A ⊆ {c | ConfinedLanding c J univ ∅ True} := by
    intro c hc
    obtain ⟨t,ht,hland,hT,hU,-⟩ := confinedLanding_of_clq hKc.isClosed hKn
      (image_mono hKJ) isClosed_univ subset_rfl isOpen_empty subset_rfl hc
    exact ⟨t,ht,hland,hT,hU,fun _ z hz => by
      obtain ⟨u,hu,rfl⟩ := hz
      by_contra hn
      exact hU u hu hn⟩
  have hpos : 0 < μ {a | N2_4Land.landM x hx a ∈ L} :=
    reference_landing_positive hk.1 hx hr isOpen_Ioo hLn (hLJ.trans hJx)
  have hready : w.ready := reference_ready hx
  obtain ⟨e,X,hR,hXa,hmap⟩ : IsStageLaw k w μ :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hready.1)
  have hXm := hR.1
  have hPath : AEMeasurable Stage.path μ := PathMeasurable.aemeasurable_path hk.1 hready.1
  have hPm : AEMeasurable Stage.path (e.law.map X) := by rw [hmap]; exact hPath
  have hPath' : AEMeasurable (Stage.path ∘ X) e.law := hPm.comp_aemeasurable hXm.aemeasurable
  have hEq : chordal k w = e.law.map (Stage.path ∘ X) := by
    change μ.map Stage.path = _
    rw [← hmap,AEMeasurable.map_map_of_aemeasurable hPm hXm.aemeasurable]
  have hevent : ∀ᵐ ω ∂e.law, N2_4Land.landM x hx (X ω) ∈ L → (X ω).path ∈ A := by
    have hvisit0 := ae_reference_first_visit (r := r) hk hx
    change Filter.Eventually _ (ae μ) at hvisit0
    rw [← hmap] at hvisit0
    have hvisit := ae_of_ae_map hXa hvisit0
    filter_upwards [N2_4Swallow.ae_mem_of_runs hk.1 hx hr.2 hR,N9_2Flow.ae_driver hR,hvisit] with ω hG hd hv hyL
    let a := X ω
    let τ := (N2_7Life.sig x hx a.W).toNNReal
    have hfacts := N2_4Swallow.facts_of_mem hx hG
    have he : a.η τ = (N2_4Land.landM x hx a : ℂ) := by
      apply Complex.ext
      · have hηc : Continuous a.η := of_decide_eq_true hG.2.1
        simp [N2_4Land.landM,N2_4Land.etaC,hηc,τ]
      · exact hfacts.2.2
    have hy0 : N2_4Land.landM x hx a ≠ 0 := (hx.trans (hJx (hLJ hyL))).ne'
    have hH (t : ℝ≥0) (ht : 0 < t) (htτ : t < τ) : pt (a.η t) ∈ half :=
      N17_2Chart.mem_half.2 (hv hd.1 hd.2.1 hd.2.2 τ hfacts.2.1 t ht htτ)
    have hdirect := direct_landing_path (J := L) (T := univ) (U := ∅) hd.1 hyL hy0 he
      (fun _ _ => mem_univ _) hH
    exact clq_of (image_mono Ioo_subset_Icc_self) subset_rfl subset_rfl isOpen_empty hdirect
  refine ⟨A,hAm,hA,?_⟩
  rw [hEq,Measure.map_apply_of_aemeasurable hPath' hAm]
  have hsub : (fun ω => N2_4Land.landM x hx (X ω)) ⁻¹' L ≤ᵐ[e.law] (Stage.path ∘ X) ⁻¹' A :=
    hevent
  have hpos' : 0 < e.law ((fun ω => N2_4Land.landM x hx (X ω)) ⁻¹' L) := by
    change 0 < μ (N2_4Land.landM x hx ⁻¹' L) at hpos
    rw [← hmap,Measure.map_apply hXm ((N2_4Land.measurable_landM x hx) isOpen_Ioo.measurableSet)] at hpos
    exact hpos
  exact hpos'.trans_le (measure_mono_ae hsub)

end IGBlueprint.Lib.N5_4
