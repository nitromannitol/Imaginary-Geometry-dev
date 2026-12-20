import IGBlueprint.Lib.N2_4DistanceBound
import IGBlueprint.Lib.N2_4Gap
import InteractingSLE.Spec.ZhanGT4.CrosscutRestart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_4

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_4Gap
open InteractingSLE InteractingSLE.MartChar.RealFlow

/-- The slope of the driver and the original passive flow supply the two gap equations.
The state stays bounded on the entire interval leading up to contact. -/
theorem gapPathBefore_of_driver {q ρ x y : ℝ} (hxy : x < y)
    {W V B : ℝ≥0 → ℝ} {τ : ℝ≥0} (hτ : 0 < τ) (hWc : Continuous W) (hVc : Continuous V)
    (hBc : Continuous B) (hW0 : W 0 = 0) (hV0 : V 0 = x)
    (hpos : ∀ t : ℝ≥0, t < τ → W t < V t)
    (hW : ∀ t : ℝ≥0, t < τ → W t = √q * B t +
      ∫ s in (0 : ℝ)..t, ρ / (W s.toNNReal - V s.toNNReal))
    (hV : ∀ t : ℝ≥0, t < τ → V t = x + ∫ s in (0 : ℝ)..t, 2 / gapF V W s) :
    let u := gapF V W
    let v := cflow (fun s : ℝ => W s.toNNReal) y
    GapPathBefore (Real.sqrt q) ρ x y B u v τ ∧
      ∃ R : ℝ, ∀ t : ℝ≥0, t < τ → ‖liftGaps (√q) (B t) (u t) (v t)‖ ≤ R := by
  dsimp only
  let w (s : ℝ) := W s.toNNReal
  let u := gapF V W
  let v := cflow w y
  have hwc : Continuous w := hWc.comp continuous_real_toNNReal
  have huc : Continuous u := N2_7Life.continuous_gapF hVc hWc
  have hxsol (t : ℝ) (ht : t ∈ Ico (0 : ℝ) τ) : IsPosSol w x t u :=
    posFlow_before hVc hWc hpos hV ht.2
  have hxalive (t : ℝ) (ht : t ∈ Ico (0 : ℝ) τ) : Alive w x t := ⟨u, hxsol t ht⟩
  have hysol (t : ℝ) (ht : t ∈ Ico (0 : ℝ) τ) : IsPosSol w y t v :=
    ((hxalive t ht).of_le hwc hxy.le ht.1).isPosSol hwc
  have hu_match (t : ℝ) (ht : t ∈ Ico (0 : ℝ) τ) : cflow w x t = u t :=
    cflow_eq_of_isPosSol hwc (hxsol t ht) ⟨ht.1, le_rfl⟩
  have hdiff (t : ℝ) (ht : t ∈ Ico (0 : ℝ) τ) : u t < v t ∧ v t - u t ≤ y - x := by
    have hle := cflow_lt_and_sub_le hwc (hxalive t ht) hxy ht.1 ⟨ht.1, le_rfl⟩
    rw [hu_match t ht] at hle
    exact hle
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hv₀ : v 0 = y := by
    have h := ((hysol 0 ⟨le_rfl, hτ'⟩).2 0 ⟨le_rfl, le_rfl⟩).2
    simpa [w, hW0] using h
  have hvcont : ContinuousOn v (Ico 0 τ) := by
    intro t ht
    obtain ⟨s, hts, hsτ⟩ := exists_between ht.2
    have hmem : Icc (0 : ℝ) s ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hts))
    have htcont : ContinuousWithinAt v (Icc 0 s) t :=
      (hysol s ⟨ht.1.trans hts.le, hsτ⟩).1.continuousWithinAt ⟨ht.1, hts.le⟩
    exact (htcont.mono_of_mem_nhdsWithin hmem).mono Ico_subset_Ici_self
  refine ⟨⟨hτ, by simp [u, gapF, hW0, hV0], hv₀, huc.continuousOn, hvcont,
    fun t ht => ⟨((hxsol t ht).2 t ⟨ht.1, le_rfl⟩).1, (hdiff t ht).1⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    have htn : t.toNNReal < τ := (Real.toNNReal_lt_iff_lt_coe ht.1).2 ht.2
    have heq := N2_4Meet.gap_eq (hW _ htn) (hV _ htn)
    rw [Real.coe_toNNReal _ ht.1] at heq
    change u t + √q * B t.toNNReal - x =
      ∫ s in (0 : ℝ)..t, (2 + ρ) / (V s.toNNReal - W s.toNNReal)
    change u t = x - √q * B t.toNNReal + _ at heq
    linarith
  · intro t ht
    have htn : t.toNNReal < τ := (Real.toNNReal_lt_iff_lt_coe ht.1).2 ht.2
    have hweq := hW _ htn
    rw [Real.coe_toNNReal _ ht.1] at hweq
    have hflow := ((hysol t ht).2 t ⟨ht.1, le_rfl⟩).2
    change v t = y - W t.toNNReal + ∫ s in (0 : ℝ)..t, 2 / v s at hflow
    have hscaled : (∫ s in (0 : ℝ)..t, ρ / u s) =
        -(∫ s in (0 : ℝ)..t, ρ / (W s.toNNReal - V s.toNNReal)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [show W s.toNNReal - V s.toNNReal = -u s by unfold u gapF; ring,div_neg,neg_neg]
    rw [hscaled]
    linarith
  · let F (p : ℝ≥0 × ℝ) :=
      liftGaps (Real.sqrt q) (B p.1) (u p.1) (u p.1 + p.2)
    have hcu : Continuous fun t : ℝ≥0 => u t := huc.comp NNReal.continuous_coe
    have hcF : Continuous F := (continuous_liftGaps _).comp
      ((hBc.comp continuous_fst).prodMk ((hcu.comp continuous_fst).prodMk
        ((hcu.comp continuous_fst).add continuous_snd)))
    have hk : IsCompact (Icc (0 : ℝ≥0) τ ×ˢ Icc (0 : ℝ) (y - x)) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨R, hR⟩ := hk.exists_bound_of_continuousOn hcF.continuousOn
    refine ⟨R, fun t ht => ?_⟩
    have ht' : (t : ℝ) ∈ Ico (0 : ℝ) τ := ⟨t.2, NNReal.coe_lt_coe.2 ht⟩
    have hD := hdiff t ht'
    have h := hR (t, v t - u t) ⟨⟨zero_le, ht.le⟩, ⟨sub_nonneg.2 hD.1.le, hD.2⟩⟩
    simpa [F, add_sub_cancel] using h

theorem coupledGaps {q ρ x y : ℝ} (hq : 0 < q) (hav : ρ < avoid q) (hx : 0 < x) (hxy : x < y)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    let τ (ω : e.space) : ℝ≥0 := (N2_7Life.sig x hx (X ω).W).toNNReal
    let u (ω : e.space) := gapF ((X ω).V .right 0) (X ω).W
    let v (ω : e.space) := cflow (fun s : ℝ => (X ω).W s.toNNReal) y
    ∃ (G : Filtration ℝ≥0 e.sigma) (B : ℝ≥0 → e.space → ℝ),
      IsFilteredBrownianReal G B e.law ∧ (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, B 0 ω = 0) ∧ (∀ᵐ ω ∂e.law, (X ω).toDrive.contact .right 0 (τ ω)) ∧
      ∀ᵐ ω ∂e.law, GapPathBefore (√q) ρ x y (B · ω) (u ω) (v ω) (τ ω) ∧
      ∃ R : ℝ, ∀ t : ℝ≥0, t < τ ω → ‖liftGaps (√q) (B t ω) (u ω t) (v ω t)‖ ≤ R := by
  dsimp only
  have htip := N2_4Swallow.ae_tip_of_runs hq hx hav hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hgen⟩ := hR
  obtain ⟨B', -, hB'c, hB'0, hB', hBB⟩ :=
    InteractingSLE.ZhanGT4.exists_continuous_version_zero hE.1
  let τ (ω : e.space) : ℝ≥0 := (N2_7Life.sig x hx (X ω).W).toNNReal
  let u (ω : e.space) := gapF ((X ω).V .right 0) (X ω).W
  let v (ω : e.space) := cflow (fun s : ℝ => (X ω).W s.toNNReal) y
  have hc : ∀ᵐ ω ∂e.law, (X ω).toDrive.contact .right 0 (τ ω) := by
    filter_upwards [htip] with ω h
    obtain ⟨-, t, ht, hcontact, -⟩ := h
    simpa only [τ, ht, ENNReal.toNNReal_coe] using hcontact
  have hpaths : ∀ᵐ ω ∂e.law, GapPathBefore (√q) ρ x y (B' · ω) (u ω) (v ω) (τ ω) ∧
      ∃ R : ℝ, ∀ t : ℝ≥0, t < τ ω → ‖liftGaps (√q) (B' t ω) (u ω t) (v ω t)‖ ≤ R := by
    filter_upwards [hE.2.2.2.2, hgen, hc, hBB] with ω hp hfg hcon hbold
    obtain ⟨hlife, htouch, hbefore⟩ := hcon
    obtain ⟨hW0, -, hV0, -, -, -, -, -, hle, -, -, -, hWeq, -, hVeq, -⟩ := hp
    change (X ω).W 0 = 0 at hW0
    let i₀ : Fin (w1 x ρ).right.length := ⟨0, by simp [w1]⟩
    have hv₀ : (X ω).V .right 0 0 = x := hV0 i₀
    have hτpos : 0 < τ ω := by
      by_contra! hnon
      have hzero : τ ω = 0 := le_antisymm hnon zero_le
      rw [hzero, hv₀, hW0] at htouch
      exact hx.ne' htouch
    have hlt (t : ℝ≥0) (ht : t < τ ω) : (t : ℝ≥0∞) < (X ω).life :=
      (ENNReal.coe_lt_coe.2 ht).trans_le hlife
    have hpost (t : ℝ≥0) (ht : t < τ ω) : (X ω).W t < (X ω).V .right 0 t :=
      lt_of_le_of_ne (hle t (hlt t ht) i₀) (hbefore t ht).symm
    have hVe (t : ℝ≥0) (ht : t < τ ω) :
        (X ω).V .right 0 t = x + ∫ s in (0 : ℝ)..t, 2 / u ω s :=
      hVeq t (hlt t ht) i₀
    have hWe (t : ℝ≥0) (ht : t < τ ω) :
        (X ω).W t = √q * B' t ω + ∫ s in (0 : ℝ)..t,
          ρ / ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) := by
      have he := hWeq t (hlt t ht)
      change (X ω).W t = √q * B t ω +
        (∑ i : Fin 0, ∫ s in (0 : ℝ)..t,
          (w1 x ρ).ρL i / ((X ω).W s.toNNReal - (X ω).V .left i s.toNNReal)) +
        (∑ i : Fin 1, ∫ s in (0 : ℝ)..t,
          (w1 x ρ).ρR i / ((X ω).W s.toNNReal - (X ω).V .right i s.toNNReal)) at he
      have hρR : (w1 x ρ).ρR (0 : Fin 1) = ρ := rfl
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one,
        hρR, Fin.val_zero, hbold t] using he
    exact gapPathBefore_of_driver hxy hτpos hfg.1.1 (hfg.1.2.1 .right 0)
      (hB'c ω) hW0 hv₀ hpost hWe hVe
  exact ⟨_,B',hB',hB'c,hB'0,hc,hpaths⟩

/-- A fixed passive point beyond the mark is almost surely exposed at first contact. -/
theorem ae_exposed_at_contact {q ρ x y : ℝ} (hq : 0 < q)
    (hcritical : ρ ≤ crit q) (hx : 0 < x) (hxy : x < y)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).toDrive.contact .right 0 t → (X ω).toDrive.exposed y t := by
  have hav := hcritical.trans_lt (N2_7.crit_lt_avoid q)
  have hexposed := ae_exposed_iff_gap hx hR
  let τ (ω : e.space) : ℝ≥0 := (N2_7Life.sig x hx (X ω).W).toNNReal
  let u (ω : e.space) := gapF ((X ω).V .right 0) (X ω).W
  let v (ω : e.space) := cflow (fun s : ℝ => (X ω).W s.toNNReal) y
  obtain ⟨_,B',hB',hB'c,hB'0,hc,hpaths⟩ := coupledGaps hq hav hx hxy hR
  have hgap := ae_distance_bounded hB' hB'c hB'0 hq (Real.sq_sqrt hq.le) hx hxy
    hcritical (hpaths.mono fun _ h => h.1) (hpaths.mono fun _ h => h.2)
  filter_upwards [hgap, hc, hexposed] with ω ⟨d, hd, hgap⟩ hcc hI
  intro t ht
  have htτ := N2_4Swallow.contact_unique ht hcc
  subst t
  refine (hI _ hcc y hxy).2 ⟨d, hd, fun s hs => ?_⟩
  have h := hgap s hs
  change d ≤ cflow (fun z : ℝ => (X ω).W z.toNNReal) y s -
    ((X ω).V .right 0 (s : ℝ).toNNReal - (X ω).W (s : ℝ).toNNReal) at h
  rw [Real.toNNReal_coe] at h
  show d ≤ (X ω).W (s : ℝ).toNNReal +
    cflow (fun z : ℝ => (X ω).W z.toNNReal) y s - (X ω).V .right 0 s
  rw [Real.toNNReal_coe]
  linarith

/-- A single event of full measure gives exposure of every rational passive point. -/
theorem ae_rat_exposed_general {q ρ x : ℝ} (hq : 0 < q)
    (hcritical : ρ ≤ crit q) (hx : 0 < x) {e : Experiment} {X : e.space → Stage}
    (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).toDrive.contact .right 0 t →
      ∀ y : ℚ, x < (y : ℝ) → (X ω).toDrive.exposed (y : ℝ) t := by
  have h (y : ℚ) : ∀ᵐ ω ∂e.law, x < (y : ℝ) → ∀ t : ℝ≥0,
      (X ω).toDrive.contact .right 0 t → (X ω).toDrive.exposed (y : ℝ) t := by
    by_cases hy : x < (y : ℝ)
    · exact (ae_exposed_at_contact hq hcritical hx hy hR).mono fun _ ho _ => ho
    · exact .of_forall fun _ hxy => (hy hxy).elim
  exact (ae_all_iff.2 h).mono fun _ ho t ht y hy => ho y hy t ht

theorem ae_rat_exposed_at_contact {q ρ x : ℝ} (hq : 0 < q) (_hρ : -2 < ρ)
    (hcritical : ρ ≤ crit q) (hx : 0 < x) {e : Experiment} {X : e.space → Stage}
    (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).toDrive.contact .right 0 t →
      ∀ y : ℚ, x < (y : ℝ) → (X ω).toDrive.exposed (y : ℝ) t :=
  ae_rat_exposed_general hq hcritical hx hR

end IGBlueprint.Lib.N2_4
