import IGBlueprint.Lib.N53_1FinWBnd

/-!
# Node 53.1, landing of the arms: the exit from the lens

A path between two walls which starts in a lens with compact closure and is unbounded leaves the closure of the lens first at a common point of the
two walls (`exists_exit`). From there on it runs along its own wall (`Wlk.land`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N40_4Fin (LineP)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {k : ℝ} {a b : Passage} {e : Side} {z f : ℝ → ℂ} {s t : ℝ}

/-- **A lens near a point of one wall.** Near a point `x` of the open set `A` the closed side of the line is in the closure of the component. -/
theorem half_near (hf : ProperLine f) (e : Side) {A U : Set ℂ} (hA : IsOpen A) (hU : IsComp (A ∩ sd1 f e) U) {x : ℂ} (hx : x ∈ A)
    (hxU : x ∈ closure U) : ∀ᶠ y in 𝓝 x, y ∈ closure (sd1 f e) → y ∈ closure U := by
  obtain ⟨G, hG⟩ := N29_13Fin.exists_str hf (pair_sd f e)
  obtain ⟨h1, h2, h3, -⟩ := (pair_sd f e).props hf
  obtain ⟨u, -, rfl⟩ := hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hA.preimage G.symm.continuous) (G x) (by show G.symm (G x) ∈ A; rwa [G.symm_apply_apply])
  have hN : G ⁻¹' ball (G x) r ∈ 𝓝 x := G.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcv : Convex ℝ {w : ℂ | 0 < w.im} := convex_halfSpace_im_gt 0
  set B := G.symm '' (ball (G x) r ∩ {w | 0 < w.im}) with hB
  have hBp : IsPreconnected B := (((convex_ball _ _).inter hcv).isPreconnected).image _ G.symm.continuous.continuousOn
  have hBs : B ⊆ A ∩ sd1 f e := by
    rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨hball hw, (hG _).1.2 (by rw [G.apply_symm_apply]; exact hw')⟩
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.1 hxU _ hN
  have hyB : y ∈ B := ⟨G y, ⟨hy, (hG y).1.1 (connectedComponentIn_subset _ _ hyU).2⟩, G.symm_apply_apply y⟩
  have hBU : B ⊆ connectedComponentIn (A ∩ sd1 f e) u := by
    rw [connectedComponentIn_eq hyU]
    exact hBp.subset_connectedComponentIn hyB hBs
  filter_upwards [hN] with y hy hyc
  refine closure_mono hBU ?_
  have h4 : y ∈ closure (G ⁻¹' ball (G x) r ∩ sd1 f e) := (isOpen_ball.preimage G.continuous).inter_closure ⟨hy, hyc⟩
  refine closure_mono ?_ h4
  rintro w ⟨hw, hw'⟩
  exact ⟨G w, ⟨hw, (hG w).1.1 hw'⟩, G.symm_apply_apply w⟩

/-- **The exit.** -/
theorem exists_exit (hB : Bdp a.pos b.pos e) (hz : Continuous z) {u₀ : ℂ} (hu : u₀ ∈ sd1 a.pos e ∩ sd1 b.pos e.opp) (h0 : Tendsto z atBot (𝓝 u₀))
    (h1 : ∀ t, z t ∈ closure (sd1 a.pos e)) (h2 : ∀ t, z t ∈ closure (sd1 b.pos e.opp))
    (hK : ∀ U, IsComp (sd1 a.pos e ∩ sd1 b.pos e.opp) U → IsCompact (closure U))
    (unb : ∀ τ K, IsCompact K → ∃ t ≥ τ, z t ∉ K) : ∃ t, z t ∈ range a.pos ∧ z t ∈ range b.pos := by
  obtain ⟨oa, -, -, ca⟩ := (pair_sd a.pos e).props hB.lf
  obtain ⟨ob', ob, -, cb⟩ := (pair_sd b.pos e).props hB.lg
  set U := connectedComponentIn (sd1 a.pos e ∩ sd1 b.pos e.opp) u₀ with hUdef
  have hU : IsComp (sd1 a.pos e ∩ sd1 b.pos e.opp) U := ⟨u₀, hu, rfl⟩
  have hU' : IsComp (sd1 b.pos e.opp ∩ sd1 a.pos e) U := by rw [inter_comm]; exact hU
  have hUo : IsOpen U := (oa.inter ob).connectedComponentIn
  let T : Set ℝ := {t | z t ∉ closure U}
  have hTo : IsOpen T := (isClosed_closure.preimage hz).isOpen_compl
  obtain ⟨t₁, -, ht₁⟩ := unb 0 _ (hK U hU)
  have hTn : T.Nonempty := ⟨t₁, ht₁⟩
  obtain ⟨m, hm⟩ := eventually_atBot.1 (h0.eventually (hUo.mem_nhds (mem_connectedComponentIn hu)))
  have hTb : BddBelow T := ⟨m, fun t ht => not_lt.1 fun h => ht (subset_closure (hm t h.le))⟩
  have hT0 : sInf T ∉ T := fun h => by
    obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 hTo _ h
    have := csInf_le hTb (h3 (show sInf T - r / 2 ∈ ball (sInf T) r by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  have hx : z (sInf T) ∈ closure U := not_not.1 hT0
  have hcl : sInf T ∈ closure T := csInf_mem_closure hTn hTb
  have key : ¬ ∀ᶠ y in 𝓝 (z (sInf T)), y ∈ closure (sd1 a.pos e) → y ∈ closure (sd1 b.pos e.opp) → y ∈ closure U := fun h => by
    obtain ⟨t, ht, ht'⟩ := mem_closure_iff_nhds.1 hcl _ (hz.continuousAt.eventually h)
    exact ht' (ht (h1 t) (h2 t))
  refine ⟨sInf T, by_contra fun h => key ?_, by_contra fun h => key ?_⟩
  · have h3 : z (sInf T) ∈ sd1 a.pos e := by
      by_contra h4
      have h5 : z (sInf T) ∈ sd1 a.pos e ∪ sd1 a.pos e.opp := ca ▸ h
      exact not_opp hB.lf (h1 _) (h5.resolve_left h4)
    filter_upwards [half_near hB.lg e.opp oa hU h3 hx] with y hy _ using hy
  · have h3 : z (sInf T) ∈ sd1 b.pos e.opp := by
      by_contra h4
      have h5 : z (sInf T) ∈ sd1 b.pos e ∪ sd1 b.pos e.opp := cb ▸ h
      have h6 := not_opp hB.lg (h2 (sInf T))
      rw [opp_opp] at h6
      exact h6 (h5.resolve_right h4)
    filter_upwards [half_near hB.lf e ob hU' h3 hx] with y hy h7 _ using hy h7

/-- A path which follows a line and is unbounded runs to its end. -/
theorem tl_of_fol (hf : ProperLine f) {σ : ℝ → ℝ} (h : ∀ B, Fol z f t B σ) (unb : ∀ τ K, IsCompact K → ∃ t ≥ τ, z t ∉ K) :
    Tl z f t σ := by
  have hm : StrictMonoOn σ (Ici t) := fun x hx y hy hxy => (h y).mono ⟨hx, hxy.le⟩ ⟨hy, le_rfl⟩ hxy
  have he : ∀ s ≥ t, z s = f (σ s) := fun s hs => ((h s).pos s ⟨hs, le_rfl⟩).symm
  refine ⟨fun x hx => ?_, hm, ?_, he⟩
  · have h1 := (h (x + 1)).cont x ⟨hx, by linarith⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show x < x + 1 by linarith))] with r h2 h3 using ⟨h2, le_of_lt h3⟩
  · refine tendsto_atTop.2 fun M => ?_
    obtain ⟨r, hr, h1⟩ := unb t (f '' Icc (σ t) M) (isCompact_Icc.image hf.cont)
    have h2 : M < σ r := by
      by_contra h3
      exact h1 ⟨σ r, ⟨hm.monotoneOn self_mem_Ici hr hr, not_lt.1 h3⟩, (he r hr).symm⟩
    filter_upwards [eventually_ge_atTop r] with y hy
    exact h2.le.trans (hm.monotoneOn hr (le_trans hr hy) hy)

/-- **The landing.** -/
theorem Wlk.land (W : Wlk k a b e z) {u₀ : ℂ} (hu : u₀ ∈ sd1 a.pos e ∩ sd1 b.pos e.opp) (h0 : Tendsto z atBot (𝓝 u₀))
    (hK : ∀ U, IsComp (sd1 a.pos e ∩ sd1 b.pos e.opp) U → IsCompact (closure U))
    (unb : ∀ τ K, IsCompact K → ∃ t ≥ τ, z t ∉ K) : ∃ t σ, Tl z a.pos t σ := by
  have h1 := W.own hu.1 h0
  have h2 := W.oth hu.2 h0
  obtain ⟨t, ⟨s, hs⟩, s', hs'⟩ := exists_exit W.bd W.cont hu h0 h1 h2 hK unb
  obtain ⟨c, v, pc, ho, ho', hv, hg, ra, rb⟩ := W.jt t
  have hla : ∀ q, LocArc z q := locArc_of_ex W.cont W.arc
  have hside : ∀ᶠ u in 𝓝[<] t, z u ∈ closure (sd1 a.pos e) ∧ z u ∈ closure (sd1 b.pos e.opp) ∧ z u ≠ z t := by
    obtain ⟨d, hd, -, hi⟩ := hla t
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show t - d < t by linarith))] with u h3 h4
    have h3 : u < t := h3
    have h4 : t - d < u := h4
    exact ⟨h1 u, h2 u, fun h => h3.ne (hi ⟨h4.le, by linarith⟩ ⟨by linarith, by linarith⟩ h)⟩
  have hco := corner W.flow W.la W.lb W.cont hs hs' W.bd hside hg pc hv ho ho' (ra s hs) (rb s' hs')
  have hf := W.la.line
  have h3 : Co z a.pos t s := (Co.log hf.cont.continuousAt W.cont.continuousAt hs hco).symm
  have hl : ∀ q, LocArc a.pos q := fun q => ⟨1, one_pos, hf.cont.continuousOn, hf.inj.injOn⟩
  have hnl : ∀ q : ℂ, ¬ Tendsto a.pos atTop (𝓝 q) := fun q hq =>
    not_tendsto_nhds_of_tendsto_atTop hf.hi q.re ((Complex.continuous_re.tendsto q).comp hq)
  obtain ⟨σ, -, hσ⟩ := fol_all hl fun B => follow (B := B) W.cont.continuousOn hf.cont (fun q _ => hl q) (fun q _ => hnl _)
    (fun α _ β _ hab hrev => (Co.log hf.cont.continuousAt W.cont.continuousAt hab.symm ((W.cr hab.symm).keep (Co.exp hrev.symm))).symm) h3
  exact ⟨t, σ, tl_of_fol hf hσ unb⟩

end IGBlueprint.Lib.N53_1Fin
