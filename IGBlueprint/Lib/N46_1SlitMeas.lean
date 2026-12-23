import IGBlueprint.Lib.N46_1EndChart
import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.N27_1_HalfFiber
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N34_3_LensShift

/-!
# The slit chart is measurable in the curve

`measurable_slitChart`: along any measurable family of simple curves which miss the pole, the value
of `Curve.slitChart` at a fixed point of the closed half plane is measurable. The two tips of a
simple arc have one preimage each (27.1), so the chart is the only one with its normalization.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Slit slit_spec pt_val contAt_value pt_mem_closure)
open IGBlueprint.Lib.SphereTopology (toPole toPole_apply_pt toPole_self invert_pt_of_ne)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H)

local notation "I" => unitInterval

/-- The inverse of `x ↦ 1 / (x - s)`. -/
private def tinv (p : ℂ × ℂ) : Sph := if p.2 = 0 then pole else pt (p.1 + p.2⁻¹)

private theorem toPole_pole (s : ℂ) : toPole s pole = pt 0 := rfl

private theorem toPole_tinv (s w : ℂ) : toPole s (tinv (s, w)) = pt w := by
  unfold tinv
  split_ifs with h
  · simp only at h
    rw [h, toPole_pole]
  · simp only at h ⊢
    rw [toPole_apply_pt, add_sub_cancel_left, invert_pt_of_ne (inv_ne_zero h), inv_inv]

private theorem continuous_tinv : Continuous tinv := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p.2 0 with h0 | h0
  · have e : tinv p = pole := if_pos h0
    rw [ContinuousAt, e]
    refine (OnePoint.hasBasis_nhds_infty (X := ℂ)).tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.exists_norm_le
    set M : ℝ := |R| + ‖p.1‖ + 2 with hM
    have hM0 : 0 < M := by positivity
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.1‖ < ‖p.1‖ + 1 :=
      (continuous_fst.norm.tendsto p).eventually_lt_const (by linarith)
    have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.2‖ < M⁻¹ :=
      (continuous_snd.norm.tendsto p).eventually_lt_const (by rw [h0, norm_zero]; positivity)
    filter_upwards [h1, h2] with q hq1 hq2
    unfold tinv
    split_ifs with hq
    · exact Or.inr rfl
    · refine Or.inl ⟨_, fun hK' => ?_, rfl⟩
      have h3 := hR _ hK'
      have h4 : M < ‖q.2⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ hM0 (norm_pos_iff.2 hq)).2 hq2
      have h5 := norm_sub_norm_le (q.2⁻¹) (-q.1)
      rw [norm_neg, sub_neg_eq_add, add_comm (q.2⁻¹)] at h5
      linarith [le_abs_self R]
  · have h : ∀ᶠ q : ℂ × ℂ in 𝓝 p, tinv q = pt (q.1 + q.2⁻¹) := by
      filter_upwards [continuous_snd.continuousAt.eventually_ne h0] with q hq
      exact if_neg hq
    refine ContinuousAt.congr ?_ (EventuallyEq.symm h)
    exact OnePoint.continuous_coe.continuousAt.comp
      (continuous_fst.continuousAt.add (continuous_snd.continuousAt.inv₀ h0))

private theorem tendsto_of_fiber {f : SphereMap} (hc : ContinuousOn f (closure half))
    {x : ℕ → Sph} {p : Sph} (hx : ∀ n, x n ∈ closure half) (hp : p ∈ closure half)
    (hfib : ∀ q ∈ closure half, f q = f p → q = p)
    (h : Tendsto (fun n => f (x n)) atTop (𝓝 (f p))) : Tendsto x atTop (𝓝 p) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hx) fun q hq hcl => ?_
  refine hfib q hq ?_
  have hne : (𝓝 q ⊓ map x atTop).NeBot := hcl
  have h1 : Tendsto f (𝓝 q ⊓ map x atTop) (𝓝 (f q)) := by
    refine (hc q hq).mono_left (le_inf inf_le_left (le_principal_iff.2 ?_))
    exact mem_inf_of_right (mem_map.2 (Eventually.of_forall hx))
  have h2 : Tendsto f (𝓝 q ⊓ map x atTop) (𝓝 (f p)) :=
    (tendsto_map'_iff.2 h).mono_left inf_le_right
  exact tendsto_nhds_unique h1 h2

private theorem trace_eq_range_rep (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by unfold Curve.run; rw [dif_pos ht]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, dif_pos t.2⟩

/-- The domain of a good curve, seen from its start. -/
private def slitDom (c : Curve) : Set ℂ := {w | tinv (value c.start, w) ∉ c.trace}

/-- The chart of a good curve, seen from its start. -/
private def slitH (c : Curve) (z : ℂ) : ℂ := value (toPole (value c.start) (c.slitChart (pt z)))

private theorem slit_ends {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) :
    IsOpen (slitDom c) ∧ IsConnected (slitDom c) ∧ IsSimplyConnected (slitDom c) ∧
      slitDom c ≠ univ ∧ (0 : ℂ) ∈ slitDom c ∧
      (∀ z ∈ H, c.slitChart (pt z) = tinv (value c.start, slitH c z)) ∧
      EndChart (slitDom c) 0 (fun w => (1 + ‖w‖)⁻¹)
        (fun w => dist w (value c.finish - value c.start)⁻¹) (slitH c) := by
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hf := slit_spec hs hp
  set f := c.slitChart with hfdef
  set s : ℂ := value c.start with hsdef
  set e : ℂ := value c.finish with hedef
  have hst : c.start ∈ c.trace := ⟨0, h0I, rfl⟩
  have hfi : c.finish ∈ c.trace := ⟨1, h1I, rfl⟩
  have hs' : pt s = c.start := pt_val fun h => hp (h ▸ hst)
  have he' : pt e = c.finish := pt_val fun h => hp (h ▸ hfi)
  have hes : e - s ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have : c.finish = c.start := by rw [← he', ← hs', h]
    exact one_ne_zero (hs h1I h0I this)
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩ := hf.1
  have hmem : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem pt hz
  -- the identity between `f` and the chart seen from the start
  have hid : ∀ x : Sph, f x ≠ c.start → tinv (s, value (toPole s (f x))) = f x := by
    intro x hx
    have h1 : toPole s (f x) ≠ pole := fun h => hx (by
      rw [← hs']
      exact (toPole s).injective (h.trans (toPole_self s).symm))
    refine (toPole s).injective ?_
    rw [toPole_tinv, pt_val h1]
  have hne : ∀ z ∈ H, f (pt z) ≠ c.start := fun z hz h => hbij.mapsTo (hmem z hz) (h ▸ hst)
  have hfz : ∀ z ∈ H, f (pt z) = tinv (s, slitH c z) := fun z hz => (hid _ (hne z hz)).symm
  have hmaps : MapsTo (slitH c) H (slitDom c) := by
    intro z hz
    show tinv (s, slitH c z) ∉ c.trace
    rw [← hfz z hz]
    exact hbij.mapsTo (hmem z hz)
  have hinj : InjOn (slitH c) H := by
    intro z hz w hw h
    refine OnePoint.coe_injective (hbij.injOn (hmem z hz) (hmem w hw) ?_)
    show f (pt z) = f (pt w)
    rw [hfz z hz, hfz w hw, h]
  have hsurj : SurjOn (slitH c) H (slitDom c) := by
    intro w hw
    obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := hbij.surjOn (show tinv (s, w) ∈ c.traceᶜ from hw)
    refine ⟨z, hz, ?_⟩
    show value (toPole s (f (pt z))) = w
    have hx' : f (pt z) = tinv (s, w) := hx
    rw [hx', toPole_tinv]
    rfl
  have hfpt : ∀ z ∈ H, ContinuousAt (fun w : ℂ => f (pt w)) z := by
    intro z hz
    have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have h : ContinuousOn (fun w : ℂ => f (pt w)) H :=
      hcont.comp OnePoint.continuous_coe.continuousOn fun w hw => subset_closure (hmem w hw)
    exact h.continuousAt (ho.mem_nhds hz)
  have hHc : ∀ z ∈ H, ContinuousAt (slitH c) z := by
    intro z hz
    have h1 : toPole s (f (pt z)) ≠ pole := fun h => hne z hz (by
      rw [← hs']
      exact (toPole s).injective (h.trans (toPole_self s).symm))
    have h2 : ContinuousAt (fun w : ℂ => toPole s (f (pt w))) z :=
      (toPole s).continuous.continuousAt.comp (hfpt z hz)
    exact ContinuousAt.comp (g := value) (f := fun w : ℂ => toPole s (f (pt w))) (contAt_value h1) h2
  have hfin : ∀ z ∈ H, f (pt z) ≠ pole → DifferentiableAt ℂ (slitH c) z := by
    intro z hz hpz
    have hlc : DifferentiableAt ℂ (localCoord f) z := hdiff z (hmem z hz) hpz
    have hv : localCoord f z ≠ s := by
      intro h
      refine hne z hz ?_
      rw [← hs', ← h]
      exact (pt_val hpz).symm
    have hev : slitH c =ᶠ[𝓝 z] fun w => (localCoord f w - s)⁻¹ := by
      have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [ho.mem_nhds hz, (hfpt z hz).eventually_ne hpz] with w hw hwp
      have h1 : f (pt w) = pt (localCoord f w) := (pt_val hwp).symm
      have h2 : localCoord f w - s ≠ 0 := by
        refine sub_ne_zero.2 fun h => hne w hw ?_
        rw [← hs', ← h]
        exact h1
      show value (toPole s (f (pt w))) = _
      rw [h1, toPole_apply_pt, invert_pt_of_ne h2]
      rfl
    exact ((hlc.sub_const s).inv (sub_ne_zero.2 hv)).congr_of_eventuallyEq hev
  have hd : DifferentiableOn ℂ (slitH c) H := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hpz : f (pt z) = pole
    · have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hHc z hz)).differentiableAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz), self_mem_nhdsWithin] with w hw hwz
      refine hfin w hw fun h => hwz ?_
      exact OnePoint.coe_injective (hbij.injOn (hmem w hw) (hmem z hz) (h.trans hpz.symm))
    · exact hfin z hz hpz
  have hconf : IsConformalBijection (slitH c) H (slitDom c) := ⟨hd, hmaps, hinj, hsurj⟩
  -- the domain
  have hUo : IsOpen (slitDom c) := by
    have hcl : IsClosed c.trace := (N74_1Full.isCompact_trace).isClosed
    exact hcl.isOpen_compl.preimage (continuous_tinv.comp (continuous_const.prodMk continuous_id))
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHs : IsSimplyConnected H := by
    have h : ContractibleSpace H :=
      (convex_halfSpace_im_gt (0 : ℝ)).contractibleSpace ⟨Complex.I, by simp⟩
    show SimplyConnectedSpace H
    infer_instance
  have hUc : IsConnected (slitDom c) := by
    have h : slitDom c = slitH c '' H := Subset.antisymm hsurj hmaps.image_subset
    rw [h]
    exact ((convex_halfSpace_im_gt (0 : ℝ)).isConnected ⟨Complex.I, by simp⟩).image _
      hd.continuousOn
  have hUs : IsSimplyConnected (slitDom c) :=
    InteractingSLE.isSimplyConnected_of_isConformalBijection hH hconf hHs
  have huniv : slitDom c ≠ univ := by
    intro h
    have h1 : (e - s)⁻¹ ∈ slitDom c := h ▸ mem_univ _
    refine h1 ?_
    have : tinv (s, (e - s)⁻¹) = c.finish := by
      rw [tinv, if_neg (inv_ne_zero hes), inv_inv, add_sub_cancel, he']
    rwa [this]
  have h00 : (0 : ℂ) ∈ slitDom c := by
    show tinv (s, 0) ∉ c.trace
    rw [tinv, if_pos rfl]
    exact hp
  -- the two tips have one preimage
  have hcl : IsClosed c.trace := (N74_1Full.isCompact_trace).isClosed
  have hu : IsComp c.traceᶜ c.traceᶜ := by
    obtain ⟨z₁, hz₁⟩ := (N74_1Full.isConnected_compl_trace hs).nonempty
    exact ⟨z₁, hz₁,
      ((N74_1Full.isConnected_compl_trace hs).isPreconnected.connectedComponentIn hz₁).symm⟩
  have hcut : ∀ a : ℝ, a ∈ unitInterval → IsConnected (unitInterval \ {a}) →
      IsConnected (c.trace \ {c.run a}) := by
    intro a ha h
    have e1 : c.trace \ {c.run a} = c.run '' (unitInterval \ {a}) := by
      rw [hs.image_sdiff_subset (singleton_subset_iff.2 ha), image_singleton]
      rfl
    rw [e1]
    exact h.image _ (N74_1Full.continuous_run (A := c)).continuousOn
  have hc0 : IsConnected (c.trace \ {c.start}) := by
    refine hcut 0 h0I ?_
    have e1 : unitInterval \ {(0 : ℝ)} = Ioc 0 1 := Icc_sdiff_left
    rw [e1]
    exact isConnected_Ioc zero_lt_one
  have hc1 : IsConnected (c.trace \ {c.finish}) := by
    refine hcut 1 h1I ?_
    have e1 : unitInterval \ {(1 : ℝ)} = Ico 0 1 := Icc_sdiff_right
    rw [e1]
    exact isConnected_Ico zero_lt_one
  have hfib0 := N27_1.HalfFiber hcl hu hf.1 hst hc0
  have hfib1 := N27_1.HalfFiber hcl hu hf.1 hfi hc1
  have hz0 : pt 0 ∈ closure half := pt_mem_closure (le_of_eq Complex.zero_im.symm)
  have hpo : pole ∈ closure half := N34_3.pole_mem_closure_half
  have hinv : ∀ q : ℕ → ℂ, (∀ n, q n ∈ slitDom c) → ∀ n,
      Function.invFunOn (slitH c) H (q n) ∈ H ∧
      f (pt (Function.invFunOn (slitH c) H (q n))) = tinv (s, q n) := by
    intro q hq n
    have h1 := hsurj (hq n)
    have h2 := Function.invFunOn_mem h1
    refine ⟨h2, ?_⟩
    rw [hfz _ h2, Function.invFunOn_eq h1]
  have hptpole : ∀ {x : ℕ → ℂ}, Tendsto (fun n => ‖x n‖) atTop atTop →
      Tendsto (fun n => pt (x n)) atTop (𝓝 pole) := by
    intro x hx
    have h1 : Tendsto x atTop (cocompact ℂ) :=
      (tendsto_norm_atTop_iff_cobounded.1 hx).mono_right (Metric.cobounded_eq_cocompact (α := ℂ)).le
    have h2 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact h2.comp h1
  have hnorm : ∀ {x : ℕ → ℂ}, Tendsto (fun n => pt (x n)) atTop (𝓝 pole) →
      Tendsto (fun n => ‖x n‖) atTop atTop := by
    intro x hx
    refine tendsto_norm_atTop_iff_cobounded.2 ?_
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    have h : comap (fun z : ℂ => pt z) (𝓝 pole) = coclosedCompact ℂ := OnePoint.comap_coe_nhds_infty
    rw [← h]
    exact tendsto_comap_iff.2 hx
  have hseq0 : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have := h.mul_const Complex.I
    rwa [Complex.ofReal_zero, zero_mul] at this
  have hseqH0 : ∀ n : ℕ, ((1 / (n + 1) : ℝ) : ℂ) * Complex.I ∈ H := by
    intro n
    show 0 < (((1 / (n + 1) : ℝ) : ℂ) * Complex.I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]
    positivity
  have hseqH1 : ∀ n : ℕ, ((n + 1 : ℝ) : ℂ) * Complex.I ∈ H := by
    intro n
    show 0 < (((n + 1 : ℝ) : ℂ) * Complex.I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]
    positivity
  have hseq1 : Tendsto (fun n : ℕ => ‖((n + 1 : ℝ) : ℂ) * Complex.I‖) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).congr fun n => ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfseq : ∀ {x : ℕ → ℂ} {p : Sph}, (∀ n, x n ∈ H) → p ∈ closure half →
      Tendsto (fun n => pt (x n)) atTop (𝓝 p) →
      Tendsto (fun n => f (pt (x n))) atTop (𝓝 (f p)) := by
    intro x p hxH hpc ht
    exact (hcont p hpc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => subset_closure (hmem _ (hxH n))⟩)
  have hgauge : ∀ {q : ℕ → ℂ}, Tendsto (fun n => (1 + ‖q n‖)⁻¹) atTop (𝓝 0) ↔
      Tendsto (fun n => ‖q n‖) atTop atTop := by
    intro q
    constructor
    · intro h
      have h1 : Tendsto (fun n => (1 + ‖q n‖)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun n => by
          show (0 : ℝ) < (1 + ‖q n‖)⁻¹
          positivity⟩
      have h2 := tendsto_inv_nhdsGT_zero.comp h1
      refine (tendsto_atTop_add_const_right _ (-1 : ℝ) h2).congr fun n => ?_
      simp only [Function.comp_apply, inv_inv]
      ring
    · intro h
      exact (tendsto_atTop_add_const_left _ (1 : ℝ) h).inv_tendsto_atTop
  refine ⟨hUo, hUc, hUs, huniv, h00, hfz, ?_⟩
  refine
    { conf := hconf
      mark := ?_
      memlo := ?_
      memhi := ?_
      lo := ?_
      hi := ?_ }
  · obtain ⟨z, hz, hn, hz'⟩ := hf.2.2.2
    refine ⟨z, hz, hn, ?_⟩
    show value (toPole s (f (pt z))) = 0
    rw [hz', toPole_pole]
    rfl
  · intro ε hε
    set x : ℕ → ℂ := fun n => ((1 / (n + 1) : ℝ) : ℂ) * Complex.I with hx
    have h1 := hfseq (x := x) hseqH0 hz0 ((OnePoint.continuous_coe.tendsto 0).comp hseq0)
    rw [hf.2.1] at h1
    have h2 : Tendsto (fun n => toPole s (f (pt (x n)))) atTop (𝓝 pole) := by
      have h := ((toPole s).continuous.tendsto c.start).comp h1
      rwa [← hs', toPole_self] at h
    have h3 : Tendsto (fun n => pt (slitH c (x n))) atTop (𝓝 pole) := by
      refine h2.congr fun n => ?_
      refine (pt_val fun h => hne _ (hseqH0 n) ?_).symm
      rw [← hs']
      exact (toPole s).injective (h.trans (toPole_self s).symm)
    have h4 := hgauge.2 (hnorm h3)
    obtain ⟨n, hn⟩ := (h4.eventually_lt_const hε).exists
    exact ⟨_, hmaps (hseqH0 n), hn⟩
  · intro ε hε
    set x : ℕ → ℂ := fun n => ((n + 1 : ℝ) : ℂ) * Complex.I with hx
    have h1 := hfseq (x := x) hseqH1 hpo (hptpole hseq1)
    rw [hf.2.2.1] at h1
    have h2 : Tendsto (fun n => toPole s (f (pt (x n)))) atTop (𝓝 (pt (e - s)⁻¹)) := by
      have h := ((toPole s).continuous.tendsto c.finish).comp h1
      rwa [← he', toPole_apply_pt, invert_pt_of_ne hes] at h
    have h3 : Tendsto (fun n => slitH c (x n)) atTop (𝓝 (e - s)⁻¹) := by
      have hv : Tendsto value (𝓝 (pt (e - s)⁻¹)) (𝓝 (e - s)⁻¹) :=
        (contAt_value (OnePoint.coe_ne_infty _)).tendsto
      exact hv.comp h2
    obtain ⟨n, hn⟩ := ((tendsto_iff_dist_tendsto_zero.1 h3).eventually_lt_const hε).exists
    exact ⟨_, hmaps (hseqH1 n), hn⟩
  · intro q hq ht
    have h1 : Tendsto (fun n => pt (q n)) atTop (𝓝 pole) := hptpole (hgauge.1 ht)
    have h2 : Tendsto (fun n => f (pt (Function.invFunOn (slitH c) H (q n)))) atTop (𝓝 (f (pt 0))) := by
      have h := ((toPole s).symm.continuous.tendsto pole).comp h1
      have e1 : (toPole s).symm pole = f (pt 0) := by
        rw [hf.2.1, ← hs', ← toPole_self s, (toPole s).symm_apply_apply]
      rw [e1] at h
      refine h.congr fun n => ?_
      rw [(hinv q hq n).2]
      refine (toPole s).injective ?_
      rw [toPole_tinv, Function.comp_apply, (toPole s).apply_symm_apply]
    have h3 := tendsto_of_fiber hcont
      (x := fun n => pt (Function.invFunOn (slitH c) H (q n))) (p := pt 0)
      (fun n => subset_closure (hmem _ (hinv q hq n).1)) hz0
      (fun y hy h => hfib0 y hy (pt 0) hz0 (h.trans hf.2.1) hf.2.1) h2
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h3
  · intro q hq ht
    have h1 : Tendsto q atTop (𝓝 (e - s)⁻¹) := tendsto_iff_dist_tendsto_zero.2 ht
    have h2 : Tendsto (fun n => f (pt (Function.invFunOn (slitH c) H (q n)))) atTop (𝓝 (f pole)) := by
      have h := (continuous_tinv.comp (continuous_const.prodMk continuous_id :
        Continuous fun w : ℂ => (s, w))).tendsto (e - s)⁻¹ |>.comp h1
      have e1 : tinv (s, (e - s)⁻¹) = f pole := by
        rw [tinv, if_neg (inv_ne_zero hes), inv_inv, add_sub_cancel, he', hf.2.2.1]
      simp only [Function.comp_apply, id_eq] at h
      rw [e1] at h
      refine h.congr fun n => ?_
      rw [(hinv q hq n).2]
      rfl
    have h3 := tendsto_of_fiber hcont
      (x := fun n => pt (Function.invFunOn (slitH c) H (q n))) (p := pole)
      (fun n => subset_closure (hmem _ (hinv q hq n).1)) hpo
      (fun y hy h => hfib1 y hy pole hpo (h.trans hf.2.2.1) hf.2.2.1) h2
    exact hnorm h3

/-- **The slit chart is measurable in the curve.** -/
theorem measurable_slitChart {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Curve} (hc : Measurable c)
    (hs : ∀ ω, (c ω).Simple) (hp : ∀ ω, pole ∉ (c ω).trace) {z : ℂ} (hz : 0 ≤ z.im) :
    Measurable fun ω => (c ω).slitChart (pt z) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hrep : Measurable fun ω => (c ω).rep := CurveRepMeasurable.measurable_rep.comp hc
  have heval : ∀ u : I, Measurable fun ω => (c ω).rep u := fun u =>
    (continuous_eval_const u).measurable.comp hrep
  have hsm : Measurable fun ω => value (c ω).start := by
    have e : (fun ω => value (c ω).start) = fun ω => value ((c ω).rep ⟨0, h0I⟩) := by
      funext ω
      exact congrArg value (dif_pos h0I)
    rw [e]
    exact N1_1.measurable_value.comp (heval _)
  have hem : Measurable fun ω => value (c ω).finish := by
    have e : (fun ω => value (c ω).finish) = fun ω => value ((c ω).rep ⟨1, h1I⟩) := by
      funext ω
      exact congrArg value (dif_pos h1I)
    rw [e]
    exact N1_1.measurable_value.comp (heval _)
  have hmeas : ∀ (a : ℂ) (r : ℝ), MeasurableSet {ω | closedBall a r ⊆ slitDom (c ω)} := by
    intro a r
    set C : Set ((RawCurve × ℂ) × (I × closedBall a r)) :=
      {x | x.1.1 x.2.1 = tinv (x.1.2, (x.2.2 : ℂ))} with hC
    have hCc : IsClosed C := by
      refine isClosed_eq ?_ (continuous_tinv.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
      exact continuous_eval.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    haveI : CompactSpace (closedBall a r) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall a r)
    have hD : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace _ hCc
    have e : {ω | closedBall a r ⊆ slitDom (c ω)}
        = (fun ω => ((c ω).rep, value (c ω).start)) ⁻¹' (Prod.fst '' C)ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff]
      constructor
      · rintro h ⟨⟨p, ⟨u, w⟩⟩, hx, he⟩
        have hx' : p.1 u = tinv (p.2, (w : ℂ)) := hx
        simp only at he
        rw [he] at hx'
        refine h w.2 ?_
        rw [trace_eq_range_rep]
        exact ⟨u, hx'⟩
      · intro h w hw hmem
        rw [trace_eq_range_rep] at hmem
        obtain ⟨u, hu⟩ := hmem
        exact h ⟨(((c ω).rep, value (c ω).start), (u, ⟨w, hw⟩)), hu, rfl⟩
    rw [e]
    exact (hrep.prodMk hsm) hD.measurableSet.compl
  have hdata := fun ω => slit_ends (hs ω) (hp ω)
  obtain ⟨g, hgm, hg⟩ := exists_measurable_endChart (fun ω => slitDom (c ω)) (fun _ => 0)
    (fun ω => (hdata ω).1) (fun ω => (hdata ω).2.1) (fun ω => (hdata ω).2.2.1)
    (fun ω => (hdata ω).2.2.2.1) measurable_const (fun ω => (hdata ω).2.2.2.2.1) hmeas
    (fun _ w => (1 + ‖w‖)⁻¹) (fun ω w => dist w (value (c ω).finish - value (c ω).start)⁻¹)
    (fun _ => measurable_const)
    (fun w => measurable_const.dist (hem.sub hsm).inv)
    (fun _ => (continuous_const.add continuous_norm).inv₀ fun w => ne_of_gt (show (0 : ℝ) < 1 + ‖w‖ by positivity))
    (fun _ => continuous_id.dist continuous_const)
    (fun _ w => by positivity) (fun _ _ => dist_nonneg)
  have hH : ∀ w ∈ H, Measurable fun ω => (c ω).slitChart (pt w) := by
    intro w hw
    have e : (fun ω => (c ω).slitChart (pt w)) = fun ω => tinv (value (c ω).start, g ω w) := by
      funext ω
      rw [(hdata ω).2.2.2.2.2.1 w hw, hg ω _ (hdata ω).2.2.2.2.2.2 hw]
    rw [e]
    exact continuous_tinv.measurable.comp (hsm.prodMk (hgm w))
  have hsH : ∀ n : ℕ, z + Complex.I / ((n : ℂ) + 1) ∈ H := fun n => by
    show 0 < (z + Complex.I / ((n : ℂ) + 1)).im
    have e : Complex.I / ((n : ℂ) + 1) = ((1 / (n + 1) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => (c ω).slitChart (pt (z + Complex.I / ((n : ℂ) + 1))))
    (fun n => hH _ (hsH n)) (tendsto_pi_nhds.2 fun ω => ?_)
  have hf := (slit_spec (hs ω) (hp ω)).1
  have ht : Tendsto (fun n : ℕ => z + Complex.I / ((n : ℂ) + 1)) atTop (𝓝 z) := by
    have h : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (h.mul_const Complex.I).const_add z
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
    refine h2.congr fun n => ?_
    push_cast; ring
  refine (hf.2 _ (pt_mem_closure hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(OnePoint.continuous_coe.tendsto z).comp ht, Eventually.of_forall fun n => ?_⟩)
  exact subset_closure (mem_image_of_mem pt (hsH n))

end IGBlueprint.Lib.N46_1
