import IGBlueprint.Lib.N79_1ConMeetOld
import IGBlueprint.Lib.N79_1ConChartTurn
import IGBlueprint.Lib.N79_1ConMeetHalf
import IGBlueprint.Lib.N79_1ConEdgeMarks

/-! ## `MeetOn` on the old edge: the deterministic step -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE InteractingSLE.R16
open QuantumZipper.CA (schwarzReflect)
open scoped NNReal ENNReal Real Classical

lemma ptvalue {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

lemma value_pt' (z : ℂ) : value (pt z) = z := rfl

lemma contOn_value {f : ℝ → Sph} {s : Set ℝ} (hf : ContinuousOn f s) (h : ∀ x ∈ s, f x ≠ pole) :
    ContinuousOn (fun x => value (f x)) s := by
  have e : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
  rw [e.continuousOn_iff]
  exact hf.congr fun x hx => ptvalue (h x hx)

/-- A curve which starts at the start of an injective one and stays on it is followed monotonically. -/
lemma arc_corr {X : Type} [TopologicalSpace X] [T2Space X] {f g : ℝ → X} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hfi : InjOn f (Icc a b)) (hg : ContinuousOn g (Icc c d))
    (hgi : InjOn g (Icc c d)) (hsub : ∀ u ∈ Icc c d, g u ∈ f '' Icc a b) (h1 : g c = f a) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc c d) ∧ StrictMonoOn m (Icc c d) ∧ MapsTo m (Icc c d) (Icc a b) ∧
      (∀ u ∈ Icc c d, f (m u) = g u) ∧ m c = a := by
  have hex : ∀ u ∈ Icc c d, ∃ x, x ∈ Icc a b ∧ f x = g u := fun u hu => hsub u hu
  set m : ℝ → ℝ := fun u => Function.invFunOn f (Icc a b) (g u) with hm
  have hmm : MapsTo m (Icc c d) (Icc a b) := fun u hu => Function.invFunOn_mem (hex u hu)
  have hme : ∀ u ∈ Icc c d, f (m u) = g u := fun u hu => Function.invFunOn_eq (hex u hu)
  have hmc : ContinuousOn m (Icc c d) := by
    rw [continuousOn_iff_continuous_restrict]
    let m' : Icc c d → Icc a b := fun u => ⟨m u, hmm u.2⟩
    have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
    have he : IsClosedEmbedding (fun x : Icc a b => f x) :=
      (continuousOn_iff_continuous_restrict.1 hf).isClosedEmbedding
        (fun x y h => Subtype.ext (hfi x.2 y.2 h))
    have hc : Continuous m' := by
      rw [he.isEmbedding.continuous_iff]
      refine (continuousOn_iff_continuous_restrict.1 hg).congr fun u => ?_
      exact (hme u u.2).symm
    exact continuous_subtype_val.comp hc
  have hmi : InjOn m (Icc c d) := fun u hu v hv h => hgi hu hv (by rw [← hme u hu, ← hme v hv, h])
  have hc0 : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hma : m c = a := hfi (hmm hc0) ⟨le_rfl, hab⟩ (by rw [hme c hc0, h1])
  refine ⟨m, hmc, ?_, hmm, hme, hma⟩
  rcases hcd.eq_or_lt with rfl | hlt
  · intro u hu v hv huv
    exact absurd (huv.trans_le (hv.2.trans hu.1)) (lt_irrefl _)
  rcases hmc.strictMonoOn_of_injOn_Icc' hlt.le hmi with h | h
  · exact h
  · have hd0 : d ∈ Icc c d := ⟨hcd, le_rfl⟩
    have := h hc0 hd0 hlt
    rw [hma] at this
    exact absurd ((hmm hd0).1.trans_lt this) (lt_irrefl _)

/-- The edge line of a usual sample, as a function of the time of the sample. -/
lemma edge_rep {p : PairParameters} {J : AnnularCut} {s : Bool} {c ε y : ℝ} {C : Set (Word × (Curve × HField))}
    {X : Fld J.window} {a : Stage} {g : HField} (sa : EdgeSample p J s c ε y C X a g) (hyc : |y - c| < ε) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ unitInterval ∧ StrictMonoOn σ unitInterval ∧ σ 0 = 0 ∧
      (∀ u ∈ unitInterval, ((J.rawLine p s c ε y X).map (fun x => pt (-I * value x))).run u =
        pt (-I * (a.η (σ u).toNNReal - y))) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, ‖a.η (σ u).toNNReal - y + c‖ < ε) ∧
      (∀ t : ℝ≥0, 0 ≤ (a.η t).im) := by
  have hg := sa.usual.gen
  have htop := sa.usual.top
  have hηi : Function.Injective a.η := by
    intro u v h
    exact sa.usual.stage.1 (by simp [htop]) (by simp [htop]) h
  have hftc := N4_3Start.fromTime_continuousOn hg
  have hft : ∀ u : ℝ, u < 1 → a.fromTime u = pt (a.η (u / (1-u)).toNNReal) := fun u hu => by
    simp [Stage.fromTime, hu]
  have hf1 : a.fromTime 1 = pole := N4_5I.fromTime_one htop
  have hdiv : ∀ u v : ℝ, 0 ≤ u → u < v → v < 1 → u / (1-u) < v / (1-v) := by
    intro u v hu huv hv
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hdiv0 : ∀ u : ℝ, u ∈ Ico (0 : ℝ) 1 → 0 ≤ u / (1-u) := fun u hu =>
    div_nonneg hu.1 (by linarith [hu.2])
  -- the values of the path lie in the closed upper half plane
  have him : ∀ t : ℝ≥0, 0 ≤ (a.η t).im := by
    intro t
    have hgood := N4_5I.path_good hg sa.usual.stage htop
    set u : ℝ := (t : ℝ) / (1 + t) with hu
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
    have hu0 : 0 ≤ u := div_nonneg ht0 (by linarith)
    have hut : (u / (1-u)).toNNReal = t := by
      have h1 : (0 : ℝ) < 1 + t := by linarith
      have : u / (1-u) = t := by
        rw [hu]; field_simp; ring
      rw [this, Real.toNNReal_coe]
    have hmem : a.fromTime u ∈ a.path.trace := by
      have h1 : a.path = Curve.ofFun a.fromTime := rfl
      have hinj : InjOn a.fromTime unitInterval := by
        intro x hx z hz h
        rcases lt_or_eq_of_le hx.2 with hx1 | hx1 <;> rcases lt_or_eq_of_le hz.2 with hz1 | hz1
        · rw [hft x hx1, hft z hz1] at h
          have h2 := hηi (OnePoint.coe_injective h)
          have h3 := congrArg (fun w : ℝ≥0 => (w : ℝ)) h2
          simp only [Real.coe_toNNReal _ (hdiv0 x ⟨hx.1, hx1⟩), Real.coe_toNNReal _ (hdiv0 z ⟨hz.1, hz1⟩)] at h3
          rcases lt_trichotomy x z with hh | hh | hh
          · exact absurd h3 (hdiv x z hx.1 hh hz1).ne
          · exact hh
          · exact absurd h3 (hdiv z x hz.1 hh hx1).ne'
        · rw [hft x hx1, hz1, hf1] at h; exact absurd h (OnePoint.coe_ne_infty _)
        · rw [hft z hz1, hx1, hf1] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
        · rw [hx1, hz1]
      obtain ⟨ψ, hψ, hr⟩ := N29_7Fin.run_ofFun hftc hinj
      have hsur : u ∈ ψ '' Icc 0 1 := by
        have h2 := intermediate_value_Icc zero_le_one hψ.cont
        rw [hψ.zero, hψ.one] at h2
        exact h2 ⟨hu0, hu1.le⟩
      obtain ⟨v, hv, hve⟩ := hsur
      exact ⟨v, hv, by rw [h1, hr v hv, hve]⟩
    have hcl : a.fromTime u ∈ closure half := hgood.2.2.2.1 hmem
    rw [hft u hu1, hut] at hcl
    have e : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    have h2 : a.η t ∈ closure QuantumZipper.H := by
      rw [e.closure_eq_preimage_closure_image]
      exact hcl
    have h3 : closure QuantumZipper.H ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
    exact h3 h2
  have hfi : InjOn a.fromTime unitInterval := by
    intro x hx z hz h
    rcases lt_or_eq_of_le hx.2 with hx1 | hx1 <;> rcases lt_or_eq_of_le hz.2 with hz1 | hz1
    · rw [hft x hx1, hft z hz1] at h
      have h2 := hηi (OnePoint.coe_injective h)
      have h3 := congrArg (fun w : ℝ≥0 => (w : ℝ)) h2
      simp only [Real.coe_toNNReal _ (hdiv0 x ⟨hx.1, hx1⟩), Real.coe_toNNReal _ (hdiv0 z ⟨hz.1, hz1⟩)] at h3
      rcases lt_trichotomy x z with hh | hh | hh
      · exact absurd h3 (hdiv x z hx.1 hh hz1).ne
      · exact hh
      · exact absurd h3 (hdiv z x hz.1 hh hx1).ne'
    · rw [hft x hx1, hz1, hf1] at h; exact absurd h (OnePoint.coe_ne_infty _)
    · rw [hft z hz1, hx1, hf1] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [hx1, hz1]
  -- the path moved to the root
  have htr : Continuous (translate ((-y : ℝ) : ℂ)) := (Homeomorph.addRight ((-y : ℝ) : ℂ)).onePointCongr.continuous
  set d : ℝ → Sph := fun u => translate ((-y : ℝ) : ℂ) (a.fromTime u) with hd
  have hdc : ContinuousOn d unitInterval := htr.comp_continuousOn hftc
  have hdi : InjOn d unitInterval := fun x hx z hz h =>
    hfi hx hz ((Homeomorph.addRight ((-y : ℝ) : ℂ)).onePointCongr.injective h)
  obtain ⟨ψ, hψ, hr⟩ := N29_7Fin.run_ofFun hdc hdi
  have hc : a.path.map (translate ((-y : ℝ) : ℂ)) = Curve.ofFun d := N5_2.map_ofFun hftc htr
  set cc : Curve := a.path.map (translate ((-y : ℝ) : ℂ)) with hcc
  have hcr : ∀ u ∈ unitInterval, cc.run u = d (ψ u) := fun u hu => by rw [hc]; exact hr u hu
  set K : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ with hK
  set τ := cc.firstTime K with hτ
  have hbdd : BddBelow (insert 1 {t ∈ unitInterval | cc.run t ∈ K}) := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  have hτ1 : τ ≤ 1 := csInf_le hbdd (mem_insert _ _)
  have hτ0' : 0 ≤ τ := le_csInf ⟨1, mem_insert _ _⟩ fun x hx => by
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  have hin : ∀ t ∈ unitInterval, t < τ → cc.run t ∈ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε} := by
    intro t ht htτ
    by_contra h
    exact (not_le.2 htτ) (csInf_le hbdd (mem_insert_of_mem _ ⟨ht, h⟩))
  have hψlt : ∀ u ∈ unitInterval, u < 1 → ψ u < 1 := fun u hu h => by
    have := hψ.mono hu ⟨zero_le_one, le_rfl⟩ h
    rwa [hψ.one] at this
  have hψ0 : ∀ u ∈ unitInterval, 0 ≤ ψ u := fun u hu => by
    have := hψ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1
    rwa [hψ.zero] at this
  have hψ1 : ∀ u ∈ unitInterval, ψ u ≤ 1 := fun u hu => by
    have := hψ.mono.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
    rwa [hψ.one] at this
  have hval : ∀ u ∈ unitInterval, u < 1 →
      cc.run u = pt (a.η (ψ u / (1 - ψ u)).toNNReal - y) := by
    intro u hu h
    rw [hcr u hu, hd]
    show translate ((-y : ℝ) : ℂ) (a.fromTime (ψ u)) = _
    rw [hft _ (hψlt u hu h)]
    show pt (a.η (ψ u / (1 - ψ u)).toNNReal + ((-y : ℝ) : ℂ)) = _
    rw [ofReal_neg, ← sub_eq_add_neg]
  have hτ1' : τ < 1 := by
    refine lt_of_le_of_ne hτ1 fun h => ?_
    have hcpt : IsClosed (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε}) := by
      have hco : IsCompact {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε} := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · exact (isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le (continuous_id.add continuous_const).norm continuous_const)
        · refine (isBounded_closedBall (x := (-(c : ℂ))) (r := ε)).subset fun ζ hζ => ?_
          rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]; exact hζ.2
      exact (hco.image OnePoint.continuous_coe).isClosed
    have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    have hlim : Tendsto cc.run (𝓝[Ico 0 1] 1) (𝓝 (cc.run 1)) :=
      ((N1_2.continuousOn_run cc) 1 h1).mono Ico_subset_Icc_self
    have hne : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (zero_ne_one' ℝ)]
      exact ⟨zero_le_one, le_rfl⟩
    have hmem := hcpt.mem_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht => by
      obtain ⟨z, hz, e⟩ := hin t ⟨ht.1, ht.2.le⟩ (h.symm ▸ ht.2)
      exact ⟨z, ⟨hz.1, hz.2.le⟩, e⟩)
    have h1p : cc.run 1 = pole := by
      rw [hcr 1 h1, hψ.one, hd]
      show translate ((-y : ℝ) : ℂ) (a.fromTime 1) = pole
      rw [hf1]; rfl
    rw [h1p] at hmem
    obtain ⟨z, -, e⟩ := hmem
    exact OnePoint.coe_ne_infty z e
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hτ0 : 0 < τ := by
    have h00 : cc.run 0 = pt (a.η 0 - y) := by
      rw [hval 0 h0I zero_lt_one, hψ.zero]; simp
    have hη0 : a.η 0 = 0 := by
      have hst := (N4_5I.path_good hg sa.usual.stage htop).2.1
      have h1 : a.path.run 0 = a.fromTime 0 := by
        obtain ⟨ψ', hψ', hr'⟩ := N29_7Fin.run_ofFun hftc hfi
        show (Curve.ofFun a.fromTime).run 0 = _
        rw [hr' 0 h0I, hψ'.zero]
      have h2 : a.path.run 0 = pt 0 := hst
      rw [h1, hft 0 zero_lt_one] at h2
      simpa using OnePoint.coe_injective h2
    refine lt_of_le_of_ne hτ0' fun h => ?_
    have hopen : IsOpen {w : Sph | w ∈ pt '' ball (-(c : ℂ)) ε} :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have h0m : cc.run 0 ∈ pt '' ball (-(c : ℂ)) ε := by
      rw [h00, hη0]
      refine ⟨0 - y, ?_, rfl⟩
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add, zero_sub]
      have : (-(y : ℂ) + c) = ((c - y : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hyc
    have hev : ∀ᶠ t in 𝓝[unitInterval] (0 : ℝ), cc.run t ∈ pt '' ball (-(c : ℂ)) ε :=
      (N1_2.continuousOn_run cc 0 h0I).preimage_mem_nhdsWithin (hopen.mem_nhds h0m)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hne : (insert 1 {t ∈ unitInterval | cc.run t ∈ K}).Nonempty := ⟨1, mem_insert _ _⟩
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf (insert 1 {t ∈ unitInterval | cc.run t ∈ K}) < min δ 1 from by
        have : τ = sInf (insert 1 {t ∈ unitInterval | cc.run t ∈ K}) := hτ
        rw [← this, ← h]; exact lt_min hδ one_pos)
    rcases ht with rfl | ht
    · exact absurd htlt (not_lt.2 (min_le_right _ _))
    have ht1 : t < 1 := htlt.trans_le (min_le_right _ _)
    have h1 : cc.run t ∈ pt '' ball (-(c : ℂ)) ε := hδ' ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
      exact htlt.trans_le (min_le_left _ _), ht.1⟩
    refine ht.2 ?_
    obtain ⟨z, hz, e⟩ := h1
    refine ⟨z, ⟨?_, ?_⟩, e⟩
    · rw [hval t ht.1 ht1] at e
      have := OnePoint.coe_injective e
      rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact him _
    · rwa [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
  have hτI : τ ∈ unitInterval := ⟨hτ0', hτ1⟩
  -- the stopped line
  set F : ℝ → Sph := fun u => cc.run (τ * u) with hF
  have hτm : ∀ u ∈ unitInterval, τ * u ∈ unitInterval := fun u hu =>
    ⟨mul_nonneg hτ0' hu.1, (mul_le_mul hτ1 hu.2 hu.1 zero_le_one).trans (one_mul _).le⟩
  have hτlt : ∀ u ∈ unitInterval, τ * u < 1 := fun u hu =>
    (mul_le_mul_of_nonneg_left hu.2 hτ0').trans_lt ((mul_one τ).le.trans_lt hτ1')
  have hFc : ContinuousOn F unitInterval :=
    (N1_2.continuousOn_run cc).comp (continuousOn_const.mul continuousOn_id) hτm
  have hFv : ∀ u ∈ unitInterval, F u = pt (a.η (ψ (τ*u) / (1 - ψ (τ*u))).toNNReal - y) :=
    fun u hu => hval _ (hτm u hu) (hτlt u hu)
  have hthrough : J.rawLine p s c ε y X = Curve.ofFun F := by
    rw [sa.line]
    show cc.part 0 τ = _
    unfold Curve.part
    refine congrArg Curve.ofFun (funext fun u => ?_)
    simp [hF]
  set Φ : SphereMap := fun x => pt (-I * value x) with hΦ
  have hΦc : ContinuousOn Φ (F '' unitInterval) := by
    have : ContinuousOn (fun x : Sph => value x) (F '' unitInterval) := by
      have e : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
      rw [e.continuousOn_iff]
      refine continuousOn_id.congr fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := hx
      exact ptvalue (by rw [hFv u hu]; exact OnePoint.coe_ne_infty _)
    exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul this)
  set σ : ℝ → ℝ := fun u => ψ (τ*u) / (1 - ψ (τ*u)) with hσ
  have hψτ : ∀ u ∈ unitInterval, ψ (τ*u) < 1 := fun u hu => hψlt _ (hτm u hu) (hτlt u hu)
  have hσ0 : ∀ u ∈ unitInterval, 0 ≤ σ u := fun u hu =>
    hdiv0 _ ⟨hψ0 _ (hτm u hu), hψτ u hu⟩
  have hσm : StrictMonoOn σ unitInterval := fun u hu v hv huv =>
    hdiv _ _ (hψ0 _ (hτm u hu)) (hψ.mono (hτm u hu) (hτm v hv) (mul_lt_mul_of_pos_left huv hτ0))
      (hψτ v hv)
  have hσc : ContinuousOn σ unitInterval := by
    have h1 : ContinuousOn (fun u => ψ (τ*u)) unitInterval :=
      hψ.cont.comp (continuousOn_const.mul continuousOn_id) hτm
    exact h1.div (continuousOn_const.sub h1) fun u hu => (sub_pos.2 (hψτ u hu)).ne'
  have hGc : ContinuousOn (Φ ∘ F) unitInterval := hΦc.comp hFc (mapsTo_image _ _)
  have hGv : ∀ u ∈ unitInterval, (Φ ∘ F) u = pt (-I * (a.η (σ u).toNNReal - y)) := fun u hu => by
    simp only [Function.comp_apply, hFv u hu]
    rfl
  have hGi : InjOn (Φ ∘ F) unitInterval := by
    intro u hu v hv h
    rw [hGv u hu, hGv v hv] at h
    have h1 := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (OnePoint.coe_injective h)
    have h2 := congrArg (fun w : ℝ≥0 => (w : ℝ)) (hηi (sub_left_injective h1))
    simp only [Real.coe_toNNReal _ (hσ0 u hu), Real.coe_toNNReal _ (hσ0 v hv)] at h2
    exact hσm.injOn hu hv h2
  obtain ⟨χ, hχ, hχr⟩ := N29_7Fin.run_ofFun hGc hGi
  have hE : (J.rawLine p s c ε y X).map Φ = Curve.ofFun (Φ ∘ F) := by
    rw [hthrough]; exact N47_2Fin.map_ofFun hFc hΦc
  have hχm : ∀ u ∈ unitInterval, χ u ∈ unitInterval := fun u hu => by
    refine ⟨?_, ?_⟩
    · have := hχ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1
      rwa [hχ.zero] at this
    · have := hχ.mono.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
      rwa [hχ.one] at this
  refine ⟨σ ∘ χ, hσc.comp hχ.cont hχm, hσm.comp hχ.mono hχm, ?_, ?_, ?_, him⟩
  · show σ (χ 0) = 0
    simp [hχ.zero, hσ, hψ.zero]
  · intro u hu
    rw [hE, hχr u hu, hGv _ (hχm u hu)]
    rfl
  · intro u hu
    have huI : u ∈ unitInterval := ⟨hu.1, hu.2.le⟩
    have hχ1 : χ u < 1 := by
      have := hχ.mono huI ⟨zero_le_one, le_rfl⟩ hu.2
      rwa [hχ.one] at this
    have h1 := hin _ (hτm _ (hχm u huI)) ((mul_lt_mul_of_pos_left hχ1 hτ0).trans_eq (mul_one τ))
    change F (χ u) ∈ _ at h1
    rw [hFv _ (hχm u huI)] at h1
    change ‖a.η (σ (χ u)).toNNReal - y + c‖ < ε
    obtain ⟨z, hz, e⟩ := h1
    rw [← OnePoint.coe_injective e]
    exact hz.2

end IGBlueprint.Root79Line2
