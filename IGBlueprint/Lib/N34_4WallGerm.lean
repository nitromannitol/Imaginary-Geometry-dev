import IGBlueprint.Lib.N34_4TwinGerm
import IGBlueprint.Lib.N34_4BandAssembly
import IGBlueprint.Lib.N17_1FinTrav
import IGBlueprint.Lib.N34_3_LensShift
/-!
# Node 34.4, `wall_step`: the same wall segment on two proper lines gives a change of clock

If the segments of two proper lines between the same two points of the sphere are equal, then near
every point of the segment one line is an increasing reparametrization of the other.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- The segment of a packed proper line between two of its points. -/
theorem line_segment {a : Passage} (ha : N34_3.ProperLine a) {x y : Sph}
    (hp : a.packedLine.precedes x y) (hxy : x ≠ y) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 1 ∧ N34_3.lineFun a t₁ = x ∧ N34_3.lineFun a t₂ = y ∧
      (a.packedLine.between x y).openTrace = N34_3.lineFun a '' Ioo t₁ t₂ := by
  set p := N34_3.lineRaw a ha with hpdef
  have hinj : Injective p := N34_3.lineRaw_injective ha
  have hL := N4_5B.clock_pos hinj
  have heq : a.packedLine = Curve.ofRaw p := N34_3.packedLine_eq ha
  obtain ⟨s₁, hs₁⟩ : x ∈ range p := by rw [← N15_3G1Cut.trace_ofRaw, ← heq]; exact hp.1
  obtain ⟨s₂, hs₂⟩ : y ∈ range p := by rw [← N15_3G1Cut.trace_ofRaw, ← heq]; exact hp.2.1
  have hf₁ : (Curve.ofRaw p).firstTime {x} = N4_3Rep.Phi p s₁ :=
    N15_1.firstTime_ofRaw hL hs₁ fun t ht => (hinj (ht.trans hs₁.symm)).ge
  have hf₂ : (Curve.ofRaw p).firstTime {y} = N4_3Rep.Phi p s₂ :=
    N15_1.firstTime_ofRaw hL hs₂ fun t ht => (hinj (ht.trans hs₂.symm)).ge
  have hle : s₁ ≤ s₂ := by
    by_contra h
    push Not at h
    have h1 : (N4_3Rep.Phi p s₂ : ℝ) ≤ N4_3Rep.Phi p s₁ := N4_3Rep.Phi_mono p h.le
    have h2 : (N4_3Rep.Phi p s₁ : ℝ) ≤ N4_3Rep.Phi p s₂ := by
      have := hp.2.2
      rwa [heq, hf₁, hf₂] at this
    have h3 : N4_3Rep.Phi p s₁ = N4_3Rep.Phi p s₂ := Subtype.ext (le_antisymm h2 h1)
    exact h.ne' (N4_5B.Phi_inj hinj h3)
  have hlt : s₁ < s₂ := lt_of_le_of_ne hle fun h => hxy (by rw [← hs₁, ← hs₂, h])
  have hlt' : (s₁ : ℝ) < s₂ := hlt
  have hmem : ∀ u : unitInterval, (s₁ : ℝ) + ((s₂ : ℝ) - s₁) * u ∈ unitInterval := fun u => by
    have h0 := u.2.1
    have h1 := u.2.2
    exact ⟨by nlinarith [s₁.2.1], by nlinarith [s₂.2.2]⟩
  let ψ : unitInterval → unitInterval := fun u => ⟨_, hmem u⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hψ0 : ψ 0 = s₁ := Subtype.ext (by simp [ψ])
  have hψ1 : ψ 1 = s₂ := Subtype.ext (by simp [ψ])
  have hψm : StrictMono ψ := fun u v h => by
    have h' : (u : ℝ) < v := h
    exact Subtype.coe_lt_coe.1 (show (s₁ : ℝ) + ((s₂ : ℝ) - s₁) * u < s₁ + ((s₂ : ℝ) - s₁) * v by
      nlinarith)
  let q : RawCurve := ⟨fun u => p (ψ u), p.continuous.comp hψ⟩
  have hq : Injective q := hinj.comp hψm.injective
  have hb : (Curve.ofRaw p).between x y = Curve.ofRaw q := by
    refine N17_1Fin.between_ofRaw hL hψ hψm.monotone (by rw [hψ0, hψ1]; exact hlt) (fun u => rfl)
      (by rw [hψ0, hs₁]) (fun u hu => ?_) (by rw [hψ1, hs₂]) (fun u hu => ?_)
    · rw [hψ0]; exact (hinj (hu.trans hs₁.symm)).ge
    · rw [hψ1]; exact (hinj (hu.trans hs₂.symm)).ge
  refine ⟨s₁, s₂, s₁.2.1, hlt', s₂.2.2, hs₁, hs₂, ?_⟩
  rw [heq, hb, N4_5B.openTrace_ofRaw hq]
  have hd : (0:ℝ) < s₂ - s₁ := by linarith
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(s₁ : ℝ) + ((s₂ : ℝ) - s₁) * u, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hu.1]
    · nlinarith [hu.2]
  · rintro ⟨t, ht, rfl⟩
    have hu : (t - s₁) / ((s₂ : ℝ) - s₁) ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (by linarith [ht.1]) hd, (div_lt_one hd).2 (by linarith [ht.2])⟩
    refine ⟨⟨_, Ioo_subset_Icc_self hu⟩, hu, ?_⟩
    have hts : t ∈ unitInterval := ⟨by linarith [ht.1, s₁.2.1], by linarith [ht.2, s₂.2.2]⟩
    show p (ψ _) = N34_3.lineFun a t
    have : ψ ⟨_, Ioo_subset_Icc_self hu⟩ = ⟨t, hts⟩ := by
      refine Subtype.ext ?_
      show (s₁ : ℝ) + ((s₂ : ℝ) - s₁) * ((t - s₁) / ((s₂ : ℝ) - s₁)) = t
      rw [mul_div_cancel₀ _ hd.ne']; ring
    rw [this]
    rfl

/-- **The same segment, the same germs.** Two proper lines whose segments between `x` and `y`
are equal run through the same points near any point of the segment, in the same direction. -/
theorem wall_germ {a a' : Passage} (ha : N34_3.ProperLine a) (ha' : N34_3.ProperLine a')
    {x y : Sph} (hp : a.packedLine.precedes x y) (hp' : a'.packedLine.precedes x y) (hxy : x ≠ y)
    (heq : (a.packedLine.between x y).openTrace = (a'.packedLine.between x y).openTrace)
    {r₁ : ℝ} (hr : packed (a.pos r₁) ∈ (a.packedLine.between x y).openTrace) :
    ∃ τ : ℝ ≃o ℝ, ∃ ε > 0, ∀ r, |r - r₁| < ε → a'.pos (τ r) = a.pos r := by
  obtain ⟨t₁, t₂, h0, h12, h1, hx, hy, ho⟩ := line_segment ha hp hxy
  obtain ⟨u₁, u₂, k0, k12, k1, kx, ky, ko⟩ := line_segment ha' hp' hxy
  have hd : (0:ℝ) < t₂ - t₁ := by linarith
  have ke : (0:ℝ) < u₂ - u₁ := by linarith
  set g : ℝ → Sph := fun v => N34_3.lineFun a (t₁ + (t₂ - t₁) * v) with hg
  set g' : ℝ → Sph := fun v => N34_3.lineFun a' (u₁ + (u₂ - u₁) * v) with hg'
  have hmap : MapsTo (fun v => t₁ + (t₂ - t₁) * v) (Icc (0:ℝ) 1) (Icc 0 1) := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hmap' : MapsTo (fun v => u₁ + (u₂ - u₁) * v) (Icc (0:ℝ) 1) (Icc 0 1) := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hgc : ContinuousOn g (Icc 0 1) :=
    (N34_3.continuousOn_lineFun ha).comp (by fun_prop) hmap
  have hgc' : ContinuousOn g' (Icc 0 1) :=
    (N34_3.continuousOn_lineFun ha').comp (by fun_prop) hmap'
  have hinj : ∀ {b : Passage}, N34_3.ProperLine b → InjOn (N34_3.lineFun b) (Icc 0 1) := by
    intro b hb s hs t ht h
    exact congrArg Subtype.val (N34_3.lineRaw_injective hb
      (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) h)
  have hgi : InjOn g (Icc 0 1) := fun s hs t ht h => by
    have := hinj ha (hmap hs) (hmap ht) h
    exact mul_left_cancel₀ hd.ne' (by linarith)
  have hgi' : InjOn g' (Icc 0 1) := fun s hs t ht h => by
    have := hinj ha' (hmap' hs) (hmap' ht) h
    exact mul_left_cancel₀ ke.ne' (by linarith)
  have himg : ∀ (b : Passage) (s₁ s₂ : ℝ), s₁ < s₂ →
      (fun v => N34_3.lineFun b (s₁ + (s₂ - s₁) * v)) '' Ioo (0:ℝ) 1
        = N34_3.lineFun b '' Ioo s₁ s₂ := by
    intro b s₁ s₂ hs
    have hd : (0:ℝ) < s₂ - s₁ := by linarith
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t - s₁) / (s₂ - s₁), ⟨div_pos (by linarith [ht.1]) hd,
        (div_lt_one hd).2 (by linarith [ht.2])⟩, ?_⟩
      show N34_3.lineFun b _ = _
      rw [mul_div_cancel₀ _ hd.ne']
      congr 1; ring
  have hopen : g '' Ioo (0:ℝ) 1 = g' '' Ioo (0:ℝ) 1 := by
    rw [hg, hg', himg a t₁ t₂ h12, himg a' u₁ u₂ k12, ← ho, ← ko, heq]
  have hcl : ∀ f : ℝ → Sph, ContinuousOn f (Icc 0 1) → f '' Icc 0 1 = closure (f '' Ioo 0 1) := by
    intro f hf
    have hI : closure (Ioo (0:ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    refine Subset.antisymm ?_ (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn hf).isClosed)
    rw [← hI]
    exact ContinuousOn.image_closure (by rwa [hI])
  have hall : g '' Icc (0:ℝ) 1 = g' '' Icc (0:ℝ) 1 := by
    rw [hcl g hgc, hcl g' hgc', hopen]
  set φ : ℝ → ℝ := fun v => invFunOn g' (Icc 0 1) (g v) with hφ
  have hφm : ∀ v ∈ Icc (0:ℝ) 1, φ v ∈ Icc (0:ℝ) 1 ∧ g' (φ v) = g v := by
    intro v hv
    have : ∃ w ∈ Icc (0:ℝ) 1, g' w = g v := by
      have h : g v ∈ g' '' Icc (0:ℝ) 1 := hall ▸ mem_image_of_mem g hv
      exact h
    exact ⟨invFunOn_mem this, invFunOn_eq this⟩
  have hφc : ContinuousOn φ (Icc 0 1) := by
    have h := continuousOn_leftInv (f := g') (g := invFunOn g' (Icc 0 1)) isCompact_Icc hgc'
      fun w hw => hgi'.leftInvOn_invFunOn hw
    exact h.comp hgc fun v hv => hall ▸ mem_image_of_mem g hv
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := by
    refine hgi' (hφm 0 hzero).1 hzero ?_
    rw [(hφm 0 hzero).2]
    simp only [hg, hg', mul_zero, add_zero, hx, kx]
  have hφ1 : φ 1 = 1 := by
    refine hgi' (hφm 1 hone).1 hone ?_
    rw [(hφm 1 hone).2]
    have e1 : t₁ + (t₂ - t₁) * 1 = t₂ := by ring
    have e2 : u₁ + (u₂ - u₁) * 1 = u₂ := by ring
    simp only [hg, hg', e1, e2, hy, ky]
  have hφi : InjOn φ (Icc 0 1) := fun s hs t ht h => hgi hs ht (by
    rw [← (hφm s hs).2, ← (hφm t ht).2, h])
  have hφs : StrictMonoOn φ (Icc 0 1) :=
    hφc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hφ0, hφ1]; exact zero_le_one) hφi
  set expit : ℝ → ℝ := fun r => Real.exp r / (1 + Real.exp r) with hexpit
  have hden : ∀ r, (0:ℝ) < 1 + Real.exp r := fun r => by positivity
  have hex01 : ∀ r, expit r ∈ Ioo (0:ℝ) 1 := fun r =>
    ⟨div_pos (Real.exp_pos r) (hden r), (div_lt_one (hden r)).2 (by linarith)⟩
  have hexm : StrictMono expit := fun r s h => by
    have := Real.exp_lt_exp.2 h
    exact (div_lt_div_iff₀ (hden r) (hden s)).2 (by nlinarith)
  have hexc : Continuous expit :=
    Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun r => (hden r).ne'
  have hlogexp : ∀ r, N34_3.logit (expit r) = r := fun r => by
    have h := (hden r).ne'
    have e : expit r / (1 - expit r) = Real.exp r := by
      simp only [hexpit]
      field_simp
      ring
    rw [N34_3.logit, e, Real.log_exp]
  have hexplog : ∀ t ∈ Ioo (0:ℝ) 1, expit (N34_3.logit t) = t := by
    intro t ht
    have h1 : (0:ℝ) < 1 - t := by linarith [ht.2]
    have e : Real.exp (N34_3.logit t) = t / (1 - t) := Real.exp_log (div_pos ht.1 h1)
    simp only [hexpit, e]
    field_simp
    ring
  have hlogm : StrictMonoOn N34_3.logit (Ioo (0:ℝ) 1) := by
    intro s hs t ht h
    by_contra hc
    push Not at hc
    have := hexm.monotone hc
    rw [hexplog s hs, hexplog t ht] at this
    exact absurd h (not_lt.2 this)
  have hlogc : ContinuousOn N34_3.logit (Ioo (0:ℝ) 1) := by
    refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun t ht => ?_) fun t ht => ?_
    · exact (sub_pos.2 ht.2).ne'
    · exact (div_pos ht.1 (sub_pos.2 ht.2)).ne'
  -- the point of the segment
  rw [ho] at hr
  obtain ⟨t, ht, htr⟩ := hr
  have ht01 : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt h0 ht.1, lt_of_lt_of_le ht.2 h1⟩
  have htlog : N34_3.logit t = r₁ := by
    rw [N34_3.lineFun_mid a ht01] at htr
    exact ha.inj (N34_3.packed_injective htr)
  have her : expit r₁ = t := by rw [← htlog, hexplog t ht01]
  obtain ⟨ε, hε, hN⟩ : ∃ ε > 0, ∀ r ∈ Icc (r₁ - ε) (r₁ + ε), expit r ∈ Ioo t₁ t₂ := by
    have h : expit ⁻¹' Ioo t₁ t₂ ∈ 𝓝 r₁ :=
      hexc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (her ▸ ht.1) (her ▸ ht.2))
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨δ / 2, by positivity, fun r hr => hs ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set ν : ℝ → ℝ := fun r => (expit r - t₁) / (t₂ - t₁) with hν
  have hν01 : ∀ r ∈ Icc (r₁ - ε) (r₁ + ε), ν r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨div_pos (by linarith [(hN r hr).1]) hd, (div_lt_one hd).2 (by linarith [(hN r hr).2])⟩
  have hφ01 : ∀ v ∈ Ioo (0:ℝ) 1, φ v ∈ Ioo (0:ℝ) 1 := by
    intro v hv
    have h1 := hφs hzero (Ioo_subset_Icc_self hv) hv.1
    have h2 := hφs (Ioo_subset_Icc_self hv) hone hv.2
    rw [hφ0] at h1
    rw [hφ1] at h2
    exact ⟨h1, h2⟩
  set m : ℝ → ℝ := fun r => u₁ + (u₂ - u₁) * φ (ν r) with hm
  have hm01 : ∀ r ∈ Icc (r₁ - ε) (r₁ + ε), m r ∈ Ioo (0:ℝ) 1 := by
    intro r hr
    have h := hφ01 _ (hν01 r hr)
    exact ⟨by simp only [hm]; nlinarith [h.1], by simp only [hm]; nlinarith [h.2]⟩
  set σ : ℝ → ℝ := fun r => N34_3.logit (m r) with hσ
  have hνc : Continuous ν := (hexc.sub continuous_const).div_const _
  have hmc : ContinuousOn m (Icc (r₁ - ε) (r₁ + ε)) :=
    continuousOn_const.add (continuousOn_const.mul
      (hφc.comp hνc.continuousOn fun r hr => Ioo_subset_Icc_self (hν01 r hr)))
  have hσc : ContinuousOn σ (Icc (r₁ - ε) (r₁ + ε)) := hlogc.comp hmc hm01
  have hσm : StrictMonoOn σ (Icc (r₁ - ε) (r₁ + ε)) := by
    intro r hr s hs h
    refine hlogm (hm01 r hr) (hm01 s hs) ?_
    have h1 : ν r < ν s := div_lt_div_of_pos_right (sub_lt_sub_right (hexm h) _) hd
    have h2 := hφs (Ioo_subset_Icc_self (hν01 r hr)) (Ioo_subset_Icc_self (hν01 s hs)) h1
    simp only [hm]; nlinarith
  obtain ⟨τ, hτ⟩ := exists_iso_extension (by linarith : r₁ - ε ≤ r₁ + ε) hσc hσm
  refine ⟨τ, ε, hε, fun r hr => ?_⟩
  have hrI : r ∈ Icc (r₁ - ε) (r₁ + ε) := by
    rw [abs_lt] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [hτ hrI]
  refine N34_3.packed_injective ?_
  have hv := hν01 r hrI
  have e1 : N34_3.lineFun a' (m r) = packed (a'.pos (σ r)) := N34_3.lineFun_mid a' (hm01 r hrI)
  have e2 : t₁ + (t₂ - t₁) * ν r = expit r := by
    simp only [hν]; rw [mul_div_cancel₀ _ hd.ne']; ring
  rw [← e1]
  show g' (φ (ν r)) = packed (a.pos r)
  rw [(hφm _ (Ioo_subset_Icc_self hv)).2]
  simp only [hg]
  rw [e2, N34_3.lineFun_mid a (hex01 r), hlogexp]

end IGBlueprint.Lib.N34_4
