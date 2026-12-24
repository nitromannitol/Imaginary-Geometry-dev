import IGBlueprint.Lib.N79_1DkfNstB
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N79_1Transfer

/-! Taken over from the other group: `tasks/79.1/QLinesRoot.lean`, branch `team/s4`, commit 1416ab96, text and names unchanged (lines 1676 to 1896). -/

set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section Nc_CutRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Cut
open scoped Real

namespace IGBlueprint

/-- A uniformization of `pt '' A` onto a region without the point at infinity, read in the plane. -/
theorem uniformization_coord {f : SphereMap} {A : Set ℂ} {V : Region} (h : IsUniformization f (pt '' A) V)
    (hp : pole ∉ V) :
    DifferentiableOn ℂ (localCoord f) A ∧ InjOn (localCoord f) A ∧ (∀ u ∈ A, f (pt u) = pt (localCoord f u)) ∧
      localCoord f '' A = pt ⁻¹' V := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hpt : ∀ u ∈ A, f (pt u) = pt (localCoord f u) := fun u hu => by
    have h1 : f (pt u) ≠ OnePoint.infty := fun e => by
      have h2 := hb.mapsTo (mem_image_of_mem pt hu)
      rw [e] at h2
      exact hp h2
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    show f (pt u) = pt (value (f (pt u)))
    rw [← hz]
    rfl
  have inj : Function.Injective pt := OnePoint.coe_injective
  refine ⟨fun u hu => ?_, fun x hx y hy e => ?_, hpt, Subset.antisymm ?_ ?_⟩
  · have h1 : f (pt u) ≠ pole := by
      rw [hpt u hu]
      exact OnePoint.coe_ne_infty _
    exact (hd u (mem_image_of_mem pt hu) h1).differentiableWithinAt
  · exact inj (hb.injOn (mem_image_of_mem pt hx) (mem_image_of_mem pt hy) (by rw [hpt x hx, hpt y hy, e]))
  · rintro _ ⟨u, hu, rfl⟩
    show pt (localCoord f u) ∈ V
    rw [← hpt u hu]
    exact hb.mapsTo (mem_image_of_mem pt hu)
  · intro z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hb.surjOn hz
    exact ⟨u, hu, inj ((hpt u hu).symm.trans e)⟩

namespace AnnularCut

/-- The facts on a marked cut which need nothing about its field. -/
structure ChartFacts (I : AnnularCut) : Prop where
  admissible : LQGMetric.ZBAdmissible I.window
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, localCoord (I.logPoint ∘ value) x = localCoord (I.logPoint ∘ value) y →
    |x.im - y.im| < fullTurn → x = y
  maps : MapsTo (localCoord (I.logPoint ∘ value)) I.openStrip (points I.window)
  modulus : 0 < I.modulus
  far : ∀ y : ℝ, ∀ K ⊆ points I.window, IsCompact K →
    ∀ᶠ w in 𝓝[I.openStrip] ((y : ℂ)*Complex.I), localCoord (I.logPoint ∘ value) w ∉ K

theorem chartFacts (I : AnnularCut) (hI : I.marked) : I.ChartFacts := by
  obtain ⟨hgood, hfill, hfc, hm, hext, -, -, -, -⟩ := hI
  obtain ⟨hp1, -, -, hψ, -⟩ := hgood
  set s := Real.exp (-I.modulus) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.2 (by linarith)
  -- the point at infinity is on the paths
  have hpo : pole ∉ I.outer.region := fun h => by
    have h1 : pole ∈ (I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hp1⟩)
  have hpr : pole ∉ I.region := fun h => hpo h.1
  have hext' : IsUniformization I.map (pt '' shell s) I.region := hext.1
  obtain ⟨hgd, hgi, hgpt, hgim⟩ := uniformization_coord hext' hpr
  obtain ⟨hkd, hki, hkpt, hkim⟩ := uniformization_coord (A := ball (0 : ℂ) 1) (V := I.outer.region) hψ.1 hpo
  have hop : IsOpen (pt ⁻¹' I.region) := hext'.2.1.1.preimage OnePoint.continuous_coe
  have hpw : points I.window = pt ⁻¹' I.region := hop.interior_eq
  -- the stub lies in the removed set
  have hsf : I.stub.trace ⊆ I.fill := fun x hx h => connectedComponentIn_subset _ _ h hx
  have htop : OnePoint.infty ∉ I.stub.trace := fun h => hpo (hfill (hsf h))
  have hne : ¬I.stub.trace.Subsingleton := by
    intro hsub
    have h0 : I.stub.run 0 ∈ I.stub.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1
      (show I.stub.run 0 ≠ OnePoint.infty from fun e => htop (e ▸ h0))
    have htr : I.stub.trace = {pt x} := hsub.eq_singleton_of_mem (by rw [show pt x = I.stub.run 0 from hx]; exact h0)
    have hcon : IsPreconnected ({pt x}ᶜ : Set Sph) := by
      have h1 : IsPreconnected (pt '' {x}ᶜ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) x).isPreconnected.image
          _ OnePoint.continuous_coe.continuousOn
      refine h1.subset_closure ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩ e
        exact hz (OnePoint.coe_injective e)
      · have h2 : Dense (pt '' ({x}ᶜ : Set ℂ)) :=
          OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (dense_compl_singleton x)
        rw [h2.closure_eq]
        exact subset_univ _
    have hF : I.fill = {pt x} := by
      show (connectedComponentIn I.stub.traceᶜ pole)ᶜ = {pt x}
      have hpx : pole ∈ ({pt x}ᶜ : Set Sph) := (OnePoint.infty_ne_coe x)
      rw [htr, Subset.antisymm (connectedComponentIn_subset _ _)
        (hcon.subset_connectedComponentIn hpx Subset.rfl), compl_compl]
    have hxo : pt x ∈ I.outer.region := hfill (by rw [hF]; rfl)
    obtain ⟨b, hb, hbx⟩ : x ∈ localCoord I.outer.diskChart '' ball (0 : ℂ) 1 := by rw [hkim]; exact hxo
    refine not_puncture hs0 hs1 hgd hgi hkd hki hb ?_
    rw [hgim, hki.image_sdiff_subset (singleton_subset_iff.2 hb), hkim, image_singleton, hbx]
    ext z
    show pt z ∈ I.outer.region \ I.fill ↔ pt z ∈ I.outer.region ∧ z ∉ ({x} : Set ℂ)
    rw [hF]
    exact and_congr Iff.rfl (not_congr OnePoint.coe_eq_coe)
  have hS : ∀ w ∈ I.openStrip, Complex.exp (w - (I.modulus : ℂ)) ∈ shell s := by
    intro w hw
    have h1 : w.re ∈ Ioo 0 I.modulus := hw
    show s < ‖Complex.exp (w - (I.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (I.modulus : ℂ))‖ < 1
    rw [Complex.norm_exp, sub_re, ofReal_re, hs, Real.exp_lt_exp, Real.exp_lt_one_iff]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hde : Differentiable ℂ fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) :=
    (differentiable_id.sub_const _).cexp
  refine ⟨?_, ?_, fun x hx y hy e h => ?_, fun w hw => ?_, hm, fun y K hK hKc => ?_⟩
  · refine zbAdmissible_of_curve htop hne fun z hz ht => ?_
    rw [hpw] at hz
    exact hz.2 (hsf ht)
  · exact hgd.comp hde.differentiableOn hS
  · have h1 := hgi (hS x hx) (hS y hy) e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : x.im - y.im = n * (2*π) := by
      have h3 := congrArg Complex.im hn
      simp [sub_im, add_im, mul_im] at h3
      linarith
    have h4 : n = 0 := by
      have h5 : |(n : ℝ)| * (2*π) < 1 * (2*π) := by
        rw [one_mul, ← abs_of_pos (show (0 : ℝ) < 2*π by positivity), ← abs_mul,
          abs_of_pos (show (0 : ℝ) < 2*π by positivity), ← h2]
        exact h
      have h6 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h5 (by positivity)
      have h7 : |n| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 h7
    rw [h4, Int.cast_zero, zero_mul, add_zero] at hn
    exact sub_left_injective hn
  · rw [hpw, ← hgim]
    exact ⟨_, hS w hw, rfl⟩
  · rw [hpw, ← hgim] at hK
    refine eventually_notMem (isOpen_shell s) hgd hgi hKc hK
      (x := Complex.exp ((y : ℂ)*Complex.I - (I.modulus : ℂ)))
      ((hde.continuous.tendsto _).mono_left nhdsWithin_le_nhds) (fun hx => ?_)
      (eventually_nhdsWithin_of_forall hS)
    have h1 := hx.1
    rw [Complex.norm_exp, sub_re, ofReal_re] at h1
    simp [hs] at h1

theorem rayFacts_of_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked)
    (hmean : InnerProductSpace.HarmonicOnNhd (I.physicalMean p) (points I.window))
    (hangle : InnerProductSpace.HarmonicOnNhd (fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
      I.openStrip) : I.RayFacts p :=
  have h := I.chartFacts hI
  ⟨h.admissible, hmean, h.diff, h.inj, h.maps, hangle⟩

theorem edgeFacts_of_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked) (hray : I.RayFacts p)
    (hread : ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p*(I.diskLift w).im
      - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im)
    (hbounded : ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C)
    (hbank : ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (leftHeight p I y+γ p*y))) :
    I.EdgeFacts p :=
  have h := I.chartFacts hI
  ⟨hray, h.modulus, hread, hbounded, hbank, h.far⟩

end AnnularCut
end IGBlueprint
end Nc_CutRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeWordsDone
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
open scoped Real

namespace IGBlueprint
namespace AnnularCut

theorem edgeWords (p : PairParameters) (I : AnnularCut) (hp : p.good) (s : Bool) : I.EdgeWords p s := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hx : ∀ c ε y : ℝ, |y - c| < ε → |(-y) + c| < ε := fun c ε y h => by
    rwa [show (-y) + c = -(y - c) by ring, abs_neg]
  refine ⟨fun c ε y hok => ?_, fun c ε y hok => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hε, -, hy, -, hready⟩ := hok
    have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
    have hb := edgeSteps_spec p I c e0
    obtain ⟨F, hF, hae⟩ := IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader hk hb.1 (-y) (pathAngle p s)
      c ε hready (hx _ _ _ hy)
    exact ⟨F, hF, hae⟩
  · obtain ⟨hε, -, hy, -, hready⟩ := hok
    have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
    have hb := edgeSteps_spec p I c e0
    have hT : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
    obtain ⟨s', hopp⟩ := IGBlueprint.Lib.N79Hopp.exists_side hk.1 hb.1 (drv := I.driver) (frc := I.force)
      (lo := c-2*ε) (hi := c+2*ε) hr hT (fun t ht => by
        rw [hb.2 t ht]
        simp only [AnnularCut.leftHeight, IGBlueprint.Lib.N79Hopp.bankH]
        ring) hready
    filter_upwards [IGBlueprint.Lib.N79Edges.simple_line ⟨hk.1, hk.2.le⟩ hb.1 (-(y : ℝ)) (pathAngle p s) hready
      hopp] with h hh
    exact hh c ε (hx _ _ _ hy)
  · intro b b' hb hb' c ε x θ _ _ hready hxc hag F hF hae
    refine IGBlueprint.Lib.N79Transfer.stopped_line_transfer hk hb hb' (fun t ht => ?_) hready hxc hF hae
    have h := abs_lt.1 ht
    exact hag t ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro b hb x x' θ
    exact IGBlueprint.Lib.N79Edges.noBranch_lines hk hb x x' θ
  · intro b hb x θ
    exact IGBlueprint.Lib.N79Edges.start_lines hk.1 hb x θ

/-- I1 (lines), I3 and I4 from the facts on the cut alone. -/
theorem lines_ae_of_facts (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.EdgeFacts p) (s : Bool) :
    ∀ᵐ h ∂I.gaussian p,
      (∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple) ∧
      (∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
        NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))) ∧
      (∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
        (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
              (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v) :=
  lines_ae p I hI s (edgeWords p I hp s)

end AnnularCut
end IGBlueprint
end Nc_EdgeWordsDone
end
