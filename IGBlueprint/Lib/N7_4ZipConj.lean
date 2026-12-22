import IGBlueprint.Lib.N7_4SinglePassCore
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N42_1InverseOrder
import IGBlueprint.Lib.N42_1ZipAccess
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N62_4StoppedLift
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N6_4Reflect
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N6_4Turn
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1FiniteCurve
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.N2_8Transfer
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal

/-!
# Node 7.4: stopped charts at a landing, and conjugation of a pocket by two of them

A simple stage `a` is stopped when it lands at `x` on the `s`-ray, and its path avoids the opposite
ray. Joining the path to the rest of the `s`-ray gives a simple chord. The closed inverse chart
`a.zipChart T` is the strip chart of the pocket of that chord up to an affine map
(`factor_of_component`), hence is injective on the closed half-plane (`RecStage.injOn`). It maps
the `s`-ray onto the part of the `s`-ray beyond `x` (`RecStage.ray`, `RecStage.ray_surj`).

If a pocket chart `q` carries the path of `b` to the path of `a`, then the conjugate
`(a.zipChart T_a)⁻¹ ∘ q.chart ∘ b.zipChart T_b` is again a pocket chart, for the chord which is the
image of the opposite ray (`exists_conj_pocket`).

The landing itself is read from the force points (`record_of_force`): if the updated word is ordered
but not ready, and the readings on the side `s.opp` stay above `-2`, then the stage has landed on
the `s`-ray and the reading of the updated word at `0` is the old reading at the landing point.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4.ZipConj

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull IsForwardSol logDerivFwd)
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N17_2Chart (aff aff_pt)

/-! ### Points and rays -/

theorem isOpen_H : IsOpen H := N1_1.isOpen_H

theorem convex_H : Convex ℝ H := convex_halfSpace_im_gt 0

theorem I_mem_H : Complex.I ∈ H := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem isCompact_cl : IsCompact (closure half) := isClosed_closure.isCompact

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem realPt_not_half (x : ℝ) : realPt x ∉ half := N15_6P.realPt_not_half x

theorem pole_not_half : pole ∉ half := N15_6P.pole_not_half

theorem not_real_of_H {z : ℂ} (hz : z ∈ H) (x : ℝ) : pt z ≠ realPt x := fun h =>
  realPt_not_half x (h ▸ ⟨z, hz, rfl⟩)

theorem cl_cases {p : Sph} (hp : p ∈ closure half) :
    p ∈ half ∨ p = pole ∨ ∃ x : ℝ, p = realPt x := by
  rcases N1_1.mem_cl_cases hp with h | ⟨z, hz, rfl⟩
  · exact Or.inr (Or.inl h)
  · rcases hz.lt_or_eq with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · refine Or.inr (Or.inr ⟨z.re, congrArg pt (Complex.ext (Complex.ofReal_re _).symm ?_)⟩)
      rw [Complex.ofReal_im]
      exact h.symm

theorem sign_abs {s : Side} {x : ℝ} (hx : x ∈ s.ray) : s.sign * x = |x| := by
  have h : 0 < s.sign * x := hx
  rw [← abs_of_pos h, abs_mul, N14_1.abs_sign, one_mul]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

theorem mem_opp {s : Side} {x : ℝ} : x ∈ s.opp.ray ↔ s.sign * x < 0 := by
  show 0 < s.opp.sign * x ↔ _
  rw [opp_sign, neg_mul, neg_pos]

theorem sign_mul_cancel {s : Side} {x y : ℝ} (h : s.sign * x = s.sign * y) : x = y := by
  have h1 := congrArg (s.sign * ·) h
  simpa only [← mul_assoc, N4_5G.sign_sq, one_mul] using h1

theorem sign_mem (s : Side) {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray := by
  show 0 < s.sign * (s.sign * r)
  rwa [← mul_assoc, N4_5G.sign_sq, one_mul]

theorem isPreconnected_ray (s : Side) : IsPreconnected s.ray := by
  cases s with
  | left =>
    have h : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
    rw [h]; exact isPreconnected_Iio
  | right =>
    have h : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
    rw [h]; exact isPreconnected_Ioi

theorem alongRay_trace_cases {s : Side} {p : Sph} (hp : p ∈ (alongRay s).trace) :
    p = pole ∨ ∃ t : ℝ, 0 ≤ s.sign * t ∧ p = realPt t := by
  rw [trace_eq_ends_union_openTrace, N14_1.alongRay_start, N14_1.alongRay_finish,
    N14_1.alongRay_openTrace] at hp
  rcases hp with (rfl | rfl) | ⟨t, ht, rfl⟩
  · exact Or.inr ⟨0, by simp, by simp [realPt]⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t, (show 0 < s.sign * t from ht).le, rfl⟩

theorem alongRay_sub (s : Side) : (alongRay s).trace ⊆ closure half := fun p hp => by
  rcases alongRay_trace_cases hp with rfl | ⟨t, -, rfl⟩
  · exact N17_2Chart.pole_mem
  · exact N9_8.realPt_mem_closure_half t

theorem alongRay_simple (s : Side) : (alongRay s).Simple := by
  rw [N14_1.alongRay_eq]
  exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw s)

theorem openTrace_of_simple {c : Curve} (hc : c.Simple) :
    c.openTrace = c.trace \ {c.start, c.finish} := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hc (Ioo_subset_Icc_self ht) unitInterval.zero_mem h)
    · exact ht.2.ne (hc (Ioo_subset_Icc_self ht) unitInterval.one_mem h)
  · rintro ⟨hp, hn⟩
    rw [trace_eq_ends_union_openTrace] at hp
    exact hp.resolve_left hn

/-! ### Affine maps -/

theorem aff_injective {c d : ℝ} (hc : 0 < c) : Function.Injective (aff c d) := by
  intro p q h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have h1 : pole = pt ((c : ℂ) * w + d) := h
      exact (pt_ne_pole _ h1.symm).elim
  | coe z =>
    induction q using OnePoint.rec with
    | infty =>
      have h1 : pt ((c : ℂ) * z + d) = pole := h
      exact (pt_ne_pole _ h1).elim
    | coe w =>
      have h1 : (c : ℂ) * z + d = c * w + d := pt_inj h
      have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have h3 : z = w := mul_left_cancel₀ h2 (add_right_cancel h1)
      rw [h3]

theorem aff_aff_inv {c : ℝ} (hc : 0 < c) (d : ℝ) (p : Sph) :
    aff c d (aff c⁻¹ (-(c⁻¹ * d)) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * z + ((-(c⁻¹ * d) : ℝ) : ℂ)) + d) = pt z
    congr 1
    have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
    ring

/-! ### Uniqueness of the chart of a pocket, up to an affine map -/

theorem localCoord_of_half {g : SphereMap} (hgm : MapsTo g half half) {z : ℂ} (hz : z ∈ H) :
    localCoord g z ∈ H ∧ g (pt z) = pt (localCoord g z) := by
  obtain ⟨w, hw, hwe⟩ := hgm ⟨z, hz, rfl⟩
  have h : localCoord g z = w := by
    show value (g (pt z)) = w
    rw [← hwe]
    rfl
  rw [h]
  exact ⟨hw, hwe.symm⟩

theorem factor_aux {f g : SphereMap} {D : Region} {x y : Sph} (hD : pole ∉ D)
    (hf : StripChart f D x y) (hgc : ContinuousOn g (closure half))
    (hgy : ∀ p ∈ closure half, g p = y → p = pole)
    (hgb : IsConformalBijection (localCoord g) H {w | pt w ∈ D})
    (hgpt : ∀ z ∈ H, g (pt z) = pt (localCoord g z)) :
    ∃ a b : ℝ, 0 < a ∧ EqOn f (g ∘ aff a b) (closure half) := by
  have hF := N17_2Chart.conformal hD hf
  set θ := Function.invFunOn (localCoord g) QuantumZipper.H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hgb) hF
  have hGθ : ∀ z ∈ QuantumZipper.H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hgb.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ QuantumZipper.H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [hgpt _ (hθc.2.mapsTo hz), N17_2Chart.chart_pt hD hf hz]
    exact congrArg pt (hGθ z hz)
  have hinf : Tendsto θ (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (Bornology.cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = Bornology.cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact N17_2Chart.mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
      refine (N17_2Chart.chart_tendsto hf).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hgc q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    exact hgy q hqc (eq_of_nhds_neBot (ClusterPt.mono hcl hlim))
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (aff a b (pt z))
    rw [aff_pt, ← hab z hz, key z hz]
  exact ⟨a, b, ha, hEq.of_subset_closure hf.1.1.2
    (hgc.comp (N17_2Chart.continuous_aff ha b).continuousOn (N17_2Chart.mapsTo_aff ha b))
    subset_closure subset_rfl⟩

/-- A map continuous on the closed half-plane that sends `x` to the real point `y` has values in
every half-ball at `y`. -/
theorem meets_ball {g : SphereMap} (hgc : ContinuousOn g (closure half)) (hgm : MapsTo g half half)
    {x y r : ℝ} (hr : 0 < r) (h : g (realPt x) = realPt y) :
    ∃ z ∈ H, localCoord g z ∈ ball (y : ℂ) r ∩ H := by
  haveI : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  have h1 : Tendsto (fun z : ℂ => g (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (realPt y)) := by
    rw [← h]
    refine (hgc _ (N9_8.realPt_mem_closure_half x)).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.2
      ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 : pt '' ball (y : ℂ) r ∈ 𝓝 (realPt y) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨y, mem_ball_self hr, rfl⟩
  obtain ⟨z, hz, hzH⟩ := ((h1.eventually h2).and self_mem_nhdsWithin).exists
  obtain ⟨hw, hwe⟩ := localCoord_of_half hgm hzH
  obtain ⟨w, hwB, hww⟩ := hz
  have hww' : pt w = g (pt z) := hww
  rw [hwe] at hww'
  exact ⟨z, hzH, pt_inj hww' ▸ hwB, hw⟩

/-- A conformal map of the half-plane into the complement of a chord, with boundary values on the
chord or the real line, is the chart of the pocket it meets, up to an affine map. -/
theorem factor_of_component {s : Side} {U : Curve} {q : Pocket} {g : SphereMap}
    (hUs : Disjoint U.realTrace s.ray) (hq : q.ofChord U) (hqb : q.base = s.physicalRay)
    (hq1 : q.chart pole = pole)
    (hgc : ContinuousOn g (closure half)) (hgm : MapsTo g half half)
    (hgd : DifferentiableOn ℂ (localCoord g) H) (hgi : InjOn (localCoord g) H)
    (hgU : ∀ p ∈ half, g p ∉ U.trace)
    (hgr : ∀ x : ℝ, g (realPt x) ∈ U.trace ∨ ∃ y : ℝ, g (realPt x) = realPt y)
    (hg1 : g pole = pole) (hgf : ∀ p ∈ closure half, g p = pole → p = pole)
    (hgx : ∃ x : ℝ, ∃ y ∈ s.ray, g (realPt x) = realPt y) :
    ∃ a b : ℝ, 0 < a ∧ EqOn q.chart (g ∘ aff a b) (closure half) := by
  set A : Set ℂ := H \ U.finiteTrace with hA
  set Ω : Set ℂ := localCoord g '' H with hΩ
  have hpt := fun z (hz : z ∈ H) => localCoord_of_half hgm hz
  have hΩA : Ω ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hpt z hz).1, fun hm => hgU _ ⟨z, hz, rfl⟩ ?_⟩
    rw [(hpt z hz).2]
    exact hm
  have hΩo : IsOpen Ω := QuantumZipper.CA.isOpen_image_of_injOn isOpen_H hgd hgi isOpen_H subset_rfl
  have hΩc : IsPreconnected Ω := convex_H.isPreconnected.image _ hgd.continuousOn
  have hΩcl : closure Ω ∩ A ⊆ Ω := by
    rintro w ⟨hw, hwA⟩
    have hcl : IsClosed (pt ⁻¹' (g '' closure half)) :=
      (isCompact_cl.image_of_continuousOn hgc).isClosed.preimage OnePoint.continuous_coe
    have hsub : Ω ⊆ pt ⁻¹' (g '' closure half) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨pt z, subset_closure ⟨z, hz, rfl⟩, (hpt z hz).2⟩
    obtain ⟨p, hp, hpe⟩ := closure_minimal hsub hcl hw
    rcases cl_cases hp with ⟨z, hz, rfl⟩ | rfl | ⟨x, rfl⟩
    · exact ⟨z, hz, pt_inj ((hpt z hz).2.symm.trans hpe)⟩
    · exact (pt_ne_pole w (hpe.symm.trans hg1)).elim
    · rcases hgr x with h | ⟨y, h⟩
      · rw [hpe] at h
        exact (hwA.2 h).elim
      · exact (not_real_of_H hwA.1 y (hpe.symm.trans h)).elim
  have hqin : onSphere q.dom ⊆ half := (N6_6Region.dom_in hq).trans sdiff_subset
  have hqm : MapsTo q.chart half half := fun p hp => hqin (hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo hp)
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  obtain ⟨x, y, hy, hxy⟩ := hgx
  have hyU : (y : ℂ) ∉ U.finiteTrace := fun hm => disjoint_left.1 hUs hm hy
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (N9_8.isClosed_finiteTrace U).isOpen_compl _ hyU
  have hBA : ball (y : ℂ) r ∩ H ⊆ A := fun w hw => ⟨hw.2, hrU hw.1⟩
  have hBc : IsPreconnected (ball (y : ℂ) r ∩ H) :=
    ((convex_ball (y : ℂ) r).inter convex_H).isPreconnected
  obtain ⟨z₁, hz₁, hz₁B⟩ := meets_ball hgc hgm hr hxy
  have hyb : realPt y ∈ q.base := by
    rw [hqb]
    exact ⟨y, hy, rfl⟩
  obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := hyb
  obtain ⟨z₂, hz₂, hz₂B⟩ := meets_ball hqc hqm hr ht
  have hz₂D : localCoord q.chart z₂ ∈ points q.dom := by
    rw [← (N4_5J.pocket_facts hq).2.2.2.1]
    exact ⟨z₂, hz₂, rfl⟩
  have hDΩ : points q.dom = Ω := by
    obtain ⟨w₀, -, hD⟩ := hq.2.2.2.1
    rw [hD] at hz₂D ⊢
    rw [connectedComponentIn_eq hz₂D]
    have h1 : localCoord g z₁ ∈ connectedComponentIn A (localCoord q.chart z₂) :=
      hBc.subset_connectedComponentIn hz₂B hBA hz₁B
    rw [connectedComponentIn_eq h1]
    refine Subset.antisymm ?_ (hΩc.subset_connectedComponentIn ⟨z₁, hz₁, rfl⟩ hΩA)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hΩo
      ⟨localCoord g z₁, mem_connectedComponentIn (hBA hz₁B), ⟨z₁, hz₁, rfl⟩⟩ fun w hw => ?_
    exact hΩcl ⟨hw.1, connectedComponentIn_subset _ _ hw.2⟩
  have hset : {w : ℂ | pt w ∈ onSphere q.dom} = Ω := by
    rw [← hDΩ]
    ext w
    constructor
    · rintro ⟨u, hu, hue⟩
      rwa [← pt_inj hue]
    · exact fun hw => ⟨w, hw, rfl⟩
  have hs := hq.2.2.2.2.1
  rw [show U.run q.last = pole from hs.1.2.2.symm.trans hq1] at hs
  refine factor_aux (fun h => pole_not_half (hqin h)) hs hgc hgf ?_ fun z hz => (hpt z hz).2
  rw [hset]
  exact ⟨hgd, hgi.bijOn_image⟩

/-! ### A stage stopped at a landing -/

/-- A generated stage read at a positive time up to its lifetime. -/
structure LiveStage (a : Stage) (T : ℝ≥0) : Prop where
  gen : a.generated
  cont : Continuous a.W
  zero : a.W 0 = 0
  pos : 0 < T
  hTl : (T : ℝ≥0∞) ≤ a.life

/-- A simple stage whose lifetime is finite and ends with a landing on the `s`-ray, and whose path
avoids the opposite ray. -/
structure RecStage (a : Stage) (s : Side) (T : ℝ≥0) : Prop extends LiveStage a T where
  simple : N2_8.SimpleStage a
  life : a.life = (T : ℝ≥0∞)
  record : N2_8.NewRecord a s T
  opp : Disjoint a.path.realTrace s.opp.ray

/-- The landing point. -/
def land (a : Stage) (T : ℝ≥0) : ℝ := (a.η T).re

/-- The boundary value of the inverse chart at a real point. -/
def bd (a : Stage) (T : ℝ≥0) (x : ℝ) : ℂ := extendFrom H (a.unzip T) (x : ℂ)

namespace LiveStage

variable {a : Stage} {T : ℝ≥0} (h : LiveStage a T)
include h

theorem closed :
    ContinuousOn (a.zipChart T) (closure half) ∧
    MapsTo (a.zipChart T) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart T (pt z) = pt (a.unzip T z)) ∧
    a.zipChart T (pt 0) = pt (a.η T) ∧ a.zipChart T pole = pole ∧
    EqOn (a.zipChart T) (N6_3Inv.uzChart a.toDrive.realDriver T) (closure half) :=
  N42_1ClosedChart.zipChart_closed h.gen h.cont h.zero h.pos h.hTl

theorem driver_cont : Continuous a.toDrive.realDriver := h.cont.comp continuous_real_toNNReal

theorem driver_zero : a.toDrive.realDriver 0 = 0 := by
  simpa [Drive.realDriver] using h.zero

theorem track_mem_T : a.η T ∈ a.track T := ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩

theorem isCompact_track : IsCompact (a.track T) :=
  isCompact_Icc.image (N2_5.continuous_eta_of_generated h.gen)

theorem path_sub : a.path.trace ⊆ closure half := N4_1.trace_path_subset h.gen

theorem zip_real (x : ℝ) : a.zipChart T (realPt x) = pt (bd a T x) := by
  refine (h.closed.2.2.2.2.2 (N9_8.realPt_mem_closure_half x)).trans ?_
  exact N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (x : ℂ) ∈ Hbar)

theorem zip_half : MapsTo (a.zipChart T) half half :=
  (N42_1ZipAccess.zip_access h.gen h.cont h.zero h.pos h.hTl).1

theorem zip_off {p : Sph} (hp : p ∈ half) : a.zipChart T p ∉ pt '' a.track T := by
  have h1 := (N42_1ZipAccess.zip_access h.gen h.cont h.zero h.pos h.hTl).2.2 p hp
  rwa [N4_6PrefixGeom.trace_segment_generated h.gen] at h1

theorem zip_pole : a.zipChart T pole = pole := h.closed.2.2.2.2.1

theorem zip_loc : EqOn (localCoord (a.zipChart T)) (a.unzip T) H := fun z hz => by
  show value (a.zipChart T (pt z)) = _
  rw [h.closed.2.2.1 z hz]
  rfl

theorem zip_fin : ∀ p ∈ closure half, a.zipChart T p = pole → p = pole := fun p hp he => by
  rcases cl_cases hp with hp | rfl | ⟨x, rfl⟩
  · exact (pole_not_half (he ▸ h.zip_half hp)).elim
  · rfl
  · rw [h.zip_real] at he
    exact (pt_ne_pole _ he).elim

theorem unzip_diff : DifferentiableOn ℂ (a.unzip T) H :=
  QuantumZipper.RS.differentiableOn_fwdMapInv h.driver_cont h.driver_zero T.coe_nonneg

theorem unzip_maps : MapsTo (a.unzip T) H H := fun _ hz =>
  QuantumZipper.RS.fwdMapInv_mem_H h.driver_cont h.driver_zero T.coe_nonneg hz

theorem fwd_unzip {z : ℂ} (hz : z ∈ H) : fwdMap a.toDrive.realDriver T (a.unzip T z) = z :=
  QuantumZipper.RS.fwdMap_fwdMapInv h.driver_cont h.driver_zero T.coe_nonneg hz

theorem unzip_inj : InjOn (a.unzip T) H := fun z hz w hw he => by
  rw [← h.fwd_unzip hz, he, h.fwd_unzip hw]

theorem unzip_lift : Lift H (a.unzip T) (fun z => -N37_3.logTerm a.toDrive.realDriver T z) := by
  refine ⟨(N37_3.continuousOn_logTerm h.driver_cont h.driver_zero T.coe_nonneg).neg, fun z hz => ?_⟩
  have h1 := N6_4.hasDerivAt_fwdMapInv' h.driver_cont h.driver_zero T.coe_nonneg hz
  have h2 : deriv (a.unzip T) z = _ := h1.deriv
  rw [h2]
  have harg := N4_5X.argOf_exp (-logDerivFwd a.toDrive.realDriver T (a.unzip T z))
  simpa [N37_3.logTerm, Complex.neg_im, Stage.unzip] using harg

theorem bd_root : bd a T 0 = a.η T := by
  have h1 := h.zip_real 0
  rw [show realPt 0 = pt 0 by simp [realPt], h.closed.2.2.2.1] at h1
  exact (pt_inj h1).symm

/-- The boundary value off the track is a live real point, on the same side. -/
theorem bd_off {d : Side} {x : ℝ} (hx : x ∈ d.ray) (hoff : bd a T x ∉ a.track T) :
    ∃ y ∈ d.ray, bd a T x = (y : ℂ) ∧
      ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y : ℂ) T u ∧ u T = (x : ℂ) :=
  N42_1InverseOrder.inverse_live h.gen h.cont h.zero h.pos h.hTl hx hoff

theorem bd_cases (x : ℝ) : bd a T x ∈ a.track T ∨ ∃ y : ℝ, bd a T x = (y : ℂ) := by
  by_cases hm : bd a T x ∈ a.track T
  · exact Or.inl hm
  · by_cases hx : x = 0
    · rw [hx, h.bd_root]
      exact Or.inl h.track_mem_T
    · rcases N4_5H.ray_cases .left hx with hr | hr
      · obtain ⟨y, -, hy, -⟩ := h.bd_off hr hm
        exact Or.inr ⟨y, hy⟩
      · obtain ⟨y, -, hy, -⟩ := h.bd_off hr hm
        exact Or.inr ⟨y, hy⟩

theorem bd_continuous : Continuous (bd a T) := by
  have h1 : Continuous fun x : ℝ => a.zipChart T (realPt x) :=
    h.closed.1.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      fun x => N9_8.realPt_mem_closure_half x
  rw [continuous_iff_continuousAt] at h1 ⊢
  intro x
  have h2 : ContinuousAt value (a.zipChart T (realPt x)) := by
    rw [h.zip_real]
    exact N1_1.continuousAt_value _
  have h3 : bd a T = value ∘ fun x : ℝ => a.zipChart T (realPt x) := funext fun x => by
    show _ = value (a.zipChart T (realPt x))
    rw [h.zip_real]
    rfl
  rw [h3]
  exact ContinuousAt.comp (f := fun x : ℝ => a.zipChart T (realPt x)) h2 (h1 x)

/-- Far real points have live boundary values, arbitrarily far out. -/
theorem far (d : Side) (R : ℝ) :
    ∃ x ∈ d.ray, ∃ y ∈ d.ray, bd a T x = (y : ℂ) ∧ (y : ℂ) ∉ a.track T ∧ R < |y| := by
  obtain ⟨R₀, hR₀⟩ := h.isCompact_track.isBounded.subset_closedBall (0 : ℂ)
  set K : Set Sph := pt '' closedBall (0 : ℂ) (max R R₀)
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hKp : pole ∈ Kᶜ := by
    rintro ⟨w, -, hw⟩
    exact pt_ne_pole w hw
  have hseq : Tendsto (fun n : ℕ => realPt (d.sign * ((n : ℝ) + 1))) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun n => N9_8.realPt_mem_closure_half _⟩
    have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
    refine h1.comp (g := fun z : ℂ => (z : OnePoint ℂ))
      (f := fun n : ℕ => ((d.sign * ((n : ℝ) + 1) : ℝ) : ℂ)) ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).congr fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign, one_mul,
      abs_of_pos (by positivity)]
  have h2 : Tendsto (fun n : ℕ => a.zipChart T (realPt (d.sign * ((n : ℝ) + 1)))) atTop (𝓝 pole) := by
    have h3 := (h.closed.1 pole N17_2Chart.pole_mem).tendsto.comp hseq
    rwa [h.zip_pole] at h3
  obtain ⟨n, hn⟩ := (h2.eventually (hK.isOpen_compl.mem_nhds hKp)).exists
  have hx : d.sign * ((n : ℝ) + 1) ∈ d.ray := sign_mem d (by positivity)
  rw [h.zip_real] at hn
  have hbig : max R R₀ < ‖bd a T (d.sign * ((n : ℝ) + 1))‖ := by
    by_contra hle
    exact hn ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
  have hoff : bd a T (d.sign * ((n : ℝ) + 1)) ∉ a.track T := fun hm =>
    absurd (mem_closedBall_zero_iff.1 (hR₀ hm)) (not_le.2 ((le_max_right _ _).trans_lt hbig))
  obtain ⟨y, hy, hye, -⟩ := h.bd_off hx hoff
  refine ⟨_, hx, y, hy, hye, hye ▸ hoff, ?_⟩
  rw [hye, Complex.norm_real, Real.norm_eq_abs] at hbig
  exact (le_max_left _ _).trans_lt hbig

/-- A live real point is determined by its image. -/
theorem live_unique {s : Side} {x y y' : ℝ} (hy : y ∈ s.ray) (hy' : y' ∈ s.ray)
    (hu : ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y : ℂ) T u ∧ u T = (x : ℂ))
    (hv : ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y' : ℂ) T u ∧ u T = (x : ℂ)) :
    y = y' := by
  obtain ⟨u, hu, hux⟩ := hu
  obtain ⟨v, hv, hvx⟩ := hv
  rcases lt_trichotomy |y| |y'| with hlt | heq | hlt
  · have h1 := N42_1PhysicalMarks.forward_real_order h.driver_cont h.driver_zero T.coe_nonneg
      hy hy' hu hv hlt
    rw [hux, hvx] at h1
    exact (lt_irrefl _ h1).elim
  · rw [← sign_abs hy, ← sign_abs hy'] at heq
    exact sign_mul_cancel heq
  · have h1 := N42_1PhysicalMarks.forward_real_order h.driver_cont h.driver_zero T.coe_nonneg
      hy' hy hv hu hlt
    rw [hux, hvx] at h1
    exact (lt_irrefl _ h1).elim

/-- The unbounded component of the complement of the track is the image of the inverse chart. -/
theorem mem_image_of_unbounded {F : ℂ → ℂ} (hF : ContinuousOn F H)
    (hm : ∀ z ∈ H, F z ∈ H ∧ F z ∉ a.track T)
    (hub : ¬ Bornology.IsBounded (F '' H)) {z : ℂ} (hz : z ∈ H) :
    ∃ w ∈ H, a.unzip T w = F z := by
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree h.gen.1 h.hTl
    (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    h.gen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans h.hTl
  have hfill := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη h.driver_cont
    h.driver_zero (NNReal.coe_pos.2 h.pos) hηc
  rw [N42_1ZipAccess.track_eq_real_image] at hfill
  have hcl := h.isCompact_track.isClosed.closure_eq
  have hmem : F z ∈ H \ fwdHull a.toDrive.realDriver T := by
    refine ⟨(hm z hz).1, ?_⟩
    rw [hfill]
    rintro ⟨-, hc | hb⟩
    · exact (hm z hz).2 (hcl ▸ hc)
    · refine hub (hb.subset ?_)
      refine (convex_H.isPreconnected.image F hF).subset_connectedComponentIn ⟨z, hz, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(hm w hw).1, ?_⟩
      rw [hcl]
      exact (hm w hw).2
  have himg := QuantumZipper.RS.image_fwdMapInv_H h.driver_cont h.driver_zero T.coe_nonneg
  have hmem' : F z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver T := hmem
  rw [← himg] at hmem'
  exact hmem'

end LiveStage

namespace RecStage

variable {a : Stage} {s : Side} {T : ℝ≥0} (h : RecStage a s T)
include h

theorem eta_land : a.η T = (land a T : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact h.record.1)

theorem land_mem : land a T ∈ s.ray := h.record.2.1

/-- Real points of the track do not pass the landing. -/
theorem track_real {y : ℝ} (hy : (y : ℂ) ∈ a.track T) : s.sign * y ≤ s.sign * land a T := by
  obtain ⟨t, ht, hte⟩ := hy
  have hte' : a.η t = (y : ℂ) := hte
  rcases ht.2.lt_or_eq with hlt | rfl
  · have h1 := h.record.2.2 t hlt (by rw [hte', Complex.ofReal_im])
    rw [hte', Complex.ofReal_re] at h1
    exact h1.le
  · have h1 := h.eta_land.symm.trans hte'
    rw [Complex.ofReal_injective h1]

theorem path_trace : a.path.trace = pt '' a.track T :=
  N4_1.finite_stage_trace h.gen h.pos h.life

theorem eta_inj {t u : ℝ≥0} (ht : t ≤ T) (hu : u ≤ T) (he : a.η t = a.η u) : t = u := by
  have hlt : ∀ v : ℝ≥0, v < T → (v : ℝ≥0∞) < a.life := fun v hv => by
    rw [h.life]; exact ENNReal.coe_lt_coe.2 hv
  have hend : ∀ v : ℝ≥0, v < T → a.η v ≠ a.η T := fun v hv hve => by
    have h1 := h.record.2.2 v hv (by rw [hve]; exact h.record.1)
    rw [hve] at h1
    exact lt_irrefl _ h1
  rcases ht.lt_or_eq with ht | rfl
  · rcases hu.lt_or_eq with hu | rfl
    · exact h.simple.1 (hlt t ht) (hlt u hu) he
    · exact (hend t ht he).elim
  · rcases hu.lt_or_eq with hu | rfl
    · exact (hend u hu he.symm).elim
    · rfl

theorem path_ends : a.path.Simple ∧ a.path.start = pt 0 ∧ a.path.finish = realPt (land a T) := by
  have hraw := N4_1.finite_stage_path_raw h.gen h.pos h.life
  have hval : ∀ u : unitInterval, N4_1.finiteStageRaw a h.gen T u =
      pt (a.η ((T : ℝ) * (u : ℝ)).toNNReal) := fun u => rfl
  have hle : ∀ u : unitInterval, ((T : ℝ) * (u : ℝ)).toNNReal ≤ T := fun u =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg u.2.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hraw]
    refine N4_5B.simple_ofRaw fun u v huv => ?_
    rw [hval, hval] at huv
    have h1 := congrArg NNReal.toReal (h.eta_inj (hle u) (hle v) (pt_inj huv))
    rw [Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg u.2.1),
      Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg v.2.1)] at h1
    exact Subtype.ext (mul_left_cancel₀ (NNReal.coe_pos.2 h.pos).ne' h1)
  · rw [hraw, N4_3Rep.start_ofRaw, hval]
    simp [h.gen.1.1]
  · rw [hraw, N4_3Rep.finish_ofRaw, hval]
    simp only [Icc.coe_one, mul_one, Real.toNNReal_coe]
    rw [h.eta_land]
    rfl

theorem zip_zero : a.zipChart T (pt 0) = realPt (land a T) := by
  rw [h.closed.2.2.2.1, h.eta_land]
  rfl

theorem bd_zero : bd a T 0 = (land a T : ℂ) := by
  have h1 := h.zip_real 0
  rw [show realPt 0 = pt 0 by simp [realPt], h.zip_zero] at h1
  exact (pt_inj h1).symm

/-- **The closed inverse chart at a landing is injective.** -/
theorem injOn : InjOn (a.zipChart T) (closure half) := by
  set x := land a T
  have hx : 0 < s.sign * x := h.land_mem
  obtain ⟨hps, hp0, hp1⟩ := h.path_ends
  have hac : ContinuousOn (aff 1 x) (closure half) := (N17_2Chart.continuous_aff one_pos x).continuousOn
  set R : Curve := (alongRay s).map (aff 1 x)
  obtain ⟨hRs, hR0, hR1⟩ := N6_4.map_simple_ends isCompact_cl (alongRay_sub s) hac
    ((aff_injective one_pos).injOn) (alongRay_simple s)
  have hR0' : R.start = realPt x := by
    rw [hR0, N14_1.alongRay_start, aff_pt]
    simp [realPt]
  have hR1' : R.finish = pole := by
    rw [hR1, N14_1.alongRay_finish]
    rfl
  have hRt : ∀ p ∈ R.trace, p = pole ∨ ∃ y : ℝ, s.sign * x ≤ s.sign * y ∧ p = realPt y := by
    intro p hp
    rw [N4_1.trace_map_compact isCompact_cl (alongRay_sub s) hac] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    rcases alongRay_trace_cases hr with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨t + x, by rw [mul_add]; linarith, ?_⟩
      show pt (((1 : ℝ) : ℂ) * (t : ℂ) + (x : ℂ)) = pt ((t + x : ℝ) : ℂ)
      congr 1
      push_cast
      ring
  have hjoin : a.path.finish = R.start := hp1.trans hR0'.symm
  set U : Curve := a.path.join R
  have hUt : U.trace = a.path.trace ∪ R.trace := N42_1JoinGeometry.trace_join hjoin
  have hUs : U.Simple := by
    refine N42_1JoinGeometry.simple_join hps hRs hjoin ?_
    rintro z ⟨hz1, hz2⟩
    rw [h.path_trace] at hz1
    obtain ⟨w, hw, rfl⟩ := hz1
    rcases hRt _ hz2 with hz | ⟨y, hy, hz⟩
    · exact (pt_ne_pole w hz).elim
    · have hwy : w = (y : ℂ) := pt_inj hz
      rw [hwy] at hw
      have h1 : y = x := sign_mul_cancel (le_antisymm (h.track_real hw) hy)
      rw [hp1, hz, h1]
  have hUh : halfChord U := by
    refine ⟨(N31_6.start_join hjoin).trans hp0, (N31_6.finish_join hjoin).trans hR1', ?_⟩
    rw [hUt]
    refine union_subset h.path_sub fun p hp => ?_
    rcases hRt p hp with rfl | ⟨y, -, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact N9_8.realPt_mem_closure_half y
  have hUo : Disjoint U.realTrace s.opp.ray := by
    refine disjoint_left.2 fun y hy hyo => ?_
    have hy' : realPt y ∈ U.trace := hy
    rw [hUt] at hy'
    rcases hy' with hy' | hy'
    · exact disjoint_left.1 h.opp hy' hyo
    · rcases hRt _ hy' with hz | ⟨y', hy1, hz⟩
      · exact pt_ne_pole _ hz
      · rw [N61_1.realPt_injective hz] at hyo
        have := mem_opp.1 hyo
        linarith
  obtain ⟨-, hq, -, -, -, -, hq1, hqb, -⟩ := incident_side_of_free hUs hUh hUo
  obtain ⟨c, d, hc, hcd⟩ := factor_of_component hUo hq hqb hq1 h.closed.1 h.zip_half
    (h.unzip_diff.congr h.zip_loc)
    (fun z hz w hw he => h.unzip_inj hz hw (by rwa [h.zip_loc hz, h.zip_loc hw] at he))
    (fun p hp hm => by
      rw [hUt, h.path_trace] at hm
      rcases hm with hm | hm
      · exact h.zip_off hp hm
      · have hhalf := h.zip_half hp
        rcases hRt _ hm with hz | ⟨y, -, hz⟩
        · exact pole_not_half (hz ▸ hhalf)
        · exact realPt_not_half y (hz ▸ hhalf))
    (fun y => by
      rw [h.zip_real, hUt, h.path_trace]
      rcases h.bd_cases y with hm | ⟨w, hw⟩
      · exact Or.inl (Or.inl ⟨_, hm, rfl⟩)
      · exact Or.inr ⟨w, congrArg pt hw⟩)
    h.zip_pole h.zip_fin
    (by
      obtain ⟨u, -, y, hy, hye, -⟩ := h.far s.opp 0
      exact ⟨u, y, hy, (h.zip_real u).trans (congrArg pt hye)⟩)
  intro p hp r hr hpr
  have hinv := N17_2Chart.mapsTo_aff (inv_pos.2 hc) (-(c⁻¹ * d))
  have h1 := hcd (hinv hp)
  have h2 := hcd (hinv hr)
  simp only [Function.comp_apply, aff_aff_inv hc] at h1 h2
  exact aff_injective (inv_pos.2 hc)
    (hq.2.2.2.2.1.2 (hinv hp) (hinv hr) (h1.trans (hpr.trans h2.symm)))

/-- Every point of the `s`-ray has a live boundary value, beyond the landing. -/
theorem ray {x : ℝ} (hx : x ∈ s.ray) :
    ∃ y ∈ s.ray, s.sign * land a T < s.sign * y ∧ bd a T x = (y : ℂ) ∧ (y : ℂ) ∉ a.track T ∧
      ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y : ℂ) T u ∧ u T = (x : ℂ) := by
  set G : Set ℝ := {u | (bd a T u).im = 0 ∧ s.sign * land a T < s.sign * (bd a T u).re}
  have hreal : ∀ {w : ℂ}, w.im = 0 → w = (w.re : ℂ) := fun {w} hw =>
    Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hw)
  have hoff : ∀ {w : ℂ}, w.im = 0 → s.sign * land a T < s.sign * w.re → w ∉ a.track T :=
    fun {w} hw hlt hm => absurd (h.track_real (hreal hw ▸ hm)) (not_le.2 hlt)
  have hre : Continuous fun u => s.sign * (bd a T u).re :=
    continuous_const.mul (Complex.continuous_re.comp h.bd_continuous)
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    filter_upwards [(isOpen_lt continuous_const hre).mem_nhds hu.2,
      (h.isCompact_track.isClosed.isOpen_compl.preimage h.bd_continuous).mem_nhds
        (hoff hu.1 hu.2)] with v hv1 hv2
    rcases h.bd_cases v with hm | ⟨y, hy⟩
    · exact (hv2 hm).elim
    · exact ⟨by rw [hy, Complex.ofReal_im], hv1⟩
  have hsub : s.ray ⊆ G := by
    refine (isPreconnected_ray s).subset_of_closure_inter_subset hGo ?_ ?_
    · obtain ⟨u, hu, y, hy, hye, -, hR⟩ := h.far s |land a T|
      refine ⟨u, hu, by rw [hye, Complex.ofReal_im], ?_⟩
      rw [hye, Complex.ofReal_re, sign_abs hy, sign_abs h.land_mem]
      exact hR
    · rintro u ⟨hu, hur⟩
      have hcl : IsClosed {u | (bd a T u).im = 0 ∧ s.sign * land a T ≤ s.sign * (bd a T u).re} :=
        (isClosed_eq (Complex.continuous_im.comp h.bd_continuous) continuous_const).inter
          (isClosed_le continuous_const hre)
      have hsub : G ⊆ {u | (bd a T u).im = 0 ∧ s.sign * land a T ≤ s.sign * (bd a T u).re} :=
        fun v hv => ⟨hv.1, hv.2.le⟩
      obtain ⟨h1, h2⟩ := closure_minimal hsub hcl hu
      refine ⟨h1, lt_of_le_of_ne h2 fun he => ?_⟩
      have h3 : bd a T u = (land a T : ℂ) := by rw [hreal h1, sign_mul_cancel he]
      have h4 : realPt u = pt 0 := h.injOn (N9_8.realPt_mem_closure_half u)
        N6_6.pt_zero_mem_closure_half (by rw [h.zip_real, h3, h.zip_zero]; rfl)
      have h5 : (u : ℂ) = 0 := pt_inj h4
      have h6 : u = 0 := by exact_mod_cast h5
      rw [h6] at hur
      simp [Side.ray] at hur
  obtain ⟨h1, h2⟩ := hsub hx
  have h3 := hoff h1 h2
  obtain ⟨y, hy, hye, hu⟩ := h.bd_off hx h3
  rw [hye] at h2 h3
  exact ⟨y, hy, h2, hye, h3, hu⟩

/-- Every point beyond the landing is a boundary value on the `s`-ray. -/
theorem ray_surj {y : ℝ} (hy : s.sign * land a T < s.sign * y) :
    ∃ x ∈ s.ray, bd a T x = (y : ℂ) := by
  have hre : Continuous fun u => s.sign * (bd a T u).re :=
    continuous_const.mul (Complex.continuous_re.comp h.bd_continuous)
  have h0 : s.sign * (bd a T 0).re < s.sign * y := by
    rwa [h.bd_zero, Complex.ofReal_re]
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (isOpen_lt hre continuous_const) 0 h0
  have hu1 : s.sign * (ε / 2) ∈ s.ray := sign_mem s (half_pos hε)
  have hu1b : s.sign * (bd a T (s.sign * (ε / 2))).re < s.sign * y := hεb (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, N14_1.abs_sign, one_mul,
      abs_of_pos (half_pos hε)]
    linarith)
  obtain ⟨u₂, hu₂, y₂, hy₂, hye₂, -, hR⟩ := h.far s |y|
  have hu2b : s.sign * y < s.sign * (bd a T u₂).re := by
    rw [hye₂, Complex.ofReal_re, sign_abs hy₂]
    calc s.sign * y ≤ |s.sign * y| := le_abs_self _
      _ = |y| := by rw [abs_mul, N14_1.abs_sign, one_mul]
      _ < |y₂| := hR
  obtain ⟨x, hx, hxe⟩ := (isPreconnected_ray s).intermediate_value hu1 hu₂ hre.continuousOn
    ⟨hu1b.le, hu2b.le⟩
  obtain ⟨y', -, -, hy', -⟩ := h.ray hx
  refine ⟨x, hx, ?_⟩
  have hxe' : s.sign * (bd a T x).re = s.sign * y := hxe
  rw [hy', Complex.ofReal_re] at hxe'
  rw [hy', sign_mul_cancel hxe']

/-- On the opposite ray the boundary values near the root lie on the track. -/
theorem near_zero : ∃ r > 0, ∀ x ∈ Ioo (-r) r, x ∈ s.opp.ray → bd a T x ∈ a.track T := by
  have hre : Continuous fun u => s.sign * (bd a T u).re :=
    continuous_const.mul (Complex.continuous_re.comp h.bd_continuous)
  have h0 : 0 < s.sign * (bd a T 0).re := by
    rw [h.bd_zero, Complex.ofReal_re]
    exact h.land_mem
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hre) 0 h0
  refine ⟨r, hr, fun x hx hxo => ?_⟩
  by_contra hoff
  obtain ⟨y, hy, hye, -⟩ := h.bd_off hxo hoff
  have h1 : 0 < s.sign * (bd a T x).re := hrb (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact abs_lt.2 hx)
  rw [hye, Complex.ofReal_re] at h1
  exact absurd (mem_opp.1 hy) (not_lt.2 h1.le)

end RecStage

/-! ### The landing read from the force points -/

section Landing

open InteractingSLE.MartChar.RealFlow (rightImg)

theorem zero_mem_closure_ray (s : Side) : (0 : ℝ) ∈ closure s.ray := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨s.sign * (ε / 2), sign_mem s (half_pos hε), ?_⟩
  rw [dist_zero_left, Real.norm_eq_abs, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (half_pos hε)]
  linarith

/-- If all boundary values on the `s`-ray are off the track, then the stage has just landed on the
`s`-ray, beyond all earlier real points. -/
theorem LiveStage.record_of_edge {a : Stage} {s : Side} {T : ℝ≥0} (h : LiveStage a T)
    (hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life})
    (hedge : ∀ x ∈ s.ray, bd a T x ∉ a.track T) : N2_8.NewRecord a s T := by
  have hre : Continuous fun u => s.sign * (bd a T u).re :=
    continuous_const.mul (Complex.continuous_re.comp h.bd_continuous)
  have hreal : ∀ {w : ℂ}, w.im = 0 → w = (w.re : ℂ) := fun {w} hw =>
    Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hw)
  have hlt : ∀ u : ℝ≥0, u ≤ T → (a.η u).im = 0 → ∀ x ∈ s.ray,
      s.sign * (a.η u).re < s.sign * (bd a T x).re := by
    intro u hu hu0 x hx
    by_contra hle
    obtain ⟨x₂, hx₂, y₂, hy₂, hye₂, -, hR⟩ := h.far s |(a.η u).re|
    have h2 : s.sign * (a.η u).re < s.sign * (bd a T x₂).re := by
      rw [hye₂, Complex.ofReal_re, sign_abs hy₂]
      calc s.sign * (a.η u).re ≤ |s.sign * (a.η u).re| := le_abs_self _
        _ = |(a.η u).re| := by rw [abs_mul, N14_1.abs_sign, one_mul]
        _ < |y₂| := hR
    obtain ⟨x₃, hx₃, hx₃e⟩ := (isPreconnected_ray s).intermediate_value hx hx₂ hre.continuousOn
      ⟨not_lt.1 hle, h2.le⟩
    have hx₃e' : s.sign * (bd a T x₃).re = s.sign * (a.η u).re := hx₃e
    obtain ⟨y₃, -, hy₃, -⟩ := h.bd_off hx₃ (hedge x₃ hx₃)
    refine hedge x₃ hx₃ ?_
    rw [hy₃, Complex.ofReal_re] at hx₃e'
    rw [hy₃, sign_mul_cancel hx₃e', ← hreal hu0]
    exact ⟨u, ⟨bot_le, hu⟩, rfl⟩
  have him : (a.η T).im = 0 := by
    have hcl : IsClosed {u | (bd a T u).im = 0} :=
      isClosed_eq (Complex.continuous_im.comp h.bd_continuous) continuous_const
    have h1 := closure_minimal (fun x (hx : x ∈ s.ray) => by
      obtain ⟨y, -, hy, -⟩ := h.bd_off hx (hedge x hx)
      show (bd a T x).im = 0
      rw [hy, Complex.ofReal_im]) hcl (zero_mem_closure_ray s)
    rw [← h.bd_root]
    exact h1
  have hle : ∀ u : ℝ≥0, u ≤ T → (a.η u).im = 0 → s.sign * (a.η u).re ≤ s.sign * (a.η T).re := by
    intro u hu hu0
    have h1 := closure_minimal (fun x (hx : x ∈ s.ray) => (hlt u hu hu0 x hx).le)
      (isClosed_le continuous_const hre) (zero_mem_closure_ray s)
    rw [← h.bd_root]
    exact h1
  have hne : ∀ u : ℝ≥0, u < T → (a.η u).im = 0 → s.sign * (a.η u).re < s.sign * (a.η T).re := by
    intro u hu hu0
    refine lt_of_le_of_ne (hle u hu.le hu0) fun he => hu.ne ?_
    refine hinj ((ENNReal.coe_le_coe.2 hu.le).trans h.hTl) h.hTl ?_
    rw [hreal hu0, hreal him, sign_mul_cancel he]
  refine ⟨him, ?_, hne⟩
  have h0 := hne 0 h.pos (by rw [h.gen.1.1]; rfl)
  rw [h.gen.1.1, Complex.zero_re, mul_zero] at h0
  exact h0

theorem LiveStage.refl {a : Stage} {T : ℝ≥0} (h : LiveStage a T) : LiveStage (N1_1.reflStage a) T :=
  ⟨N1_1.generated_refl h.gen, h.cont.neg, by
    show -a.W 0 = 0
    rw [h.zero, neg_zero], h.pos, h.hTl⟩

/-- After a collision at the right edge, the collided force points are those up to the tip. -/
theorem LiveStage.collided_iff {b : Stage} {T : ℝ≥0} (h : LiveStage b T)
    (hz : rightImg b.toDrive.realDriver 0 T = b.toDrive.realDriver T) (x : ℝ) :
    rightImg b.toDrive.realDriver x T = b.toDrive.realDriver T ↔ x ≤ (b.η T).re := by
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree h.gen.1 h.hTl
    (U := b.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => b.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    h.gen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans h.hTl
  have hTr : (0 : ℝ) < T := NNReal.coe_pos.2 h.pos
  have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη h.driver_cont
    h.driver_zero hTr hηc
  have htip : extendFrom H (fwdMapInv b.toDrive.realDriver T) 0 = b.η T := by
    have h1 := h.bd_root
    unfold bd at h1
    rw [Complex.ofReal_zero] at h1
    exact h1
  exact InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision h.driver_cont
    h.driver_zero hTr.le hB htip hz x

/-- A nonpositive jump at `0` on the right side of the updated word forces a collision at the right
edge, and the jump is the old reading at the tip. -/
theorem LiveStage.right_jump {b : Stage} {T : ℝ≥0} (h : LiveStage b T) {n : ℕ} {x ρ : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j)
    (hlt : (∑ j, if rightImg b.toDrive.realDriver (x j) T = b.toDrive.realDriver T then ρ j else 0) < 0) :
    rightImg b.toDrive.realDriver 0 T = b.toDrive.realDriver T ∧ 0 ≤ (b.η T).re ∧
      (∑ j, if rightImg b.toDrive.realDriver (x j) T = b.toDrive.realDriver T then ρ j else 0) =
        ∑ j, if |x j| ≤ |(b.η T).re| then ρ j else 0 := by
  obtain ⟨j, hj⟩ : ∃ j, rightImg b.toDrive.realDriver (x j) T = b.toDrive.realDriver T := by
    by_contra hno
    push_neg at hno
    rw [Finset.sum_eq_zero fun j _ => if_neg (hno j)] at hlt
    exact lt_irrefl _ hlt
  have hz : rightImg b.toDrive.realDriver 0 T = b.toDrive.realDriver T :=
    le_antisymm (hj ▸ InteractingSLE.MartChar.RealFlow.rightImg_mono_index h.driver_cont T.coe_nonneg (hx j))
      (InteractingSLE.MartChar.RealFlow.le_rightImg h.driver_cont 0 T.coe_nonneg)
  have htip : 0 ≤ (b.η T).re := (hx j).trans ((h.collided_iff hz (x j)).1 hj)
  refine ⟨hz, htip, Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl⟩
  rw [h.collided_iff hz (x i), abs_of_nonneg (hx i), abs_of_nonneg htip]

/-- **The landing.** If the updated word is ordered but not ready, while the readings of the old word
on the side `s.opp` stay above `-2`, then the stage has landed on the `s`-ray. The reading of the
updated word at `0` is the old reading at the landing point, and is at most `-2`. -/
theorem LiveStage.record_of_force {w : Word} {s : Side} {a : Stage} {T : ℝ≥0} (h : LiveStage a T)
    (hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) (hw : w.ordered)
    (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r)
    (hL : ∀ i : Fin w.left.length, a.toDrive.left w i T =
      -rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length, a.toDrive.right w j T =
      rightImg a.toDrive.realDriver (w.xR j) T)
    (hord : (a.reword w T).ordered) (hnr : ¬ (a.reword w T).ready) :
    N2_8.NewRecord a s T ∧ (a.reword w T).cum s 0 = w.cum s |(a.η T).re| ∧
      w.cum s |(a.η T).re| ≤ -2 := by
  have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
  -- both sides
  have hside : ∀ d : Side, (a.reword w T).cum d 0 ≤ -2 →
      (∀ x ∈ d.ray, bd a T x ∉ a.track T) ∧
        (a.reword w T).cum d 0 = w.cum d |(a.η T).re| := by
    intro d hd
    cases d with
    | right =>
      have he : (a.reword w T).cum .right 0 = ∑ j : Fin w.right.length,
          if rightImg a.toDrive.realDriver (w.xR j) T = a.toDrive.realDriver T then w.ρR j else 0 := by
        rw [N4_6TipClass.cum_right_open]
        exact Finset.sum_congr rfl fun j _ => if_congr (by rw [hR j, hWT]) rfl rfl
      rw [he] at hd ⊢
      obtain ⟨hz, -, hsum⟩ := h.right_jump (fun j => hw.2.2.2 j) (hd.trans_lt (by norm_num))
      refine ⟨fun x hx => ?_, hsum⟩
      refine N42_1NewBank.right_edge_off h.gen h.cont h.zero h.pos h.hTl ?_
      rw [hz, hWT, sub_self]
      simpa [Side.ray, Side.sign] using hx
    | left =>
      have hdr : (N1_1.reflStage a).toDrive.realDriver = fun r => -a.toDrive.realDriver r := rfl
      have he : (a.reword w T).cum .left 0 = ∑ i : Fin w.left.length,
          if rightImg (N1_1.reflStage a).toDrive.realDriver (-w.xL i) T =
            (N1_1.reflStage a).toDrive.realDriver T then w.ρL i else 0 := by
        rw [N4_6TipClass.cum_left_open]
        refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
        rw [hL i, hdr, ← hWT]
        constructor <;> intro h1 <;> linarith
      rw [he] at hd ⊢
      obtain ⟨hz, -, hsum⟩ := h.refl.right_jump (fun i => neg_nonneg.2 (hw.2.1 i))
        (hd.trans_lt (by norm_num))
      refine ⟨fun x hx => ?_, ?_⟩
      · refine N42_1NewBank.left_edge_off h.gen h.cont h.zero h.pos h.hTl ?_
        rw [hdr] at hz
        beta_reduce at hz
        rw [hz, neg_neg, hWT, sub_self]
        simpa [Side.ray, Side.sign] using hx
      · rw [hsum]
        refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
        have h1 : ((N1_1.reflStage a).η T).re = -(a.η T).re := by
          simp [N1_1.reflStage, InteractingSLE.LP.reflectC]
        rw [h1, abs_neg, abs_neg]
        rfl
  obtain ⟨d, hd⟩ : ∃ d : Side, (a.reword w T).cum d 0 ≤ -2 := by
    by_contra hno
    push_neg at hno
    exact hnr (N61_1.ready_of hord hno)
  obtain ⟨hedge, hcum⟩ := hside d hd
  have hds : d = s := by
    by_contra hne
    have hdo : d = s.opp := by cases d <;> cases s <;> simp_all [Side.opp]
    rw [hcum, hdo] at hd
    exact absurd (hopp _ (abs_nonneg _)) (not_lt.2 hd)
  subst hds
  exact ⟨h.record_of_edge hinj hedge, hcum, hcum ▸ hd⟩

/-- The updated word is ordered as soon as its force points are the images of the old ones. -/
theorem LiveStage.ordered_of_force {w : Word} {a : Stage} {T : ℝ≥0} (h : LiveStage a T)
    (hw : w.ordered)
    (hL : ∀ i : Fin w.left.length, a.toDrive.left w i T =
      -rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length, a.toDrive.right w j T =
      rightImg a.toDrive.realDriver (w.xR j) T) : (a.reword w T).ordered := by
  have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
  have hc := h.driver_cont
  have hcn : Continuous fun r => -a.toDrive.realDriver r := hc.neg
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩
  · rw [N15_1M.xL_rw, N15_1M.xL_rw, hL, hL]
    have h1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hcn T.coe_nonneg
      (neg_le_neg (hw.1 (show Fin.cast N15_1M.length_left_rw i ≤ Fin.cast N15_1M.length_left_rw j from hij)))
    linarith
  · rw [N15_1M.xL_rw, hL]
    have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hcn
      (-w.xL (Fin.cast N15_1M.length_left_rw i)) T.coe_nonneg
    linarith
  · rw [N15_1M.xR_rw, N15_1M.xR_rw, hR, hR]
    have h1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hc T.coe_nonneg
      (hw.2.2.1 (show Fin.cast N15_1M.length_right_rw i ≤ Fin.cast N15_1M.length_right_rw j from hij))
    linarith
  · rw [N15_1M.xR_rw, hR]
    have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hc
      (w.xR (Fin.cast N15_1M.length_right_rw j)) T.coe_nonneg
    linarith

/-- The landing stage of a step of a cursor: everything the coupling reads from it. -/
theorem recStage_of_force {w : Word} {s : Side} {a : Stage} (hgen : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg8 : a ∈ N2_8Transfer.G8) (hpos : 0 < a.life)
    (hfin : a.life ≠ ⊤) (hw : w.ordered) (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r)
    (hdisj : Disjoint a.path.realTrace s.opp.ray)
    (hL : ∀ i : Fin w.left.length, a.toDrive.left w i a.life.toNNReal =
      -rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal)
    (hR : ∀ j : Fin w.right.length, a.toDrive.right w j a.life.toNNReal =
      rightImg a.toDrive.realDriver (w.xR j) a.life.toNNReal)
    (hnr : ¬ (a.reword w a.life.toNNReal).ready) :
    RecStage a s a.life.toNNReal ∧ (a.reword w a.life.toNNReal).ordered ∧
      (a.reword w a.life.toNNReal).cum s 0 = w.cum s |land a a.life.toNNReal| ∧
      w.cum s |land a a.life.toNNReal| ≤ -2 := by
  have hT : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hl : LiveStage a a.life.toNNReal :=
    ⟨hgen, hW, h0, ENNReal.toNNReal_pos hpos.ne' hfin, hT.le⟩
  have hinj := N2_8Transfer.injOn_of_injCond (N2_5.continuous_eta_of_generated hgen) hg8.2.2.2.2.2.2
  have hord := hl.ordered_of_force hw hL hR
  obtain ⟨hrec, hcum, hle⟩ := hl.record_of_force hinj hw hopp hL hR hord hnr
  exact ⟨⟨hl, N2_8Transfer.simpleStage_of_mem hg8, hT.symm, hrec, hdisj⟩, hord, hcum, hle⟩

/-- What a step of a cursor knows about a stage of finite life: the updated word is not ready, and its
force points are the images of the old ones. -/
def Lands (a : Stage) (w : Word) : Prop :=
  a.life ≠ ⊤ →
    ¬ (a.reword w a.life.toNNReal).ready ∧
    (∀ i : Fin w.left.length, a.toDrive.left w i a.life.toNNReal =
      -rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal) ∧
    (∀ j : Fin w.right.length, a.toDrive.right w j a.life.toNNReal =
      rightImg a.toDrive.realDriver (w.xR j) a.life.toNNReal)

theorem recStage_of_gen {w : Word} {s : Side} {a : Stage} (hg : a ∈ N4_6Gen.Gen)
    (hg8 : a ∈ N2_8Transfer.G8) (hpos : 0 < a.life) (hdisj : Disjoint a.path.realTrace s.opp.ray)
    (hw : w.ordered) (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r) (hl : Lands a w)
    (hfin : a.life ≠ ⊤) :
    RecStage a s a.life.toNNReal ∧ (a.reword w a.life.toNNReal).ordered ∧
      (a.reword w a.life.toNNReal).cum s 0 = w.cum s |land a a.life.toNNReal| ∧
      w.cum s |land a a.life.toNNReal| ≤ -2 :=
  recStage_of_force (N4_6Gen.generated_of_mem hg) hg.1.1.1 hg.1.2.1 hg8 hpos hfin hw hopp hdisj
    (hl hfin).2.1 (hl hfin).2.2 (hl hfin).1

/-- The end of a stage of finite life. -/
theorem endpoint_of_gen {w : Word} {s : Side} {a : Stage} (hg : a ∈ N4_6Gen.Gen)
    (hg8 : a ∈ N2_8Transfer.G8) (hpos : 0 < a.life) (hdisj : Disjoint a.path.realTrace s.opp.ray)
    (hw : w.ordered) (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r) (hl : Lands a w)
    (hfin : a.life ≠ ⊤) :
    ∃ x₀ ∈ s.ray, a.path.finish = realPt x₀ ∧ a.η a.life.toNNReal = (x₀ : ℂ) ∧
      N2_8.NewRecord a s a.life.toNNReal ∧ w.cum s |x₀| ≤ -2 := by
  obtain ⟨hr, -, -, hle⟩ := recStage_of_gen hg hg8 hpos hdisj hw hopp hl hfin
  exact ⟨land a a.life.toNNReal, hr.land_mem, hr.path_ends.2.2, hr.eta_land, hr.record, hle⟩

/-- The path of a good stage is simple. -/
theorem path_simple_of_gen {w : Word} {s : Side} {a : Stage} (hg : a ∈ N4_6Gen.Gen)
    (hg8 : a ∈ N2_8Transfer.G8) (hpos : 0 < a.life) (hdisj : Disjoint a.path.realTrace s.opp.ray)
    (hw : w.ordered) (hopp : ∀ r : ℝ, 0 ≤ r → -2 < w.cum s.opp r) (hl : Lands a w) :
    a.path.Simple := by
  by_cases htop : a.life = ⊤
  · exact (N4_5I.path_good (N4_6Gen.generated_of_mem hg) (N2_8Transfer.simpleStage_of_mem hg8) htop).1
  · exact (recStage_of_gen hg hg8 hpos hdisj hw hopp hl htop).1.path_ends.1

end Landing

/-! ### Pockets from self-maps of the half-plane -/

theorem isRegion_half : IsRegion half :=
  ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_H,
    IsConnected.image (s := H) ⟨⟨_, I_mem_H⟩, convex_H.isPreconnected⟩ _
      OnePoint.continuous_coe.continuousOn⟩

/-- A conformal self-map `Θ` of the half-plane that extends injectively to the closed half-plane,
fixes `0` and `∞` and maps the `s`-ray onto itself is the chart of a pocket: the pocket on side
`s` of the image of the opposite ray. -/
theorem pocket_of_selfmap {Θ : SphereMap} {s : Side} {α : ℂ → ℝ}
    (hc : ContinuousOn Θ (closure half)) (hi : InjOn Θ (closure half)) (hm : MapsTo Θ half half)
    (hd : DifferentiableOn ℂ (localCoord Θ) H) (h0 : Θ (pt 0) = pt 0) (h1 : Θ pole = pole)
    (hr : Θ '' s.physicalRay = s.physicalRay) (hα : Lift H (localCoord Θ) α)
    (hα0 : ∀ x ∈ s.ray, Tendsto α (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ (q : Pocket) (M : Curve), q.chart = Θ ∧ q.arg = α ∧ q.side = s ∧ q.ofChord M ∧
      q.base = s.physicalRay ∧ M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
  set M : Curve := (alongRay s.opp).map Θ
  obtain ⟨hMs, hM0, hM1⟩ := N6_4.map_simple_ends isCompact_cl (alongRay_sub s.opp) hc hi
    (alongRay_simple s.opp)
  have hM0' : M.start = pt 0 := by rw [hM0, N14_1.alongRay_start, h0]
  have hM1' : M.finish = pole := by rw [hM1, N14_1.alongRay_finish, h1]
  have hMt : M.trace = Θ '' (alongRay s.opp).trace :=
    N4_1.trace_map_compact isCompact_cl (alongRay_sub s.opp) hc
  have hMo : M.openTrace = Θ '' s.opp.physicalRay := by
    rw [openTrace_of_simple hMs, hM0', hM1', hMt, trace_eq_ends_union_openTrace,
      N14_1.alongRay_start, N14_1.alongRay_finish, N14_1.alongRay_openTrace]
    ext p
    constructor
    · rintro ⟨⟨r, (rfl | rfl) | hr, rfl⟩, hn⟩
      · exact (hn (Or.inl h0)).elim
      · exact (hn (Or.inr h1)).elim
      · exact ⟨r, hr, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨⟨realPt t, Or.inr ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
      rintro (h | h)
      · have h2 : (t : ℂ) = 0 := pt_inj (hi (N9_8.realPt_mem_closure_half t)
          N6_6.pt_zero_mem_closure_half (h.trans h0.symm))
        have h3 : t = 0 := by exact_mod_cast h2
        rw [h3] at ht
        simp [Side.ray] at ht
      · exact pt_ne_pole _ (hi (N9_8.realPt_mem_closure_half t) N17_2Chart.pole_mem
          (h.trans h1.symm))
  have hdisj : Disjoint s.physicalRay M.trace := by
    refine disjoint_left.2 fun p hp hpM => ?_
    rw [← hr] at hp
    rw [hMt] at hpM
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    obtain ⟨r, hrt, hre⟩ := hpM
    have hrt' := hi (alongRay_sub s.opp hrt) (N9_8.realPt_mem_closure_half t) hre
    rw [hrt'] at hrt
    rcases alongRay_trace_cases hrt with hz | ⟨u, hu, hz⟩
    · exact pt_ne_pole _ hz
    · rw [← N61_1.realPt_injective hz, opp_sign, neg_mul] at hu
      have ht' : 0 < s.sign * t := ht
      linarith
  have hpt := fun z (hz : z ∈ H) => localCoord_of_half hm hz
  have hinj : InjOn (localCoord Θ) H := fun z hz w hw he =>
    pt_inj (hi (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) (by
      rw [(hpt z hz).2, (hpt w hw).2, he]))
  set D : Set ℂ := localCoord Θ '' H with hD
  have hDo : IsOpen D := QuantumZipper.CA.isOpen_image_of_injOn isOpen_H hd hinj isOpen_H subset_rfl
  have hDc : IsConnected D := ⟨⟨_, _, I_mem_H, rfl⟩, convex_H.isPreconnected.image _ hd.continuousOn⟩
  have hDΘ : pt '' D = Θ '' half := by
    rw [hD, half, image_image, image_image]
    exact image_congr fun z hz => (hpt z hz).2.symm
  set A : Set ℂ := H \ M.finiteTrace
  have hDA : D ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hpt z hz).1, fun hmem => ?_⟩
    have hmem' : pt (localCoord Θ z) ∈ M.trace := hmem
    rw [← (hpt z hz).2, hMt] at hmem'
    obtain ⟨r, hrt, hre⟩ := hmem'
    have he := hi (alongRay_sub s.opp hrt) (subset_closure ⟨z, hz, rfl⟩) hre
    rcases alongRay_trace_cases hrt with hz' | ⟨u, -, hz'⟩
    · exact pt_ne_pole z (he.symm.trans hz')
    · exact not_real_of_H hz u (he.symm.trans hz')
  have hDcl : closure D ∩ A ⊆ D := by
    rintro w ⟨hw, hwA⟩
    have hcl : IsClosed (pt ⁻¹' (Θ '' closure half)) :=
      (isCompact_cl.image_of_continuousOn hc).isClosed.preimage OnePoint.continuous_coe
    have hsub : D ⊆ pt ⁻¹' (Θ '' closure half) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨pt z, subset_closure ⟨z, hz, rfl⟩, (hpt z hz).2⟩
    obtain ⟨p, hp, hpe⟩ := closure_minimal hsub hcl hw
    rcases cl_cases hp with ⟨z, hz, rfl⟩ | rfl | ⟨x, rfl⟩
    · exact ⟨z, hz, pt_inj ((hpt z hz).2.symm.trans hpe)⟩
    · exact (pt_ne_pole w (hpe.symm.trans h1)).elim
    · by_cases hx : x = 0
      · have h2 : pt w = realPt 0 := by
          rw [← hpe, hx, show realPt 0 = pt 0 by simp [realPt], h0]
        exact (not_real_of_H hwA.1 0 h2).elim
      · rcases N4_5H.ray_cases s hx with hs | hs
        · have h2 : Θ (realPt x) ∈ s.physicalRay := hr ▸ ⟨realPt x, ⟨x, hs, rfl⟩, rfl⟩
          obtain ⟨y, -, hy⟩ := h2
          exact (not_real_of_H hwA.1 y (hpe.symm.trans hy.symm)).elim
        · have h2 : pt w ∈ M.openTrace := by
            rw [hMo, ← hpe]
            exact ⟨realPt x, ⟨x, hs, rfl⟩, rfl⟩
          obtain ⟨t, ht, hte⟩ := h2
          exact (hwA.2 ⟨t, Ioo_subset_Icc_self ht, hte⟩).elim
  have hcomp : IsComp A D := by
    obtain ⟨w, hw⟩ := hDc.nonempty
    refine ⟨w, hDA hw, Subset.antisymm (hDc.isPreconnected.subset_connectedComponentIn hw hDA) ?_⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hDo
      ⟨w, mem_connectedComponentIn (hDA hw), hw⟩ fun v hv => ?_
    exact hDcl ⟨hv.1, connectedComponentIn_subset _ _ hv.2⟩
  let W : Window := ⟨D, hDo⟩
  let q : Pocket := ⟨s, 0, 1, W, Θ, α⟩
  have hstrip : StripChart Θ (pt '' D) (pt 0) pole := by
    refine ⟨⟨⟨⟨isRegion_half, ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ hDo,
      hDc.image _ OnePoint.continuous_coe.continuousOn⟩, ?_, hc.mono subset_closure, ?_⟩, hc⟩,
      h0, h1⟩, hi⟩
    · rw [hDΘ]
      exact (hi.mono subset_closure).bijOn_image
    · rintro z ⟨w, hw, hwz⟩ -
      rw [← pt_inj hwz]
      exact hd.differentiableAt (isOpen_H.mem_nhds hw)
  have hbase : q.base = s.physicalRay := hr
  have harc : q.arc M = M := N1_1.part_zero_one M
  refine ⟨q, M, rfl, rfl, rfl, ⟨le_rfl, zero_lt_one, le_rfl, hcomp, ?_, hbase.le, ?_, ?_, ?_, hα, hα0⟩,
    hbase, hMs, ⟨hM0', hM1', ?_⟩, ?_⟩
  · show StripChart Θ (pt '' D) M.start M.finish
    rw [hM0', hM1']
    exact hstrip
  · rw [hbase]
    exact hdisj
  · rw [harc, hMo]
    rfl
  · rw [harc]
    exact hMs
  · rw [hMt]
    have hcl := hm.closure_of_continuousOn hc
    exact image_subset_iff.2 fun p hp => hcl (alongRay_sub s.opp hp)
  · exact disjoint_left.2 fun y hyM hyr => disjoint_left.1 hdisj ⟨y, hyr, rfl⟩ hyM

/-- If a pocket chart is real near `0`, then its argument vanishes there. -/
theorem arg_tendsto_near_zero {q : Pocket} {C : Curve} (hq : q.ofChord C)
    (hq1 : q.chart pole = pole) {r : ℝ} (hr : 0 < r)
    (hreal : ∀ x ∈ Ioo (-r) r, ∃ y : ℝ, q.chart (realPt x) = realPt y) :
    ∀ x ∈ Ioo (-r) r, Tendsto q.arg (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hpf := N4_5J.pocket_facts hq
  have hcal := hq.2.2.2.2.2.2.2.2.2
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hqi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hcont : ContinuousOn (localCoord q.chart)
      (QuantumZipper.H ∪ Complex.ofReal '' Ioo (-r) r) := by
    have hsub : ∀ z ∈ QuantumZipper.H ∪ Complex.ofReal '' Ioo (-r) r, pt z ∈ closure half := by
      rintro z (hz | ⟨x, -, rfl⟩)
      · exact subset_closure ⟨z, hz, rfl⟩
      · exact N9_8.realPt_mem_closure_half x
    intro z hz
    have hne : q.chart (pt z) ≠ pole := fun he =>
      pt_ne_pole z (hqi (hsub z hz) N17_2Chart.pole_mem (he.trans hq1.symm))
    have h1 : ContinuousAt value (q.chart (pt z)) := by
      rw [← N17_2Chart.pt_value hne]
      exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => q.chart (pt w)) h1
      ((hqc _ (hsub z hz)).comp OnePoint.continuous_coe.continuousWithinAt hsub)
  have hreg : ∀ x ∈ Ioo (-r) r, N6_4.TurnRegular (localCoord q.chart) q.arg x := fun x hx =>
    N6_4.turnRegular_of isOpen_Ioo hcont hpf.1 (fun u hu => by
      obtain ⟨y, hy⟩ := hreal u hu
      show (value (q.chart (realPt u))).im = 0
      rw [hy]
      exact Complex.ofReal_im y) hpf.2.1 hpf.2.2.1 hcal.1 hx
  have hmem : q.side.sign * (r / 2) ∈ Ioo (-r) r := by
    refine abs_lt.1 ?_
    rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (half_pos hr)]
    linarith
  exact fun x hx => N6_4.anchored_turn hreg hmem (hcal.2 _ (sign_mem _ (half_pos hr))) x hx

/-- The argument of a conjugate: if `g ∘ f = F` on the half-plane, a lift for `F` and a lift for
`g` give a lift for `f`. -/
theorem lift_of_comp {f g F : ℂ → ℂ} {β γ : ℂ → ℝ} (hf : DifferentiableOn ℂ f H)
    (hg : DifferentiableOn ℂ g H) (hfm : MapsTo f H H) (hgf : EqOn (g ∘ f) F H)
    (hF : Lift H F β) (hG : Lift H g γ) : Lift H f (fun z => β z - γ (f z)) := by
  refine ⟨hF.1.sub (hG.1.comp hf.continuousOn hfm), fun z hz => ?_⟩
  have h1 := (hg.differentiableAt (isOpen_H.mem_nhds (hfm hz))).hasDerivAt
  have h2 := (hf.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
  have h3 : deriv F z = deriv g (f z) * deriv f z := by
    rw [← (h1.comp z h2).deriv]
    exact ((hgf.eventuallyEq_of_mem (isOpen_H.mem_nhds hz)).deriv_eq).symm
  have h4 := hG.2 (f z) (hfm hz)
  have h5 := N5_3LiftDivide.argOf_quotient (hF.2 z hz) h4
  rwa [h3, mul_div_cancel_left₀ _ h4.1] at h5

/-! ### Conjugation -/

/-- **Conjugation of a pocket by two stopped charts.** The pocket chart `q` maps the path of `b`
to the path of `a`; both stages stop at a landing on the side `s` of the pocket. -/
theorem exists_conj_pocket {k : ℝ} {s : Side} {q : Pocket} {C : Curve} {a b : Stage}
    {S T : ℝ≥0} (hq : q.ofChord C) (hqs : q.side = s) (hqb : q.base = s.physicalRay)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    (ha : RecStage a s S) (hb : RecStage b s T) (hab : b.path.map q.chart = a.path) :
    ∃ (q' : Pocket) (M : Curve),
      M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧
      q'.ofChord M ∧ q'.side = s ∧ q'.base = s.physicalRay ∧
      q'.chart (pt 0) = pt 0 ∧ q'.chart pole = pole ∧
      EqOn (a.zipChart S ∘ q'.chart) (q.chart ∘ b.zipChart T) (closure half) ∧
      (∀ h : HField, q'.inPocket k (a.active k h S) = b.active k (q.inPocket k h) T) ∧
      (∀ x ∈ s.ray, ∃ y ∈ s.ray,
        extendFrom H (b.unzip T) (x : ℂ) = (y : ℂ) ∧ (y : ℂ) ∉ b.track T ∧
        extendFrom H (a.unzip S) ((q'.atReal x : ℝ) : ℂ) = ((q.atReal y : ℝ) : ℂ) ∧
        ((q.atReal y : ℝ) : ℂ) ∉ a.track S ∧
        (∀ y' ∈ s.ray, (y' : ℂ) ∉ b.track T →
          ((∃ u, IsForwardSol b.toDrive.realDriver (y' : ℂ) T u ∧ u T = (x : ℂ)) ↔ y' = y)) ∧
        (∀ y' ∈ s.ray, (y' : ℂ) ∉ a.track S →
          ((∃ u, IsForwardSol a.toDrive.realDriver (y' : ℂ) S u ∧
            u S = ((q'.atReal x : ℝ) : ℂ)) ↔ y' = q.atReal y))) ∧
      ∃ r > 0,
        (∀ x ∈ Ioo (-r) r, ∃ y : ℝ, q'.chart (realPt x) = realPt y ∧
          (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
        (∀ x ∈ Ioo (-r) r, Tendsto q'.arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
  have hpf := N4_5J.pocket_facts hq
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hqi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hqin : onSphere q.dom ⊆ half := (N6_6Region.dom_in hq).trans sdiff_subset
  have hqm : MapsTo q.chart half half := fun p hp => hqin (hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo hp)
  have hqcl : MapsTo q.chart (closure half) (closure half) := hqm.closure_of_continuousOn hqc
  obtain ⟨hat, hatm, hainv, -⟩ := atReal_realInv_props hq hqs hqb hq0 hq1
  have hcal := hq.2.2.2.2.2.2.2.2.2
  rw [Pocket.calibrated, hqs] at hcal
  -- paths and tracks
  have htr : pt '' a.track S = q.chart '' (pt '' b.track T) := by
    rw [← ha.path_trace, ← hb.path_trace, ← hab]
    exact N4_1.trace_map_compact isCompact_cl hb.path_sub hqc
  have hland : q.atReal (land b T) = land a S := by
    have h1 := (N6_4.map_simple_ends isCompact_cl hb.path_sub hqc hqi hb.path_ends.1).2.2
    rw [hab, ha.path_ends.2.2, hb.path_ends.2.2, (hat _ hb.land_mem).2] at h1
    exact (N61_1.realPt_injective h1).symm
  have hatlt : ∀ {x y : ℝ}, x ∈ s.ray → y ∈ s.ray →
      (s.sign * q.atReal x < s.sign * q.atReal y ↔ s.sign * x < s.sign * y) := by
    intro x y hx hy
    have h1 := hatm.lt_iff_lt hx hy
    have h2 := hatm.lt_iff_lt hy hx
    cases s <;> simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff] <;> assumption
  -- the composite `G = q ∘ b.zip`
  set G : SphereMap := q.chart ∘ b.zipChart T with hG
  have hGc : ContinuousOn G (closure half) := hqc.comp hb.closed.1 hb.closed.2.1
  have hGi : InjOn G (closure half) := hqi.comp hb.injOn hb.closed.2.1
  have hGm : MapsTo G half half := hqm.comp hb.zip_half
  have hG0 : G (pt 0) = realPt (land a S) := by
    show q.chart (b.zipChart T (pt 0)) = _
    rw [hb.zip_zero, (hat _ hb.land_mem).2, hland]
  have hG1 : G pole = pole := by
    show q.chart (b.zipChart T pole) = _
    rw [hb.zip_pole, hq1]
  set F : ℂ → ℂ := localCoord q.chart ∘ b.unzip T with hF
  have hGF : ∀ z ∈ H, G (pt z) = pt (F z) := fun z hz => by
    show q.chart (b.zipChart T (pt z)) = pt (localCoord q.chart (b.unzip T z))
    rw [hb.closed.2.2.1 z hz]
    exact (localCoord_of_half hqm (hb.unzip_maps hz)).2
  have hFd : DifferentiableOn ℂ F H := hpf.1.comp hb.unzip_diff hb.unzip_maps
  have hFm : MapsTo F H H := hpf.2.1.comp hb.unzip_maps
  have hFoff : ∀ z ∈ H, F z ∉ a.track S := fun z hz hmem => by
    have h1 : pt (F z) ∈ q.chart '' (pt '' b.track T) := htr ▸ ⟨_, hmem, rfl⟩
    rw [← hGF z hz] at h1
    obtain ⟨p, hp, hpe⟩ := h1
    have hpc : p ∈ closure half := hb.path_sub (by rw [hb.path_trace]; exact hp)
    have h2 : p = b.zipChart T (pt z) :=
      hqi hpc (hb.closed.2.1 (subset_closure ⟨z, hz, rfl⟩)) hpe
    exact hb.zip_off ⟨z, hz, rfl⟩ (h2 ▸ hp)
  have hFub : ¬ Bornology.IsBounded (F '' H) := fun hbd => by
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
    have hK : IsClosed (pt '' closedBall (0 : ℂ) R) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hGK : MapsTo G half (pt '' closedBall (0 : ℂ) R) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hGF z hz]
      exact ⟨_, hR ⟨z, hz, rfl⟩, rfl⟩
    have h1 := hGK.closure_of_continuousOn hGc N17_2Chart.pole_mem
    rw [hK.closure_eq, hG1] at h1
    obtain ⟨w, -, hw⟩ := h1
    exact pt_ne_pole w hw
  have hFimg : ∀ z ∈ H, ∃ w ∈ H, a.unzip S w = F z := fun z hz =>
    ha.mem_image_of_unbounded hFd.continuousOn (fun w hw => ⟨hFm hw, hFoff w hw⟩) hFub hz
  have hGimg : MapsTo G (closure half) (a.zipChart S '' closure half) := by
    have h1 : MapsTo G half (a.zipChart S '' closure half) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hFimg z hz
      refine ⟨pt w, subset_closure ⟨w, hw, rfl⟩, ?_⟩
      rw [ha.closed.2.2.1 w hw, hwe, hGF z hz]
    have h2 := h1.closure_of_continuousOn hGc
    rwa [(isCompact_cl.image_of_continuousOn ha.closed.1).isClosed.closure_eq] at h2
  -- the conjugate
  set Θ : SphereMap := InverseOn (a.zipChart S) (closure half) ∘ G with hΘ
  have hΘs : ∀ p ∈ closure half, Θ p ∈ closure half ∧ a.zipChart S (Θ p) = G p := fun p hp =>
    N14_1.inverseOn_spec (hGimg hp)
  have hΘe : ∀ {p r : Sph}, p ∈ closure half → r ∈ closure half → a.zipChart S r = G p → Θ p = r :=
    fun {p r} hp hr he => ha.injOn (hΘs p hp).1 hr ((hΘs p hp).2.trans he.symm)
  have hΘc : ContinuousOn Θ (closure half) :=
    (N14_1.continuousOn_inverseOn isCompact_cl ha.closed.1 ha.injOn).comp hGc hGimg
  have hΘi : InjOn Θ (closure half) := fun p hp r hr he => hGi hp hr (by
    rw [← (hΘs p hp).2, ← (hΘs r hr).2, he])
  have hΘm : MapsTo Θ half half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hFimg z hz
    rw [hΘe (r := pt w) (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) (by
      rw [ha.closed.2.2.1 w hw, hwe, hGF z hz])]
    exact ⟨w, hw, rfl⟩
  have hΘ0 : Θ (pt 0) = pt 0 := hΘe N6_6.pt_zero_mem_closure_half N6_6.pt_zero_mem_closure_half
    (ha.zip_zero.trans hG0.symm)
  have hΘ1 : Θ pole = pole := hΘe N17_2Chart.pole_mem N17_2Chart.pole_mem
    (ha.zip_pole.trans hG1.symm)
  set θ : ℂ → ℂ := localCoord Θ with hθ
  have hθs := fun z (hz : z ∈ H) => localCoord_of_half hΘm hz
  have hθm : MapsTo θ H H := fun z hz => (hθs z hz).1
  have hθF : EqOn (a.unzip S ∘ θ) F H := fun z hz => by
    refine pt_inj ?_
    show pt (a.unzip S (localCoord Θ z)) = pt (F z)
    rw [← ha.closed.2.2.1 _ (hθm hz), ← (hθs z hz).2, (hΘs _ (subset_closure ⟨z, hz, rfl⟩)).2,
      hGF z hz]
  have hθd : DifferentiableOn ℂ θ H := by
    have h1 : DifferentiableOn ℂ (fwdMap a.toDrive.realDriver S)
        (H \ fwdHull a.toDrive.realDriver S) :=
      QuantumZipper.FwdHolo.differentiableOn_fwdMap ha.driver_cont S.coe_nonneg
    refine (h1.comp hFd fun z hz => ?_).congr fun z hz => ?_
    · show F z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver S
      rw [← QuantumZipper.RS.image_fwdMapInv_H ha.driver_cont ha.driver_zero S.coe_nonneg]
      exact ⟨θ z, hθm hz, hθF hz⟩
    · show θ z = fwdMap a.toDrive.realDriver S (F z)
      rw [← hθF hz]
      exact (ha.fwd_unzip (hθm hz)).symm
  -- real points
  have hΘray : ∀ x ∈ s.ray, ∃ y ∈ s.ray, ∃ x' ∈ s.ray, Θ (realPt x) = realPt x' ∧
      bd b T x = (y : ℂ) ∧ bd a S x' = ((q.atReal y : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨y, hy, hylt, hye, -⟩ := hb.ray hx
    have h1 : s.sign * land a S < s.sign * q.atReal y := by
      rw [← hland]
      exact (hatlt hb.land_mem hy).2 hylt
    obtain ⟨x', hx', hxe⟩ := ha.ray_surj h1
    refine ⟨y, hy, x', hx', ?_, hye, hxe⟩
    refine hΘe (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half x') ?_
    show _ = q.chart (b.zipChart T (realPt x))
    rw [ha.zip_real, hb.zip_real, hxe, hye]
    exact (hat y hy).2.symm
  have hΘr : Θ '' s.physicalRay = s.physicalRay := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨-, -, x', hx', he, -⟩ := hΘray x hx
      exact ⟨x', hx', he.symm⟩
    · rintro _ ⟨x', hx', rfl⟩
      obtain ⟨y', hy', hylt, hye, -⟩ := ha.ray hx'
      obtain ⟨hy, hyy⟩ := hainv y' hy'
      have h1 : s.sign * land b T < s.sign * q.realInv y' := by
        rw [← hatlt hb.land_mem hy, hland, hyy]
        exact hylt
      obtain ⟨x, hx, hxe⟩ := hb.ray_surj h1
      refine ⟨realPt x, ⟨x, hx, rfl⟩, ?_⟩
      refine hΘe (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half x') ?_
      show _ = q.chart (b.zipChart T (realPt x))
      rw [ha.zip_real, hb.zip_real, hxe, hye]
      have h2 := (hat _ hy).2
      rw [hyy] at h2
      exact h2.symm
  -- the argument
  have hFl : Lift H F (fun z => q.arg (b.unzip T z) + -N37_3.logTerm b.toDrive.realDriver T z) := by
    refine ⟨(hcal.1.1.comp hb.unzip_diff.continuousOn hb.unzip_maps).add hb.unzip_lift.1,
      fun z hz => ?_⟩
    have h1 := (hpf.1.differentiableAt (isOpen_H.mem_nhds (hb.unzip_maps hz))).hasDerivAt
    have h2 := (hb.unzip_diff.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
    rw [(h1.comp z h2).deriv]
    exact N4_5X.argOf_mul (hcal.1.2 _ (hb.unzip_maps hz)) (hb.unzip_lift.2 z hz)
  set α : ℂ → ℝ := fun z => q.arg (b.unzip T z) + -N37_3.logTerm b.toDrive.realDriver T z -
    -N37_3.logTerm a.toDrive.realDriver S (θ z) with hα
  have hαl : Lift H θ α := lift_of_comp hθd ha.unzip_diff hθm hθF hFl ha.unzip_lift
  -- approach of the inverse chart to a live real point
  have hbdlim : ∀ {c : Stage} {R : ℝ≥0}, RecStage c s R → ∀ {x y : ℝ},
      bd c R x = (y : ℂ) → Tendsto (c.unzip R) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
    intro c R hc x y hxy
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hc.unzip_maps hz⟩
    have h1 : Tendsto (fun z : ℂ => c.zipChart R (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (pt (y : ℂ))) := by
      rw [← hxy, ← hc.zip_real]
      refine (hc.closed.1 _ (N9_8.realPt_mem_closure_half x)).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.2
        ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
    refine ((N1_1.continuousAt_value (y : ℂ)).tendsto.comp h1).congr' ?_
    exact eventually_nhdsWithin_of_forall fun z hz => hc.zip_loc hz
  have hα0 : ∀ x ∈ s.ray, Tendsto α (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨y, hy, x', hx', hΘx, hye, hxe⟩ := hΘray x hx
    have hlb := hbdlim hb hye
    have h1 : Tendsto (fun z => q.arg (b.unzip T z)) (𝓝[H] (x : ℂ)) (𝓝 0) := (hcal.2 y hy).comp hlb
    obtain ⟨y₁, -, -, hy₁e, -, u, hu, -⟩ := hb.ray hx
    have hyy : y₁ = y := Complex.ofReal_injective (hy₁e.symm.trans hye)
    rw [hyy] at hu
    have h2 := N62_4.logTerm_limit_of_alive hb.cont hu (f := id) hlb
    obtain ⟨y₂, -, -, hy₂e, -, v, hv, -⟩ := ha.ray hx'
    have hyy₂ : y₂ = q.atReal y := Complex.ofReal_injective (hy₂e.symm.trans hxe)
    rw [hyy₂] at hv
    have hθlim : Tendsto θ (𝓝[H] (x : ℂ)) (𝓝[H] (x' : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hθm hz⟩
      have h3 : Tendsto (fun z : ℂ => Θ (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (pt (x' : ℂ))) := by
        rw [show pt (x' : ℂ) = Θ (realPt x) from hΘx.symm]
        refine (hΘc _ (N9_8.realPt_mem_closure_half x)).tendsto.comp ?_
        exact tendsto_nhdsWithin_iff.2
          ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
      exact (N1_1.continuousAt_value (x' : ℂ)).tendsto.comp h3
    have h4 := N62_4.logTerm_limit_of_alive ha.cont hv (f := θ) ((hbdlim ha hxe).comp hθlim)
    have h5 := (h1.add h2.neg).sub h4.neg
    simpa [hα] using h5
  obtain ⟨q', M, hq'c, hq'a, hq's, hq'M, hq'b, hMs, hMh, hMd⟩ :=
    pocket_of_selfmap hΘc hΘi hΘm hθd hΘ0 hΘ1 hΘr hαl hα0
  have hatq' : ∀ {x x' : ℝ}, Θ (realPt x) = realPt x' → q'.atReal x = x' := fun {x x'} he => by
    unfold Pocket.atReal
    rw [hq'c, he]
    exact Complex.ofReal_re x'
  have hθi : InjOn θ H := fun z hz w hw he => pt_inj (hΘi (subset_closure ⟨z, hz, rfl⟩)
    (subset_closure ⟨w, hw, rfl⟩) (by rw [(hθs z hz).2, (hθs w hw).2]; exact congrArg pt he))
  refine ⟨q', M, hMs, hMh, hMd, hq'M, hq's, hq'b, by rw [hq'c, hΘ0], by rw [hq'c, hΘ1], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hq'c]
    exact (hΘs p hp).2
  · intro h
    unfold Pocket.inPocket coordField Stage.active
    rw [hq'c, hq'a]
    have e1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin)
      (f := a.unzip S) (g := localCoord Θ)
      (a := fun z => chi k * (logDerivFwd a.toDrive.realDriver S (a.unzip S z)).im)
      (b := fun z => -chi k * α z) ha.unzip_diff ha.unzip_inj ha.unzip_maps
      ((N37_3.continuousOn_logTerm ha.driver_cont ha.driver_zero S.coe_nonneg).const_mul _)
      hθd hθi hθm (hαl.1.const_mul _) h
    have e2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin)
      (f := localCoord q.chart) (g := b.unzip T) (a := fun z => -chi k * q.arg z)
      (b := fun z => chi k * (logDerivFwd b.toDrive.realDriver T (b.unzip T z)).im)
      hpf.1 hpf.2.2.1 hpf.2.1 (hpf.2.2.2.2.const_mul _)
      hb.unzip_diff hb.unzip_inj hb.unzip_maps
      ((N37_3.continuousOn_logTerm hb.driver_cont hb.driver_zero T.coe_nonneg).const_mul _) h
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => hθF hz) (fun z hz => ?_)
    show chi k * N37_3.logTerm a.toDrive.realDriver S (θ z) + -chi k *
        (q.arg (b.unzip T z) + -N37_3.logTerm b.toDrive.realDriver T z -
          -N37_3.logTerm a.toDrive.realDriver S (θ z)) =
      -chi k * q.arg (b.unzip T z) + chi k * N37_3.logTerm b.toDrive.realDriver T z
    ring
  · intro x hx
    obtain ⟨y, hy, x', hx', hΘx, hye, hxe⟩ := hΘray x hx
    obtain ⟨y₁, hy₁, -, hy₁e, hy₁off, hu⟩ := hb.ray hx
    have hyy : y₁ = y := Complex.ofReal_injective (hy₁e.symm.trans hye)
    rw [hyy] at hu hy₁off
    obtain ⟨y₂, hy₂, -, hy₂e, hy₂off, hv⟩ := ha.ray hx'
    have hyy₂ : y₂ = q.atReal y := Complex.ofReal_injective (hy₂e.symm.trans hxe)
    rw [hyy₂] at hv hy₂off
    rw [hatq' hΘx]
    refine ⟨y, hy, hye, hy₁off, hxe, hy₂off, fun y' hy' _ => ⟨fun hw => ?_, ?_⟩,
      fun y' hy' _ => ⟨fun hw => ?_, ?_⟩⟩
    · exact hb.live_unique hy' hy hw hu
    · rintro rfl
      exact hu
    · exact ha.live_unique hy' (hat y hy).1 hw hv
    · rintro rfl
      exact hv
  · obtain ⟨r, hr, hrb⟩ := hb.near_zero
    have hsgn : ∀ {x y : ℝ}, (x ∈ s.ray ∧ y ∈ s.ray) ∨ (x ∈ s.opp.ray ∧ y ∈ s.opp.ray) →
        (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
      intro x y hxy
      cases s <;> simp only [Side.ray, Side.opp, Side.sign, mem_setOf_eq] at hxy <;>
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h3 <;> linarith
    have hreal : ∀ x ∈ Ioo (-r) r, ∃ y : ℝ, q'.chart (realPt x) = realPt y ∧
        (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
      intro x hx
      rw [hq'c]
      by_cases hx0 : x = 0
      · refine ⟨0, ?_, fun h => absurd h (by rw [hx0]; exact lt_irrefl _),
          fun h => absurd h (by rw [hx0]; exact lt_irrefl _)⟩
        rw [hx0, show realPt 0 = pt 0 by simp [realPt], hΘ0]
      · rcases N4_5H.ray_cases s hx0 with hxs | hxo
        · obtain ⟨-, -, x', hx', hΘx, -⟩ := hΘray x hxs
          exact ⟨x', hΘx, hsgn (Or.inl ⟨hxs, hx'⟩)⟩
        · have hxc := N9_8.realPt_mem_closure_half x
          have h1 : a.zipChart S (Θ (realPt x)) ∈ pt '' a.track S := by
            rw [(hΘs _ hxc).2, htr]
            refine ⟨b.zipChart T (realPt x), ?_, rfl⟩
            rw [hb.zip_real]
            exact ⟨_, hrb x hx hxo, rfl⟩
          rcases cl_cases (hΘs _ hxc).1 with hh | hp | ⟨y, hy⟩
          · exact (ha.zip_off hh h1).elim
          · exact (pt_ne_pole _ (hΘi hxc N17_2Chart.pole_mem (hp.trans hΘ1.symm))).elim
          · refine ⟨y, hy, hsgn (Or.inr ⟨hxo, ?_⟩)⟩
            have hy0 : y ≠ 0 := fun h0 => hx0 (by
              have h2 : Θ (realPt x) = Θ (pt 0) := by
                rw [hy, h0, hΘ0]
                simp [realPt]
              have h3 : (x : ℂ) = 0 := pt_inj (hΘi hxc N6_6.pt_zero_mem_closure_half h2)
              exact_mod_cast h3)
            rcases N4_5H.ray_cases s hy0 with hys | hyo
            · have h2 : realPt y ∈ Θ '' s.physicalRay := hΘr.symm ▸ ⟨y, hys, rfl⟩
              obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂e⟩ := h2
              have h3 := N61_1.realPt_injective
                (hΘi (N9_8.realPt_mem_closure_half x₂) hxc (hx₂e.trans hy.symm))
              rw [h3] at hx₂
              have h4 : 0 < s.sign * x := hx₂
              exact absurd (mem_opp.1 hxo) (not_lt.2 h4.le)
            · exact hyo
    exact ⟨r, hr, hreal, arg_tendsto_near_zero hq'M (by rw [hq'c, hΘ1]) hr fun x hx =>
      (hreal x hx).imp fun y hy => hy.1⟩

end IGBlueprint.Lib.N7_4.ZipConj
