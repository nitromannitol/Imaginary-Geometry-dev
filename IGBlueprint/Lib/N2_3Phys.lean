import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N2_9C
import IGBlueprint.Lib.N4_3Rep
import SmallGammaGeodesics.CC.Pullback

/-!
# Node 2.3: the physical curve of a chart, read off countably many chart values

A frame (window `V`, chart `C`) gives the physical curve `physP V C.2.1 c` (restating
`Frame.physical`): the image of `c` under the continuous extension `g` of `C.2.1` to the closed
half-plane, if there is one (`ExtP`). We read it off the values of `C.2.1` at the rational points
of `ℍ`:

* `UCq G`: `pt ∘ G` is uniformly continuous on the rational points of `ℍ` (spherical metric); a
  countable condition on the values of `G`, measurable in a parameter (`measurableSet_UCq`);
* `extQ G x`: the limit of `pt (G z)` at rational points `z` chosen measurably (`rsel`) near `x`;
* for a valid chart (`Forward C (points V)`), an extension exists iff `UCq C.2.1`
  (`exists_ext`, `ucq_of_ext`), and every extension is `extQ` on the closed half-plane
  (`ext_eq_extQ`);
* `physS G c`: `some` of the curve `extQ G ∘ rep c` when `UCq G` (and `c` stays in the closed
  half-plane), else `none`. It is jointly measurable in a parameter of `G` and the curve
  (`measurable_physS`) and equals `physP` for valid charts and curves in the closed half-plane
  (`physP_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Rational points of the half-plane -/

/-- The complex number of a pair of rationals. -/
def zq (i : ℚ × ℚ) : ℂ := ((i.1 : ℝ) : ℂ) + ((i.2 : ℝ) : ℂ) * Complex.I

/-- Its point on the sphere. -/
def pq (i : ℚ × ℚ) : Sph := pt (zq i)

/-- Pairs with positive imaginary part. -/
def QI : Set (ℚ × ℚ) := {i | 0 < i.2}

/-- The rational points of the half-plane on the sphere. -/
def QP : Set Sph := pq '' QI

theorem zq_re (i : ℚ × ℚ) : (zq i).re = i.1 := by simp [zq]

theorem zq_im (i : ℚ × ℚ) : (zq i).im = i.2 := by simp [zq]

theorem zq_mem_H {i : ℚ × ℚ} (hi : i ∈ QI) : zq i ∈ H := by
  show 0 < (zq i).im
  rw [zq_im]
  exact_mod_cast hi

theorem QP_subset_half : QP ⊆ half := by
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨zq i, zq_mem_H hi, rfl⟩

theorem H_subset_closure_zq : H ⊆ closure (zq '' QI) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hz' : 0 < z.im := hz
  obtain ⟨a, ha⟩ := exists_rat_btwn (show z.re - ε / 4 < z.re by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show max 0 (z.im - ε / 4) < z.im from max_lt hz' (by linarith))
  have hb0 : (0 : ℝ) < b := lt_of_le_of_lt (le_max_left _ _) hb.1
  have hb1 : z.im - ε / 4 < b := lt_of_le_of_lt (le_max_right _ _) hb.1
  refine ⟨zq (a, b), ⟨(a, b), (Rat.cast_pos.1 hb0 : (0 : ℚ) < b), rfl⟩, ?_⟩
  rw [Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  rw [Complex.sub_re, Complex.sub_im, zq_re, zq_im]
  have h1 : |z.re - (a : ℝ)| < ε / 4 := by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]
  have h2 : |z.im - (b : ℝ)| < ε / 4 := by rw [abs_lt]; constructor <;> linarith
  push_cast
  linarith

theorem closure_QP : closure QP = closure half := by
  refine le_antisymm (closure_mono QP_subset_half) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨z, hz, rfl⟩
  have h := image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe
    (mem_image_of_mem pt (H_subset_closure_zq hz))
  rwa [image_image] at h

/-! ### Measurable choice of rational points near a point -/

/-- The `k`-th pair of rationals is near `x` at scale `n`. -/
def NearQ (n k : ℕ) (x : Sph) : Prop :=
  Denumerable.ofNat (ℚ × ℚ) k ∈ QI ∧ dist (pq (Denumerable.ofNat (ℚ × ℚ) k)) x < 1 / ((n : ℝ) + 1)

theorem exists_selQ (n : ℕ) (x : Sph) : ∃ k, NearQ n k x ∨ ¬ ∃ j, NearQ n j x := by
  by_cases h : ∃ j, NearQ n j x
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr h⟩

/-- The first rational point near `x` at scale `n`. -/
def rsel (n : ℕ) (x : Sph) : ℚ × ℚ := Denumerable.ofNat (ℚ × ℚ) (Nat.find (exists_selQ n x))

theorem measurableSet_nearQ (n k : ℕ) : MeasurableSet {x : Sph | NearQ n k x} := by
  by_cases hk : Denumerable.ofNat (ℚ × ℚ) k ∈ QI
  · have e : {x : Sph | NearQ n k x} = ball (pq (Denumerable.ofNat (ℚ × ℚ) k)) (1 / ((n : ℝ) + 1)) := by
      ext x
      show (_ ∈ QI ∧ _) ↔ _
      rw [mem_ball, dist_comm]
      exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    rw [e]
    exact isOpen_ball.measurableSet
  · have e : {x : Sph | NearQ n k x} = ∅ := by
      ext x
      exact ⟨fun h => absurd h.1 hk, fun h => h.elim⟩
    rw [e]
    exact MeasurableSet.empty

theorem measurable_rsel (n : ℕ) : Measurable (rsel n) := by
  refine measurable_from_nat.comp (measurable_find _ fun k => ?_)
  have h1 := measurableSet_nearQ n k
  have h2 : MeasurableSet {x : Sph | ∃ j, NearQ n j x} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_nearQ n j
  exact h1.union h2.compl

theorem rsel_spec {n : ℕ} {x : Sph} (hx : x ∈ closure half) :
    rsel n x ∈ QI ∧ dist (pq (rsel n x)) x < 1 / ((n : ℝ) + 1) := by
  have hex : ∃ j, NearQ n j x := by
    rw [← closure_QP, Metric.mem_closure_iff] at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, hd⟩ := hx (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk⟩ : ∃ k, Denumerable.ofNat (ℚ × ℚ) k = i :=
      ⟨@Encodable.encode _ Denumerable.toEncodable i, Denumerable.ofNat_encode i⟩
    refine ⟨k, ?_⟩
    show _ ∈ QI ∧ _
    rw [hk]
    exact ⟨hi, by rw [dist_comm]; exact hd⟩
  have := Nat.find_spec (exists_selQ n x)
  rcases this with h | h
  · exact h
  · exact absurd hex h

theorem tendsto_rsel {x : Sph} (hx : x ∈ closure half) :
    Tendsto (fun n => pq (rsel n x)) atTop (𝓝[QP] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
    mem_image_of_mem _ (rsel_spec hx).1⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (rsel_spec (n := n) hx).2.le) ?_)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Uniform continuity on rational points and the extension -/

/-- The chart read on the sphere. -/
def Fq (G : ℂ → ℂ) (y : Sph) : Sph := pt (G (value y))

theorem Fq_pt (G : ℂ → ℂ) (z : ℂ) : Fq G (pt z) = pt (G z) := rfl

/-- The limit of the chart at rational points near `x`. -/
def extQ (G : ℂ → ℂ) (x : Sph) : Sph := limUnder atTop fun n => Fq G (pq (rsel n x))

/-- Uniform continuity of `pt ∘ G` on the rational points of `ℍ`, in countable form. -/
def UCq (G : ℂ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ i j : ℚ × ℚ, i ∈ QI → j ∈ QI → dist (pq i) (pq j) < 1 / ((k : ℝ) + 1) →
    dist (pt (G (zq i))) (pt (G (zq j))) < 1 / ((m : ℝ) + 1)

theorem ucq_iff (G : ℂ → ℂ) : UCq G ↔ UniformContinuousOn (Fq G) QP := by
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h m
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd
    exact (hk i j hi hj hd).trans hm
  · intro h m
    obtain ⟨δ, hδ, hδ'⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun i j hi hj hd => ?_⟩
    have hi' : pq i ∈ QP := ⟨i, hi, rfl⟩
    have hj' : pq j ∈ QP := ⟨j, hj, rfl⟩
    have hd' : dist (pq i) (pq j) < δ := lt_trans hd hk
    exact hδ' (pq i) hi' (pq j) hj' hd'

theorem measurableSet_UCq {Θ : Type*} [MeasurableSpace Θ] {G : Θ → ℂ → ℂ}
    (hG : ∀ z, Measurable fun θ => G θ z) : MeasurableSet {θ | UCq (G θ)} := by
  have hm : ∀ i j : ℚ × ℚ, ∀ r : ℝ,
      MeasurableSet {θ | dist (pt (G θ (zq i))) (pt (G θ (zq j))) < r} := by
    intro i j r
    exact measurableSet_lt
      ((OnePoint.continuous_coe.measurable.comp (hG _)).dist
        (OnePoint.continuous_coe.measurable.comp (hG _))) measurable_const
  simp only [UCq, setOf_forall, setOf_exists]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => hm i j _

theorem exists_tendsto_Fq {G : ℂ → ℂ} (hU : UCq G) {x : Sph} (hx : x ∈ closure QP) :
    ∃ y, Tendsto (Fq G) (𝓝[QP] x) (𝓝 y) := by
  haveI : (𝓝[QP] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hc : Cauchy (𝓝[QP] x) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact cauchy_map_iff_exists_tendsto.1 (hc.map_of_le ((ucq_iff G).1 hU) inf_le_right)

/-- Any map continuous on the closed half-plane that is `pt ∘ G` at the rational points is
`extQ G` on the closed half-plane. -/
theorem extQ_eq_of {G : ℂ → ℂ} {g : Sph → Sph} (hg : ContinuousOn g (closure half))
    (hgq : ∀ i ∈ QI, g (pq i) = pt (G (zq i))) {x : Sph} (hx : x ∈ closure half) :
    extQ G x = g x := by
  have h1 := tendsto_rsel hx
  have h2 : Tendsto (fun n => g (pq (rsel n x))) atTop (𝓝 (g x)) :=
    (hg x hx).tendsto.comp (tendsto_nhdsWithin_mono_right (QP_subset_half.trans subset_closure) h1)
  have e : (fun n => Fq G (pq (rsel n x))) = fun n => g (pq (rsel n x)) :=
    funext fun n => (hgq _ (rsel_spec hx).1).symm
  unfold extQ
  rw [e]
  exact h2.limUnder_eq

theorem continuousOn_extQ {G : ℂ → ℂ} (hU : UCq G) : ContinuousOn (extQ G) (closure half) := by
  have hc : ContinuousOn (extendFrom QP (Fq G)) (closure half) := by
    rw [← closure_QP]
    exact continuousOn_extendFrom subset_rfl fun x hx => exists_tendsto_Fq hU hx
  have hq : ∀ i ∈ QI, extendFrom QP (Fq G) (pq i) = pt (G (zq i)) := fun i hi =>
    extendFrom_extends ((ucq_iff G).1 hU).continuousOn _ ⟨i, hi, rfl⟩
  exact hc.congr fun x hx => extQ_eq_of hc hq hx

/-! ### Valid charts -/

section Valid

variable {V : Window} {C : InteractingSLE.Chart}

theorem image_fwd (hC : Forward C (points V)) : C.1 '' points V = H := by
  refine (hC.2.2.1.image_subset).antisymm fun w hw => ?_
  exact ⟨C.2.1 w, hC.2.2.2.1 hw, hC.2.2.2.2.1.2 hw⟩

theorem differentiableOn_inv (hC : Forward C (points V)) : DifferentiableOn ℂ C.2.1 H := by
  have h := SmallGammaGeodesics.CC.differentiableOn_leftInv hC.1.1 hC.2.1
    hC.2.2.2.2.1.1.injOn fun z hz => hC.2.2.2.2.1.1 hz
  rwa [image_fwd hC] at h

theorem continuousAt_Fq (hC : Forward C (points V)) {z : ℂ} (hz : z ∈ H) :
    ContinuousAt (Fq C.2.1) (pt z) := by
  refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := Fq C.2.1) (x := z)).1 ?_
  have hG : ContinuousAt C.2.1 z :=
    ((differentiableOn_inv hC).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt
  exact OnePoint.continuous_coe.continuousAt.comp hG

theorem isOpen_pt_image {S : Set ℂ} (hS : IsOpen S) : IsOpen (pt '' S) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap S hS

theorem isRegion_pt_image {S : Set ℂ} (hS : IsRegion S) : IsRegion (pt '' S) :=
  ⟨isOpen_pt_image hS.1, hS.2.image _ OnePoint.continuous_coe.continuousOn⟩

theorem isRegion_H : IsRegion H :=
  ⟨QuantumZipper.isOpen_H, (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩⟩

/-- The extension property of a frame (restating `Frame.ext`). -/
def ExtP (V : Window) (G : ℂ → ℂ) (g : SphereMap) : Prop :=
  Extended g half (onSphere V) ∧ ∀ z ∈ H, g (pt z) = pt (G z)

/-- **Every extension is `extQ` on the closed half-plane.** -/
theorem ext_eq_extQ {G : ℂ → ℂ} {g : SphereMap} (hg : ExtP V G g) {x : Sph}
    (hx : x ∈ closure half) : g x = extQ G x :=
  (extQ_eq_of hg.1.2 (fun i hi => hg.2 _ (zq_mem_H hi)) hx).symm

/-- **An extension gives uniform continuity on the rational points.** -/
theorem ucq_of_ext {G : ℂ → ℂ} {g : SphereMap} (hg : ExtP V G g) : UCq G := by
  have hu : UniformContinuousOn g (closure half) :=
    isClosed_closure.isCompact.uniformContinuousOn_of_continuous hg.1.2
  refine (ucq_iff G).2 ?_
  rw [Metric.uniformContinuousOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd
  have e1 : Fq G (pq i) = g (pq i) := (hg.2 _ (zq_mem_H hi)).symm
  have e2 : Fq G (pq j) = g (pq j) := (hg.2 _ (zq_mem_H hj)).symm
  rw [e1, e2]
  exact h _ (subset_closure (QP_subset_half ⟨i, hi, rfl⟩)) _
    (subset_closure (QP_subset_half ⟨j, hj, rfl⟩)) hd

/-- **For a valid chart, uniform continuity on the rational points gives an extension.** -/
theorem exists_ext (hC : Forward C (points V)) (hU : UCq C.2.1) : ∃ g, ExtP V C.2.1 g := by
  have hcont := continuousOn_extQ hU
  have hH : ∀ z ∈ H, extQ C.2.1 (pt z) = pt (C.2.1 z) := by
    intro z hz
    have hx : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
    have hx' : pt z ∈ closure QP := by rw [closure_QP]; exact hx
    haveI : (𝓝[QP] (pt z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx'
    have h1 : Tendsto (Fq C.2.1) (𝓝[QP] (pt z)) (𝓝 (Fq C.2.1 (pt z))) :=
      (continuousAt_Fq hC hz).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun n => Fq C.2.1 (pq (rsel n (pt z)))) atTop (𝓝 (Fq C.2.1 (pt z))) :=
      h1.comp (tendsto_rsel hx)
    exact h2.limUnder_eq
  refine ⟨extQ C.2.1, ⟨⟨isRegion_pt_image isRegion_H, isRegion_pt_image hC.1, ?_,
    hcont.mono subset_closure, ?_⟩, hcont⟩, hH⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hH z hz]
      exact mem_image_of_mem _ (hC.2.2.2.1 hz)
    · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ h
      rw [hH z₁ hz₁, hH z₂ hz₂] at h
      have h' : C.2.1 z₁ = C.2.1 z₂ := OnePoint.coe_injective h
      have hz : z₁ = z₂ := calc
        z₁ = C.1 (C.2.1 z₁) := (hC.2.2.2.2.1.2 hz₁).symm
        _ = C.1 (C.2.1 z₂) := by rw [h']
        _ = z₂ := hC.2.2.2.2.1.2 hz₂
      rw [hz]
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨pt (C.1 u), ⟨C.1 u, hC.2.2.1 hu, rfl⟩, ?_⟩
      rw [hH _ (hC.2.2.1 hu), hC.2.2.2.2.1.1 hu]
  · intro z hz _
    obtain ⟨z', hz', hzz⟩ := hz
    have hzz' : z' = z := OnePoint.coe_injective hzz
    subst hzz'
    have hd : DifferentiableAt ℂ C.2.1 z' :=
      (differentiableOn_inv hC).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with w hw
    show value (extQ C.2.1 (pt w)) = C.2.1 w
    rw [hH w hw]
    rfl

end Valid

/-! ### The physical curve -/

/-- The physical curve of a frame (restating `Frame.physical`). -/
def physP (V : Window) (G : ℂ → ℂ) (c : Curve) : Option Curve :=
  if ∃ g, ExtP V G g then some (c.map (Classical.epsilon (ExtP V G))) else none

/-- The curve stays in the closed half-plane. -/
def InHalf (c : Curve) : Prop := ∀ u : I, c.rep u ∈ closure half

theorem continuous_extQ_rep {G : ℂ → ℂ} {c : Curve} (h : UCq G ∧ InHalf c) :
    Continuous fun u : I => extQ G (c.rep u) :=
  (continuousOn_extQ h.1).comp_continuous c.rep.continuous h.2

/-- The raw curve `extQ G ∘ rep c` (constant at the pole off the good set). -/
def physRaw (G : ℂ → ℂ) (c : Curve) : RawCurve :=
  if h : UCq G ∧ InHalf c then ⟨fun u => extQ G (c.rep u), continuous_extQ_rep h⟩
  else ContinuousMap.const _ pole

/-- **The physical curve read off the rational chart values.** -/
def physS (G : ℂ → ℂ) (c : Curve) : Option Curve :=
  if UCq G then some (Curve.ofRaw (physRaw G c)) else none

theorem inHalf_of_trace {c : Curve} (hc : c.trace ⊆ closure half) : InHalf c := fun u =>
  hc ⟨u, u.2, by rw [IGBlueprint.Lib.N61_1.run_of_mem u.2]⟩

/-- **For a valid chart and a curve in the closed half-plane, `physS = physP`.** -/
theorem physP_eq {V : Window} {C : InteractingSLE.Chart} (hC : Forward C (points V)) {c : Curve}
    (hc : c.trace ⊆ closure half) : physP V C.2.1 c = physS C.2.1 c := by
  by_cases hU : UCq C.2.1
  · have hex := exists_ext hC hU
    have hε := Classical.epsilon_spec hex
    have hin := inHalf_of_trace hc
    rw [physP, if_pos hex, physS, if_pos hU]
    congr 1
    show Curve.ofRaw _ = _
    congr 1
    have hR : ∀ u : I, physRaw C.2.1 c u = (Classical.epsilon (ExtP V C.2.1) ∘ c.run) u := by
      intro u
      simp only [physRaw, dif_pos (And.intro hU hin), ContinuousMap.coe_mk, Function.comp_apply,
        IGBlueprint.Lib.N61_1.run_of_mem u.2]
      exact (ext_eq_extQ hε (hin u)).symm
    have hspec := Classical.epsilon_spec (p := fun p : RawCurve =>
      ∀ u, p u = (Classical.epsilon (ExtP V C.2.1) ∘ c.run) u) ⟨_, hR⟩
    ext u
    rw [hspec u, hR u]
  · rw [physP, if_neg (fun hex => hU (ucq_of_ext hex.choose_spec)), physS, if_neg hU]

/-! ### Measurability -/

theorem measurableSet_inHalf : MeasurableSet {c : Curve | InHalf c} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I
  have e : {c : Curve | InHalf c} = ⋂ u ∈ D, {c : Curve | c.rep u ∈ closure half} := by
    ext c
    simp only [InHalf, mem_setOf_eq, mem_iInter]
    refine ⟨fun h u _ => h u, fun h u => ?_⟩
    have hcl : IsClosed {u : I | c.rep u ∈ closure half} :=
      isClosed_closure.preimage c.rep.continuous
    have : closure D ⊆ {u : I | c.rep u ∈ closure half} :=
      closure_minimal (fun u hu => h u hu) hcl
    exact this (hDd.closure_eq ▸ mem_univ u)
  rw [e]
  exact MeasurableSet.biInter hDc fun u _ =>
    ((continuous_eval_const u).measurable.comp
      CurveRepMeasurable.measurable_rep) isClosed_closure.measurableSet

theorem measurable_extQ {Θ : Type*} [MeasurableSpace Θ] {G : Θ → ℂ → ℂ}
    (hG : ∀ z, Measurable fun θ => G θ z) {X : Θ → Sph} (hX : Measurable X) :
    Measurable fun θ => extQ (G θ) (X θ) := by
  have hn : ∀ n, Measurable fun θ => Fq (G θ) (pq (rsel n (X θ))) := by
    intro n
    have h2 : Measurable fun q : Θ × (ℚ × ℚ) => pt (G q.1 (zq q.2)) :=
      measurable_from_prod_countable_left fun i =>
        OnePoint.continuous_coe.measurable.comp (hG (zq i))
    exact h2.comp (measurable_id.prodMk ((measurable_rsel n).comp hX))
  exact (StronglyMeasurable.limUnder fun n => (hn n).stronglyMeasurable).measurable

theorem measurable_physRaw {Θ : Type*} [MeasurableSpace Θ] {G : Θ → ℂ → ℂ}
    (hG : ∀ z, Measurable fun θ => G θ z) :
    Measurable fun q : Θ × Curve => physRaw (G q.1) q.2 := by
  have hS : MeasurableSet {q : Θ × Curve | UCq (G q.1) ∧ InHalf q.2} :=
    (measurable_fst (measurableSet_UCq hG)).inter (measurable_snd measurableSet_inHalf)
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have e : (fun q : Θ × Curve => physRaw (G q.1) q.2 u) =
      fun q => if UCq (G q.1) ∧ InHalf q.2 then extQ (G q.1) (q.2.rep u) else pole := by
    funext q
    by_cases h : UCq (G q.1) ∧ InHalf q.2
    · simp only [physRaw, dif_pos h, if_pos h, ContinuousMap.coe_mk]
    · simp only [physRaw, dif_neg h, if_neg h, ContinuousMap.const_apply]
  rw [e]
  refine Measurable.ite hS ?_ measurable_const
  exact measurable_extQ (G := fun q : Θ × Curve => G q.1) (fun z => (hG z).comp measurable_fst)
    ((continuous_eval_const u).measurable.comp
      (CurveRepMeasurable.measurable_rep.comp measurable_snd))

/-- **`physS` is jointly measurable** in a parameter of the chart and the curve. -/
theorem measurable_physS {Θ : Type*} [MeasurableSpace Θ] {G : Θ → ℂ → ℂ}
    (hG : ∀ z, Measurable fun θ => G θ z) :
    Measurable fun q : Θ × Curve => physS (G q.1) q.2 := by
  have hm : Measurable fun q : Θ × Curve => Curve.ofRaw (physRaw (G q.1) q.2) :=
    continuous_ofRaw.measurable.comp (measurable_physRaw hG)
  have hsome : Measurable fun q : Θ × Curve => (some (Curve.ofRaw (physRaw (G q.1) q.2)) :
      Option Curve) := by
    have e : (fun q : Θ × Curve => (some (Curve.ofRaw (physRaw (G q.1) q.2)) : Option Curve)) =
        optDec ∘ fun q => (true, Curve.ofRaw (physRaw (G q.1) q.2)) := by
      funext q; rfl
    rw [e]
    exact measurable_optDec.comp (measurable_const.prodMk hm)
  have e : (fun q : Θ × Curve => physS (G q.1) q.2) = fun q =>
      if UCq (G q.1) then some (Curve.ofRaw (physRaw (G q.1) q.2)) else none := rfl
  rw [e]
  exact Measurable.ite (measurable_fst (measurableSet_UCq hG)) hsome measurable_const

/-! ### The path of a generated stage stays in the closed half-plane -/

theorem eta_im_nonneg {a : Stage} (ha : a.generated) (t : ℝ≥0) : 0 ≤ (a.η t).im := by
  by_cases ht : (t : ℝ≥0∞) ≤ a.life
  · exact ha.2.1 t ht
  · have hlt : a.life < t := lt_of_not_ge ht
    have hne : a.life ≠ ⊤ := ne_top_of_lt hlt
    rw [ha.2.2.1 t hlt.le]
    exact ha.2.1 _ (by rw [ENNReal.coe_toNNReal hne])

theorem fromTime_mem {a : Stage} (ha : a.generated) (u : ℝ) : a.fromTime u ∈ closure half := by
  unfold Stage.fromTime
  split_ifs
  · exact IGBlueprint.Lib.N2_9.pt_mem_closure_half (eta_im_nonneg ha _)
  · unfold Stage.endPoint
    split_ifs
    · exact IGBlueprint.Lib.N1_1.pole_mem_closure_half
    · exact IGBlueprint.Lib.N2_9.pt_mem_closure_half (eta_im_nonneg ha _)

theorem trace_ofRaw_subset {p : RawCurve} (hp : ∀ u, p u ∈ closure half) :
    (Curve.ofRaw p).trace ⊆ closure half := by
  set c := Curve.ofRaw p
  have hm : matchCost c.rep p = 0 := by
    have h1 : Curve.ofRaw c.rep = Curve.ofRaw p :=
      IGBlueprint.Lib.N1_2.ofRaw_rep (IGBlueprint.Lib.N4_3Rep.hasRep c)
    exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h1)
  have hr := IGBlueprint.Lib.N61_1.range_rep_eq hm
  rintro _ ⟨t, ht, rfl⟩
  rw [IGBlueprint.Lib.N61_1.run_of_mem ht]
  have : c.rep ⟨t, ht⟩ ∈ range (c.rep : I → Sph) := ⟨_, rfl⟩
  rw [hr] at this
  obtain ⟨u, hu⟩ := this
  rw [← hu]
  exact hp u

/-- **Under the coupled law the path stays in the closed half-plane.** -/
theorem ae_trace_coupled {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    ∀ᵐ x ∂coupled q w, x.1.path.trace ⊆ closure half := by
  have hμ : IsCoupledLaw q w (coupled q w) := Classical.epsilon_spec (exists_isCoupledLaw hq hw)
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hr, hμe⟩ := isCoupledLaw_data hμ
  have hφ : Measurable fun ω => (X ω, h ω) := hXm.prodMk hC.2.1
  have hG : ∀ᵐ x ∂coupled q w, x.1 ∈ {a : Stage | a ∈ PathMeasurable.good ∧
      Curve.ofRaw (PathMeasurable.raw a) ∈ {c : Curve | InHalf c}} := by
    rw [hμe]
    refine (ae_map_iff (p := fun x : Stage × HField => x.1 ∈ {a : Stage | a ∈ PathMeasurable.good ∧
      Curve.ofRaw (PathMeasurable.raw a) ∈ {c : Curve | InHalf c}}) hφ.aemeasurable
      (measurable_fst (PathMeasurable.measurableSet_good.inter
        (PathMeasurable.measurable_path' measurableSet_inHalf)))).2 ?_
    filter_upwards [hr] with ω hω
    have hg := PathMeasurable.good_of_generated hω.2.1
    refine ⟨hg, inHalf_of_trace (trace_ofRaw_subset fun u => ?_)⟩
    rw [PathMeasurable.raw_apply, if_pos hg]
    exact fromTime_mem hω.2.1 u
  filter_upwards [hG] with x hx
  rw [PathMeasurable.path_eq_raw hx.1]
  intro y hy
  obtain ⟨t, ht, rfl⟩ := hy
  rw [IGBlueprint.Lib.N61_1.run_of_mem ht]
  exact hx.2 ⟨t, ht⟩

end IGBlueprint.Lib.N2_3
