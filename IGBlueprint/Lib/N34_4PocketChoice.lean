import IGBlueprint.Lib.N34_4PocketAt
import IGBlueprint.Lib.N34_4OfChordMeas
import IGBlueprint.Lib.N17_2Chart
import SupercriticalConformalCovariance.Selection.JVN

/-!
# Nodes 34.3 and 34.4: a measurable choice of the normalised pocket

A pocket is coded by its two times, the rational balls inside its domain, its chart on the closed
half-plane and its argument on the half-plane. The valid normalised codes form an analytic set, so
the Jankov-von Neumann theorem gives a choice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N34_4.OfChordMeas

namespace PocketChoice

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : CompactSpace (closure half) := isCompact_iff_compactSpace.mp isCompact_cl
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
local instance : PolishSpace H := N1_1.isOpen_H.polishSpace
local instance : MeasurableSpace C(closure half, Sph) := borel _
local instance : BorelSpace C(closure half, Sph) := ⟨rfl⟩
local instance : MeasurableSpace C(H, ℝ) := borel _
local instance : BorelSpace C(H, ℝ) := ⟨rfl⟩
local instance : PolishSpace C(closure half, Sph) := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace C(closure half, Sph) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact inferInstance
local instance : PolishSpace C(H, ℝ) := inferInstance

/-! ### Changing a pocket -/

lemma ofChord_congr {p q : Pocket} {c : Curve} (h : p.ofChord c) (hs : q.side = p.side)
    (h1 : q.first = p.first) (h2 : q.last = p.last) (hd : q.dom = p.dom)
    (hf : EqOn q.chart p.chart (closure half)) (ha : EqOn q.arg p.arg H) : q.ofChord c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  have hh : EqOn q.chart p.chart half := hf.mono subset_closure
  have h0 : pt 0 ∈ closure half := by simpa using real_mem_cl 0
  have hreal : ∀ s : Side, EqOn q.chart p.chart s.physicalRay := by
    rintro s _ ⟨r, -, rfl⟩
    exact hf (real_mem_cl r)
  have hbank : ∀ s : Side, bank q.chart s = bank p.chart s := fun s =>
    image_congr (hreal s)
  have hloc : ∀ z ∈ H, localCoord q.chart =ᶠ[𝓝 z] localCoord p.chart := by
    intro z hz
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
    exact congrArg value (hh ⟨w, hw, rfl⟩)
  obtain ⟨⟨⟨⟨r1, r2, bij, con, dif⟩, conc⟩, e0, e1⟩, inj⟩ := a5
  refine ⟨h1 ▸ a1, by rw [h1, h2]; exact a2, h2 ▸ a3, hd ▸ a4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd, h1, h2]
    refine ⟨⟨⟨⟨r1, r2, bij.congr hh.symm, con.congr hh, fun z hz hne => ?_⟩, conc.congr hf⟩,
      (hf h0).trans e0, (hf pole_mem_cl).trans e1⟩, inj.congr hf.symm⟩
    have hzH : z ∈ H := by
      obtain ⟨w, hw, e⟩ := hz
      exact OnePoint.coe_injective e ▸ hw
    exact (dif z hz (by rwa [← hh hz])).congr_of_eventuallyEq (hloc z hzH)
  · unfold Pocket.base
    rw [hs, hbank]
    exact a6
  · unfold Pocket.base
    rw [hs, hbank]
    exact a7
  · rw [hs, hbank]
    unfold Pocket.arc
    rw [h1, h2]
    exact a8
  · unfold Pocket.arc
    rw [h1, h2]
    exact a9
  · obtain ⟨⟨c1, c2⟩, c3⟩ := a10
    refine ⟨⟨c1.congr ha, fun z hz => ?_⟩, fun x hx => ?_⟩
    · rw [ha hz, (hloc z hz).deriv_eq]
      exact c2 z hz
    · refine (c3 x (hs ▸ hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (ha hw).symm

/-- The pocket with its chart precomposed with `z ↦ l z`. -/
def scale (p : Pocket) (l : ℝ) : Pocket :=
  { p with chart := p.chart ∘ N17_2Chart.aff l 0, arg := fun u => p.arg ((l : ℂ) * u) }

lemma aff_aff {a b : ℝ} (w : Sph) :
    N17_2Chart.aff a 0 (N17_2Chart.aff b 0 w) = N17_2Chart.aff (a*b) 0 w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change N17_2Chart.aff a 0 (N17_2Chart.aff b 0 (pt z)) = N17_2Chart.aff (a*b) 0 (pt z)
    simp only [N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero, Complex.ofReal_mul, mul_assoc]

lemma aff_one (w : Sph) : N17_2Chart.aff 1 0 w = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change N17_2Chart.aff 1 0 (pt z) = pt z
    simp only [N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero, Complex.ofReal_one, one_mul]

lemma scale_ofChord {p : Pocket} {c : Curve} (h : p.ofChord c) {l : ℝ} (hl : 0 < l) :
    (scale p l).ofChord c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  set m := N17_2Chart.aff l 0 with hm
  have hli : 0 < l⁻¹ := inv_pos.2 hl
  have left : ∀ w, N17_2Chart.aff l⁻¹ 0 (m w) = w := fun w => by
    rw [hm, aff_aff, inv_mul_cancel₀ hl.ne', aff_one]
  have right : ∀ w, m (N17_2Chart.aff l⁻¹ 0 w) = w := fun w => by
    rw [hm, aff_aff, mul_inv_cancel₀ hl.ne', aff_one]
  have hmc : Continuous m := N17_2Chart.continuous_aff hl 0
  have mh : MapsTo m half half := N17_2Chart.mapsTo_aff_half hl 0
  have mc : MapsTo m (closure half) (closure half) := N17_2Chart.mapsTo_aff hl 0
  have mb : BijOn m half half :=
    ⟨mh, fun x _ y _ e => by rw [← left x, ← left y, e],
      fun y hy => ⟨_, N17_2Chart.mapsTo_aff_half hli 0 hy, right y⟩⟩
  have mi : InjOn m (closure half) := fun x _ y _ e => by rw [← left x, ← left y, e]
  have mray : ∀ s : Side, ∀ x ∈ s.ray, l * x ∈ s.ray := by
    intro s x hx
    show 0 < s.sign * (l * x)
    have : 0 < l * (s.sign * x) := mul_pos hl hx
    linarith [show s.sign * (l * x) = l * (s.sign * x) by ring]
  have mpr : ∀ s : Side, m '' s.physicalRay = s.physicalRay := by
    intro s
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨l * x, mray s x hx, ?_⟩
      show pt ((l * x : ℝ) : ℂ) = m (pt (x : ℂ))
      rw [hm, N17_2Chart.aff_pt]
      simp
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : l⁻¹ * x ∈ s.ray := by
        show 0 < s.sign * (l⁻¹ * x)
        have : 0 < l⁻¹ * (s.sign * x) := mul_pos hli hx
        linarith [show s.sign * (l⁻¹ * x) = l⁻¹ * (s.sign * x) by ring]
      refine ⟨pt ((l⁻¹ * x : ℝ) : ℂ), ⟨_, hx', rfl⟩, ?_⟩
      rw [hm, N17_2Chart.aff_pt]
      show pt _ = pt (x : ℂ)
      congr 1
      push_cast
      rw [add_zero, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hl.ne'), one_mul]
  have hbank : ∀ s : Side, bank (p.chart ∘ m) s = bank p.chart s := fun s => by
    unfold bank
    rw [image_comp, mpr]
  have hmH : ∀ z ∈ H, (l : ℂ) * z ∈ H := by
    intro z hz
    show 0 < ((l : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hl hz
  have hloc : localCoord (p.chart ∘ m) = fun z => localCoord p.chart ((l : ℂ) * z) := by
    funext z
    show value (p.chart (m (pt z))) = value (p.chart (pt ((l : ℂ) * z)))
    rw [hm, N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero]
  obtain ⟨⟨⟨⟨r1, r2, bij, con, dif⟩, conc⟩, e0, e1⟩, inj⟩ := a5
  have m0 : m (pt 0) = pt 0 := by
    rw [hm, N17_2Chart.aff_pt]
    simp
  have mpole : m pole = pole := rfl
  refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ?_, a9, ?_⟩
  · show StripChart (p.chart ∘ m) (onSphere p.dom) (c.run p.first) (c.run p.last)
    refine ⟨⟨⟨⟨r1, r2, bij.comp mb, con.comp hmc.continuousOn mh, fun z hz hne => ?_⟩,
      conc.comp hmc.continuousOn mc⟩, ?_, ?_⟩, inj.comp mi mc⟩
    · have hz' : pt ((l : ℂ) * z) ∈ half := by
        have := mh hz
        rwa [hm, N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero] at this
      have hne' : p.chart (pt ((l : ℂ) * z)) ≠ pole := by
        have e : m (pt z) = pt ((l : ℂ) * z) := by
          rw [hm, N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero]
        rw [← e]
        exact hne
      rw [hloc]
      exact (dif _ hz' hne').comp z (differentiableAt_id.const_mul (l : ℂ))
    · show p.chart (m (pt 0)) = _
      rw [m0, e0]
    · show p.chart (m pole) = _
      rw [mpole, e1]
  · show bank (p.chart ∘ m) p.side ⊆ p.side.physicalRay
    rw [hbank]
    exact a6
  · show Disjoint (bank (p.chart ∘ m) p.side) c.trace
    rw [hbank]
    exact a7
  · show bank (p.chart ∘ m) p.side.opp = (p.arc c).openTrace
    rw [hbank]
    exact a8
  · obtain ⟨⟨c1, c2⟩, c3⟩ := a10
    have hcl : Continuous fun z : ℂ => (l : ℂ) * z := continuous_const.mul continuous_id
    refine ⟨⟨c1.comp hcl.continuousOn hmH, fun z hz => ?_⟩, fun x hx => ?_⟩
    · show ArgOf (p.arg ((l : ℂ) * z)) (deriv (localCoord (p.chart ∘ m)) z)
      obtain ⟨hne, e⟩ := c2 _ (hmH z hz)
      rw [hloc, deriv_comp_mul_left, smul_eq_mul]
      have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      refine ⟨mul_ne_zero hl0 hne, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, Complex.ofReal_mul, mul_assoc,
        ← e]
    · show Tendsto (fun u => p.arg ((l : ℂ) * u)) (𝓝[H] (x : ℂ)) (𝓝 0)
      refine (c3 (l * x) (mray _ x hx)).comp ?_
      rw [Complex.ofReal_mul]
      exact hcl.continuousWithinAt.tendsto_nhdsWithin hmH

/-- The chart has norm one at the preimage of the first later point in the pocket. -/
def Normed (p : Pocket) (y : ℕ → ℂ) : Prop :=
  ∀ n, y (n+1) ∈ points p.dom → (∀ i < n, y (i+1) ∉ points p.dom) →
    ∃ u ∈ H, ‖u‖ = 1 ∧ localCoord p.chart u = y (n+1)

lemma exists_normed {p : Pocket} {c : Curve} (h : p.ofChord c) (y : ℕ → ℂ) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = p.side ∧ q.dom = p.dom ∧ Normed q y := by
  by_cases hex : ∃ n, y (n+1) ∈ points p.dom
  swap
  · exact ⟨p, h, rfl, rfl, fun n hn => absurd ⟨n, hn⟩ hex⟩
  set n := Nat.find hex with hn
  have hmem : y (n+1) ∈ points p.dom := Nat.find_spec hex
  have hbij : BijOn p.chart half (onSphere p.dom) := h.2.2.2.2.1.1.1.1.2.2.1
  obtain ⟨w, ⟨u, hu, rfl⟩, hw⟩ := hbij.surjOn (mem_image_of_mem pt hmem)
  have hu0 : 0 < ‖u‖ := by
    refine norm_pos_iff.2 fun e => ?_
    have : 0 < u.im := hu
    rw [e] at this
    exact lt_irrefl _ this
  refine ⟨scale p ‖u‖, scale_ofChord h hu0, rfl, rfl, fun k hk hmin => ?_⟩
  have hk' : y (k+1) ∈ points p.dom := hk
  have e : k = n := by
    refine le_antisymm ?_ (Nat.find_min' hex hk')
    by_contra hlt
    exact hmin n (not_le.1 hlt) hmem
  subst e
  have hl0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) * u, ?_, ?_, ?_⟩
  · show 0 < (((‖u‖⁻¹ : ℝ) : ℂ) * u).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hu0) hu
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hu0.le),
      inv_mul_cancel₀ hu0.ne']
  · show value (p.chart (N17_2Chart.aff ‖u‖ 0 (pt (((‖u‖⁻¹ : ℝ) : ℂ) * u)))) = y (n+1)
    rw [N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ hl0, one_mul, hw]
    rfl

/-! ### The code of a pocket -/

/-- The first time, the last time, the balls inside the domain, the chart and the argument. -/
abbrev Code : Type := ℝ × ℝ × (ℕ → Bool) × C(closure half, Sph) × C(H, ℝ)

local instance : Nonempty C(closure half, Sph) := ⟨ContinuousMap.const _ (pt 0)⟩

local instance : PolishSpace Bool :=
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (f := Bool.toNat)
    continuous_of_discreteTopology (by decide : Function.Injective Bool.toNat)
    (fun s _ => isClosed_discrete _)).polishSpace

local instance : PolishSpace (ℕ → Bool) := inferInstance
local instance : PolishSpace (C(closure half, Sph) × C(H, ℝ)) := inferInstance
local instance : PolishSpace Code := inferInstance
local instance : BorelSpace Code := inferInstance
local instance : PolishSpace ((ℕ → ℂ) × Curve) := inferInstance
local instance : BorelSpace ((ℕ → ℂ) × Curve) := inferInstance

def cen (n : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ n.unpair.1
def rad (n : ℕ) : ℝ := 1 / ((n.unpair.2 : ℝ) + 1)

def domOf (b : ℕ → Bool) : Window :=
  ⟨⋃ n, ⋃ _ : b n = true, ball (cen n) (rad n),
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball⟩

lemma mem_domOf {b : ℕ → Bool} {v : ℂ} :
    v ∈ points (domOf b) ↔ ∃ n, b n = true ∧ v ∈ ball (cen n) (rad n) := by
  show v ∈ (⋃ n, ⋃ _ : b n = true, ball (cen n) (rad n)) ↔ _
  simp only [mem_iUnion, exists_prop]

/-- Every point of an open set lies in a closed rational ball inside the set. -/
lemma exists_cball {U : Set ℂ} (hU : IsOpen U) {v : ℂ} (hv : v ∈ U) :
    ∃ n, v ∈ ball (cen n) (rad n) ∧ closedBall (cen n) (rad n) ⊆ U := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hU v hv
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < e/2 by positivity)
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt v
    (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  refine ⟨Nat.pair j m, ?_, fun w hw => hsub ?_⟩
  · simpa [cen, rad, mem_ball] using hj
  · have h1 : dist w (TopologicalSpace.denseSeq ℂ j) ≤ 1 / ((m : ℝ) + 1) := by
      simpa [cen, rad, mem_closedBall] using hw
    have h2 := dist_triangle w (TopologicalSpace.denseSeq ℂ j) v
    rw [dist_comm (TopologicalSpace.denseSeq ℂ j) v] at h2
    rw [mem_ball]
    linarith

lemma domOf_balls (V : Window) : domOf (fun n => decide (ball (cen n) (rad n) ⊆ points V)) = V := by
  refine TopologicalSpace.Opens.ext (Subset.antisymm ?_ ?_)
  · intro v hv
    obtain ⟨n, hn, hvn⟩ := mem_domOf.1 hv
    exact (of_decide_eq_true hn) hvn
  · intro v hv
    obtain ⟨n, hvn, hsub⟩ := exists_cball V.isOpen hv
    exact mem_domOf.2 ⟨n, decide_eq_true (ball_subset_closedBall.trans hsub), hvn⟩

lemma measurable_domOf : Measurable domOf := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have key : ∀ m, MeasurableSet {b : ℕ → Bool |
      closedBall (cen m) (rad m) ⊆ points (domOf b)} := by
    intro m
    have e : {b : ℕ → Bool | closedBall (cen m) (rad m) ⊆ points (domOf b)} =
        ⋃ F : Finset ℕ, {b | (∀ n ∈ F, b n = true) ∧
          closedBall (cen m) (rad m) ⊆ ⋃ n ∈ F, ball (cen n) (rad n)} := by
      ext b
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨F, hF⟩ := (isCompact_closedBall (cen m) (rad m)).elim_finite_subcover
          (fun n : {n // b n = true} => ball (cen n.1) (rad n.1)) (fun _ => isOpen_ball) (by
            intro v hv
            obtain ⟨n, hn, hvn⟩ := mem_domOf.1 (h hv)
            exact mem_iUnion.2 ⟨⟨n, hn⟩, hvn⟩)
        refine ⟨F.image Subtype.val, fun n hn => ?_, fun v hv => ?_⟩
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
          exact a.2
        · obtain ⟨a, ha, hva⟩ := mem_iUnion₂.1 (hF hv)
          exact mem_iUnion₂.2 ⟨a.1, Finset.mem_image_of_mem _ ha, hva⟩
      · rintro ⟨F, hF, hsub⟩ v hv
        obtain ⟨n, hn, hvn⟩ := mem_iUnion₂.1 (hsub hv)
        exact mem_domOf.2 ⟨n, hF n hn, hvn⟩
    rw [e]
    refine MeasurableSet.iUnion fun F => ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    have e2 : {b : ℕ → Bool | ∀ n ∈ F, b n = true} = ⋂ n ∈ F, {b | b n = true} := by
      ext b
      simp
    change MeasurableSet {b : ℕ → Bool | ∀ n ∈ F, b n = true}
    rw [e2]
    exact MeasurableSet.biInter F.countable_toSet fun n _ =>
      measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have e : domOf ⁻¹' {V : Window | (U \ points V).Nonempty} =
      (⋂ m, ⋂ _ : closedBall (cen m) (rad m) ⊆ U,
        {b | closedBall (cen m) (rad m) ⊆ points (domOf b)})ᶜ := by
    ext b
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_iInter, sdiff_nonempty]
    refine not_congr ⟨fun h m hm => hm.trans h, fun h v hv => ?_⟩
    obtain ⟨m, hvm, hsub⟩ := exists_cball hU hv
    exact h m hsub (ball_subset_closedBall hvm)
  rw [e]
  exact (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => key m).compl

def extC (f : C(closure half, Sph)) : SphereMap :=
  fun w => if h : w ∈ closure half then f ⟨w, h⟩ else pt 0

def extA (g : C(H, ℝ)) : ℂ → ℝ := fun u => if h : u ∈ H then g ⟨u, h⟩ else 0

def dec (s : Side) (z : Code) : Pocket :=
  ⟨s, z.1, z.2.1, domOf z.2.2.1, extC z.2.2.2.1, extA z.2.2.2.2⟩

lemma continuousOn_extC (f : C(closure half, Sph)) : ContinuousOn (extC f) (closure half) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine f.continuous.congr fun w => ?_
  show f w = extC f w.1
  unfold extC
  rw [dif_pos w.2]

lemma continuousOn_extA (g : C(H, ℝ)) : ContinuousOn (extA g) H := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine g.continuous.congr fun u => ?_
  show g u = extA g u.1
  unfold extA
  rw [dif_pos u.2]

lemma measurable_dec (s : Side) : Measurable (dec s) := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun z : Code => z.1 := measurable_fst
  have h2 : Measurable fun z : Code => z.2.1 := measurable_snd.fst
  have h3 : Measurable fun z : Code => domOf z.2.2.1 := measurable_domOf.comp measurable_snd.snd.fst
  have h4 : Measurable fun z : Code => extC z.2.2.2.1 := by
    refine measurable_pi_iff.2 fun w => ?_
    unfold extC
    by_cases h : w ∈ closure half
    · simp only [dif_pos h]
      exact (continuous_eval_const (⟨w, h⟩ : closure half)).measurable.comp
        measurable_snd.snd.snd.fst
    · simp only [dif_neg h]
      exact measurable_const
  have h5 : Measurable fun z : Code => extA z.2.2.2.2 := by
    refine measurable_pi_iff.2 fun u => ?_
    unfold extA
    by_cases h : u ∈ H
    · simp only [dif_pos h]
      exact (continuous_eval_const (⟨u, h⟩ : H)).measurable.comp measurable_snd.snd.snd.snd
    · simp only [dif_neg h]
      exact measurable_const
  have h6 : (fun z : Code => decide (ContinuousOn (extC z.2.2.2.1) (closure half) ∧
      ContinuousOn (extA z.2.2.2.2) H)) = fun _ => true := by
    funext z
    exact decide_eq_true ⟨continuousOn_extC _, continuousOn_extA _⟩
  have h7 : Measurable fun z : Code => decide (ContinuousOn (extC z.2.2.2.1) (closure half) ∧
      ContinuousOn (extA z.2.2.2.2) H) := h6 ▸ measurable_const
  exact measurable_const.prodMk (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h7)))))

/-- A normalised pocket has a normalised code with the same domain. -/
lemma exists_dec {s : Side} {p : Pocket} {c : Curve} (h : p.ofChord c) (hs : p.side = s)
    {y : ℕ → ℂ} (hn : Normed p y) :
    ∃ z : Code, (dec s z).ofChord c ∧ Normed (dec s z) y ∧ (dec s z).dom = p.dom := by
  have hf : ContinuousOn p.chart (closure half) := h.2.2.2.2.1.1.1.2
  have ha : ContinuousOn p.arg H := h.2.2.2.2.2.2.2.2.2.1.1
  let f : C(closure half, Sph) := ⟨fun w => p.chart w.1, continuousOn_iff_continuous_domRestrict.1 hf⟩
  let g : C(H, ℝ) := ⟨fun u => p.arg u.1, continuousOn_iff_continuous_domRestrict.1 ha⟩
  let z : Code := (p.first, p.last, fun n => decide (ball (cen n) (rad n) ⊆ points p.dom), f, g)
  have hd : (dec s z).dom = p.dom := domOf_balls p.dom
  have hc : EqOn (dec s z).chart p.chart (closure half) := fun w hw => by
    show extC f w = p.chart w
    unfold extC
    rw [dif_pos hw]
    rfl
  have harg : EqOn (dec s z).arg p.arg H := fun u hu => by
    show extA g u = p.arg u
    unfold extA
    rw [dif_pos hu]
    rfl
  refine ⟨z, ofChord_congr h hs.symm rfl rfl hd hc harg, fun n hn1 hn2 => ?_, hd⟩
  rw [hd] at hn1 hn2
  obtain ⟨u, hu, hu1, e⟩ := hn n hn1 hn2
  refine ⟨u, hu, hu1, ?_⟩
  rw [← e]
  exact congrArg value (hc (pt_H_mem_cl hu))

/-! ### The choice -/

abbrev Data : Type := (ℕ → ℂ) × Curve

def Good (s : Side) : Set (Data × Code) :=
  {w | (dec s w.2).ofChord w.1.2 ∧ Normed (dec s w.2) w.1.1}

def Marked0 : Set (Data × Code) := {w | w.1.1 0 ∈ points (domOf w.2.2.2.1)}

lemma measurableSet_memPt (i : ℕ) :
    MeasurableSet {w : Data × Code | w.1.1 i ∈ points (domOf w.2.2.2.1)} := by
  have e : {w : Data × Code | w.1.1 i ∈ points (domOf w.2.2.2.1)} =
      ⋃ n, {w | w.2.2.2.1 n = true} ∩ {w | w.1.1 i ∈ ball (cen n) (rad n)} := by
    ext w
    simp only [mem_setOf_eq, mem_domOf, mem_iUnion, mem_inter_iff]
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact (show Measurable fun w : Data × Code => w.2.2.2.1 n from
      (measurable_pi_apply n).comp measurable_snd.snd.snd.fst) (measurableSet_singleton true)
  · exact (show Measurable fun w : Data × Code => w.1.1 i from
      (measurable_pi_apply i).comp measurable_fst.fst) isOpen_ball.measurableSet

lemma analytic_unit (n : ℕ) : AnalyticSet {w : Data × Code |
    ∃ u ∈ H, ‖u‖ = 1 ∧ localCoord (dec Side.left w.2).chart u = w.1.1 (n+1)} := by
  let T : Set ((Data × Code) × H) := {q | ‖(q.2 : ℂ)‖ = 1 ∧
    value (q.1.2.2.2.2.1 ⟨pt (q.2 : ℂ), pt_H_mem_cl q.2.2⟩) = q.1.1.1 (n+1)}
  have hT : MeasurableSet T := by
    refine MeasurableSet.inter ?_ ?_
    · have h : Measurable fun q : (Data × Code) × H => ‖(q.2 : ℂ)‖ :=
        (measurable_subtype_coe.comp measurable_snd).norm
      exact h (measurableSet_singleton (1 : ℝ))
    · have hev : Continuous fun q : (Data × Code) × H =>
          q.1.2.2.2.2.1 ⟨pt (q.2 : ℂ), pt_H_mem_cl q.2.2⟩ := by
        have h1 : Continuous fun q : (Data × Code) × H => q.1.2.2.2.2.1 := by fun_prop
        have h2 : Continuous fun q : (Data × Code) × H =>
            (⟨pt (q.2 : ℂ), pt_H_mem_cl q.2.2⟩ : closure half) :=
          (cont_pt.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        exact continuous_eval.comp (h1.prodMk h2)
      have h3 : Measurable fun q : (Data × Code) × H => q.1.1.1 (n+1) :=
        (measurable_pi_apply (n+1)).comp measurable_fst.fst.fst
      exact measurableSet_eq_fun (N1_1.measurable_value.comp hev.measurable) h3
  have e : {w : Data × Code |
      ∃ u ∈ H, ‖u‖ = 1 ∧ localCoord (dec Side.left w.2).chart u = w.1.1 (n+1)} =
      Prod.fst '' T := by
    have key : ∀ (w : Data × Code) (u : ℂ) (hu : u ∈ H),
        localCoord (dec Side.left w.2).chart u =
          value (w.2.2.2.2.1 ⟨pt u, pt_H_mem_cl hu⟩) := by
      intro w u hu
      show value (extC w.2.2.2.2.1 (pt u)) = _
      unfold extC
      rw [dif_pos (pt_H_mem_cl hu)]
    ext w
    constructor
    · rintro ⟨u, hu, h1, h2⟩
      exact ⟨(w, ⟨u, hu⟩), ⟨h1, (key w u hu).symm.trans h2⟩, rfl⟩
    · rintro ⟨⟨w', u⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨u.1, u.2, h1, (key _ _ u.2).trans h2⟩
  rw [e]
  exact hT.analyticSet.image_of_continuous continuous_fst

lemma analytic_union {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : AnalyticSet A)
    (hB : AnalyticSet B) : AnalyticSet (A ∪ B) := by
  rw [union_eq_iUnion]
  exact AnalyticSet.iUnion fun b => by cases b <;> assumption

lemma analytic_inter {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  rw [inter_eq_iInter]
  exact AnalyticSet.iInter fun b => by cases b <;> assumption

lemma analytic_good (s : Side) : AnalyticSet (Good s) := by
  have hof : MeasurableSet {w : Data × Code | (dec s w.2).ofChord w.1.2} :=
    measurableSet_ofChord ((measurable_dec s).comp measurable_snd) measurable_fst.snd
  have e : Good s = {w | (dec s w.2).ofChord w.1.2} ∩ ⋂ n,
      (({w : Data × Code | w.1.1 (n+1) ∈ points (domOf w.2.2.2.1)} ∩
          ⋂ i, ⋂ _ : i < n, {w | w.1.1 (i+1) ∈ points (domOf w.2.2.2.1)}ᶜ)ᶜ ∪
        {w | ∃ u ∈ H, ‖u‖ = 1 ∧ localCoord (dec Side.left w.2).chart u = w.1.1 (n+1)}) := by
    ext w
    refine and_congr Iff.rfl ?_
    rw [mem_iInter]
    refine forall_congr' fun n => ?_
    simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      by_cases hc : w.1.1 (n+1) ∈ points (domOf w.2.2.2.1) ∧
          ∀ i < n, w.1.1 (i+1) ∉ points (domOf w.2.2.2.1)
      · exact Or.inr (h hc.1 hc.2)
      · exact Or.inl hc
    · rintro (h | h) h1 h2
      · exact absurd ⟨h1, h2⟩ h
      · exact h
  rw [e]
  refine analytic_inter hof.analyticSet (AnalyticSet.iInter fun n => ?_)
  refine analytic_union (MeasurableSet.analyticSet ?_) (analytic_unit n)
  exact ((measurableSet_memPt (n+1)).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => (measurableSet_memPt (i+1)).compl)).compl

/-- A measurable choice of the normalised pocket on the side `s`. -/
theorem _root_.IGBlueprint.Lib.N34_4.pocket_choice (s : Side) (μ : Measure ((ℕ → ℂ) × Curve)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y.2.Simple ∧ halfChord y.2 ∧ ∃ p : Pocket, p.ofChord y.2 ∧ p.side = s) :
    ∃ q : (ℕ → ℂ) × Curve → Pocket, Measurable q ∧ ∀ᵐ y ∂μ, PocketAt s (q y) y.1 y.2 := by
  have hA2 : AnalyticSet (Good s) := analytic_good s
  have hA1 : AnalyticSet (Good s ∩ Marked0) :=
    analytic_inter hA2 (measurableSet_memPt 0).analyticSet
  obtain ⟨f1, f1s, f1m⟩ :=
    SupercriticalConformalCovariance.Selection.analytic_uniformization hA1
  obtain ⟨f2, f2s, f2m⟩ :=
    SupercriticalConformalCovariance.Selection.analytic_uniformization hA2
  have h1 := SupercriticalConformalCovariance.Selection.umap_aemeasurable f1m μ
  have h2 := SupercriticalConformalCovariance.Selection.umap_aemeasurable f2m μ
  set T : Set Data := Prod.fst '' (Good s ∩ Marked0) with hT
  have hTn : NullMeasurableSet T μ :=
    SupercriticalConformalCovariance.Selection.analytic_projection_um hA1 μ inferInstance
  obtain ⟨T', hT', hTe⟩ := hTn
  set g : Data → Code := T'.piecewise (h1.mk f1) (h2.mk f2) with hg
  have hgm : Measurable g := h1.measurable_mk.piecewise hT' h2.measurable_mk
  refine ⟨fun y => dec s (g y), (measurable_dec s).comp hgm, ?_⟩
  filter_upwards [hμ, h1.ae_eq_mk, h2.ae_eq_mk, hTe.mem_iff] with x hx e1 e2 eT
  obtain ⟨-, -, p, hp, hps⟩ := hx
  have code : ∀ p : Pocket, p.ofChord x.2 → p.side = s →
      ∃ z : Code, (x, z) ∈ Good s ∧ (dec s z).dom = p.dom := by
    intro p hp hps
    obtain ⟨q, hq, hqs, hqd, hqn⟩ := exists_normed hp x.1
    obtain ⟨z, hz1, hz2, hz3⟩ := exists_dec hq (hqs.trans hps) hqn
    exact ⟨z, ⟨hz1, hz2⟩, hz3.trans hqd⟩
  have key : (x, g x) ∈ Good s ∧
      ((∃ p' : Pocket, p'.ofChord x.2 ∧ p'.side = s ∧ x.1 0 ∈ points p'.dom) →
        x.1 0 ∈ points (domOf (g x).2.2.1)) := by
    by_cases hxT : x ∈ T
    · have hx' : x ∈ T' := eT.1 hxT
      have e : g x = f1 x := by rw [hg, piecewise_eq_of_mem _ _ _ hx', ← e1]
      have h := f1s x hxT
      rw [e]
      exact ⟨h.1, fun _ => h.2⟩
    · have hx' : x ∉ T' := fun h => hxT (eT.2 h)
      have e : g x = f2 x := by rw [hg, piecewise_eq_of_notMem _ _ _ hx', ← e2]
      obtain ⟨z, hz, -⟩ := code p hp hps
      rw [e]
      refine ⟨f2s x ⟨(x, z), hz, rfl⟩, fun h => absurd ?_ hxT⟩
      obtain ⟨p', hp', hps', h0⟩ := h
      obtain ⟨z', hz', hd⟩ := code p' hp' hps'
      refine ⟨(x, z'), ⟨hz', ?_⟩, rfl⟩
      have hd' : domOf z'.2.2.1 = p'.dom := hd
      show x.1 0 ∈ points (domOf z'.2.2.1)
      rw [hd']
      exact h0
  exact ⟨key.1.1, rfl, key.2, key.1.2⟩

end PocketChoice

end IGBlueprint.Lib.N34_4
