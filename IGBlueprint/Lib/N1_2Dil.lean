import IGBlueprint.Lib.N1_2Clock

/-!
# Clause 1 of node 1.2: the representative of the axis, and scaling

Monotonicity of the arc length `dax = sdist (pt 0) ·` along a curve on the axis passes through
matching cost zero. With the constant clock this pins down `axisCurve.rep`: it is `axisFun`
composed with the inverse of the order iso `axE` (`axisRep_eq`). Every curve built from the run
of the axis is then an explicit reparametrization of the axis; in particular a dilation maps
the axis to itself (`dilation_axis`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-! ### Arc length on the axis -/

/-- Spherical distance from `pt 0`. -/
def dax (x : Sph) : ℝ := sdist (pt 0) x

theorem pt_zero_axis : pt 0 = pt (((0 : ℝ) : ℂ) * Complex.I) := by simp

theorem dax_pt {y : ℝ} (hy : 0 ≤ y) : dax (pt ((y : ℂ) * Complex.I)) = 2 * Real.arctan y := by
  have := sdist_axis_pt le_rfl hy
  rw [Real.arctan_zero, mul_zero, sub_zero] at this
  rw [dax, pt_zero_axis, this]

theorem dax_pole : dax pole = Real.pi := by
  have := sdist_axis_pole (a := 0) le_rfl
  rw [Real.arctan_zero, mul_zero, sub_zero] at this
  rw [dax, pt_zero_axis, this]

theorem onAxis_cases {x : Sph} (hx : OnAxis x) :
    x = pole ∨ ∃ y : ℝ, 0 ≤ y ∧ x = pt ((y : ℂ) * Complex.I) := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨hre, him⟩ := onAxis_pt.1 hx
    refine Or.inr ⟨z.im, him, ?_⟩
    congr 1
    apply Complex.ext <;> simp [hre]

theorem sdist_onAxis {x y : Sph} (hx : OnAxis x) (hy : OnAxis y) (h : dax x ≤ dax y) :
    sdist x y = dax y - dax x := by
  rcases onAxis_cases hx with rfl | ⟨a, ha, rfl⟩ <;>
    rcases onAxis_cases hy with rfl | ⟨b, hb, rfl⟩
  · rw [sdist_self, sub_self]
  · rw [dax_pole, dax_pt hb] at h
    have := Real.arctan_lt_pi_div_two b
    linarith
  · rw [dax_pole, dax_pt ha, sdist_axis_pole ha]
  · rw [dax_pt ha, dax_pt hb] at h ⊢
    have hab : a ≤ b := Real.arctan_le_arctan_iff.1 (by linarith)
    rw [sdist_axis_pt ha hab]

theorem eq_of_dax_eq {x y : Sph} (hx : OnAxis x) (hy : OnAxis y) (h : dax x = dax y) : x = y := by
  apply eq_of_sdist_eq_zero
  rw [sdist_onAxis hx hy h.le, h, sub_self]

theorem dax_lt_add {x y : Sph} (hx : OnAxis x) (hy : OnAxis y) {δ : ℝ} (hδ : 0 < δ)
    (h : sdist x y < δ) : dax x < dax y + δ := by
  rcases le_total (dax x) (dax y) with hle | hle
  · linarith
  · have := sdist_onAxis hy hx hle
    rw [sdist_comm] at this
    linarith

theorem axisFun_zero : axisFun 0 = pt 0 := by simp [axisFun, north]

theorem dax_axisFun {u : ℝ} (hu : u ∈ unitInterval) : dax (axisFun u) = apos u := by
  have := sdist_axisFun le_rfl hu.1 hu.2
  rw [axisFun_zero, apos_zero, sub_zero] at this
  exact this

/-! ### Monotone curves on the axis -/

/-- A raw curve on the axis whose arc length from `pt 0` is nondecreasing. -/
def AxMono (q : RawCurve) : Prop :=
  (∀ u, OnAxis (q u)) ∧ ∀ u v, u ≤ v → dax (q u) ≤ dax (q v)

theorem axMono_of_match {p q : RawCurve} (h : matchCost p q = 0) (hq : AxMono q)
    (hp : ∀ u, OnAxis (p u)) : ∀ u v, u ≤ v → dax (p u) ≤ dax (p v) := by
  intro u v huv
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_match h (half_pos hε)
  have h1 := dax_lt_add (hp u) (hq.1 (e u)) (half_pos hε) (he u)
  have h2 := dax_lt_add (hq.1 (e v)) (hp v) (half_pos hε) (by rw [sdist_comm]; exact he v)
  have h3 := hq.2 _ _ (e.monotone huv)
  linarith

theorem axMono_of_match' {p q : RawCurve} (h : matchCost p q = 0) (hp : AxMono p)
    (hq : ∀ u, OnAxis (q u)) : ∀ u v, u ≤ v → dax (q u) ≤ dax (q v) := by
  intro u v huv
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_match h (half_pos hε)
  have hu := he (e.symm u)
  have hv := he (e.symm v)
  rw [OrderIso.apply_symm_apply] at hu hv
  have h1 := dax_lt_add (hq u) (hp.1 (e.symm u)) (half_pos hε) (by rw [sdist_comm]; exact hu)
  have h2 := dax_lt_add (hp.1 (e.symm v)) (hq v) (half_pos hε) hv
  have h3 := hp.2 _ _ (e.symm.monotone huv)
  linarith

theorem axMono_of_quot {p q : RawCurve}
    (h : Quot.mk (fun f g : RawCurve => matchCost f g = 0) p = Quot.mk _ q) :
    AxMono p ↔ AxMono q := by
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel a b hab =>
    constructor
    · intro ha
      have hb := (onAxis_of_match hab).2 ha.1
      exact ⟨hb, axMono_of_match' hab ha hb⟩
    · intro hb
      have ha := (onAxis_of_match hab).1 hb.1
      exact ⟨ha, axMono_of_match hab hb ha⟩
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact hab.trans hbc

/-! ### The representative of the axis -/

/-- The order iso of `[0,1]` given by the normalized axis clock. -/
def axE : unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective eI eI_strictMono eI_surjective

theorem axE_apply (u : unitInterval) : ((axE u : unitInterval) : ℝ) = eclock u := by
  rw [show axE u = eI u from
    congrFun (StrictMono.coe_orderIsoOfSurjective eI eI_strictMono eI_surjective) u]
  rfl

theorem axisRaw_spec (u : unitInterval) :
    (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = axisFun u) u = axisFun u :=
  ofFun_spec (f := axisFun) continuousOn_axisFun u

theorem apos_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : apos u ≤ apos v := by
  rcases huv.lt_or_eq with h | rfl
  · exact (apos_lt hu h hv).le
  · exact le_rfl

/-- **The representative of the axis.** -/
theorem axisRep_eq (t : unitInterval) : axisCurve.rep t = axisFun (axE.symm t) := by
  set r := Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = axisFun u with hrdef
  have hq : Quot.mk (fun f g : RawCurve => matchCost f g = 0) axisCurve.rep = Quot.mk _ r :=
    ofRaw_rep hasRep_axis
  have hrM : AxMono r := by
    refine ⟨fun u => by rw [axisRaw_spec]; exact onAxis_axisFun u.2, fun u v huv => ?_⟩
    rw [axisRaw_spec, axisRaw_spec, dax_axisFun u.2, dax_axisFun v.2]
    exact apos_mono u.2.1 huv v.2.2
  have hM : AxMono axisCurve.rep := (axMono_of_quot hq).2 hrM
  let θ : unitInterval → ℝ := fun u => dax (axisCurve.rep u)
  have hd : ∀ u v : unitInterval, u ≤ v →
      sdist (axisCurve.rep u) (axisCurve.rep v) = θ v - θ u :=
    fun u v huv => sdist_onAxis (hM.1 u) (hM.1 v) (hM.2 u v huv)
  have hθ : Monotone θ := fun u v huv => hM.2 u v huv
  have h0 : θ 0 = 0 := by
    show dax (axisCurve.rep 0) = 0
    rw [axis_rep_at 0 orderIso_zero, show ((0 : unitInterval) : ℝ) = 0 from rfl, axisFun_zero,
      dax, sdist_self]
  have h1 : θ 1 = Real.pi := by
    show dax (axisCurve.rep 1) = Real.pi
    rw [axis_rep_at 1 orderIso_one, show axisFun ((1 : unitInterval) : ℝ) = pole by simp [axisFun],
      dax_pole]
  have hclock := clock_eq hθ h0 hd
  have hconst : Curve.clock axisCurve.rep t = (t : ℝ) * Curve.clock axisCurve.rep 1 :=
    (Classical.epsilon_spec hasRep_axis).2 t
  rw [hclock, hclock, h1] at hconst
  set w := axE.symm t with hw
  have hcw : cprof (apos w) = (t : ℝ) * cprof Real.pi := by
    have e1 : cprof (apos w) = eclock w * cprof Real.pi := by
      rw [eclock, div_mul_cancel₀ _ cprof_pi_pos.ne']
    rw [e1, ← axE_apply, hw, OrderIso.apply_symm_apply]
  have hθ0 : 0 ≤ θ t := sdist_nonneg _ _
  have hw0 : 0 ≤ apos w := apos_nonneg w.2.1 w.2.2
  have heq : θ t = apos w := by
    rcases lt_trichotomy (θ t) (apos w) with hlt | heq | hgt
    · have := cprof_lt hlt (lt_of_le_of_lt hθ0 hlt)
      linarith
    · exact heq
    · have := cprof_lt hgt (lt_of_le_of_lt hw0 hgt)
      linarith
  refine eq_of_dax_eq (hM.1 t) (onAxis_axisFun w.2) ?_
  rw [dax_axisFun w.2]
  exact heq

theorem run_axis {u : ℝ} (hu : u ∈ unitInterval) :
    axisCurve.run u = axisFun (axE.symm ⟨u, hu⟩) := by
  rw [show axisCurve.run u = axisCurve.rep ⟨u, hu⟩ from run_eq_rep axisCurve ⟨u, hu⟩,
    axisRep_eq]

/-- A curve given by a reparametrization of `axisFun` by an order iso is the axis. -/
theorem ofFun_eq_axis (G : unitInterval ≃o unitInterval) {f : ℝ → Sph}
    (hf : ∀ u (hu : u ∈ unitInterval), f u = axisFun (G ⟨u, hu⟩)) :
    Curve.ofFun f = axisCurve := by
  set r := Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = axisFun u with hrdef
  let q : RawCurve := r.comp ⟨G, G.continuous⟩
  have hq : ∀ u : unitInterval, q u = f u := fun u => by
    rw [hf u u.2]
    exact axisRaw_spec (G u)
  have hspec : (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = f u) = q := by
    have hex : ∃ p : RawCurve, ∀ u : unitInterval, p u = f u := ⟨q, hq⟩
    exact ContinuousMap.ext fun u => (Classical.epsilon_spec hex u).trans (hq u).symm
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = f u) =
    axisCurve
  rw [hspec]
  exact Quot.sound (r := fun f g : RawCurve => matchCost f g = 0)
    (matchCost_eq_zero_of G fun u => rfl)

/-! ### Scaling -/

/-- The clock change of `[0,1]` induced by `y ↦ a·y` on the axis. -/
def sig (a w : ℝ) : ℝ := a * w / (1 - w + a * w)

theorem sig_den_pos {a w : ℝ} (ha : 0 < a) (hw : w ∈ unitInterval) : 0 < 1 - w + a * w := by
  rcases hw.2.lt_or_eq with h | h
  · have := mul_nonneg ha.le hw.1
    linarith
  · rw [h]
    linarith

theorem sig_mem {a w : ℝ} (ha : 0 < a) (hw : w ∈ unitInterval) : sig a w ∈ unitInterval := by
  have hd := sig_den_pos ha hw
  exact ⟨div_nonneg (mul_nonneg ha.le hw.1) hd.le, (div_le_one hd).2 (by linarith [hw.2])⟩

theorem sig_lt {a u v : ℝ} (ha : 0 < a) (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (huv : u < v) : sig a u < sig a v := by
  unfold sig
  rw [div_lt_div_iff₀ (sig_den_pos ha hu) (sig_den_pos ha hv)]
  nlinarith [mul_lt_mul_of_pos_left huv ha]

theorem sig_zero (a : ℝ) : sig a 0 = 0 := by simp [sig]

theorem sig_one {a : ℝ} (ha : 0 < a) : sig a 1 = 1 := by
  simp only [sig, mul_one, sub_self, zero_add]
  exact div_self ha.ne'

theorem sig_ratio {a w : ℝ} (ha : 0 < a) (hw : w ∈ unitInterval) (h1 : w < 1) :
    sig a w < 1 ∧ sig a w / (1 - sig a w) = a * (w / (1 - w)) := by
  have hd := sig_den_pos ha hw
  have hlt : sig a w < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨hlt, ?_⟩
  have hs1 : 1 - sig a w = (1 - w) / (1 - w + a * w) := by
    unfold sig
    field_simp
    ring
  rw [hs1, sig, div_div_eq_mul_div, div_mul_cancel₀ _ hd.ne', mul_div_assoc]

def sigI {a : ℝ} (ha : 0 < a) (w : unitInterval) : unitInterval := ⟨sig a w, sig_mem ha w.2⟩

theorem sigI_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (sigI ha) :=
  fun u v h => sig_lt ha u.2 v.2 h

theorem sigI_surjective {a : ℝ} (ha : 0 < a) : Function.Surjective (sigI ha) := by
  intro u
  have hc : ContinuousOn (sig a) (Icc 0 1) := by
    show ContinuousOn (fun w : ℝ => a * w / (1 - w + a * w)) (Icc 0 1)
    exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun w hw => (sig_den_pos ha hw).ne'
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc zero_le_one hc
    (show (u : ℝ) ∈ Icc (sig a 0) (sig a 1) by rw [sig_zero, sig_one ha]; exact u.2)
  exact ⟨⟨v, hv⟩, Subtype.ext hgv⟩

def sigE {a : ℝ} (ha : 0 < a) : unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective (sigI ha) (sigI_strictMono ha) (sigI_surjective ha)

theorem sigE_apply {a : ℝ} (ha : 0 < a) (u : unitInterval) :
    ((sigE ha u : unitInterval) : ℝ) = sig a u := by
  rw [show sigE ha u = sigI ha u from
    congrFun (StrictMono.coe_orderIsoOfSurjective (sigI ha) (sigI_strictMono ha)
      (sigI_surjective ha)) u]
  rfl

theorem dilation_axisFun {a : ℝ} (ha : 0 < a) (w : unitInterval) :
    dilation a (axisFun w) = axisFun (sigE ha w) := by
  rw [sigE_apply]
  rcases w.2.2.lt_or_eq with h1 | h1
  · obtain ⟨hlt, hr⟩ := sig_ratio ha w.2 h1
    simp only [axisFun, if_pos h1, if_pos hlt, north]
    show pt ((a : ℂ) * (((w / (1 - w) : ℝ) : ℂ) * Complex.I)) =
      pt (((sig a w / (1 - sig a w) : ℝ) : ℂ) * Complex.I)
    rw [hr]
    congr 1
    push_cast
    ring
  · rw [h1, sig_one ha]
    simp only [axisFun, lt_irrefl, if_false]
    rfl

/-- **Scaling fixes the axis.** -/
theorem dilation_axis {a : ℝ} (ha : 0 < a) : axisCurve.map (dilation a) = axisCurve := by
  refine ofFun_eq_axis (axE.symm.trans (sigE ha)) fun u hu => ?_
  show dilation a (axisCurve.run u) = _
  rw [run_axis hu, dilation_axisFun ha]
  rfl

theorem dilation_axis_law {a : ℝ} (ha : 0 < a) :
    inChart (dilation a) (Measure.dirac axisCurve) = Measure.dirac axisCurve := by
  rw [inChart_dirac, dilation_axis ha]

end IGBlueprint.Lib.N1_2
