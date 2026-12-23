import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N36_2FinPhyMap
import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N73_1FinSym

/-!
# Node 49.2: rooted curves under a Möbius map of the half-plane

`Mov T φ`: `T` is a homeomorphism of the sphere which keeps the half-plane, with the coordinates `φ`. It carries the clauses `Sparse`, `Once`,
the order of two points, and the projections. The three maps of the statement are of this kind: `rootMap x`, `rootBack x` and the affine maps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (NC run_iso cont once_of_times times_of_once)
open IGBlueprint.Lib.N49_1Fin (Crd openH pt_inj ae_chart ae_chart2)

local notation "I" => unitInterval

/-- A Möbius map of the half-plane and its coordinates. -/
structure Mov (T : SphereMap) (φ : ℂ → ℂ) : Prop where
  cont : Continuous T
  inj : Function.Injective T
  eq : ∀ z ∈ H, T (pt z) = pt (φ z)
  crd : Crd φ
  onto : T '' half = half

variable {T S : SphereMap} {φ ψ : ℂ → ℂ} {A : Curve}

theorem Mov.clos (h : Mov T φ) : T '' closure half = closure half := by
  have h1 := N36_2Fin.Phy.closure_map h.cont.continuousOn (subset_refl half)
  rw [h.onto] at h1; exact h1.symm

/-- A curve with `Sparse` is constant on no interval. -/
theorem nc_of_sparse (h : N36_2Fin.Sparse A) : NC A.run := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  obtain ⟨t, ⟨v, -, ht⟩, htab⟩ := Metric.mem_closure_iff.1 (h.2 (show (a+b)/2 ∈ I from ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩))
    ((b-a)/4) (by linarith)
  rw [Real.dist_eq, abs_lt] at htab
  have h1 : t ∈ A.times (pt v) := by rw [ht]; rfl
  have h2 : A.run a = pt v := by rw [← hn t ⟨by linarith, by linarith⟩]; exact h1.2
  have h3 : a ∈ A.times (pt v) := ⟨ha, h2⟩
  rw [ht, mem_singleton_iff] at h3
  linarith

theorem Mov.clock (h : Mov T φ) (hA : N36_2Fin.Sparse A) : ∃ e : I ≃o I, ∀ t : I, (A.map T).run (e t) = T (A.run t) := by
  refine run_iso (F := T ∘ A.run) (h.cont.comp (N36_2Fin.cont A)).continuousOn fun a ha b hb hab => ?_
  obtain ⟨t, ht, h1⟩ := nc_of_sparse hA a ha b hb hab
  exact ⟨t, ht, fun h2 => h1 (h.inj h2)⟩

theorem Mov.times (h : Mov T φ) {e : I ≃o I} (he : ∀ t : I, (A.map T).run (e t) = T (A.run t)) (x : Sph) (t : I) :
    ((e t : I) : ℝ) ∈ (A.map T).times (T x) ↔ (t : ℝ) ∈ A.times x :=
  ⟨fun h1 => ⟨t.2, h.inj ((he t).symm.trans h1.2)⟩, fun h1 => ⟨(e t).2, (he t).trans (congrArg T h1.2)⟩⟩

theorem Mov.single (h : Mov T φ) {e : I ≃o I} (he : ∀ t : I, (A.map T).run (e t) = T (A.run t)) {x : Sph} {t : I}
    (h1 : A.times x = {(t : ℝ)}) : (A.map T).times (T x) = {((e t : I) : ℝ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨(h.times he x t).2 (by rw [h1]; rfl), fun r hr => ?_⟩
  have h2 := (h.times he x (e.symm ⟨r, hr.1⟩)).1 (by rw [OrderIso.apply_symm_apply]; exact hr)
  rw [h1, mem_singleton_iff] at h2
  have h3 := Subtype.ext h2
  rw [← h3, OrderIso.apply_symm_apply]

theorem Mov.once (h : Mov T φ) (hA : N36_2Fin.Sparse A) {v : ℂ} (hv : v ∈ H) (h1 : Once A v) : Once (A.map T) (φ v) := by
  obtain ⟨e, he⟩ := h.clock hA
  have h2 := times_of_once h1
  have h3 : A.firstTime {pt v} ∈ A.times (pt v) := by rw [h2]; rfl
  have h4 := h.single he (t := ⟨_, h3.1⟩) h2
  rw [h.eq v hv] at h4
  exact once_of_times h4

theorem Mov.sparse (h : Mov T φ) (hA : N36_2Fin.Sparse A) : N36_2Fin.Sparse (A.map T) := by
  obtain ⟨e, he⟩ := h.clock hA
  constructor
  · -- each point is the image of its preimage
    have h1 : ∀ᵐ z ∂HA, z ∈ H ∧ Once (A.map T) (φ z) := by
      filter_upwards [hA.1, ae_restrict_mem openH.measurableSet] with z h1 h2 using ⟨h2, h.once hA h2 h1⟩
    rw [ae_restrict_iff' openH.measurableSet] at h1 ⊢
    have h2 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure ℂ)
      ((h.crd.diff.restrictScalars ℝ).mono (s := {z | ¬ (z ∈ H → z ∈ H ∧ Once (A.map T) (φ z))}) fun z hz => by
        by_contra h'; exact hz fun h3 => absurd h3 h') h1
    refine measure_mono_null (fun v hv => ?_) h2
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hv
    obtain ⟨h3, h4⟩ := hv
    obtain ⟨_, ⟨z, hz, rfl⟩, h5⟩ : pt v ∈ T '' half := by rw [h.onto]; exact ⟨v, h3, rfl⟩
    rw [h.eq z hz] at h5
    have h6 := pt_inj h5
    exact ⟨z, fun h7 => h4 (h6 ▸ (h7 hz).2), h6⟩
  · intro r hr
    rw [Metric.mem_closure_iff]
    intro ε hε
    set r' : I := e.symm ⟨r, hr⟩
    have hc : Continuous e := e.continuous
    obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hc r' ε hε
    obtain ⟨t, ⟨v, hv, ht⟩, h2⟩ := Metric.mem_closure_iff.1 (hA.2 r'.2) δ hδ
    have h3 : t ∈ A.times (pt v) := by rw [ht]; rfl
    refine ⟨e ⟨t, h3.1⟩, ⟨φ v, h.crd.maps hv, ?_⟩, ?_⟩
    · have := h.single he (t := ⟨t, h3.1⟩) ht
      rwa [h.eq v hv] at this
    · have h4 := h1 ⟨t, h3.1⟩ (by rw [Subtype.dist_eq, dist_comm]; exact h2)
      rw [show e r' = ⟨r, hr⟩ from e.apply_symm_apply _, dist_comm] at h4
      exact h4

theorem Mov.first (h : Mov T φ) {e : I ≃o I} (he : ∀ t : I, (A.map T).run (e t) = T (A.run t)) {x : Sph} (hx : x ∈ A.trace) :
    ∃ t : I, A.firstTime {x} = t ∧ (A.map T).firstTime {T x} = e t := by
  obtain ⟨k1, k2⟩ := N17_2Step.firstTime_spec hx
  refine ⟨⟨_, k1⟩, rfl, ?_⟩
  refine le_antisymm (N16_1Fin.firstTime_le (e _).2 ((he ⟨_, k1⟩).trans (congrArg T k2)))
    (N16_1Fin.le_firstTime (e _).2 fun r hr h1 => ?_)
  have h2 := (h.times he x (e.symm ⟨r, hr⟩)).1 (by rw [OrderIso.apply_symm_apply]; exact ⟨hr, h1⟩)
  have h3 : A.firstTime {x} ≤ e.symm ⟨r, hr⟩ := N16_1Fin.firstTime_le h2.1 h2.2
  have h4 : (⟨_, k1⟩ : I) ≤ e.symm ⟨r, hr⟩ := h3
  have h5 := e.monotone h4
  rw [OrderIso.apply_symm_apply] at h5
  exact h5

theorem Mov.prior (h : Mov T φ) (hA : N36_2Fin.Sparse A) (ht : A.trace = closure half) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    Prior (A.map T) (φ w) (φ v) ↔ Prior A w v := by
  obtain ⟨e, he⟩ := h.clock hA
  obtain ⟨a, a1, a2⟩ := h.first he (x := pt w) (by rw [ht]; exact subset_closure ⟨w, hw, rfl⟩)
  obtain ⟨b, b1, b2⟩ := h.first he (x := pt v) (by rw [ht]; exact subset_closure ⟨v, hv, rfl⟩)
  unfold N36_2Fin.Prior
  rw [← h.eq v hv, ← h.eq w hw, a1, a2, b1, b2]
  exact Subtype.coe_lt_coe.trans (e.lt_iff_lt.trans Subtype.coe_lt_coe.symm)

theorem Mov.projects (h : Mov T φ) (hA : A.trace ⊆ closure half) {x : Sph} {b : Curve} (h1 : A.projectsTo half x b) :
    (A.map T).projectsTo half (T x) (b.map T) := by
  have := N36_2Fin.Phy.projects_map h.cont.continuousOn h.inj.injOn hA h1
  rwa [h.onto] at this

theorem Mov.trace (h : Mov T φ) (hA : A.trace = closure half) : (A.map T).trace = closure half := by
  rw [N19_2.trace_map_eq hA.subset h.cont.continuousOn, hA, h.clos]

theorem Mov.start (h : Mov T φ) (hA : A.trace = closure half) : (A.map T).start = T A.start :=
  N6_4Fin.start_map_on hA.subset h.cont.continuousOn

theorem Mov.finish (h : Mov T φ) (hA : A.trace = closure half) : (A.map T).finish = T A.finish :=
  N6_4Fin.finish_map_on hA.subset h.cont.continuousOn

/-! ### The maps of the statement -/

theorem mov_of {T S : SphereMap} {φ ψ : ℂ → ℂ} (hT : Continuous T) (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x)
    (e : ∀ z ∈ H, T (pt z) = pt (φ z)) (hφ : MapsTo φ H H) (e' : ∀ z ∈ H, S (pt z) = pt (ψ z)) (hψ : MapsTo ψ H H)
    (hd : DifferentiableOn ℂ φ H) : Mov T φ := by
  have hi : Function.Injective T := fun x y h => by rw [← hST x, h, hST]
  refine ⟨hT, hi, e, ⟨hd, fun a ha b hb h => pt_inj (hi (by rw [e a ha, e b hb, h])), hφ⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨φ z, hφ hz, (e z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨pt (ψ z), ⟨ψ z, hψ hz, rfl⟩, by rw [← e' z hz, hTS]⟩

theorem ne_zero_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have h1 : (0 : ℝ) < z.im := hz
  rw [h] at h1; simp at h1

theorem neg_inv_H {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h1 : (0 : ℝ) < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 (ne_zero_H hz))

theorem sub_real_H {z : ℂ} (hz : z ∈ H) (x : ℝ) : z - x ∈ H := by
  have h1 : (0 : ℝ) < z.im := hz
  show 0 < (z - x).im
  simpa using h1

theorem add_real_H {z : ℂ} (hz : z ∈ H) (x : ℝ) : z + x ∈ H := by
  have h1 : (0 : ℝ) < z.im := hz
  show 0 < (z + x).im
  simpa using h1

theorem bk_mem {v : ℂ} (hv : v ∈ H) (x : ℝ) : bk x v ∈ H := neg_inv_H (sub_real_H hv x)

theorem cont_exchange : Continuous exchange := N17_2Rev.continuous_exchange
theorem cont_translate (a : ℂ) : Continuous (translate a) := N5_2.continuous_translate a

theorem translate_neg (a : ℂ) (x : Sph) : translate (-a) (translate a x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + a + -a) = pt z; rw [add_neg_cancel_right]

theorem rootBack_rootMap (x : ℝ) (y : Sph) : rootBack x (rootMap x y) = y := by
  show exchange (translate (-x) (translate x (exchange y))) = y
  rw [translate_neg, N3_2.exchange_exchange]

theorem rootMap_rootBack (x : ℝ) (y : Sph) : rootMap x (rootBack x y) = y := by
  show translate x (exchange (exchange (translate (-x) y))) = y
  rw [N3_2.exchange_exchange]
  have := translate_neg (-x : ℂ) y
  rwa [neg_neg] at this

theorem rootBack_pt (x : ℝ) {v : ℂ} (hv : v ∈ H) : rootBack x (pt v) = pt (bk x v) := by
  show exchange (pt (v + -x)) = _
  rw [N33_1Fin.exchange_pt (ne_zero_H (by rw [← sub_eq_add_neg]; exact sub_real_H hv x)), ← sub_eq_add_neg]
  rfl

theorem rootMap_pt (x : ℝ) {v : ℂ} (hv : v ∈ H) : rootMap x (pt v) = pt (-v⁻¹ + x) := by
  show translate x (exchange (pt v)) = _
  rw [N33_1Fin.exchange_pt (ne_zero_H hv)]
  rfl

theorem rootMap_zero (x : ℝ) : rootMap x (pt 0) = pole := by
  show translate x (exchange (pt 0)) = pole
  rw [N17_2Ends.exchange_pt_zero]; rfl

theorem rootBack_pole (x : ℝ) : rootBack x pole = pt 0 := by rw [← rootMap_zero x, rootBack_rootMap]

theorem diff_neg_inv (a b : ℂ) (h : ∀ z ∈ H, z - a ≠ 0) : DifferentiableOn ℂ (fun z => -(z - a)⁻¹ + b) H := fun z hz =>
  (((differentiableAt_id.sub_const a).inv (h z hz)).neg.add_const b).differentiableWithinAt

theorem mov_back (x : ℝ) : Mov (rootBack x) (bk x) := by
  refine mov_of (S := rootMap x) (ψ := fun v => -v⁻¹ + x) (cont_exchange.comp (cont_translate _)) (rootMap_rootBack x) (rootBack_rootMap x)
    (fun z hz => rootBack_pt x hz) (fun z hz => bk_mem hz x) (fun z hz => rootMap_pt x hz) (fun z hz => add_real_H (neg_inv_H hz) x) ?_
  have := diff_neg_inv x 0 fun z hz => ne_zero_H (sub_real_H hz x)
  exact this.congr fun z _ => by rw [add_zero]; rfl

theorem mov_map (x : ℝ) : Mov (rootMap x) fun v => -v⁻¹ + x := by
  refine mov_of (S := rootBack x) (ψ := bk x) ((cont_translate _).comp cont_exchange) (rootBack_rootMap x) (rootMap_rootBack x)
    (fun z hz => rootMap_pt x hz) (fun z hz => add_real_H (neg_inv_H hz) x) (fun z hz => rootBack_pt x hz) (fun z hz => bk_mem hz x) ?_
  have := diff_neg_inv 0 x fun z hz => by rw [sub_zero]; exact ne_zero_H hz
  simpa only [sub_zero] using this

theorem aff_H {a : ℝ} (ha : 0 < a) (x : ℝ) {z : ℂ} (hz : z ∈ H) : (a * z + x : ℂ) ∈ H := add_real_H (smul_H ha hz) x

theorem mov_aff (x : ℝ) {a : ℝ} (ha : 0 < a) : Mov (translate x ∘ dilation a) fun z => a * z + x := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine mov_of (S := dilation a⁻¹ ∘ translate (-x)) (ψ := fun z => ((a⁻¹ : ℝ) : ℂ) * (z - x))
    ((cont_translate _).comp (N17_2Rev.continuous_dilation ha)) (fun y => ?_) (fun y => ?_) (fun z hz => rfl) (fun z hz => aff_H ha x hz)
    (fun z hz => ?_) (fun z hz => smul_H (inv_pos.2 ha) (sub_real_H hz x)) ?_
  · induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((a⁻¹ : ℝ) : ℂ) * (a * z + x + -x)) = pt z
      congr 1; push_cast; field_simp; ring
  · induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * (z + -x)) + x) = pt z
      congr 1; push_cast; field_simp; ring
  · show pt (((a⁻¹ : ℝ) : ℂ) * (z + -x)) = _
    rw [← sub_eq_add_neg]
  · exact ((differentiable_id.const_mul _).add_const _).differentiableOn

theorem map_back (x : ℝ) (A : Curve) : (A.map (rootMap x)).map (rootBack x) = A := by
  rw [N73_1Fin.map_map_univ _ (mov_map x).cont (mov_back x).cont, show rootBack x ∘ rootMap x = id from funext (rootBack_rootMap x)]
  exact N1_1.map_id _

theorem map_forth (x : ℝ) (A : Curve) : (A.map (rootBack x)).map (rootMap x) = A := by
  rw [N73_1Fin.map_map_univ _ (mov_back x).cont (mov_map x).cont, show rootMap x ∘ rootBack x = id from funext (rootMap_rootBack x)]
  exact N1_1.map_id _

end IGBlueprint.Lib.N49_2Fin
