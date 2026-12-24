import IGBlueprint.Lib.N78_MxdMob
import IGBlueprint.Lib.N78_MuaChg
import IGBlueprint.Lib.N79_1RulWtrRod
import IGBlueprint.Lib.N78_MubCel

/-!
# Node 78.1, `corr_cell`: two records of the last chamber

`two_records`: two chambers `E`, `K` with one region and one entrance at the outer edge, with terminal words `w`, `v`. A continuous map `T` of the sphere
takes the chart of `E` to that of `K`, and along the line of `w` stopped at the edge `flowMean - mean` is one function in the two charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mua (mob mob_mem den_ne edge_change)
open IGBlueprint.Root782 (ChamberFacts)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {s : Bool} {D E K : Chamber} {α β α' β' : ℝ} {T T' : SphereMap} {v w : Word}

theorem inv_ch (hM : D.marked) {u : Sph} (hu : u ∈ closure half) : InverseOn D.chart (closure half) (D.chart u) = u :=
  QWrap.inv_eq (N79_1Rul.chart_inj hM) hu rfl

/-- The stopping set in the chart. -/
theorem mem_stop (hM : D.marked) {u : Sph} (hu : u ∈ closure half) : u ∈ cellStop I D ↔ D.chart u ∈ I.oneEdge := by
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, h3⟩
    rw [← N79_1RulWtr.chart_onto hM] at h1
    obtain ⟨q, hq, rfl⟩ := h1
    rw [inv_ch hM hq] at h3
    rwa [← h3]
  · exact fun h => ⟨_, ⟨N79_1Rul.chart_image hM (mem_image_of_mem _ hu), h⟩, inv_ch hM hu⟩

theorem stop_sub (hM : D.marked) : cellStop I D ⊆ closure half := by
  rintro _ ⟨y, ⟨h1, -⟩, rfl⟩
  rw [← N79_1RulWtr.chart_onto hM] at h1
  obtain ⟨q, hq, rfl⟩ := h1
  rwa [inv_ch hM hq]

theorem stop_closed (hM : D.marked) (hp : pole ∉ closure D.U) : IsClosed (cellStop I D) := by
  have e : cellStop I D = closure half ∩ D.chart ⁻¹' (I.oneEdge ∪ {pole}) := by
    ext u
    refine ⟨fun h => ⟨stop_sub hM h, Or.inl ((mem_stop hM (stop_sub hM h)).1 h)⟩, fun h => (mem_stop hM h.1).2 (h.2.resolve_right fun h' => hp ?_)⟩
    rw [← show D.chart u = pole from h']
    exact N79_1Rul.chart_image hM (mem_image_of_mem _ h.1)
  rw [e]
  exact (N79_1Rul.chart_cont hM).preimage_isClosed_of_isClosed isClosed_closure (QWrap.closed_one I)

theorem half_ext {f g : SphereMap} (hf : ContinuousOn f (closure half)) (hg : ContinuousOn g (closure half)) (h : ∀ z ∈ H, f (pt z) = g (pt z)) :
    EqOn f g (closure half) := by
  refine EqOn.of_subset_closure (s := half) ?_ hf hg subset_closure subset_rfl
  rintro _ ⟨z, hz, rfl⟩; exact h z hz

theorem mob_val (hT : IsMob α β T T') {z : ℂ} (hz : z ∈ H) : T (pt z) = pt (mob α β z) :=
  hT.val z (le_of_lt hz) (den_ne hz)

/-- The inverse of the Moebius map. -/
theorem mob_back (hα : 0 < α) {z : ℂ} (hz : z ∈ H) : mob α β (mob α⁻¹ (-β / α) z) = z := by
  have hd : ((-β / α : ℝ) : ℂ) * z + 1 ≠ 0 := den_ne hz
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have e : (β : ℂ) * mob α⁻¹ (-β / α) z + 1 = (((-β / α : ℝ) : ℂ) * z + 1)⁻¹ := by
    unfold mob
    refine eq_inv_of_mul_eq_one_left ?_
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    push_cast; field_simp; ring
  have h1 : mob α β (mob α⁻¹ (-β / α) z) = (α : ℂ) * mob α⁻¹ (-β / α) z / ((β : ℂ) * mob α⁻¹ (-β / α) z + 1) := rfl
  rw [h1, e, div_inv_eq_mul]
  unfold mob
  rw [mul_assoc, div_mul_cancel₀ _ hd]
  push_cast; field_simp

theorem mob_val' (hT : IsMob α β T T') (hα : 0 < α) {z : ℂ} (hz : z ∈ H) : T' (pt z) = pt (mob α⁻¹ (-β / α) z) := by
  have h := mob_val hT (mob_mem (β := -β / α) (inv_pos.2 hα) hz)
  rw [mob_back hα hz] at h
  rw [← h, hT.left]

theorem up_of {F : SphereMap} (hF : Continuous F) (h : ∀ z ∈ H, ∃ y ∈ H, F (pt z) = pt y) : MapsTo F (closure half) (closure half) := by
  refine (show MapsTo F half half from ?_).closure hF
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, e⟩ := h z hz
  exact ⟨y, hy, e.symm⟩

theorem mob_maps (hT : IsMob α β T T') (hα : 0 < α) : MapsTo T (closure half) (closure half) :=
  up_of hT.cont fun _ hz => ⟨_, mob_mem hα hz, mob_val hT hz⟩

theorem mob_maps' (hT : IsMob α β T T') (hα : 0 < α) : MapsTo T' (closure half) (closure half) :=
  up_of hT.cont' fun _ hz => ⟨_, mob_mem (inv_pos.2 hα) hz, mob_val' hT hα hz⟩

/-- The two charts differ by the Moebius map. -/
def Chg (E K : Chamber) (α β : ℝ) : Prop :=
  ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 → E.chart (pt ζ) = K.chart (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)))

theorem chg_all (hE : E.marked) (hK : K.marked) (hα : 0 < α) (hT : IsMob α β T T') (h : Chg E K α β) {u : Sph} (hu : u ∈ closure half) :
    E.chart u = K.chart (T u) := by
  refine half_ext (N79_1Rul.chart_cont hE) (g := K.chart ∘ T) ((N79_1Rul.chart_cont hK).comp hT.cont.continuousOn (mob_maps hT hα)) (fun z hz => ?_) hu
  show _ = K.chart (T (pt z))
  rw [mob_val hT hz]
  exact h z (le_of_lt hz) (den_ne hz)

theorem chg_stop (hE : E.marked) (hK : K.marked) (hα : 0 < α) (hT : IsMob α β T T') (h : Chg E K α β) : T ⁻¹' cellStop I K = cellStop I E := by
  ext u
  constructor
  · intro hu
    have h1 : T u ∈ closure half := stop_sub hK hu
    have h2 : u ∈ closure half := by rw [← hT.left u]; exact mob_maps' hT hα h1
    rw [mem_stop hE h2, chg_all hE hK hα hT h h2]
    exact (mem_stop hK h1).1 hu
  · intro hu
    have h2 := stop_sub hE hu
    rw [mem_stop hE h2, chg_all hE hK hα hT h h2] at hu
    exact (mem_stop hK (mob_maps hT hα h2)).2 hu

/-- The two changes of the chart are inverse to one another. -/
theorem chg_sign (hE : E.marked) (hα : 0 < α) (hα' : 0 < α') (h : Chg E K α β) (h' : Chg K E α' β') : β' * α + β = 0 := by
  have hi : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hm : mob α β Complex.I ∈ H := mob_mem hα hi
  have h1 : E.chart (pt Complex.I) = E.chart (pt (mob α' β' (mob α β Complex.I))) :=
    (h _ (le_of_lt hi) (den_ne hi)).trans (h' _ (le_of_lt hm) (den_ne hm))
  have cl : ∀ {z : ℂ}, z ∈ H → pt z ∈ closure half := fun hz => subset_closure ⟨_, hz, rfl⟩
  have h2 := N79_1RulHld.pt_emb.injective (N79_1Rul.chart_inj hE (cl hi) (cl (mob_mem hα' hm)) h1)
  have d1 : (β : ℂ) * Complex.I + 1 ≠ 0 := den_ne hi
  have d2 : (β' : ℂ) * mob α β Complex.I + 1 ≠ 0 := den_ne hm
  have h3 : Complex.I * ((β' : ℂ) * mob α β Complex.I + 1) = (α' : ℂ) * mob α β Complex.I := (eq_div_iff d2).1 h2
  have h4 : mob α β Complex.I * ((β : ℂ) * Complex.I + 1) = (α : ℂ) * Complex.I := div_mul_cancel₀ _ d1
  have h5 : Complex.I * ((β' : ℂ) * ((α : ℂ) * Complex.I) + ((β : ℂ) * Complex.I + 1)) = (α' : ℂ) * ((α : ℂ) * Complex.I) := by
    rw [← h4]; linear_combination ((β : ℂ) * Complex.I + 1) * h3
  have h6 := congrArg Complex.re h5
  simp at h6
  linarith

/-- The data of a record of the last chamber. -/
structure Rec (p : PairParameters) (I : AnnularCut) (A : Curve) (s : Bool) (D : Chamber) (w : Word) : Prop where
  disk : D ∈ I.disks A s
  word : I.terminalWord p s A D w
  facts : ChamberFacts I A s D
  enter : D.enter ∉ I.oneEdge

/-- The set where the line is stopped has the properties which `mob_mean` needs. -/
theorem far_of (hp : p.good) (hK : Rec p I A s K v) (h2 : ∀ x : ℝ, β * x + 1 ≤ 0 → E.chart (realPt x) ∈ I.oneEdge) (hc : Chg E K α β) :
    Far v (cellStop I K) α β := by
  have hM := hK.disk.2.1
  have hcl : IsClosed (cellStop I K) := stop_closed hM hK.facts.2.2.2
  have hr : ∀ x : ℝ, realPt x ∈ closure half := N9_8.realPt_mem_closure_half
  have h0 : pt (0 : ℂ) ∈ closure half := by
    have h := hr 0
    rwa [show realPt 0 = pt (0 : ℂ) by show pt ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero]] at h
  refine ⟨hcl, ?_, ?_, fun hβ t ht => ?_, fun σ r hr0 hb => ?_⟩
  · rw [mem_stop hM N4_5.pole_mem_closure_half, (N79_1Rul.chart_strip hM).1.2.2]
    exact hK.facts.1
  · rw [mem_stop hM h0, N79_1Rul.chart_zero hM]
    exact hK.enter
  · have h3 : ∀ t : ℝ, 1 < t → realPt (α / β * t) ∈ cellStop I K := fun t ht => by
      have h1 : 1 - t < 0 := by linarith
      have h1' := h1.ne
      have e : β * (t / (β * (1 - t))) + 1 = (1 - t)⁻¹ := by field_simp; ring
      have h4 := h2 (t / (β * (1 - t))) (by rw [e]; exact (inv_lt_zero.2 h1).le)
      have h5 := hc ((t / (β * (1 - t)) : ℝ) : ℂ) (Complex.ofReal_im _).ge (by
        have : β * (t / (β * (1 - t))) + 1 ≠ 0 := by rw [e]; exact (inv_lt_zero.2 h1).ne
        exact_mod_cast this)
      rw [mem_stop hM (hr _)]
      have e2 : (α : ℂ) * ((t / (β * (1 - t)) : ℝ) : ℂ) / ((β : ℂ) * ((t / (β * (1 - t)) : ℝ) : ℂ) + 1) = ((α / β * t : ℝ) : ℂ) := by
        have : α * (t / (β * (1 - t))) / (β * (t / (β * (1 - t))) + 1) = α / β * t := by
          rw [e, div_inv_eq_mul]
          field_simp
        rw [← this]; push_cast; rfl
      rw [e2] at h5
      show K.chart (pt ((α / β * t : ℝ) : ℂ)) ∈ I.oneEdge
      rw [← h5]; exact h4
    have h4 : IsClosed {t : ℝ | realPt (α / β * t) ∈ cellStop I K} :=
      hcl.preimage (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have h5 := closure_minimal (s := Ioi (1 : ℝ)) (fun t ht => h3 t ht) h4
    rw [closure_Ioi] at h5
    exact h5 ht
  · rw [mem_stop hM (hr _)]
    by_contra hn
    rw [hK.word.2.1 σ r hr0 hn] at hb
    exact absurd hb (not_le.2 (QWrap.base_gt p hp s I A K σ hr0))

/-- **One direction**, `0 ≤ β`. -/
theorem one_way (hp : p.good) (hE : Rec p I A s E w) (hK : Rec p I A s K v) (hα : 0 < α) (hβ : 0 ≤ β) (hc : Chg E K α β)
    (h2 : ∀ x : ℝ, β * x + 1 ≤ 0 → E.chart (realPt x) ∈ I.oneEdge) (h3 : Hts p.q v w α β) :
    ∃ T T' : SphereMap, IsMob α β T T' ∧ stopLaw p.q v (cellStop I K) = (stopLaw p.q w (cellStop I E)).map (fun c => c.map T) ∧
      ∀ᵐ c ∂stopLaw p.q w (cellStop I E), Rel p.q v w T α β c := by
  obtain ⟨T, T', hT, h4, h5⟩ := mob_mean hp.1 hK.word.1 hE.word.1 hα hβ h3 (far_of hp hK h2 hc)
  rw [chg_stop hE.disk.2.1 hK.disk.2.1 hα hT hc] at h4 h5
  exact ⟨T, T', hT, h4, h5⟩

/-- **Two records of the last chamber.** -/
theorem two_records (hp : p.good) (hI : I.marked) (hE : Rec p I A s E w) (hK : Rec p I A s K v) (hU : K.U = E.U) (hen : K.enter = E.enter) :
    ∃ T : SphereMap, Continuous T ∧ MapsTo T (closure half) (closure half) ∧ (∀ u ∈ closure half, E.chart u = K.chart (T u)) ∧
      ∀ᵐ c ∂stopLaw p.q w (cellStop I E), ∀ᵐ z ∂volume.restrict QuantumZipper.H, flowMean p.q w c z - w.mean p.q z =
        flowMean p.q v (c.map T) (value (T (pt z))) - v.mean p.q (value (T (pt z))) := by
  have hH : ∀ᵐ z ∂volume.restrict QuantumZipper.H, z ∈ H := ae_restrict_mem QuantumZipper.isOpen_H.measurableSet
  have hEM := hE.disk.2.1
  have hKM := hK.disk.2.1
  obtain ⟨α, β, hα, hc, h2, h3⟩ := edge_change I p hp hI A s K E hK.disk hE.disk v w hK.word hE.word hU hen hK.facts hE.facts
  rcases le_or_gt 0 β with hβ | hβ
  · obtain ⟨T, T', hT, -, h5⟩ := one_way hp hE hK hα hβ hc h2 h3
    refine ⟨T, hT.cont, mob_maps hT hα, fun u hu => chg_all hEM hKM hα hT hc hu, ?_⟩
    filter_upwards [h5] with c h6
    filter_upwards [h6, hH] with z h7 hz
    rw [h7, mob_val hT hz]; rfl
  · obtain ⟨α', β', hα', hc', h2', h3'⟩ :=
      edge_change I p hp hI A s E K hE.disk hK.disk w v hE.word hK.word hU.symm hen.symm hE.facts hK.facts
    have hs := chg_sign hEM hα hα' hc hc'
    have hβ' : 0 ≤ β' := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) hα
      linarith
    obtain ⟨T, T', hT, h4, h5⟩ := one_way hp hK hE hα' hβ' hc' h2' h3'
    refine ⟨T', hT.cont', mob_maps' hT hα', fun u hu => ?_, ?_⟩
    · rw [chg_all hKM hEM hα' hT hc' (mob_maps' hT hα' hu), hT.right]
    have e : stopLaw p.q v (cellStop I K) = (stopLaw p.q w (cellStop I E)).map fun c => c.map T' := by
      rw [h4, Measure.map_map (g := fun c : Curve => c.map T') (f := fun c : Curve => c.map T) (meas_map hT.cont') (meas_map hT.cont)]
      have : ((fun c : Curve => c.map T') ∘ fun c : Curve => c.map T) = id := funext fun c => map_cancel hT.cont hT.cont' hT.left c
      rw [this, Measure.map_id]
    rw [e] at h5
    filter_upwards [ae_of_ae_map (meas_map hT.cont').aemeasurable h5] with c h6
    unfold Rel at h6
    rw [map_cancel hT.cont' hT.cont hT.right] at h6
    have hN : DifferentiableOn ℂ (mob α' β') H := fun z hz => (N78_Mua.mob_diff (den_ne hz)).differentiableAt.differentiableWithinAt
    filter_upwards [ae_move (M := mob α'⁻¹ (-β' / α')) (fun z hz => mob_mem (inv_pos.2 hα') hz) hN (fun z hz => mob_back hα' hz) h6, hH] with z h7 hz
    rw [mob_back hα' hz] at h7
    rw [mob_val' hT hα' hz]
    exact h7.symm

end IGBlueprint.Lib.N78_Mxd
