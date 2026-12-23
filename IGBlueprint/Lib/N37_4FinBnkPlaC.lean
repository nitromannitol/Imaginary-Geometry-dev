import IGBlueprint.Lib.N37_4FinBnkPlaB
import IGBlueprint.Lib.N37_4FinTipOwJ
import IGBlueprint.Lib.N60_3FinNea

/-!
# Node 37.4, `PlaneMeet`: the charts are measurable in the first ray

`phi_facts`: the chart of an index is conformal and without zeros. `exists_phiM`: it is a Borel function of the code of the ray.
`meas_bad`: the set of the samples for which `RdGood` fails is Borel.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Clean Fine)
open IGBlueprint.Lib.N22_1Fin (RayPath rayDecode rayDecode_good measurable_rayDecode measurable_rayX measurable_rayU measurable_rayη)
open IGBlueprint.Lib.N24_3Fin (E F mem_punc norm_E E_ne E_cont hull_trace mapOf_trace mapOf)
open IGBlueprint.Lib.N27_3K2 (GoodR HS hullR meas_hullR coe_hullR exists_chart_read)
open IGBlueprint.Lib.N27_1Fin (hat)
open QuantumZipper (H)

theorem countable_cix : {i : Cix | i.Ok}.Countable := by
  have h1 : ({x : ℚ × ((ℂ → ℂ) × (ℂ → ℂ)) × ℚ × ℚ × ℚ × ℚ | x.2.1 ∈ ChFam}).Countable := by
    have h2 : ((univ : Set ℚ) ×ˢ ChFam ×ˢ (univ : Set (ℚ × ℚ × ℚ × ℚ))).Countable :=
      (to_countable _).prod (chFam_spec.1.prod (to_countable _))
    exact h2.mono fun x hx => mem_prod.2 ⟨mem_univ _, mem_prod.2 ⟨hx, mem_univ _⟩⟩
  refine (h1.image fun x => (⟨x.1, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ : Cix)).mono fun i hi => ?_
  exact ⟨(i.t, (i.m, i.k), i.h, i.a₁, i.a₂, i.a₃), hi.mem, rfl⟩

variable {i : Cix} {a : PlaneRay}

theorem E_mem {z : ℂ} (hz : z ∈ H) : E z ∈ (N21_3.puncDisc : Set ℂ) := by
  refine mem_punc.2 ⟨?_, E_ne _⟩
  rw [norm_E, Real.exp_lt_one_iff]
  exact neg_lt_zero.2 hz

/-- The chart of the exterior in the coordinates of the disc. -/
theorem epsi_F (hg : a.generated) (T : ℝ) {y : ℂ} (hy : y ∈ H) : epsi a T y = F (a.trace T) (E y) := by
  have hE : Complex.exp (Complex.I * y) = E y := by unfold N24_3Fin.E; rw [mul_comm]
  have h1 := N29_7Fin.inv_exp hg (N29_7Fin.vis_of_pos hg T hy)
  rw [hE, ← mapOf_trace (hg T) le_rfl, (hull_trace (hg T) le_rfl).mapOf_eq (mem_punc.1 (E_mem hy)).1.le (E_ne _)] at h1
  exact (OnePoint.coe_injective h1).symm

/-- **The chart of an index is conformal and has no zero.** -/
theorem phi_facts (hi : i.Ok) (hg : a.generated) :
    DifferentiableOn ℂ (i.phi a) H ∧ InjOn (i.phi a) H ∧ ∀ z ∈ H, i.phi a z ≠ 0 := by
  refine ⟨hi.phi_diff hg, fun z hz w hw h => ?_, fun z _ => Complex.exp_ne_zero _⟩
  have hz' := hi.plc_mem a hz
  have hw' := hi.plc_mem a hw
  have h : epsi a i.t (i.plc a z) = epsi a i.t (i.plc a w) := h
  rw [epsi_F hg _ hz', epsi_F hg _ hw'] at h
  have hK := hull_trace (hg i.t) le_rfl
  have h1 : E (i.plc a z) = E (i.plc a w) := by rw [← hK.J_F (E_mem hz'), h, hK.J_F (E_mem hw')]
  unfold Cix.plc at h1
  rw [N24_3Fin.E_add, N24_3Fin.E_add] at h1
  have h2 := mul_left_cancel₀ (E_ne _) h1
  refine hi.turn (Or.inl hz) (Or.inl hw) ?_
  show Complex.exp (Complex.I * hat i.m i.k z) = Complex.exp (Complex.I * hat i.m i.k w)
  rw [mul_comm, mul_comm Complex.I (hat i.m i.k w)]
  exact h2

/-- **The chart is a Borel function of the code of the ray.** -/
theorem exists_phiM (hi : i.Ok) {z : ℂ} (hz : z ∈ H) :
    ∃ f : RayPath → ℂ, Measurable f ∧ ∀ s, (rayDecode s).generated → f s = i.phi (rayDecode s) z := by
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := exists_chart_read
  have hr : Measurable fun s : RayPath => (((i.t : ℝ), rayDecode s) : N27_3Fin.Rcd) := measurable_const.prodMk measurable_rayDecode
  have hp : Measurable fun s : RayPath => i.plc (rayDecode s) z := by
    unfold Cix.plc frc
    exact (Complex.measurable_ofReal.comp ((((measurable_rayX _).comp measurable_rayDecode).neg).sub
      ((measurable_rayU _).comp measurable_rayDecode))).add_const _
  refine ⟨fun s => (ψ (hullR ((i.t : ℝ), rayDecode s), E (i.plc (rayDecode s) z)))⁻¹,
    (hψ.comp ((meas_hullR.comp hr).prodMk (E_cont.measurable.comp hp))).inv, fun s hg => ?_⟩
  have hy := hi.plc_mem (rayDecode s) hz
  have hG : (((i.t : ℝ), rayDecode s) : N27_3Fin.Rcd) ∈ GoodR := rayDecode_good s
  have hK := coe_hullR hG (hg i.t)
  have hH := hull_trace (hg i.t) le_rfl
  have h1 := hψe (hullR ((i.t : ℝ), rayDecode s), E (i.plc (rayDecode s) z))
    ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, (E_mem hy).1⟩
  show _ = epsi (rayDecode s) i.t (i.plc (rayDecode s) z)
  rw [epsi_F hg _ hy]
  beta_reduce
  rw [h1, hK, N21_3.recipChart_eq hH.spec (E_mem hy), inv_inv]
  rfl

/-- **The field in the chart is a Borel function** of the first ray and the field, for some choice of the branches. -/
theorem exists_rawM (p : Seed) (hi : i.Ok) {G₀ : Set RayPath} (hm : MeasurableSet G₀) (hg : ∀ s ∈ G₀, (rayDecode s).generated) :
    ∃ (Λ : RayPath → ℂ → ℂ) (α : RayPath → ℂ → ℝ), (∀ s ∈ G₀, Brs (i.phi (rayDecode s)) (Λ s) (α s)) ∧
      Measurable fun q : G₀ × PlaneField => rawF p i.N.middle.inside (i.phi (rayDecode q.1)) (Λ q.1) (α q.1) q.2 := by
  obtain ⟨Λ, α, 𝒳, h𝒳, hb⟩ := exists_view_family (Φ := fun s => i.phi (rayDecode s)) hm (U := ⊤) (fun z hz => by
      obtain ⟨f, hf, he⟩ := exists_phiM hi hz
      exact (funext fun s : G₀ => he s (hg s s.2) : (fun s : G₀ => f s) = _) ▸ hf.comp measurable_subtype_coe)
    (fun s hs => ⟨(phi_facts hi (hg s hs)).1, (phi_facts hi (hg s hs)).2.1, fun _ _ => trivial, (phi_facts hi (hg s hs)).2.2⟩) p 0
  have hB : ∀ s ∈ G₀, Brs (i.phi (rayDecode s)) (Λ s) (α s) := fun s hs => ⟨(hb s hs).1, (hb s hs).2.1, (hb s hs).2.2.1⟩
  refine ⟨Λ, α, hB, ?_⟩
  have hA : i.N.middle.inside ≤ hWin := N4_1.inside_le_hWin hi.valid.2.1
  have h1 : (fun q : G₀ × PlaneField => rawF p i.N.middle.inside (i.phi (rayDecode q.1)) (Λ q.1) (α q.1) q.2) =
      fun q => restrictField i.N.middle.inside (𝒳 (q.1, q.2)) := funext fun ⟨⟨s, hs⟩, g⟩ => by
    show _ = restrictField _ (𝒳 (s, g))
    rw [(hb s hs).2.2.2 g]
    have h2 : (fun z => 0 * p.σ - p.A * (Λ s z).im - p.b * (Λ s z).re - p.σ * α s z) = brn p (Λ s) (α s) := funext fun z => by
      unfold brn; ring
    rw [h2, restrict_view (U := ⊤) hA (phi_facts hi (hg s hs)).1 (phi_facts hi (hg s hs)).2.1 (fun _ _ => trivial) (hB s hs).cont]
    rfl
  rw [h1]
  exact (N2_3R.measurable_restrictField hA).comp (h𝒳.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))

/-- A point is in the closure of a curve, by rational times. -/
theorem mem_closure_rat {η : ℝ → ℂ} (hη : Continuous η) {w : ℂ} : w ∈ closure (range η) ↔ ∀ n : ℕ, ∃ r : ℚ, dist w (η r) < 1 / (n + 1) := by
  constructor
  · intro h n
    obtain ⟨_, ⟨t, rfl⟩, h1⟩ := Metric.mem_closure_iff.1 h (1 / (n + 1)) (by positivity)
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt (continuous_const.dist hη) continuous_const) ⟨t, h1⟩
    exact ⟨r, hr⟩
  · refine fun h => Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨r, hr⟩ := h n
    exact ⟨_, mem_range_self _, hr.trans hn⟩

/-- The points where a random chart of a random point is on a random closed curve. -/
theorem meas_on {T : Type} [MeasurableSpace T] {c : T → Sph} (hc : Measurable c) {Φ : T → ℂ → ℂ}
    (hΦ : Measurable fun q : T × ℂ => if q.2 ∈ H then Φ q.1 q.2 else 0) {η : T → ℝ → ℂ} (hη : ∀ q, Continuous (η q))
    (hm : ∀ t, Measurable fun q => η q t) : MeasurableSet {q | ∀ z ∈ H, c q = pt z → Φ q z ∈ closure (range (η q))} := by
  have := PathMeasurable.sph_borel
  set f : T → ℂ := fun q => if value (c q) ∈ H then Φ q (value (c q)) else 0 with hf
  have k2 : Measurable f := hΦ.comp (measurable_id.prodMk (N1_1.measurable_value.comp hc))
  have k3 : MeasurableSet {q : T | ∀ n : ℕ, ∃ r : ℚ, dist (f q) (η q r) < 1 / ((n : ℝ) + 1)} := by
    have e : {q : T | ∀ n : ℕ, ∃ r : ℚ, dist (f q) (η q r) < 1 / ((n : ℝ) + 1)} =
        ⋂ n : ℕ, ⋃ r : ℚ, {q : T | dist (f q) (η q r) < 1 / ((n : ℝ) + 1)} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r => measurableSet_lt (k2.dist (hm r)) measurable_const
  have hv : ∀ q : T, ∀ z ∈ H, c q = pt z → f q = Φ q z := fun q z hz he => by
    have h1 : value (c q) = z := by rw [he]; rfl
    simp only [hf, h1, ite_eq_left hz]
  have e : {q | ∀ z ∈ H, c q = pt z → Φ q z ∈ closure (range (η q))} =
      (c ⁻¹' half)ᶜ ∪ {q : T | ∀ n : ℕ, ∃ r : ℚ, dist (f q) (η q r) < 1 / ((n : ℝ) + 1)} := by
    ext q
    constructor
    · intro h
      by_cases h6 : c q ∈ half
      · obtain ⟨z, hz, he⟩ := h6
        have h7 := (mem_closure_rat (hη q)).1 (h z hz he.symm)
        rw [← hv q z hz he.symm] at h7
        exact Or.inr h7
      · exact Or.inl h6
    · rintro (h | h) z hz he
      · refine absurd ?_ h
        show c q ∈ half
        rw [he]; exact mem_image_of_mem pt hz
      · have h7 : f q ∈ closure (range (η q)) := (mem_closure_rat (hη q)).2 h
        rwa [hv q z hz he] at h7
  rw [e]
  exact (hc N60_3Fin.half_open.measurableSet).compl.union k3

theorem meas_phi (hi : i.Ok) {G₀ : Set RayPath} (hg : ∀ s ∈ G₀, (rayDecode s).generated) :
    Measurable fun q : G₀ × ℂ => if q.2 ∈ H then i.phi (rayDecode q.1) q.2 else 0 := by
  refine joint_chart (F := fun s : G₀ => i.phi (rayDecode s)) (fun z hz => ?_) fun s => (phi_facts hi (hg s s.2)).1.continuousOn
  obtain ⟨f, hf, he⟩ := exists_phiM hi hz
  have e : (fun s : G₀ => i.phi (rayDecode s) z) = fun s : G₀ => f s := funext fun s => (he s (hg s s.2)).symm
  rw [e]
  exact hf.comp measurable_subtype_coe

/-- The good readings of a random field in a random chart. -/
theorem meas_read {T : Type} [MeasurableSpace T] (p : Seed) (θ : Fin 2 → ℝ) {G : Fld i.N.middle.inside → Curve} (hG : Measurable G)
    {R : T → Fld i.N.middle.inside} (hR : Measurable R) {Φ : T → ℂ → ℂ}
    (hΦ : Measurable fun q : T × ℂ => if q.2 ∈ H then Φ q.1 q.2 else 0) {η : T → ℝ → ℂ} (hη : ∀ q, Continuous (η q))
    (hm : ∀ t, Measurable fun q => η q t) :
    MeasurableSet {q | pin p.q i.N.middle.inside (R q - regular i.N.middle.inside (adjD p.q (wl p θ) (wr p θ))) ∈ Vn p.q i.N.middle.inside ∧
      ∀ s : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ z ∈ H, (G (pinA p.q (wl p θ) (wr p θ) i.N.middle.inside (R q))).run s = pt z →
        Φ q z ∈ closure (range (η q))} := by
  have h1 : Measurable fun q => pin p.q i.N.middle.inside (R q - regular i.N.middle.inside (adjD p.q (wl p θ) (wr p θ))) :=
    measurable_pin.comp ((N25_2.measurable_sub_fld _).comp hR)
  have h2 : Measurable fun q => G (pinA p.q (wl p θ) (wr p θ) i.N.middle.inside (R q)) := hG.comp ((N25_2.measurable_add_fld _).comp h1)
  have h5 := fun s : ℚ => meas_on ((N1_1.measurable_run (s : ℝ)).comp h2) hΦ hη hm
  have h6 := (h1 (measurableSet_vn p.q i.N.middle.inside)).inter
    (MeasurableSet.iInter fun s : ℚ => MeasurableSet.iInter fun _ : (s : ℝ) ∈ Icc (0 : ℝ) 1 => h5 s)
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp h6
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨a1, fun s hs => mem_iInter.1 (mem_iInter.1 a2 s) hs⟩
  · rintro ⟨a1, a2⟩
    exact ⟨a1, mem_iInter.2 fun s => mem_iInter.2 fun hs => a2 s hs⟩

/-- **The samples for which the reading is good** are a Borel set. -/
theorem meas_good (p : Seed) (θ : Fin 2 → ℝ) (hi : i.Ok) {G : Fld i.N.middle.inside → Curve} (hG : Measurable G) {G₀ : Set RayPath}
    (hg : ∀ s ∈ G₀, (rayDecode s).generated) {Λ : RayPath → ℂ → ℂ} {α : RayPath → ℂ → ℝ}
    (hR : Measurable fun q : G₀ × PlaneField => rawF p i.N.middle.inside (i.phi (rayDecode q.1)) (Λ q.1) (α q.1) q.2) :
    MeasurableSet {q : G₀ × RayPath × PlaneField |
      RdGood p θ i G (i.phi (rayDecode q.1)) (Λ q.1) (α q.1) q.2.2 (rayDecode q.2.1).η} := by
  have m1 : Measurable fun q : G₀ × RayPath × PlaneField => ((q.1, q.2.2) : G₀ × PlaneField) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have m2 : Measurable fun q : (G₀ × RayPath × PlaneField) × ℂ => ((q.1.1, q.2) : G₀ × ℂ) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have m3 : ∀ t : ℝ, Measurable fun q : G₀ × RayPath × PlaneField => (rayDecode q.2.1).η t := fun t =>
    ((measurable_rayη t).comp measurable_rayDecode).comp (measurable_fst.comp measurable_snd)
  have hR' := Measurable.comp hR m1
  have h3 := Measurable.comp (meas_phi hi hg) m2
  exact meas_read p θ hG hR' (Φ := fun q : G₀ × RayPath × PlaneField => i.phi (rayDecode q.1)) h3
    (η := fun q => (rayDecode q.2.1).η) (fun q => (rayDecode_good q.2.1).2.1) m3

end IGBlueprint.Lib.N37_4Fin
