import IGBlueprint.Lib.N40_2RepStaC
import IGBlueprint.Lib.N24_2FinPath

/-!
# Node 40.2, repaired form: the start of the origin ray

`startPart`: the state of the origin ray at the time `-n` and its field in the disk avoid every null set, and the choice `F`
reads the origin ray after the time `-n`. The proof uses the restart of the entrance pair at the time `-n` with the coupled
kernel of the disk (`diskK`), lifted from the period to absolute fields, and then the law of the field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N20_0 (exteriorDriver)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

variable {p : Seed} {K θ : ℝ} {F : CircleWord → DiskField → Radial} {N : Set (St × DiskField)}

/-- The reduction of a disk field. -/
def redD (p : Seed) (b : DiskField) : ModField punctured p.r := reduceField p.r (restrictField punctured b)

theorem measurable_redD (p : Seed) : Measurable (redD p) :=
  (show Measurable (reduceField (U := punctured) p.r) from fun _ h => h).comp (N25_2.measurable_restrictField punctured_le)

theorem punctured_ne : (points punctured).Nonempty := by
  rw [PlaneTurn.points_punctured]
  refine ⟨(1/2 : ℂ), ?_, ?_⟩
  · norm_num [IGBlueprint.D, Metric.mem_ball, dist_zero_right, Complex.norm_div]
  · norm_num

theorem measurableSet_redD (hr : 0 < p.r) : MeasurableSet {x : DiskField × ModField punctured p.r | redD p x.1 = x.2} := by
  have hrep := N29_1.measurable_rep_window punctured_ne hr
  have he (a b : ModField punctured p.r) : a = b ↔ a.rep = b.rep := by
    refine ⟨congrArg ModField.rep, fun he => ?_⟩
    rw [← (N25_2Pin.rep_spec punctured_ne hr a).1, ← (N25_2Pin.rep_spec punctured_ne hr b).1, he]
  simp_rw [he]
  exact measurableSet_eq_fun (hrep.comp ((measurable_redD p).comp measurable_fst)) (hrep.comp measurable_snd)

/-- The word of a record. -/
theorem record_word (hp : p.good) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    (e.record p.ρ s).2.2 = CircleWord.reciprocal (e.record p.ρ s).2.2.w (RMk.headV (e.record p.ρ s).2.2) p.ρ ∧
      (e.record p.ρ s).2.2.legal := by
  have h1 := N28_3.initial_mem_reciprocalRecordSet he p.ρ s
  have h2 := N28_3.reciprocalRecordSet_word h1
  have h3 := N28_3.legal_reciprocalRecord hp.2 h1
  rw [← h2] at h3
  exact ⟨h2, h3⟩

theorem ae_generated (hp : p.good) : ∀ᵐ x ∂entrance p, x.1.generated :=
  (N24_5.Closed.isEntrance hp).2.2.1.mono fun _ hx t => (hx.2 t).1

/-- The restart of the entrance pair, with a kernel which is `diskK` at the word of the record. -/
theorem exists_restart (hp : p.good) (s : ℝ) : ∃ L : ExteriorRecord → Measure DiskPair,
    Given (entrance p) (fun x => x.1.record p.ρ s) (fun x => (x.1.inward s, x.1.rechart p s x.2))
      (fun z => (L z).map fun x => (x.1, redD p x.2)) ∧
    AEMeasurable L ((entrance p).map fun x => x.1.record p.ρ s) ∧
    (∀ᵐ z ∂(entrance p).map (fun x => x.1.record p.ρ s), IsProbabilityMeasure (L z)) ∧
    ∀ᵐ x ∂entrance p, L (x.1.record p.ρ s) = dlaw p (x.1.record p.ρ s).2.2 := by
  obtain ⟨L, hL, hG⟩ := (N24_5.Closed.isEntrance hp).2.2.2
  have hG := hG (fun _ => s) (N21_3.recordStop_const (entrance p) s)
  have hw : Measurable fun z : ExteriorRecord => z.2.2 := measurable_snd.snd
  have ho : ∀ᵐ z ∂(entrance p).map (fun x => x.1.record p.ρ s), z.2.2.ordered := by
    have hm : MeasurableSet {z : ExteriorRecord | z.2.2 ∈ N28_3.reciprocalRecordSet p.ρ} :=
      (N28_3.measurableSet_reciprocalRecordSet p.ρ).preimage hw
    have h1 := (ae_map_iff hG.1 hm).2 ((ae_generated hp).mono fun x hx =>
      N28_3.initial_mem_reciprocalRecordSet hx p.ρ s)
    filter_upwards [h1] with z hz
    rw [N28_3.reciprocalRecordSet_word hz]
    exact (N28_3.legal_reciprocalRecord hp.2 hz).1
  obtain ⟨L', hLm, hLe⟩ := hL.1.1
  refine ⟨fun z => L z.2.2, hG, ?_, ho.mono fun z hz => hL.1.2 _ hz, ?_⟩
  · exact (hLm.comp hw).aemeasurable.congr (ho.mono fun z hz => hLe hz)
  · filter_upwards [ae_generated hp] with x hx
    have h1 := (record_word hp hx s).2
    exact RepDisk.data_unique hp.1 h1.1 (N24_2Fin.not_killed_of_legal h1) (RepDisk.data_of_kernels hL h1.1)
      (RepDisk.data_of_kernels (RepDisk.diskKernels_diskK hp.1) h1.1)

/-! ### The entrance ray is nice -/

theorem ae_inward_reg (hp : p.sector K) (s : ℝ) :
    ∀ᵐ x ∂entrance p, ∀ m : ℤ, turnA 1 (2 * π * m) (x.1.inward s) ∈ RegEv [(p.ρ, 1)] 0 := by
  have hq : 0 < p.q := hp.2.2.1.1
  have := N24_5.Closed.isProb_entrance hp.2.2.1
  obtain ⟨L, hG, -, -, hL⟩ := exists_restart hp.2.2.1 s
  have hG' := N29_2.given_comp_output hG measurable_fst
  have hT : Measurable fun x : DiskPair => (x.1, redD p x.2) :=
    measurable_fst.prodMk ((measurable_redD p).comp measurable_snd)
  have hπ : π ∈ strictAngles := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs := stage_one (p := p) hπ
  let Q : Set (ExteriorRecord × Radial) := {x | ∀ m : ℤ, turnA 1 (2 * π * m) x.2 ∈ RegEv [(p.ρ, 1)] 0}
  have hQ : MeasurableSet Q := measurableSet_setOfPred.2 (Measurable.forall fun m => measurableSet_setOfPred.1
    (((measurable_turnA _ _).comp measurable_snd) (measurableSet_RegEv _ _)))
  refine ae_given hG' hQ ?_
  filter_upwards [hL, ae_generated hp.2.2.1] with x h1 he
  obtain ⟨h2, h3⟩ := record_word hp.2.2.1 he s
  rw [h1, Measure.map_map measurable_fst hT]
  show ∀ᵐ d ∂(dlaw p _).map Prod.fst, _
  rw [(dlaw_coupling hq h3.1).1]
  refine ae_all_iff.2 fun m => ?_
  have ho := (ordered_tw (c := 2 * π * m)).2 h3.1
  have hS : shape (tw (2 * π * m) (x.1.record p.ρ s).2.2) = [(p.ρ, 1)] := (shape_tw _ _).trans (by rw [h2]; rfl)
  have h4 := hs.strict hp hS ho
  have h5 := ae_regEv (ordinary_of_sector hp) h4 hS (hs.shp.offset hS h4.lt) (p.b / Real.sqrt p.q)
  rw [radial_tw hq h3.1] at h5
  exact (ae_of_ae_map (measurable_turnA _ _).aemeasurable h5).mono fun d hd => hd.1

/-- **Every lift of the entrance ray is nice.** -/
theorem ae_rayNice (hp : p.sector K) : ∀ᵐ x ∂entrance p, ∀ i : ℤ, RayNice (x.1.addIndex i) := by
  filter_upwards [ae_all_iff.2 fun k : ℕ => ae_inward_reg hp (-(k : ℝ))] with x hx i M
  obtain ⟨k, hk⟩ := exists_nat_ge (-M)
  set e := x.1
  set s : ℝ := -(k : ℝ) with hs
  obtain ⟨n, hn⟩ : ∃ n : ℤ, e.U s = -e.w s + n * fullTurn := by
    obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U s)
    exact ⟨n, by unfold PlaneRay.w; linarith⟩
  have h1 := (reg_of_mem (hx k (-(n + i)))).nice
  refine ⟨s, by linarith, ?_⟩
  have hW : (turnA 1 (2 * π * ((-(n + i) : ℤ) : ℝ)) (e.inward s)).W = exteriorDriver (e.addIndex i).U s := by
    funext u
    show e.w s - (e.U (s + u) - e.U s) + 2 * π * ((-(n + i) : ℤ) : ℝ) = -(e.U (s + u) + i * fullTurn)
    unfold fullTurn at hn ⊢
    push_cast; linarith
  have hX : src 0 (turnA 1 (2 * π * ((-(n + i) : ℤ) : ℝ)) (e.inward s)) =
      fun u : ℝ≥0 => fullTurn - (e.addIndex i).X (s + u) := by
    funext u
    unfold src
    rw [turnA_V one_pos]
    show e.w s - (e.U (s + u) - e.U s) - e.X (s + u) + _ + 2 * π - (e.w s - (e.U (s + u) - e.U s) + _) =
      fullTurn - e.X (s + u)
    unfold fullTurn; ring
  rwa [hW, hX] at h1

/-! ### The start of the aligned lifts -/

theorem nul_union {S : List (ℝ × ℤ)} {j : ℕ} {N' : Set (St × DiskField)} (h : Nul p S j N) (h' : Nul p S j N') :
    Nul p S j (N ∪ N') :=
  ⟨h.1.union h'.1, fun y hy => ((h.2 y hy).and (h'.2 y hy)).mono fun _ hb hn => hn.elim hb.1 hb.2⟩

/-- **The start of every aligned lift of the entrance ray.** -/
theorem ae_start (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F) (hN : Nul p [(p.ρ, 1)] 0 N) (n : ℕ) :
    ∀ᵐ x ∂entrance p, ∀ i l : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (l * p.r)) →
      Starts p F N (-(n : ℝ)) (x.1.addIndex i) (shift x.2.rep (l * p.r)) := by
  have hr := N21_2.seed_r_pos hp.2.2.1
  have := N24_5.Closed.isProb_entrance hp.2.2.1
  obtain ⟨N', hN', hNf⟩ := exists_fillset p
  obtain ⟨E, hE, hEa, hEg⟩ := N28_3.exists_uniform_absolute_bank_event
  set s : ℝ := -(n : ℝ) with hs
  obtain ⟨L, hG, hLm, hLp, hL⟩ := exists_restart hp.2.2.1 s
  have hNN := nul_union hN (hN' _ _)
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hnice := ae_rayNice hp
  have h1 := ae_exists_lift (measurable_redD p) (measurableSet_redD hr) hG hLm hLp
    (measurableSet_goodS hF hNN.1 hE s (n : ℝ≥0)) (by
      filter_upwards [hL, ae_generated hp.2.2.1, hnice] with x h2 he hi
      obtain ⟨h3, h4⟩ := record_word hp.2.2.1 he s
      rw [h2]
      refine ae_goodS hp hθ hF hNN hE hEa s n h3 h4.1 fun m => ?_
      obtain ⟨k, hk⟩ := N22_1Fin.exists_turn (x.1.U s)
      have h5 : (x.1.addIndex (m - k)).U s = -x.1.w s + m * fullTurn := by
        show x.1.U s + ((m - k : ℤ) : ℝ) * fullTurn = _
        unfold PlaneRay.w; push_cast; linarith
      rw [stR_eq (N20_0.continuous_of_generated he).1 p.ρ s h5]
      exact ⟨_, held_rayS hp.2.2.1 (gen_addIndex he _) (hi _) s⟩)
  filter_upwards [h1, ae_generated hp.2.2.1, hnice] with x ⟨b, hb, hg⟩ he hi i l ha
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 hb
  have h2 := start_det hp.2.2.1 he hi (s := s) (v := (n : ℝ≥0)) (by rw [hs]; simp) (N := N ∪ N')
    (fun y b h => hNf y b fun h' => h (Or.inr h')) hEg (H := x.2.rep) (b := b) (m₀ := j) hj hg i l ha
  exact ⟨fun h => h2.1 (Or.inl h), h2.2⟩

/-- The start of the origin ray. -/
theorem ae_origin (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F) (hN : Nul p [(p.ρ, 1)] 0 N) (n : ℕ) :
    ∀ᵐ h ∂wpField p.r, Starts p F N (-(n : ℝ)) (originRay p θ h.rep) (shift h.rep (θ * p.σ)) := by
  have hg := hp.2.2.1
  have hr := N21_2.seed_r_pos hg
  have hV := planeVersion_spec hg (sector_q_lt hp)
  have h1 := ae_start hp hθ hF hN n
  rw [N29_2Closed.entrance_eq_map hg hV] at h1
  have h2 := ae_of_ae_map (hV.1.prodMk measurable_id).aemeasurable h1
  rw [← N29_1.wpField_map_raise hg (θ * p.σ)] at h2
  have h3 := ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h2
  filter_upwards [h3, (originRay_spec hg (sector_q_lt hp) θ).2] with h h4 h5
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (h.raise (θ * p.σ)))
  rw [hj] at h5 ⊢
  exact h4 _ j h5

/-- **The start of the origin ray**: the state at the time `-n` avoids every null set, and the choice reads the ray. -/
theorem startPart : StartPart := by
  intro K p θ F n hp hθ hF
  refine ⟨fun N hN => (ae_origin hp hθ hF hN n).mono fun h hh => hh.1, ?_⟩
  have h0 : Nul p [(p.ρ, 1)] 0 (∅ : Set (St × DiskField)) := ⟨MeasurableSet.empty, fun _ _ => ae_of_all _ fun _ h => h⟩
  exact (ae_origin hp hθ hF h0 n).mono fun h hh => hh.2

end IGBlueprint.Lib.N40_2Rep
