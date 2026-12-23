import IGBlueprint.Lib.N49_1FinPai
import IGBlueprint.Lib.N49_1FinKnw
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N20_1Z

/-!
# Node 49.1: the change of the target (`MoveStep`)

`WholeStep`: the branches are measurable, and almost surely generated with the tip going to the target. `moveStep`: with the graph of 36.2 this
gives `MoveStep`. The stops are measurable by the measurability of the radial flow in the driver, the time and the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint (plainFill FillingGraph)
open IGBlueprint.Lib.N36_2Fin (J)
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc measurable_decodeAngle_eval)

/-- The branches are measurable and generated. -/
def WholeStep : Prop := ∀ K, narrow K → ∀ v ∈ H, Measurable (RT K v) ∧ ∀ᵐ g ∂J K, Whole (RT K v g)

theorem branch_pt {K : ℝ} {u : ℂ} (hu : u ∈ H) (g : HField) :
    N36_2Fin.targetBranch K .bare (pt u) g = (RT K u g).path.map (diskToHalf u) := by
  have h0 : pt u ≠ pt 0 := fun e => by
    rw [show u = 0 from OnePoint.coe_injective e] at hu; exact lt_irrefl (0:ℝ) hu
  have h1 : pt u ≠ pole := OnePoint.coe_ne_infty u
  have h2 : pt u ∈ half := ⟨u, hu, rfl⟩
  unfold N36_2Fin.targetBranch
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; rfl

theorem pair_ae {K : ℝ} (G : FillingGraph K .bare (plainFill K)) (F : FineStep) (Wh : WholeStep) (hK : narrow K) {u v : ℂ} (hu : u ∈ H)
    (hv : v ∈ H) : ∀ᵐ g ∂J K, Pair u v (plainFill K g) (RT K u g) (RT K v g) := by
  obtain ⟨-, -, g1, g2, -⟩ := G
  filter_upwards [g1, g2 _ (mem_chalf hu), g2 _ (mem_chalf hv), F K hK u hu, F K hK v hv, (Wh K hK u hu).2, (Wh K hK v hv).2]
    with g h1 h2 h3 h4 h5 h6 h7
  rw [branch_pt hu] at h2
  rw [branch_pt hv] at h3
  exact ⟨h6, hu, h7, hv, h1.1, h1.2.2.2.1, h2, h3, h4, h5⟩

/-! ### The stops -/

def mv (K : ℝ) (u v : ℂ) (T : HField → ℝ≥0) (n : ℕ) (g : HField) : ℝ≥0 :=
  if cz u v ∈ (RT K u g).dom (T g) then min (kap (RT K u g).W (cz u v) (T g)).toNNReal n else n

/-- The density of the new time, read from the code of the driver. -/
def dens (ζ : ℂ) (p : (PCode × ℝ≥0) × ℝ) : ℝ :=
  (Ioc 0 (p.1.2:ℝ)).indicator (fun _ => rr (N21_1Pair.diskMapRead (p.1.1, (cl p.1.2 p.2).toNNReal, ζ) *
    cis (-decodeAngle p.1.1 (cl p.1.2 p.2).toNNReal))) p.2

theorem measurable_rr : Measurable rr := by
  unfold rr
  exact ((measurable_const.sub Complex.continuous_normSq.measurable).div (Complex.continuous_normSq.measurable.comp (measurable_const.sub measurable_id))).pow_const 2

theorem measurable_dens (ζ : ℂ) : Measurable (dens ζ) := by
  have h1 : Measurable fun p : (PCode × ℝ≥0) × ℝ => (cl p.1.2 p.2).toNNReal :=
    (measurable_const.max (measurable_snd.min measurable_fst.snd.coe_nnreal_real)).real_toNNReal
  have h2 : Measurable fun p : (PCode × ℝ≥0) × ℝ => rr (N21_1Pair.diskMapRead (p.1.1, (cl p.1.2 p.2).toNNReal, ζ) *
      cis (-decodeAngle p.1.1 (cl p.1.2 p.2).toNNReal)) := by
    refine measurable_rr.comp (Measurable.mul ?_ ?_)
    · exact N21_1Pair.measurable_diskMapRead.comp (measurable_fst.fst.prodMk (h1.prodMk measurable_const))
    · exact continuous_cis'.measurable.comp (measurable_decodeAngle_eval.comp (measurable_fst.fst.prodMk h1)).neg
  have h3 : MeasurableSet {p : (PCode × ℝ≥0) × ℝ | p.2 ∈ Ioc 0 (p.1.2:ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.snd.coe_nnreal_real)
  have e : dens ζ = {p : (PCode × ℝ≥0) × ℝ | p.2 ∈ Ioc 0 (p.1.2:ℝ)}.indicator (fun p => rr (N21_1Pair.diskMapRead (p.1.1, (cl p.1.2 p.2).toNNReal, ζ) *
      cis (-decodeAngle p.1.1 (cl p.1.2 p.2).toNNReal))) := by
    funext p; unfold dens; simp only [indicator, mem_ofPred_eq]
  rw [e]; exact h2.indicator h3

theorem kap_read {W : Angle} (hW : Continuous W) {c : PCode} (hc : decodeAngle c = W) {ζ : ℂ} {T : ℝ≥0} (h : ζ ∈ radialDomain W T) :
    kap W ζ T = ∫ s, dens ζ ((c, T), s) := by
  unfold kap rho
  have e : (fun s => dens ζ ((c, T), s)) = (Ioc 0 (T:ℝ)).indicator (fun s => rr (pv W T (fun s => radialMap W s.toNNReal ζ) s)) := by
    funext s
    unfold dens
    by_cases hs : s ∈ Ioc 0 (T:ℝ)
    · rw [indicator_of_mem hs, indicator_of_mem hs]
      have h1 : (cl T s).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (cl_mem s).2
      obtain ⟨y, hy⟩ := h
      have h2 : ζ ∈ radialDomain W (cl T s).toNNReal := ⟨y, N21_3.diskSol_restrict hy h1⟩
      unfold N21_1Pair.diskMapRead pv
      simp only [hc]
      rw [ite_eq_left h2]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  rw [e, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le T.coe_nonneg]

theorem aemeas_mv {K : ℝ} (Wh : WholeStep) (hK : narrow K) {u v : ℂ} (hu : u ∈ H) {T : HField → ℝ≥0} (hT : AEMeasurable T (J K)) (n : ℕ) :
    AEMeasurable (mv K u v T n) (J K) := by
  obtain ⟨hm, hw⟩ := Wh K hK u hu
  let c : HField → PCode := fun g => enc (RT K u g).W
  have hc : Measurable c := OneStrong.measurable_enc.comp (N20_1T.measurable_W.comp hm)
  set T' := hT.mk T
  have hT' : Measurable T' := hT.measurable_mk
  have h1 : MeasurableSet {g | cz u v ∈ radialDomain (decodeAngle (c g)) (T' g)} :=
    N21_1Pair.measurableSet_diskSurvives.preimage (hc.prodMk (hT'.prodMk measurable_const))
  have h2 : Measurable fun g => ∫ s, dens (cz u v) ((c g, T' g), s) := by
    have h3 : StronglyMeasurable (Function.uncurry fun (g : HField) (s : ℝ) => dens (cz u v) ((c g, T' g), s)) :=
      ((measurable_dens _).comp (((hc.comp measurable_fst).prodMk (hT'.comp measurable_fst)).prodMk measurable_snd)).stronglyMeasurable
    exact h3.integral_prod_right.measurable
  refine ⟨fun g => if cz u v ∈ radialDomain (decodeAngle (c g)) (T' g) then min (∫ s, dens (cz u v) ((c g, T' g), s)).toNNReal n else n,
    Measurable.ite h1 (h2.real_toNNReal.min measurable_const) measurable_const, ?_⟩
  filter_upwards [hw, hT.ae_eq_mk] with g h3 h4
  have h5 : decodeAngle (c g) = (RT K u g).W := decodeAngle_enc h3.cont
  unfold mv
  rw [h4]
  show ite (cz u v ∈ radialDomain (RT K u g).W (T' g)) _ _ = _
  rw [h5]
  by_cases h6 : cz u v ∈ radialDomain (RT K u g).W (T' g)
  · rw [ite_eq_left h6, ite_eq_left h6, kap_read h3.cont h5 h6]
  · rw [ite_eq_right h6, ite_eq_right h6]

theorem mv_le {K : ℝ} {u v : ℂ} {T : HField → ℝ≥0} {n : ℕ} {g : HField} {t : ℝ≥0} : mv K u v T n g ≤ t ↔
    (n:ℝ≥0) ≤ t ∨ (cz u v ∈ (RT K u g).dom (T g) ∧ (kap (RT K u g).W (cz u v) (T g)).toNNReal ≤ t) := by
  unfold mv
  split_ifs with h
  · rw [min_le_iff]; tauto
  · tauto

theorem measurable_oneMark {K : ℝ} (Wh : WholeStep) (hK : narrow K) {v : ℂ} (hv : v ∈ H) (s : ℝ≥0) :
    Measurable fun g => oneMark (RT K v g) 1 s := by
  have hm := (Wh K hK v hv).1
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply (min s x)).comp (N20_1T.measurable_W.comp hm)).prodMk
    ((measurable_pi_apply (min s x)).comp ((measurable_pi_apply 1).comp (N20_1Z.measurable_V.comp hm)))

theorem oneMark_eq {r r' : Radial} {s : ℝ≥0} : oneMark r 1 s = oneMark r' 1 s ↔ ∀ z ≤ s, r.W z = r'.W z ∧ r.V 1 z = r'.V 1 z := by
  constructor
  · intro h z hz
    have := congrFun h z
    simp only [oneMark, min_eq_right hz, Prod.mk.injEq] at this
    exact this
  · intro h; funext z
    have := h (min s z) (min_le_left _ _)
    simp only [oneMark, this.1, this.2]

/-- **The change of the target.** -/
theorem moveStep (S : SortStep) (F : FineStep) (Wh : WholeStep) : MoveStep := by
  intro K hK u hu v hv T hT
  have hP := pair_ae (S K hK).1 F Wh hK hu hv
  refine ⟨mv K u v T, fun n => ⟨aemeas_mv Wh hK hu hT.1 n, fun t s hts => ?_⟩, ?_⟩
  · choose B hB hBe using fun p : {p : ℚ≥0 × ℚ≥0 // p.1 < p.2} => hT.2 p.1.1 p.1.2 (by exact_mod_cast p.2)
    refine known_of (measurable_oneMark Wh hK hv s) ((aemeas_mv Wh hK hu hT.1 n).nullMeasurable measurableSet_Iic)
      (G := fun g => Pair u v (plainFill K g) (RT K u g) (RT K v g) ∧ ∀ p, T g ≤ (p : {p : ℚ≥0 × ℚ≥0 // p.1 < p.2}).1.1 ↔ g ∈ B p)
      (hP.and (ae_all_iff.2 hBe)) (fun g hg => ?_) (fun g g' hg hg' e h => ?_)
    · have h1 : Continuous fun x : ℝ≥0 => min s x := continuous_const.min continuous_id
      exact (hg.1.F'.cW.comp h1).prodMk ((hg.1.F'.cV 1).comp h1)
    · have e' := oneMark_eq.1 e
      rcases mv_le.1 h with h1 | h1
      · exact mv_le.2 (Or.inl h1)
      · refine mv_le.2 (Or.inr (det hg.1 hg'.1 hts (fun z hz => (e' z hz).1) (fun z hz => (e' z hz).2) (fun x x' hx ha hx' => ?_) h1))
        have h2 := (hg.2 ⟨(x, x'), hx⟩).1 hx'
        refine (hg'.2 ⟨(x, x'), hx⟩).2 ?_
        obtain ⟨C, hC, hCe⟩ := hB ⟨(x, x'), hx⟩
        rw [← hCe] at h2 ⊢
        show oneMark (RT K u g') 1 _ ∈ C
        rw [← oneMark_eq.2 ha]; exact h2
  · filter_upwards [hP] with g L hs hm
    have h1 : cz u v ∈ (RT K u g).dom (T g) := L.alive_iff.1 hm
    obtain ⟨n, hn⟩ := exists_nat_ge (kap (RT K u g).W (cz u v) (T g)).toNNReal
    refine ⟨n, ?_⟩
    have e : mv K u v T n g = (kap (RT K u g).W (cz u v) (T g)).toNNReal := by
      unfold mv; rw [ite_eq_left h1, min_eq_left hn]
    rw [e]
    exact L.same K g h1 hs

end IGBlueprint.Lib.N49_1Fin
