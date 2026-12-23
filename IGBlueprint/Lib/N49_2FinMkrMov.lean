import IGBlueprint.Lib.N49_2FinMkrPai
import IGBlueprint.Lib.N49_2FinLaw
import IGBlueprint.Lib.N49_1FinMov

/-!
# Node 49.2: the change of the target (`MoveR`)

`pairR_ae`: by 35.3 the branches to `u` and `v` agree up to the split, almost surely; this is a `PairR`. `moveR`: the stops for `v` are the
changed times, cut at `n`. For `u = v` the two branches are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc measurable_decodeAngle_eval)
open IGBlueprint.Lib.N49_1Fin (cz kap kap_read dens measurable_dens known_of)

variable {K : ℝ} {s : Side} {u v : ℂ}

/-- The branch to a point of the half-plane. -/
theorem branch_mkr {w : Word} (hv : v ∈ H) (g : HField) :
    N36_2Fin.targetBranch K w (pt v) g = (radialTarget K w v g).path.map (diskToHalf v) := by
  have h0 : pt v ≠ pt 0 := fun e => by
    rw [show v = 0 from OnePoint.coe_injective e] at hv; exact lt_irrefl (0:ℝ) hv
  have h1 : pt v ≠ pole := OnePoint.coe_ne_infty v
  have h2 : pt v ∈ half := ⟨v, hv, rfl⟩
  unfold N36_2Fin.targetBranch
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; rfl

/-- The branches of the root agree up to the split. -/
theorem split_ae (h35 : Open35_3) (hK : narrow K) (s : Side) (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) : ∀ᵐ g ∂JR K s,
    agreeToSplit half (pt u) (pt v) ((RR K s u g).path.map (diskToHalf u)) ((RR K s v g).path.map (diskToHalf v)) := by
  have h := (h35 K (s.rootWord K) hK.1 (word_ok (s := s) hK).1 half (pt 0) pole id N17_2Close.stripChart_id).2.2.2 (pt u) (N49_1Fin.mem_chalf hu) (pt v)
    (N49_1Fin.mem_chalf hv) fun e => hne (OnePoint.coe_injective e).symm
  filter_upwards [h] with g hg
  rw [N1_1.map_id, N1_1.map_id, branch_mkr hu, branch_mkr hv] at hg
  exact hg

theorem pairR_ae (h35 : Open35_3) (hK : narrow K) (s : Side) (hu : u ∈ H) (hv : v ∈ H) :
    ∀ᵐ g ∂JR K s, PairR s u v (RR K s u g) (RR K s v g) := by
  have F := fineRStep h35 K s hK
  by_cases e : u = v
  · subst e
    filter_upwards [F u hu] with g h
    exact ⟨h.whole, hu, h.whole, hu, oth_self, oth_self, h, h⟩
  · filter_upwards [F u hu, F v hv, split_ae h35 hK s hu hv e, split_ae h35 hK s hv hu (Ne.symm e)] with g h h' h1 h2
    exact ⟨h.whole, hu, h'.whole, hv, oth_of_split h.whole hu h'.whole hv h1, oth_of_split h'.whole hv h.whole hu h2, h, h'⟩

/-! ### The stops -/

def mvR (K : ℝ) (s : Side) (u v : ℂ) (T : HField → ℝ≥0) (n : ℕ) (g : HField) : ℝ≥0 :=
  if cz u v ∈ (RR K s u g).dom (T g) then min (kap (RR K s u g).W (cz u v) (T g)).toNNReal n else n

theorem aemeas_mvR (h35 : Open35_3) (hK : narrow K) (hu : u ∈ H) {T : HField → ℝ≥0} (hT : AEMeasurable T (JR K s)) (n : ℕ) :
    AEMeasurable (mvR K s u v T n) (JR K s) := by
  have hm := measurable_RR (by linarith [hK.1]) s hu
  let c : HField → PCode := fun g => enc (RR K s u g).W
  have hc : Measurable c := OneStrong.measurable_enc.comp (N20_1T.measurable_W.comp hm)
  set T' := hT.mk T
  have hT' : Measurable T' := hT.measurable_mk
  have h1 : MeasurableSet {g | cz u v ∈ radialDomain (decodeAngle (c g)) (T' g)} :=
    N21_1Pair.measurableSet_diskSurvives.preimage (hc.prodMk (hT'.prodMk measurable_const))
  have h2 : Measurable fun g => ∫ x, dens (cz u v) ((c g, T' g), x) := by
    have h3 : StronglyMeasurable (Function.uncurry fun (g : HField) (x : ℝ) => dens (cz u v) ((c g, T' g), x)) :=
      ((measurable_dens _).comp (((hc.comp measurable_fst).prodMk (hT'.comp measurable_fst)).prodMk measurable_snd)).stronglyMeasurable
    exact h3.integral_prod_right.measurable
  refine ⟨fun g => if cz u v ∈ radialDomain (decodeAngle (c g)) (T' g) then min (∫ x, dens (cz u v) ((c g, T' g), x)).toNNReal n else n,
    Measurable.ite h1 (h2.real_toNNReal.min measurable_const) measurable_const, ?_⟩
  filter_upwards [fineRStep h35 K s hK u hu, hT.ae_eq_mk] with g h3 h4
  have h5 : decodeAngle (c g) = (RR K s u g).W := decodeAngle_enc h3.cW
  unfold mvR
  rw [h4]
  show ite (cz u v ∈ radialDomain (RR K s u g).W (T' g)) _ _ = _
  rw [h5]
  by_cases h6 : cz u v ∈ radialDomain (RR K s u g).W (T' g)
  · rw [ite_eq_left h6, ite_eq_left h6, kap_read h3.cW h5 h6]
  · rw [ite_eq_right h6, ite_eq_right h6]

theorem mvR_le {T : HField → ℝ≥0} {n : ℕ} {g : HField} {t : ℝ≥0} : mvR K s u v T n g ≤ t ↔
    (n:ℝ≥0) ≤ t ∨ (cz u v ∈ (RR K s u g).dom (T g) ∧ (kap (RR K s u g).W (cz u v) (T g)).toNNReal ≤ t) := by
  unfold mvR
  split_ifs with h
  · rw [min_le_iff]; tauto
  · tauto

theorem measurable_oneMarkR (hK : 0 < K) (s : Side) (hv : v ∈ H) (i : ℕ) (t : ℝ≥0) : Measurable fun g => oneMark (RR K s v g) i t := by
  have hm := measurable_RR hK s hv
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply (min t x)).comp (N20_1T.measurable_W.comp hm)).prodMk
    ((measurable_pi_apply (min t x)).comp ((measurable_pi_apply i).comp (N20_1Z.measurable_V.comp hm)))

theorem oneMark_eqR {r r' : Radial} {i : ℕ} {t : ℝ≥0} : oneMark r i t = oneMark r' i t ↔ ∀ z ≤ t, r.W z = r'.W z ∧ r.V i z = r'.V i z := by
  constructor
  · intro h z hz
    have := congrFun h z
    simp only [oneMark, min_eq_right hz, Prod.mk.injEq] at this
    exact this
  · intro h; funext z
    have := h (min t z) (min_le_left _ _)
    simp only [oneMark, this.1, this.2]

/-- **The step `MoveR`.** -/
theorem moveR : MoveR := by
  intro h35 K s hK u hu v hv T hT
  have hK0 : 0 < K := by linarith [hK.1]
  have hP := pairR_ae h35 hK s hu hv
  refine ⟨mvR K s u v T, fun n => ⟨aemeas_mvR h35 hK hu hT.1 n, fun t t₁ hts => ?_⟩, ?_⟩
  · choose B hB hBe using fun p : {p : ℚ≥0 × ℚ≥0 // p.1 < p.2} => hT.2 p.1.1 p.1.2 (by exact_mod_cast p.2)
    refine known_of (measurable_oneMarkR hK0 s hv (ix s) t₁) ((aemeas_mvR h35 hK hu hT.1 n).nullMeasurable measurableSet_Iic)
      (G := fun g => PairR s u v (RR K s u g) (RR K s v g) ∧ ∀ p, T g ≤ (p : {p : ℚ≥0 × ℚ≥0 // p.1 < p.2}).1.1 ↔ g ∈ B p)
      (hP.and (ae_all_iff.2 hBe)) (fun g hg => ?_) (fun g g' hg hg' e h => ?_)
    · have h1 : Continuous fun x : ℝ≥0 => min t₁ x := continuous_const.min continuous_id
      exact (hg.1.F'.cW.comp h1).prodMk ((hg.1.F'.cV (ix s)).comp h1)
    · have e' := oneMark_eqR.1 e
      rcases mvR_le.1 h with h1 | h1
      · exact mvR_le.2 (Or.inl h1)
      · refine mvR_le.2 (Or.inr (detR hg.1 hg'.1 hts (fun z hz => (e' z hz).1) (fun z hz => (e' z hz).2) (fun x x' hx ha hx' => ?_) h1))
        have h2 := (hg.2 ⟨(x, x'), hx⟩).1 hx'
        refine (hg'.2 ⟨(x, x'), hx⟩).2 ?_
        obtain ⟨C, hC, hCe⟩ := hB ⟨(x, x'), hx⟩
        rw [← hCe] at h2 ⊢
        show oneMark (RR K s u g') (ix s) _ ∈ C
        rw [← oneMark_eqR.2 ha]; exact h2
  · filter_upwards [hP] with g L hs hm
    have h1 : cz u v ∈ (RR K s u g).dom (T g) := L.alive_iff.1 hm
    obtain ⟨n, hn⟩ := exists_nat_ge (kap (RR K s u g).W (cz u v) (T g)).toNNReal
    refine ⟨n, ?_⟩
    have e : mvR K s u v T n g = (kap (RR K s u g).W (cz u v) (T g)).toNNReal := by
      unfold mvR; rw [ite_eq_left h1, min_eq_left hn]
    rw [e]
    exact L.same K g h1 hs

end IGBlueprint.Lib.N49_2Fin
