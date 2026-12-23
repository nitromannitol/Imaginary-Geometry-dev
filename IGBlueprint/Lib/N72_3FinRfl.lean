import IGBlueprint.Lib.N72_3FinMir
import IGBlueprint.Lib.N72_3FinCnj
import IGBlueprint.Lib.N72_3FinUni
import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N76_1Reflection

/-!
# Node 72.3: `ReflectStep`

At the other collision the reflected path has its increasing collision at the same time; its lift, its band and its record are those of the reflected profile.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)

theorem ae_frozen {p : ConeProfile} (hp : Fit p) (h : ∀ᵐ r ∂rad p, r.life = ⊤) : ∀ᵐ r ∂rad p, r.frozen (markedWord p) := by
  have ho := marked_ordered hp.1
  have hP := prob_rad hp
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (h.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho hk
  unfold rad
  rw [← hL]
  refine ae_radial_of_experiment hX.2.1 hXc ?_
  filter_upwards [hX.2.2.2.2] with c hc using hc.1

theorem rev_eq {p : ConeProfile} {r : Radial} (h : r.frozen (markedWord p)) : reverseDriver p r = mirN (markedWord p).data.length r := by
  show Radial.mk _ _ _ = Radial.mk _ _ _
  congr 1
  funext i t
  by_cases hi : i < (markedWord p).data.length
  · rw [ite_eq_left hi, ite_eq_left hi]; rfl
  · rw [ite_eq_right hi, ite_eq_right hi, h.2.2.1 i (not_lt.1 hi)]

section
variable {p : ConeProfile} {r : Radial}

theorem full_mir (t : ℝ≥0) : (mirN (markedWord p).data.length r).fullFusion (markedWord (reflected p)) t ↔ ∀ i : (markedWord p).Idx, r.gap (markedWord p) i t = fullTurn := by
  have h := mark_rfl p
  constructor
  · intro h1 i
    have := h1 (h.po i)
    rw [h.mgap, h.op_po] at this
    show _ = 2 * π; linarith
  · intro h1 i
    rw [h.mgap]
    show 2 * π - _ = 0
    rw [h1]; unfold fullTurn; ring

theorem all_mir (t : ℝ≥0) : (mirN (markedWord p).data.length r).allFused (markedWord (reflected p)) t ↔ r.allFused (markedWord p) t := by
  unfold Radial.allFused
  rw [full_mir, or_comm]
  refine or_congr ⟨fun h1 i => ?_, fun h1 i => ?_⟩ Iff.rfl
  · have h := mark_rfl p
    have := h1 (h.po i)
    rw [h.mgap, h.op_po] at this
    have h2 : 2 * π - r.gap (markedWord p) i t = 2 * π := this
    linarith
  · rw [(mark_rfl p).mgap]
    show 2 * π - _ = 2 * π
    rw [h1]; ring

theorem T_mir : T (reflected p) (mirN (markedWord p).data.length r) = T p r := by
  unfold T fusionTime
  simp only [all_mir]

theorem path_mir (hw : Whole r) (n : ℕ) : (mirN n r).path = r.path.map cj := by
  rw [path_def r, N62_7Fin.map_ofFun hw.cont_path (cj.continuous.comp_continuousOn hw.cont_path), path_def]
  refine N1_2.ofFun_congr fun u hu => ?_
  show (if u < 1 then _ else _) = cj (if u < 1 then _ else _)
  by_cases h : u < 1
  · rw [ite_eq_left h, ite_eq_left h, cj_pt]
    exact congrArg pt (N66_2Fin.tip_neg hw.cont (hw.valid.2 _ (by rw [hw.life]; exact ENNReal.coe_lt_top)))
  · rw [ite_eq_right h, ite_eq_right h, cj_pt, star_zero]

end

/-- The lift of a path from `1`. -/
theorem lift_spec {r : Radial} (hw : Whole r) (hA : N23_1Fin.AllGen r.W) (h0 : r.W 0 = 0) (p : ConeProfile) (g : DiskField) :
    (p.lift (r, g)).liftsFrom Complex.I (r.path.map (dilation (-1))) ∧ (p.lift (r, g)).finish = pt 0 ∧
      ∀ A : Curve, A.liftsFrom Complex.I (r.path.map (dilation (-1))) → A = p.lift (r, g) := by
  have e0 : r.W 0 = 2 * (1 : ℂ).arg := by rw [h0, arg_1]
  obtain ⟨h1, h2, -⟩ := N57_2Fin.lift_ok hw hA 1 e0
  have h3 : (p.lift (r, g)).liftsFrom Complex.I (r.path.map (dilation (-1))) :=
    Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom Complex.I (r.path.map (dilation (-1)))) ⟨_, lifts_iff.2 h1⟩
  have h4 := N57_2Fin.lift_unique hw hA 1 e0 (lifts_iff.1 h3)
  exact ⟨h3, by rw [h4]; exact h2, fun A hA' => by rw [h4]; exact N57_2Fin.lift_unique hw hA 1 e0 (lifts_iff.1 hA')⟩

/-- The regular field of the reflected pair. -/
theorem exists_field (h : DiskField) (c : ℝ) : ∃ g : DiskField, ∀ φ : DiskTest, g φ = -h (asTest dWin (fun z => φ (star z))) + regular dWin (fun _ => c) φ := by
  have hU : MapsTo star (points dWin) (points dWin) := by
    have e : points dWin = D := by show interior D = D; exact Metric.isOpen_ball.interior_eq
    rw [e]; intro z hz
    exact mem_ball_zero_iff.2 (by rw [norm_star]; exact mem_ball_zero_iff.1 hz)
  refine ⟨(show DiskField from -(h.comp (N76_1Reflection.conjTest hU))) + regular dWin (fun _ => c), fun φ => ?_⟩
  rw [N76_1Reflection.conj_asTest hU φ]
  rfl

/-- **`ReflectStep`.** -/
theorem reflectStep : ReflectStep := by
  intro hs hu hL p hp
  have hq := fit_rfl hp
  have hm := (measurable_mirN (markedWord p).data.length).aemeasurable (μ := rad p)
  have h1 := hL _ hq
  have h2 := hs _ hq
  rw [← mir_rad hp] at h1 h2
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2, hs p hp, ae_frozen hp ((hs p hp).mono fun r h => h.life)] with r a1 a2 a3 a4 hg g₀
  have e := rev_eq a4
  have hw : Whole r := ⟨a3.life, a3.valid, a3.zero, a3.cont⟩
  have hw' : Whole (mirN (markedWord p).data.length r) := ⟨a2.life, a2.valid, a2.zero, a2.cont⟩
  obtain ⟨g, hg'⟩ := exists_field g₀ (3*period (dual p.K)/2)
  have hf : (mirN (markedWord p).data.length r).fullFusion (markedWord (reflected p)) (T p r) := (full_mir _).2 hg
  obtain ⟨J, hJ, hd⟩ := a1 (by rw [T_mir]; exact hf) g
  obtain ⟨l1, l2, l3⟩ := lift_spec hw a3.gen a3.seed p g₀
  obtain ⟨m1, m2, m3⟩ := lift_spec hw' a2.gen a2.seed (reflected p) g
  have hl : (reflected p).lift (mirN (markedWord p).data.length r, g) = (p.lift (r, g₀)).map mirror := by
    refine (m3 _ ?_).symm
    rw [path_mir hw]; exact lift_flip l1
  have hl' : p.lift (r, g₀) = ((reflected p).lift (mirN (markedWord p).data.length r, g)).map mirror := by
    rw [hl, N73_1Fin.map_map_univ _ N3_2.continuous_mirror N3_2.continuous_mirror]
    exact (N60_4Fin.map_self fun x _ => M_M x).symm
  have hJ' : shape (reflected p) (mirN (markedWord p).data.length r, g) (banks (reflected p) (mirN (markedWord p).data.length r, g)) :=
    Classical.epsilon_spec (p := shape (reflected p) (mirN (markedWord p).data.length r, g)) ⟨J, hJ⟩
  have hB : shape p (r, g₀) (flipB (banks (reflected p) (mirN (markedWord p).data.length r, g))) := by
    refine ⟨l1, l2, ?_⟩
    rw [hl']; exact occ_flip rfl hJ'.2.2
  have hB' : banks p (r, g₀) = flipB (banks (reflected p) (mirN (markedWord p).data.length r, g)) :=
    hu p _ _ _ (Classical.epsilon_spec (p := shape p (r, g₀)) ⟨_, hB⟩) hB
  refine Or.inr ⟨hg, g, hg', ?_⟩
  show (reflected p).good ∧ _
  rw [e]
  refine ⟨hq.1, T_mir, hf, hl, fun s => ?_, hd⟩
  rw [hB']
  show _ = ((banks (reflected p) _ s.opp.opp).map mirror).map mirror
  rw [N73_1Fin.map_map_univ _ N3_2.continuous_mirror N3_2.continuous_mirror]
  refine Eq.trans ?_ (N60_4Fin.map_self fun x _ => M_M x).symm
  cases s <;> rfl

end IGBlueprint.Lib.N72_3Fin
