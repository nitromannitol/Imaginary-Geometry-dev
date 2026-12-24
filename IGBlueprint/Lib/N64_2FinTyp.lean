import IGBlueprint.Lib.N64_2FinWlk
import IGBlueprint.Lib.N51_3FinBra
import IGBlueprint.Lib.N47_2FinLawDrw
import IGBlueprint.Lib.N47_2FinFil
import IGBlueprint.Lib.N64_2FinSlD

/-!
# Node 64.2: what holds almost surely for the two walks and the chord of the frame

`Typ`: the conditions of 47.2 on the two walks and the chord; the chord is `jointGraph` and `graphPath` of the word of the frame; if this word
is not filling, one of the walks enters the open half-plane. `typ_ae`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K : ℝ} {v w : Word} {e : Sph}

/-- The outward data of the frame. -/
abbrev outB (K : ℝ) (w : Word) (e : Sph) : Steps := (wordAt K w e).outerSteps K

/-- The two walks of the frame. -/
def two (K : ℝ) (w : Word) (e : Sph) (g : HField) : Curve × Curve := wks K (outB K w e) (outF K e g)

/-- The chord of the frame. -/
def crd (K : ℝ) (w : Word) (e : Sph) (g : HField) : Curve := jointGraph ((K, wordAt K w e), (TargetFrame.mk K w e g).h)

/-- What holds for almost every field. -/
structure Typ (K : ℝ) (w : Word) (e : Sph) (g : HField) : Prop where
  tri : Wal.Tri (two K w e g).1 (two K w e g).2 (crd K w e g)
  inn : jointGraph ((K, (outB K w e).innerWord K), (TargetFrame.mk K w e g).h) = crd K w e g
  path : graphPath K (wordAt K w e) (TargetFrame.mk K w e g).h = crd K w e g
  into : ¬ (wordAt K w e).filling K → Into (two K w e g).1 (two K w e g).2

/-- The same path for the word and for the inner word of its outward data. -/
theorem same_ae (hK : 4 < K) (hv : v.legal) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → HField} (hA : HasLawOn P A (v.field K)) :
    ∀ᵐ g ∂P, jointGraph ((K, (v.outerSteps K).innerWord K), A g) = jointGraph ((K, v), A g) := by
  have hb := outerSteps_valid K v
  have hl : ((v.outerSteps K).innerWord K).legal := by
    have h1 := Wal.inner_legal hK (tipSteps_valid _ _) (base_permits hK hv)
    rwa [base_inner hK] at h1
  have one : ∀ {a : ℝ} (ha : 0 < a), a = 1 → ∀ g, dilField ha g = g := fun ha h1 g => by subst h1; exact dilField_one ha g
  obtain ⟨-, -, h⟩ := graph_dil hK hb hv.1 hl one_pos (fun x _ _ _ => by rw [one_mul]) hA
    (ae_of_all _ fun g => (one (inv_pos.2 one_pos) inv_one (A g)).symm)
  filter_upwards [h] with g ⟨_, h2⟩
  rw [h2]
  have : dilation (1 : ℝ)⁻¹ = id := by
    funext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1:ℝ)⁻¹ : ℝ) * z) = pt z; simp
  rw [this, N1_1.map_id]

/-- A property of the pair of the path and the field passes to `jointGraph`. -/
theorem joint_ae (hK : 0 < K) (hv : v.ordered) {p : Curve → Prop} (hp : MeasurableSet {c | p c}) (h : ∀ᵐ c ∂chordal K v, p c)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → HField} (hA : HasLawOn P A (v.field K)) :
    ∀ᵐ g ∂P, p (jointGraph ((K, v), A g)) := by
  have h1 := (Wal.jointGraph_spec.2 K v hK hv).2
  rw [← N6_3.paired_fst hK hv] at h
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h
  have h3 : ∀ᵐ g ∂v.field K, p (jointGraph ((K, v), g)) := by
    rw [← N37_3.paired_snd hK hv]
    refine (ae_map_iff measurable_snd.aemeasurable (hp.preimage (meas_joint v))).2 ?_
    filter_upwards [h1, h2] with q h3 h4
    exact h3 ▸ h4
  rw [← hA.2] at h3
  exact ae_of_ae_map hA.1 h3

theorem path_ae (hK : 0 < K) (hv : v.ordered) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → HField} (hA : HasLawOn P A (v.field K)) :
    ∀ᵐ g ∂P, graphPath K v (A g) = jointGraph ((K, v), A g) := by
  have h1 := Wal.jointGraph_spec.2 K v hK hv
  have h2 : FieldGraph K v (graphPath K v) := Classical.epsilon_spec (p := FieldGraph K v) ⟨_, h1⟩
  have h3 : ∀ᵐ g ∂v.field K, graphPath K v g = jointGraph ((K, v), g) := by
    rw [← N37_3.paired_snd hK hv]
    refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun h2.1 h1.1)).2 ?_
    filter_upwards [h1.2, h2.2] with q h3 h4
    exact h4.trans h3.symm
  rw [← hA.2] at h3
  exact ae_of_ae_map hA.1 h3

/-- **A chord of a word which is not filling misses a boundary point.** -/
theorem exists_missed (hK : narrow K) (hv : v.legal) (hf : ¬ v.filling K) : ∃ z : ℝ, z ≠ 0 ∧ ∀ᵐ c ∂chordal K v, realPt z ∉ c.trace := by
  have h1 : ∃ s r, 0 ≤ r ∧ crit K < v.cum s r := by
    by_contra h
    push Not at h
    exact hf ⟨hv, h⟩
  obtain ⟨s, r, hr, h2⟩ := h1
  obtain ⟨r', h3, h4⟩ := ((N42_1Fin.cum_right v s r).and self_mem_nhdsWithin).exists
  have h5 : 0 < r' := lt_of_le_of_lt hr h4
  have h6 : |s.sign * r'| = r' := by cases s <;> simp [Side.sign, abs_of_pos h5]
  refine ⟨s.sign * r', mul_ne_zero (N7_3Fin.sign_ne s) h5.ne', ?_⟩
  refine N51_3Fin.miss_point (s := s) (by linarith [hK.1]) hv.1 ?_ (fun y hy _ => hv.2 s y hy) (by rw [h6, h3]; exact h2)
  show 0 < s.sign * (s.sign * r')
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact h5

/-- **The typical fields.** -/
theorem typ_ae (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) : ∀ᵐ g ∂w.field K, Typ K w e g := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hv := word_legal' hK.1 hw he h0
  have hA := N64_2Fin.frame_law (e := e) hK0 hw.1.1 he h0
  obtain ⟨m1, m2⟩ := out_law (e := e) hK0 hw.1.1 he h0
  have hb := outerSteps_valid K (wordAt K w e)
  have hT := Wal.tri_fixed hK.1 (tipSteps_valid _ _) (base_permits hK.1 hv)
  rw [base_law hK.1, base_inner hK.1, ← m2] at hT
  have hT' := ae_of_ae_map m1.aemeasurable hT
  have hS := same_ae hK.1 hv hA
  have hmiss : ∀ᵐ g ∂w.field K, ¬ (wordAt K w e).filling K → ∃ z : ℝ, z ≠ 0 ∧ realPt z ∉ (crd K w e g).trace := by
    by_cases hf : (wordAt K w e).filling K
    · exact ae_of_all _ fun g h => absurd hf h
    · obtain ⟨z, hz, h⟩ := exists_missed hK hv hf
      filter_upwards [joint_ae hK0 hv.1 (measurableSet_setOfPred.2 (Wal.meas_on measurable_id measurable_const)).compl h hA] with g hg _
      exact ⟨z, hz, hg⟩
  filter_upwards [hT', hS, path_ae hK0 hv.1 hA, hmiss] with g g1 g2 g3 g4
  have h1 : Wal.Tri (two K w e g).1 (two K w e g).2 (crd K w e g) := by
    rw [in_out (w := w)] at g1
    have e1 := congrFun (base_wks (v := wordAt K w e) hK.1) (outF K e g)
    have e2 := congrArg Prod.fst e1
    have e3 := congrArg Prod.snd e1
    unfold crd
    rw [← g2]
    show Wal.Tri (wks K (outB K w e) _).1 (wks K (outB K w e) _).2 _
    rw [← e2, ← e3]
    exact g1
  refine ⟨h1, g2, g3, fun hf => ?_⟩
  obtain ⟨z, hz, h2⟩ := g4 hf
  exact into_of h1 hz h2

end IGBlueprint.Lib.N64_2Fin
