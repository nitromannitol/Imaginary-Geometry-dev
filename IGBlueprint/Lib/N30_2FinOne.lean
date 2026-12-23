import IGBlueprint.Lib.N30_2FinRepl
import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.Lib.N30_2FinComp
import IGBlueprint.S25Bank

/-!
# Node 30.2: the mean of the schedule at the banks of one ray

`one_banks`: where the ray `i`, cut at `o` or at its exit from the stage `k`, belongs to the observed set of the
schedule, the mean `M` of the schedule minus the mean of this one request tends to zero at the banks of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The sealed node 25.5. -/
theorem h25_5 : Input25_5 := @IGBlueprint.n25_5

/-- An event which is read almost everywhere from the record is an event of its σ-algebra. -/
theorem meas_read {H : Type} [MeasurableSpace H] {F : Ω → H} {S : Set Ω} (hS : MeasurableSet S) {C : Set H}
    (hC : MeasurableSet C) (h : ∀ᵐ x ∂P, x ∈ S ↔ F x ∈ C) : MeasurableSet[readSigma P F] S :=
  mem_readSigma.2 ⟨hS, C, hC, h⟩

/-- Whether a closed ball meets the wall is an event of the window. -/
theorem measurableSet_ball_wall (U : Window) (a : ℂ) (t : ℝ) :
    MeasurableSet {A : Window | Disjoint (closedBall a t) (points U \ points A)} := by
  have h := measurableSet_wall_sub U ⟨(closedBall a t)ᶜ, isClosed_closedBall.isOpen_compl⟩
  refine (congrArg _ (Set.ext fun A => ?_)).mp h
  exact (subset_compl_iff_disjoint_left (s := points U \ points A) (t := closedBall a t))

theorem window_top_iff {V W : Window} : V ⊓ W = W ↔ points W ⊆ points V := by
  rw [inf_eq_right]; rfl

/-- A full event contains a measurable one. -/
theorem exists_full_set {p : Ω → Prop} (h : ∀ᵐ x ∂P, p x) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ x ∈ E, p x) ∧ ∀ᵐ x ∂P, x ∈ E := by
  obtain ⟨T, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Tᶜ, h2.compl, fun x hx => by_contra fun hp => hx (h1 hp), ?_⟩
  rw [ae_iff]
  simpa using h3

omit mΩ in
theorem one_core {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} {h M₁ M' M : Ω → Fld b.U} {A₁ A : Ω → Window} {H : Type} [MeasurableSpace H] {R₁ : Ω → H}
    (hG : G ≤ mΩ) (hle : (letI := mΩ; readSigma P R₁) ≤ G) (hh : AEMeasurable h P)
    (hm₁ : letI := mΩ; SplitMean b P (readSigma P R₁) h A₁ M₁)
    (hm' : letI := mΩ; SplitMean b P G h (fun x => A₁ x ⊓ A x) M')
    (heq : ∀ᵐ x ∂P, A₁ x ⊓ A x = A x → M' x = M x) (hR₁ : AEMeasurable R₁ P) {a : H → Window} (ha : Measurable a)
    (hRa : ∀ᵐ x ∂P, a (R₁ x) = A₁ x) (hU : ∀ᵐ x ∂P, A₁ x ≤ b.U)
    (hw : ∀ᵐ x ∂P, IsClosed (b.wall (A₁ x)) ∧ IsPreconnected (b.wall (A₁ x))) :
    ∀ᵐ x ∂P, points (A x) ⊆ points (A₁ x) →
      ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ b.wall (A₁ x) →
        F '' (IGBlueprint.H ∩ D) ⊆ points (A x) → ∀ t ∈ Ioo (-1 : ℝ) 1,
          Tendsto (hvalue (M x - M₁ x)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0) := by
  classical
  obtain ⟨E, hEm, hEp, hE⟩ := exists_full_set (P := P) (p := fun x => a (R₁ x) = A₁ x ∧ R₁ x = hR₁.mk R₁ x ∧
    IsClosed (b.wall (A₁ x)) ∧ IsPreconnected (b.wall (A₁ x))) (by
      filter_upwards [hRa, hR₁.ae_eq_mk, hw] with x h1 h2 h3 using ⟨h1, h2, h3⟩)
  let K : Ω → Set ℂ := fun x => if x ∈ E then b.wall (A₁ x) else ∅
  have hKcl : ∀ x, IsClosed (K x) := fun x => by
    by_cases hx : x ∈ E
    · simpa only [K, ite_eq_left hx] using (hEp x hx).2.2.1
    · simpa only [K, ite_eq_right hx] using isClosed_empty
  have hKc : ∀ x, IsPreconnected (K x) := fun x => by
    by_cases hx : x ∈ E
    · simpa only [K, ite_eq_left hx] using (hEp x hx).2.2.2
    · simpa only [K, ite_eq_right hx] using isPreconnected_empty
  have hKA : ∀ᵐ x ∂P, b.wall (A₁ x) = K x := by
    filter_upwards [hE] with x hx
    simp only [K, ite_eq_left hx]
  have hKm : ∀ (c : ℂ) (t : ℝ), MeasurableSet[(letI := mΩ; readSigma P R₁)] {x | Disjoint (closedBall c t) (K x)} := by
    intro c t
    have hCm := ha (measurableSet_ball_wall b.U c t)
    refine meas_read (P := P) ?_ hCm ?_
    · have e : {x | Disjoint (closedBall c t) (K x)} = Eᶜ ∪ (E ∩ hR₁.mk R₁ ⁻¹' (a ⁻¹' {A : Window | Disjoint (closedBall c t) (points b.U \ points A)})) := by
        ext x
        by_cases hx : x ∈ E
        · simp only [K, mem_ofPred_eq, mem_union, mem_compl_iff, hx, not_true, false_or, mem_inter_iff, true_and,
            mem_preimage]
          rw [← (hEp x hx).2.1, (hEp x hx).1]
          rfl
        · simp [K, hx]
      rw [e]
      exact hEm.compl.union (hEm.inter (hR₁.measurable_mk hCm))
    · filter_upwards [hE] with x hx
      simp only [K, mem_ofPred_eq, ite_eq_left hx, mem_preimage]
      rw [(hEp x hx).1]
      rfl
  have key := bank_vanishing h25_5 hle hG hh (M₁ := M₁) (M := M') (A := A₁) (B := fun x => A₁ x ⊓ A x)
    (hU.mono fun x hx => ⟨inf_le_left, hx⟩) hm₁ hm' hKcl hKc hKm hKA
  filter_upwards [key, hKA, heq] with x h1 h2 h3 h4 F h5 h6 t ht
  have e := window_top_iff.2 h4
  rw [e, h3 e] at h1
  exact h1 F (h2 ▸ h5) h6 t ht

/-- What `compare` says about one more request. -/
def Compares {n : ℕ} (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (z : Fin n → ℂ) (γ : Ω → Fin n → Ray)
    (A : Ω → Window) (M : Ω → Fld b.U) : Prop :=
  ∀ s₁ : Ω → Schedule n 1, Schedule.adapted b.U z P γ s₁ .all → (∀ᵐ x ∂P, Schedule.positive (s₁ x)) →
    ∃ (G : MeasurableSpace Ω) (M' : Ω → Fld b.U), letI := mΩ; G ≤ mΩ ∧
      readSigma P (fun x => Schedule.record b.U z (γ x) (s₁ x) .all) ≤ G ∧
      SplitMean b P G h (fun x => Schedule.outside b.U z (γ x) (s₁ x) ⊓ A x) M' ∧
      ∀ᵐ x ∂P, Schedule.outside b.U z (γ x) (s₁ x) ⊓ A x = A x → M' x = M x

variable {n : ℕ} {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}

/-- **The mean at the banks of one ray.** -/
theorem one_banks (hB : OneRequest d) (hE : ObservedThin d) (hs : d.samples P h γ) {A : Ω → Window} {M : Ω → Fld d.b.U}
    (hC : Compares d.b P h d.z γ A M) (i : Fin n) (o : Option ℝ) (k : ℕ) :
    let s := fun x => oneCut i o (exhauster (around d.b.U (d.z i)) k) k (γ x)
    let A₁ := fun x => Schedule.outside d.b.U d.z (γ x) (s x)
    ∃ (M₁ : Ω → Fld d.b.U) (f : Reports n → Fld d.b.U),
      (∀ᵐ x ∂P, ∀ g, (d.b.U ≠ ⊤ → plateau (d.b.wall (A₁ x)) d.b.U g 1) →
        M₁ x = f (Schedule.record d.b.U d.z (γ x) (s x) .geometric) +
          (((s x 0).index d.b.U d.z (γ x) : ℝ) * d.p.r) • turnMean d.b.U (d.b.wall (A₁ x)) g) ∧
      ∀ᵐ x ∂P, HarmonicDist (M₁ x) (points (A₁ x)) ∧ (points (A x) ⊆ points (A₁ x) →
        ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ (s x 0).seen d.b.U d.z (γ x) →
          F '' (IGBlueprint.H ∩ D) ⊆ points (A x) → ∀ t ∈ Ioo (-1 : ℝ) 1,
            Tendsto (hvalue (M x - M₁ x)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0)) := by
  intro s A₁
  have hf := hs.2.2.2
  have : IsProbabilityMeasure P := hf.2.1
  have hrg := ae_rg h21 h22 hs.1 hf
  have hex : Exhausts (around d.b.U (d.z i)) (exhauster (around d.b.U (d.z i))) := by
    obtain ⟨x, hx⟩ := hrg.exists
    exact (hx i).ex
  obtain ⟨ha₁, M₁, f, -, hSM, hform⟩ := hB P h γ hs i o (exhauster (around d.b.U (d.z i)) k) k (hex.1 k).1 le_rfl
  refine ⟨M₁, f, hform, ?_⟩
  have hC₁ := hC s ha₁ (ae_of_all _ fun x => ⟨0, by simp [s, oneCut]⟩)
  obtain ⟨hRm, a, ham, hRa⟩ := recovers_record hrg ha₁ .all
  have hthin := hE P h γ hs
  have hwall : ∀ᵐ x ∂P, d.b.wall (A₁ x) = (s x 0).seen d.b.U d.z (γ x) ∧
      IsCompact ((s x 0).seen d.b.U d.z (γ x)) ∧ IsConnected ((s x 0).seen d.b.U d.z (γ x)) := by
    filter_upwards [hthin] with x hx
    obtain ⟨h1, h2, h3, -, h5⟩ := hx 1 (s x) (fun j => ⟨k, by
      show stp o _ _ ≤ _
      rcases o with - | q
      · exact le_rfl
      · exact min_le_right _ _⟩) (fun j => by simp [s, oneCut])
    have e : ⋃ j, (s x j).seen d.b.U d.z (γ x) = (s x 0).seen d.b.U d.z (γ x) := by
      ext w; simp [mem_iUnion, Fin.exists_fin_one]
    simp only [e] at h1 h2 h3
    refine ⟨?_, h1, (h5 0 (by simp [s, oneCut])).1⟩
    show points d.b.U \ points (Schedule.outside d.b.U d.z (γ x) (s x)) = _
    rw [points_outside, e, h1.isClosed.closure_eq,
      sdiff_sdiff_right_self]
    exact inter_eq_right.2 h2
  have key : ∀ᵐ x ∂P, points (A x) ⊆ points (A₁ x) →
      ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ d.b.wall (A₁ x) →
        F '' (IGBlueprint.H ∩ D) ⊆ points (A x) → ∀ t ∈ Ioo (-1 : ℝ) 1,
          Tendsto (hvalue (M x - M₁ x)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0) := by
    have hw : ∀ᵐ x ∂P, IsClosed (d.b.wall (A₁ x)) ∧ IsPreconnected (d.b.wall (A₁ x)) := by
      filter_upwards [hwall] with x hx
      rw [hx.1]
      exact ⟨hx.2.1.isClosed, hx.2.2.isPreconnected⟩
    have hU : ∀ᵐ x ∂P, A₁ x ≤ d.b.U := ae_of_all _ fun x => outside_le _ _ _ _
    match hC₁ with
    | ⟨G, M', h1, h2, h3, h4⟩ => exact one_core (mΩ := mΩ) (G := G) h1 h2 hf.2.2.1.1 hSM h3 h4 hRm ham hRa hU hw
  filter_upwards [key, hwall, hSM.2.2.2.1] with x h1 h2 h3
  refine ⟨h3, fun h4 F h5 => h1 h4 F ?_⟩
  rwa [h2.1]

end IGBlueprint.Lib.N30_2Fin
