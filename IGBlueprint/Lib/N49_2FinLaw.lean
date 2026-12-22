import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N49_1FinLaw

/-!
# Node 49.2: the law of the branches of the root

`rc α K s`: the word of the target with the angle `α`. From 35.3: `pairR_law` (the branch with its disk field has the law of
this word), `goodR_ae` (it solves the equations), and the step `fineRStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_2Fin (Good Cls exists_cls ae_good)

variable {K : ℝ} {s : Side} {v : ℂ}

/-- The word of the target with the angle `α`. -/
def rc (α K : ℝ) (s : Side) : CircleWord :=
  ⟨2 * α, [(2 * α, 0, 0), (2 * α, s.select 0 (K - 6), 0), (2 * π, 0, 0), (2 * α + 2 * π, s.select (K - 6) 0, 0), (2 * α + 2 * π, 0, 0)]⟩

theorem circR (hK : narrow K) (s : Side) (v : ℂ) : (s.rootWord K).circular K v = rc v.arg K s := by
  unfold Word.circular rc
  rw [(word_ok (s := s) hK).2]
  cases s <;> simp [Side.rootWord, Side.select, Word.adjacent, fullTurn]

/-- What 35.3 gives at a target. -/
theorem open_R (h35 : Open35_3) (hK : narrow K) (s : Side) (hv : v ∈ H) : N33_1Rep.interiorGraph K (s.rootWord K) v :=
  ((h35 K _ hK.1 (word_ok hK).1 half (pt 0) pole id N17_2Close.stripChart_id).2.1 v hv).1

/-- The constant of the target. -/
abbrev rk (K : ℝ) (s : Side) (v : ℂ) : ℝ := (s.rootWord K).diskConstant K v

theorem legalR (h35 : Open35_3) (hK : narrow K) (s : Side) (hv : v ∈ H) : (rc v.arg K s).legal := circR hK s v ▸ (open_R h35 hK s hv).1

theorem pairR_law (h35 : Open35_3) (hK : narrow K) (s : Side) (hv : v ∈ H) :
    HasLawOn (JR K s) (fun g => (RR K s v g, diskTargetField K v g)) (diskK K 0 (rk K s v) (rc v.arg K s)) :=
  circR hK s v ▸ (open_R h35 hK s hv).2.2.2.2.1

theorem RR_eq (hK : narrow K) (s : Side) (v : ℂ) (g : HField) :
    RR K s v g = IGBlueprint.jointDisk K 0 ((rk K s v, rc v.arg K s), diskTargetField K v g) := by
  rw [← circR hK]; rfl

theorem measurable_RR (hK : 0 < K) (s : Side) (hv : v ∈ H) : Measurable (RR K s v) :=
  (jointDisk_spec (b := 0) hK).1.comp (measurable_const.prodMk (N33_1Fin.measurable_diskTargetField K hv))

/-- What holds for almost every pair of the kernel holds for the branch with its field. -/
theorem of_pairR (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) {p : DiskPair → Prop}
    (h : ∀ᵐ x ∂diskK K 0 (rk K s v) (rc v.arg K s), p x) : ∀ᵐ g ∂JR K s, p (RR K s v g, diskTargetField K v g) := by
  have hl := pairR_law h35 hK s hv
  rw [← hl.2] at h
  exact ae_of_ae_map hl.1 h

theorem radialR_law (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) :
    (JR K s).map (RR K s v) = radial K (0 / Real.sqrt K) (rc v.arg K s) := by
  have hl := pairR_law h35 hK s hv
  have h1 := ((N35_2Fin.diskK_spec K 0 (rk K s v) (by linarith [hK.1])).2 _ (legalR h35 hK s hv).1).1.1
  rw [← h1, ← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]
  rfl

theorem of_radialR (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) {p : Radial → Prop}
    (h : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (rc v.arg K s), p r) : ∀ᵐ g ∂JR K s, p (RR K s v g) := by
  rw [← radialR_law h35 hK hv] at h
  exact ae_of_ae_map (measurable_RR (by linarith [hK.1]) s hv).aemeasurable h

/-- The branch solves the equations. -/
theorem goodR_ae (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) : ∃ ε, 0 < ε ∧
    ∀ᵐ g ∂JR K s, Good (rc v.arg K s) ε K (0 / Real.sqrt K) (RR K s v g) ∧ (RR K s v g).atCut (rc v.arg K s) 0 = rc v.arg K s := by
  obtain ⟨ε, h0, hc⟩ := exists_cls (legalR h35 hK s hv)
  exact ⟨ε, h0, of_radialR h35 hK hv (ae_good (by linarith [hK.1]) h0 hc)⟩

theorem ix_lt (s : Side) (α K : ℝ) : ix s < (rc α K s).data.length := by cases s <;> simp [ix, rc, Side.select]

/-- The mark of the root in the word. -/
def ixr (s : Side) (α K : ℝ) : (rc α K s).Idx := ⟨ix s, ix_lt s α K⟩

theorem turn_ixr (s : Side) (α K : ℝ) (i : (rc α K s).Idx) : (rc α K s).offset i = 0 := by
  have : (rc α K s).turns i = 0 := by
    obtain ⟨i, hi⟩ := i
    simp only [rc, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  unfold CircleWord.offset; rw [this]; simp

theorem gap_ixr (r : Radial) (s : Side) (α K : ℝ) : r.gap (rc α K s) (ixr s α K) = gq (ix s) r := by
  funext t
  show r.V (ix s) t + (rc α K s).offset _ - r.W t = r.V (ix s) t - r.W t
  rw [turn_ixr, add_zero]

/-- Only the mark of the root has a weight. -/
theorem sum_rc (s : Side) (α K : ℝ) (f : ℕ → ℝ) : ∑ i : (rc α K s).Idx, (rc α K s).ρ i * f i = (K - 6) * f (ix s) := by
  have h : ∑ i : (rc α K s).Idx, (rc α K s).ρ i * f i = 0 * f 0 + s.select 0 (K - 6) * f 1 + 0 * f 2 + s.select (K - 6) 0 * f 3 + 0 * f 4 :=
    Fin.sum_univ_five (M := ℝ) _
  rw [h]
  cases s <;> simp [ix, Side.select]

theorem fineR_of_good {ε μ : ℝ} {r : Radial} (h : Good (rc v.arg K s) ε K μ r) (h0 : r.atCut (rc v.arg K s) 0 = rc v.arg K s)
    (ht : Tendsto r.tip atTop (𝓝 0)) : FineR s v r := by
  obtain ⟨B, hB, -, hr, hW⟩ := h.run
  have e0 : r.W 0 = 2 * v.arg := congrArg CircleWord.w h0
  have e1 : r.V (ix s) 0 = 2 * v.arg + s.select (2 * π) 0 := by
    have h1 := congrArg (fun a : CircleWord => (a.data.getD (ix s) (0, 0, 0)).1) h0
    have h2 : ((r.atCut (rc v.arg K s) 0).data.getD (ix s) (0, 0, 0)).1 = r.V (ix s) 0 := by cases s <;> rfl
    have h3 : ((rc v.arg K s).data.getD (ix s) (0, 0, 0)).1 = 2 * v.arg + s.select (2 * π) 0 := by
      cases s <;> simp [rc, ix, Side.select]
    rw [← h2, ← h3]; exact h1
  refine ⟨h.life, h.valid, h.contW, h.contV, e0, fun t => ?_, fun t => ?_, fun t => ?_, ht⟩
  · rw [← gap_ixr r s v.arg K]; exact hr.mem _ t
  · rw [← gap_ixr r s v.arg K]; exact hr.nc _ t
  · have h1 := hr.eq (ixr s v.arg K) t
    have h2 := hW t
    have h3 : ∑ j, (rc v.arg K s).ρ j / 2 * cotInt (r.gap (rc v.arg K s) j) t = (∑ i, (rc v.arg K s).ρ i * cotInt (r.gap (rc v.arg K s) i) t) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, gap_ixr] at h1
    unfold gq at h1 ⊢
    linarith

/-- **The step `FineRStep`.** -/
theorem fineRStep (h35 : Open35_3) : FineRStep := fun K s hK v hv => by
  obtain ⟨ε, -, h⟩ := goodR_ae (s := s) h35 hK hv
  filter_upwards [h, (open_R h35 hK s hv).2.2.2.2.2] with g h1 h2
  exact fineR_of_good h1.1 h1.2 h2.2.2

end IGBlueprint.Lib.N49_2Fin
