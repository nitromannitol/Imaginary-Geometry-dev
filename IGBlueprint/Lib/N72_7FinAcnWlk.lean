import IGBlueprint.Lib.N69_4FinSeeFst
import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N47_2FinWalFix
import IGBlueprint.Lib.N63_3FinCov

/-!
# Node 72.7, `AbsNear`: a walk with one turn begins as the path of its field

`first_prefix`: the walk with one instruction `foreverTurn θ s` starts with the path (`graphPath`) of the word of the data plus `θ χ`, up to the end of the life of this path.
`cum_gt`: the sums of a word from the readings of the data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N69_4Fin (fst ini_turn' ini_strand' first_line)

variable {k θ : ℝ} {b : Steps} {s s₀ : Side} {h : HField}

/-- The data in which the walk with the angle `θ` is a flow line. -/
def tw (k θ : ℝ) (b : Steps) : Steps := b.withHeight (θ * chi k)

theorem tw_valid (hb : b.valid) : (tw k θ b).valid := fun x hx => (hb x hx).mono fun _ hz => congrArg (· + θ * chi k) hz

/-- **A sum from the readings just beyond.** -/
theorem cum_gt (hk : 0 < k) {w : Word} (hw : w.ordered) {S : Set ℝ} (hS : S.Finite) (hh : ∀ y ∉ S, b.value y + θ * chi k = w.heights k y)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ᶠ z in 𝓝[>] r, -2 < b.reading k θ s (s.sign * z)) : -2 < w.cum s r := by
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (S ∪ w.marks)).Finite := by
    refine (hS.union ?_).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.cum_right_cont hw s r).and ((N8_2Fin.ne_of_finite hfin r).and
    ((show ∀ᶠ z in 𝓝[>] r, z ∈ Ioi r from self_mem_nhdsWithin).and h))).exists
  have hz : 0 < z := hr.trans_lt h3
  have hray : s.sign * z ∈ s.ray := by
    show 0 < s.sign * (s.sign * z)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hz
  have e1 := N42_1Fin.heights_cum (k := k) hw hray fun h => h2 (Or.inr h)
  have hab : |s.sign * z| = z := by cases s <;> simp [Side.sign, abs_of_pos hz]
  rw [hab, h1, ← hh _ fun h => h2 (Or.inl h)] at e1
  have hl := lam_pos hk
  unfold Steps.reading at h4
  rw [e1, ← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul, mul_div_cancel_left₀ _ hl.ne'] at h4
  linarith

theorem tw_heights (hk : 0 < k) (hb : b.valid) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, b.value y + θ * chi k = ((tw k θ b).word k 0 0).heights k y := by
  obtain ⟨S, hS, h⟩ := N33_1FinBd.word_heights hk (tw_valid (k := k) (θ := θ) hb)
  exact ⟨S, hS, fun y hy => (h y hy).symm⟩

/-- The two words of the walk are ready if the readings near `0` are above `-2`. -/
theorem tw_ready (hk : 0 < k) (hb : b.valid) (h : ∀ s : Side, ∀ᶠ z in 𝓝[>] (0:ℝ), -2 < b.reading k θ s (s.sign * z)) :
    ((tw k θ b).word k 0 0).ready ∧ (turnW k (b.word k 0 0) θ).ready := by
  obtain ⟨S, hS, h1⟩ := tw_heights (θ := θ) hk hb
  obtain ⟨S', hS', h2⟩ := N33_1FinBd.word_heights hk hb
  refine ⟨ready_iff.2 ⟨N5_2.word_ordered _ _ _ _, fun s => cum_gt hk (N5_2.word_ordered _ _ _ _) hS h1 le_rfl (h s)⟩,
    ready_iff.2 ⟨turnW_ordered (N5_2.word_ordered _ _ _ _) θ, fun s => cum_gt hk (turnW_ordered (N5_2.word_ordered _ _ _ _) θ) (hS'.insert 0) (fun y hy => ?_) le_rfl (h s)⟩⟩
  rw [mem_insert_iff, not_or] at hy
  rw [turnW_heights hk _ _ hy.1, h2 y hy.2]

theorem tw_law (hb : b.valid) (hk : 0 < k) : b.law.map (fun g => shift g (θ * chi k)) = ((tw k θ b).word k 0 0).field k := by
  rw [N42_1Fin.field_word hk (tw_valid hb)]
  exact N63_3Fin.law_shift hb _

/-- **The walk begins as the path of its field.** -/
theorem first_prefix (hk : flowing k) (hb : b.valid) (hV : BoundaryPlan.valid [foreverTurn θ s]) (hp : b.permits k [foreverTurn θ s])
    (h : ∀ s : Side, ∀ᶠ z in 𝓝[>] (0:ℝ), -2 < b.reading k θ s (s.sign * z)) :
    ∀ᵐ g ∂b.law, (graphPath k ((tw k θ b).word k 0 0) (shift g (θ * chi k))).Prefix (Outward.result k b [foreverTurn θ s] g).state.past := by
  obtain ⟨S, hS, h1⟩ := tw_heights (θ := θ) hk.1 hb
  have hr := (tw_ready hk.1 hb h).2
  filter_upwards [ae_path hk hb hV hp, first_line hk hb θ hr (N5_2.word_ordered _ _ _ _) hS h1] with g hP h2
  rw [← h2.1]
  set c := Outward.initial k b g with hc
  set i := foreverTurn θ s
  have hrun : c.state.runs k i.θ := ⟨rfl, by rw [ini_turn']; exact hr⟩
  have hg : N42_1Fin.Good k (c.state.turn k i.θ) (c.state.strand k i.θ) := hP.launch 0 i rfl hrun
  have hX := ini_strand' (k := k) (b := b) (h := g) θ
  have hne : ¬ c.ended [foreverTurn θ s] := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · exact absurd (show 1 ≤ 0 from h) (by norm_num)
  have hs1 : Outward.atStage k b [foreverTurn θ s] g 1 = c.flow k i := (atStage_succ 0).trans (step_flow hne rfl hrun)
  have hreg := hg.ok.reg
  have hlife := hg.ok.pos
  have h3 : (c.state.strand k i.θ).path.Prefix (c.flow k i).state.past := by
    have hf : ftime c k i = (c.state.strand k i.θ).life := by unfold ftime; exact min_eq_right le_top
    rcases lt_or_eq_of_le (le_top : (c.state.strand k i.θ).life ≤ ⊤) with ht | ht
    · rw [N59_1Fin.path_seg hreg hlife ht]
      exact N47_3Fin.seg_flow hg (by rw [hf, ENNReal.coe_toNNReal ht.ne])
    · rw [flow_top (hf.trans ht)]
      show (c.state.strand k i.θ).path.Prefix (c.state.past.join ((c.state.strand k i.θ).path.map c.state.chart))
      have e : c.state.past.join ((c.state.strand k i.θ).path.map c.state.chart) = (c.state.strand k i.θ).path := by
        have h4 : (c.state.strand k i.θ).path.start = pt 0 := (hreg.path_facts hlife ht).1
        rw [show c.state.chart = id from N42_1Fin.translate_zero, N1_1.map_id]
        have : c.state.past = Curve.const (c.state.strand k i.θ).path.start := by rw [h4]; exact congrArg Curve.const N7_3Fin.realPt_zero
        rw [this, N7_4Fin.const_join_all]
      rw [e]; exact N43_1Fin.prefix_refl _
  rw [← hs1] at h3
  rw [← hX, result_eq hk hV.2.2 hP]
  exact StrongMarkov.prefix_trans h3 (N47_3Fin.run_pre hk hP (by unfold bound; omega))

end IGBlueprint.Lib.N72_7Fin.Acn
