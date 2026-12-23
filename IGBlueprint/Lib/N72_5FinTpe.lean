import IGBlueprint.Lib.N72_5FinTpc
import IGBlueprint.Lib.N72_5FinTpd
import IGBlueprint.Lib.N61_2FinJmp
import IGBlueprint.Lib.N61_2FinTrn
import IGBlueprint.Lib.N61_2FinNea

/-!
# Node 72.5, `TipStep`: the landing beyond the outermost mark

The pole `g` is on the free arc, all marks are on one side of it, and `m` is the last one. The path comes at the time `T` to the angle `ψ`, which is at `m`
or beyond it. `land_law`: for a sum above `crit K` it is not at `m`, and beyond `m` it misses a given null set; for the sum `crit K` it is at `m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N61_2Fin (Par Over exists_par rotH)

/-- A set of zero length on the circle is null in the chart. -/
theorem null_chart {b : CircleWord} (hw : b.w = 0) {e : ℝ} (he : e ∈ Ioo 0 (2 * π)) {N : Set Sph} (hN : circleNull N) :
    volume {x : ℝ | chS (opb b e) (realPt x) ∈ N} = 0 := by
  have hu : ze e ∈ H := ze_im he
  refine measure_mono_null (fun x hx => ?_) (N61_2Fin.null_line hu (N61_2Fin.null_rot hN (-e)))
  refine ⟨_, hx, ?_⟩
  rw [N61_2Fin.roundIn_real hu]
  show rotH (-e) (pt ((opb b e).f x)) = _
  have h1 := N61_2Fin.roundIn_real hu x
  rw [show realPt x = pt (x : ℂ) from rfl, N47_2Fin.roundIn_pt hu (by simp)] at h1
  rw [← h1, N61_2Fin.rotH_pt]
  congr 1
  have h2 : (opb b e).f x = cis e * ((x - ze e) / (x - star (ze e))) := by
    rw [← opb_pole hw e]
    show (opb b e).poleImage * (x - ze e) / (x - star (ze e)) = _
    rw [mul_div_assoc]
  rw [h2, ← mul_assoc, ← N61_2Fin.cis_add, neg_add_cancel, show cis 0 = 1 by simp [cis], one_mul]
  rfl

theorem opb_strip {b : CircleWord} (hw : b.w = 0) {e : ℝ} (he : e ∈ Ioo 0 (2 * π)) :
    StripChart (chS (opb b e)) disc (cpt 0) (cpt (0 + e)) := by
  have hz : 0 < (wp b (ze e) [] 0 0).z.im := ze_im he
  have hw' : (wp b (ze e) [] 0 0).a.w = 0 := hw
  have h0 : cis e = (wp b (ze e) [] 0 0).poleImage := (opb_pole hw e).symm
  have h1 := chS_chart hz hw' h0
  have h3 : chS (wp b (ze e) [] 0 0).toOpening = chS (opb b e) := rfl
  have h2 : cpt 0 = pt 1 := by unfold cpt cis; simp
  have h4 := chS_inj hz
  rw [h3] at h1 h4
  rw [zero_add, h2]
  exact ⟨h1, h4⟩

/-- The coordinate of the chart, with the marks and the sums. -/
theorem par_word {b : CircleWord} (hb : b.legal) (hw : b.w = 0) {e : ℝ} (he : e ∈ Ioo 0 (2 * π)) (hm : ∀ i, cis (b.v i) ≠ cis e) :
    ∃ φ, Par (chS (opb b e)) 0 e φ ∧
      (∀ x, 0 < x → (x ∈ (opb b e).word.sites .right ↔ ∃ i, b.gap i = φ x) ∧ (opb b e).word.cum .right |x| = ∑ i, if b.gap i ≤ φ x then b.ρ i else 0) ∧
      ∀ x, x < 0 → (x ∈ (opb b e).word.sites .left ↔ ∃ i, b.gap i = φ x) ∧ (opb b e).word.cum .left |x| = ∑ i, if φ x ≤ b.gap i then b.ρ i else 0 := by
  have hz : 0 < (opb b e).z.im := ze_im he
  have hm' : ∀ i, cis ((opb b e).a.v i) ≠ (opb b e).poleImage := fun i => by rw [opb_pole hw]; exact hm i
  have hS := opb_strip hw he
  have he' : e ∈ Ioo 0 fullTurn := he
  obtain ⟨φ, hφ⟩ := exists_par he' hS
  have hf : ∀ x : ℝ, x ≠ 0 → (opb b e).f x = cis (φ x) := fun x hx => by
    have h := hφ.eq x hx
    rw [zero_add] at h
    exact OnePoint.coe_injective h
  refine ⟨φ, hφ, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hφ.pos x hx
    exact (side_right hz hm' hb.1 hw hx ⟨h1.1, h1.2.trans he.2⟩ (hf x hx.ne')).2
  · have h1 := hφ.neg x hx
    exact (side_left hz hm' hb.1 hw hx ⟨he.1.trans h1.1, h1.2⟩ (hf x hx.ne)).2

/-- All marks lie on the side `s` of the pole `g`, and `m` is the last one. -/
structure FarM (b : CircleWord) (s : Side) (g m : ℝ) : Prop where
  mem : ∃ i, b.gap i = m
  last : ∀ i, s.sign * b.gap i ≤ s.sign * m
  lt : s.sign * m < s.sign * g

/-- The path comes at the time `T` to the angle `ψ`, at the last mark or beyond it. -/
structure Lands (r : Radial) (s : Side) (g m ψ : ℝ) (T : ℝ≥0) : Prop where
  ge : s.sign * m ≤ s.sign * ψ
  lt : s.sign * ψ < s.sign * g
  mem : ψ ∈ Ioo 0 (2 * π)
  tip : r.tip T = cis ψ
  fresh : m ≠ ψ → ∃ η, s.sign * η < s.sign * ψ ∧ ∀ v < T, ∀ φ ∈ Ioo 0 (2 * π), s.sign * φ < s.sign * g → r.tip v = cis φ → s.sign * φ ≤ s.sign * η

/-- What is used of the chord. -/
structure Cho (K : ℝ) (w : Word) (N : Set ℝ) (Z : Set ℝ) (C : Curve) : Prop where
  heavy : ∀ s : Side, ∀ x ∈ w.sites s, 0 < s.sign * x → crit K < w.cum s |x| → realPt x ∉ C.trace
  light : ∀ s : Side, ∀ x ∈ Z, 0 < s.sign * x → (∀ x' ∈ w.sites s, s.sign * x' < s.sign * x) → w.cum s |x| ≤ crit K → realPt x ∈ C.trace
  order : ∀ (s : Side) (x z t : ℝ), 0 < s.sign * z → s.sign * z < s.sign * x → t ∈ unitInterval → C.run t = realPt x → realPt z ∈ C.trace →
    ∃ t' ∈ Ico 0 t, C.run t' = realPt z
  jump : ∀ s t x, C.skips s t x → x ∉ w.marks → x ∉ N

theorem countable_sites (w : Word) (s : Side) : (w.sites s).Countable := by
  have h : w.sites s ⊆ range fun i : Fin (w.atSide s).length => ((w.atSide s).get i).1 := by
    rintro x ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
    exact ⟨i, congrArg Prod.fst hi⟩
  exact (countable_range _).mono h

theorem ae_cho {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) {N : Set ℝ} (hN : volume N = 0) {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᵐ C ∂chordal K w, Cho K w N Z C := by
  have hK0 : 0 < K := by linarith
  have hS : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have h1 : ∀ᵐ C ∂chordal K w, ∀ s : Side, ∀ x ∈ w.sites s, 0 < s.sign * x → crit K < w.cum s |x| → realPt x ∉ C.trace := by
    refine ae_all_iff.2 fun s => (ae_ball_iff (countable_sites w s)).2 fun x hx => ?_
    by_cases h : 0 < s.sign * x ∧ crit K < w.cum s |x|
    · filter_upwards [no_mark hK0 hw s h.1 hx h.2] with C hC _ _ using hC
    · exact ae_of_all _ fun C a b => absurd ⟨a, b⟩ h
  have h2 : ∀ᵐ C ∂chordal K w, ∀ s : Side, ∀ x ∈ Z, 0 < s.sign * x → (∀ x' ∈ w.sites s, s.sign * x' < s.sign * x) → w.cum s |x| ≤ crit K →
      realPt x ∈ C.trace := by
    refine ae_all_iff.2 fun s => (ae_ball_iff hZ).2 fun x hx => ?_
    by_cases h : 0 < s.sign * x ∧ (∀ x' ∈ w.sites s, s.sign * x' < s.sign * x) ∧ w.cum s |x| ≤ crit K
    · filter_upwards [vis_beyond hK hw s h.1 h.2.1 h.2.2] with C hC _ _ _ using hC
    · exact ae_of_all _ fun C a b c => absurd ⟨a, b, c⟩ h
  filter_upwards [h1, h2, ae_order hK0 hw, N61_1.ae_jump_null hK0 hw N hN] with C a b c d
  exact ⟨a, b, c, d⟩

end IGBlueprint.Lib.N72_5Fin
