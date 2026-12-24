import IGBlueprint.Lib.N72_7FinKanStp
import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N47_2FinTipCon

/-!
# Node 72.7, `AngleStep`: the first states, and strands with the same path

`wq_ini`: the turned words of the first states are related. `lk_ini`: the first states are related. `same_of_reg`: two regular strands with the same path have the same
driver, trace and lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kan

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {v v' : Word} {A A' : Stage}

/-- In the word of steps only the first marks depend on the angle. -/
theorem word_form (b : Steps) (k : ℝ) : ∃ (x y : ℝ) (L R : Marks), ∀ θ, b.word k 0 θ = ⟨(0, x - θ * chi k / lam k) :: L, (0, y + θ * chi k / lam k) :: R⟩ := by
  refine ⟨-(InteractingSLE.PiecewiseConstantBoundaryData.leftLim b.value 0) / lam k - 1, InteractingSLE.PiecewiseConstantBoundaryData.rightLim b.value 0 / lam k - 1,
    List.ofFn fun i => (InteractingSLE.flowLineXL b.value b.changes 0 (Fin.succ i), InteractingSLE.flowLineRhoL k b.value b.changes 0 0 (Fin.succ i)),
    List.ofFn fun i => (InteractingSLE.flowLineXR b.value b.changes 0 (Fin.succ i), InteractingSLE.flowLineRhoR k b.value b.changes 0 0 (Fin.succ i)), fun θ => ?_⟩
  refine congrArg₂ Word.mk (List.ofFn_succ.trans (congrArg₂ List.cons (Prod.ext rfl ?_) rfl)) (List.ofFn_succ.trans (congrArg₂ List.cons (Prod.ext rfl ?_) rfl))
  · show -(_ + θ * chi k) / lam k - 1 = _
    ring
  · show (_ + θ * chi k) / lam k - 1 = _
    ring

theorem wq_angle (b : Steps) (k : ℝ) {θ φ θ' φ' : ℝ} (h : θ + φ = θ' + φ') : Wq (turnW k (b.word k 0 θ) φ) (turnW k (b.word k 0 θ') φ') := by
  obtain ⟨x, y, L, R, e⟩ := word_form b k
  have hφ : φ = θ' + φ' - θ := by linarith
  rw [e, e, hφ]
  refine ⟨fun s => by cases s <;> rfl, fun s f => ?_⟩
  cases s
  · show f 0 * -((θ' + φ' - θ) * chi k / lam k) + (f 0 * (x - θ * chi k / lam k) + (L.map fun m => f m.1 * m.2).sum) =
      f 0 * -(φ' * chi k / lam k) + (f 0 * (x - θ' * chi k / lam k) + (L.map fun m => f m.1 * m.2).sum)
    ring
  · show f 0 * ((θ' + φ' - θ) * chi k / lam k) + (f 0 * (y + θ * chi k / lam k) + (R.map fun m => f m.1 * m.2).sum) =
      f 0 * (φ' * chi k / lam k) + (f 0 * (y + θ' * chi k / lam k) + (R.map fun m => f m.1 * m.2).sum)
    ring

theorem wq_ini {b : Steps} (hb : b.valid) (k a φ : ℝ) : Wq (turnW k (b.word k 0 0) φ) (turnW k ((b.withHeight (a * chi k)).word k 0 0) (φ - a)) := by
  have h1 := N43_4Fin.word_height hb k (-a)
  rw [neg_mul, neg_neg] at h1
  rw [← h1]
  exact wq_angle _ k (by ring)

/-- **The first states.** -/
theorem lk_ini {b : Steps} (hb : b.valid) (k a : ℝ) (h : HField) :
    Lk k a (Outward.initial k b h) (Outward.initial k (b.withHeight (a * chi k)) (shift h (a * chi k))) := by
  refine ⟨rfl, rfl, rfl, (conf_shift 0).pull_shift continuousOn_const _ _, rfl, rfl, fun _ φ => ?_⟩
  have h1 := wq_ini hb k a φ
  show Wq (turnW k (b.word k 0 0) (φ - 0)) (turnW k ((b.withHeight (a * chi k)).word k 0 0) (φ - a - 0))
  rwa [sub_zero, sub_zero]

/-- **Two regular strands with the same path.** -/
theorem same_of_reg (h : Reg v A) (h' : Reg v' A') (h0 : 0 < A.life) (he : A.path = A'.path) : N8_3Fin.Same A A' := by
  obtain ⟨hl, h1⟩ := N4_5CapacityRead.life_eta_eq_of_path_eq h.gen h'.gen (h.inj.mono fun t ht => (le_of_lt ht : (t : ℝ≥0∞) ≤ _))
    (h'.inj.mono fun t ht => (le_of_lt ht : (t : ℝ≥0∞) ≤ _)) h.fr.1 h'.fr.1 h.zero h'.zero he
  have h2 := N4_5CapacityRead.driver_eq_before_end h.gen h'.gen h.fr.1 h'.fr.1 h.zero h'.zero hl h1
  have hη : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ A.life → A.η t = A'.η t := fun t ht => by
    rcases ht.lt_or_eq with h3 | h3
    · exact h1 h3
    · have ht0 : 0 < t := by rw [← h3] at h0; exact_mod_cast h0
      refine Complex.ext (eq_upto (Complex.continuous_re.comp h.cont) (Complex.continuous_re.comp h'.cont) (fun s hs => ?_) ht0 ht)
        (eq_upto (Complex.continuous_im.comp h.cont) (Complex.continuous_im.comp h'.cont) (fun s hs => ?_) ht0 ht)
      · exact congrArg Complex.re (h1 hs)
      · exact congrArg Complex.im (h1 hs)
  have hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ A.life → A.W t = A'.W t := fun t ht => by
    rcases ht.lt_or_eq with h3 | h3
    · exact h2 h3
    · exact eq_upto h.fr.1 h'.fr.1 (fun s hs => h2 hs) (by rw [← h3] at h0; exact_mod_cast h0) ht
  have hT : ∀ t : ℝ≥0, A.life ≤ (t : ℝ≥0∞) → ((A.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ A.life := fun t ht =>
    (ENNReal.coe_toNNReal fun e => ENNReal.coe_ne_top (top_le_iff.1 (e ▸ ht))).le
  refine ⟨hl, funext fun t => ?_, funext fun t => ?_⟩ <;> rcases le_total (t : ℝ≥0∞) A.life with ht | ht
  · exact hη t ht
  · rw [h.gen.2.2.1 t ht, h'.gen.2.2.1 t (hl ▸ ht), ← hl]; exact hη _ (hT t ht)
  · exact hW t ht
  · rw [(h.fr.2.2.2 t ht).1, (h'.fr.2.2.2 t (hl ▸ ht)).1, ← hl]; exact hW _ (hT t ht)

/-- The path as a measurable function of the strand. -/
def rp (A : Stage) : Curve := Curve.ofRaw (PathMeasurable.raw A)

theorem rp_eq (h : Reg v A) : rp A = A.path := (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.gen)).symm

theorem rp_same (h : N8_3Fin.Same A A') : rp A = rp A' := by
  obtain ⟨⟨W, V, l⟩, η⟩ := A
  obtain ⟨⟨W', V', l'⟩, η'⟩ := A'
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  have h2 : (⟨⟨W, V, l⟩, η⟩ : Stage) ∈ PathMeasurable.good ↔ (⟨⟨W, V', l⟩, η⟩ : Stage) ∈ PathMeasurable.good := Iff.rfl
  refine congrArg Curve.ofRaw ?_
  ext u
  rw [PathMeasurable.raw_apply, PathMeasurable.raw_apply]
  by_cases h3 : (⟨⟨W, V, l⟩, η⟩ : Stage) ∈ PathMeasurable.good
  · rw [ite_eq_left h3, ite_eq_left (h2.1 h3)]; rfl
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.2 h4)]

end IGBlueprint.Lib.N72_7Fin.Kan
