import IGBlueprint.Lib.N11_4TgbTxt
import IGBlueprint.Lib.N11_4TgcLan

/-! # Facts on one alternative chord which the locality clause uses (node 11.4) -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph}
  {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x y : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {N : ℕ} {B : ℝ}

theorem dil_cancel (a : ℝ) {p q : Sph} (h : dilation (Real.exp (-a)) p = dilation (Real.exp (-a)) q) : p = q := by
  have h'' := congrArg (dilation (Real.exp a)) h
  have one : ∀ p : Sph, dilation 1 p = p := fun p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show ((((1 : ℝ) : ℂ) * v : ℂ) : Sph) = (v : Sph)
      rw [Complex.ofReal_one, one_mul]
  rwa [dilation_dilation, dilation_dilation, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one, one] at h''

/-- The alternative chord is good, with the tip of the chord and the other end, each seen from one point only. -/
structure AltFacts (J₁ : Junction) (a : ChordData) (x : MidChord) : Prop where
  good : a.good
  launch : a.launch = x.d.launch
  goal : a.goal = J₁.e.turn (pt 0)
  tip_one : Sees a a.launch (pt 0)
  goal_one : Sees a a.goal pole

theorem alt_facts (S : N11_4Tgb.NearSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x)
    (w : TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x)) : AltFacts J₁ (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x := by
  have hn := S.normal x ok hx
  have g := (S.done x ok hx).geom
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀)
    (R := R (trim J₀ J₁ κ x)) ok hn
  refine ⟨(farAlt_good (J₀ := J₀) (x₀ := x₀) (R := R (trim J₀ J₁ κ x)) hn (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1) w.ready).1, hsg.1, hsg.2,
    fun u hu h => ?_, fun u hu h => ?_⟩
  · have e : Φ (trim J₀ J₁ κ x) u = Φ (trim J₀ J₁ κ x) (pt 0) := dil_cancel _ h
    exact fibre_unique_of_local hn.1 (trimU_subset J₀ J₁ κ x₀ _ _) g.tip hu zero_mem_closure_half (e.trans hn.2.1) hn.2.1
  · have e : Φ (trim J₀ J₁ κ x) u = Φ (trim J₀ J₁ κ x) pole := dil_cancel _ h
    exact fibre_unique_of_local hn.1 (trimU_subset J₀ J₁ κ x₀ _ _) g.other hu pole_mem_closure_half (e.trans hn.2.2.2) hn.2.2.2

/-- The readings are those of `farG`, off finitely many points. -/
theorem alt_cum {z : MidRec} (w : TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ z) :
    ∃ F : Finset ℝ, ∀ s r, 0 ≤ r → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).w.cum s r := by
  obtain ⟨w', ⟨F, hF⟩, hlen, -⟩ := w.word
  exact ⟨F, fun s r hr hrF => (hF s r hr hrF).trans (farAlt_cum (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (r₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) _ w' hlen F hF s hr).symm⟩

theorem sign_abs {s : Side} {x : ℝ} (hx : x ∈ s.ray) : s.sign * |x| = x := by
  cases s
  · have hx : x < 0 := by simpa [Side.ray, Side.sign] using hx
    rw [abs_of_neg hx]; simp [Side.sign]
  · have hx : 0 < x := by simpa [Side.ray, Side.sign] using hx
    rw [abs_of_pos hx]; simp [Side.sign]

/-- The weight at an image point. -/
def atP (J₀ J₁ : Junction) (κ : Shape) (ρ : Side → Sph → ℝ) (r₀ r₁ : Side → ℝ) (z : MidRec) (s : Side) (p : Sph) : ℝ :=
  open Classical in
  if p ∈ farWin J₁ z then r₁ s
  else if p ∈ nearWin J₀ κ z then
    if p ∉ movedCross J₀ κ z then r₀ s else if p ∈ ⋃ t, (z.2.1 t).trace then r₀ s else 0
  else if p ∈ ⋃ t, (z.2.1 t).trace then ρ s p else 0

theorem farG_at (z : MidRec) (s : Side) (r : ℝ) : farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = atP J₀ J₁ κ ρ r₀ r₁ z s (midF J₁ κ Φ z (realPt (s.sign * r))) := rfl

/-- **The weight depends on the image point only**, and on the trimmed flanks there. -/
theorem farG_congr {z z' : MidRec} (h1 : z.1 = z'.1) (h2 : z.2.2 = z'.2.2) {s : Side} {u v : ℝ} (hu : u ∈ s.ray) (hv : v ∈ s.ray)
    (e : midF J₁ κ Φ z' (realPt v) = midF J₁ κ Φ z (realPt u))
    (h : midF J₁ κ Φ z (realPt u) ∈ farWin J₁ z ∨ (midF J₁ κ Φ z (realPt u) ∈ (⋃ t, (z.2.1 t).trace) ↔ midF J₁ κ Φ z (realPt u) ∈ ⋃ t, (z'.2.1 t).trace)) :
    farG J₀ J₁ κ ρ r₀ r₁ Φ z s |u| = farG J₀ J₁ κ ρ r₀ r₁ Φ z' s |v| := by
  have w1 : farWin J₁ z' = farWin J₁ z := by unfold farWin; rw [h1]
  have w2 : nearWin J₀ κ z' = nearWin J₀ κ z := by unfold nearWin; rw [h1]
  have w3 : movedCross J₀ κ z' = movedCross J₀ κ z := by unfold movedCross; rw [h1, h2]
  rw [farG_at, farG_at, sign_abs hu, sign_abs hv, e]
  unfold atP
  rw [w1, w2, w3]
  rcases h with h | h
  · rw [ite_eq_left h, ite_eq_left h]
  · by_cases k : midF J₁ κ Φ z (realPt u) ∈ ⋃ t, (z.2.1 t).trace
    · rw [ite_eq_left k, ite_eq_left k, ite_eq_left (h.1 k), ite_eq_left (h.1 k)]
    · rw [ite_eq_right k, ite_eq_right k, ite_eq_right fun l => k (h.2 l), ite_eq_right fun l => k (h.2 l)]

end IGBlueprint.Lib.N11_4Tgc
