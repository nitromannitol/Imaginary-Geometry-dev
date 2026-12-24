import IGBlueprint.Lib.N11_4SheLvl
import IGBlueprint.Lib.N11_4SsaPth

/-! # Node 11.4, the middle of a walk, `IdleStep`: the path along the flank

`leg_seg`: all legs are parts of one path. `way_facts`: a walk which only follows the flank is one leg: traces and ends of its pieces. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4She
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {φ : SphereMap} {t : Side}

/-- The whole flank with a parameter in the unit interval. -/
def big (t : Side) (φ : SphereMap) (R : ℝ) (s : ℝ) : Sph := fp t φ (R * s)

theorem big_cont (hφ : ContinuousOn φ (closure half)) (R : ℝ) : ContinuousOn (big t φ R) I :=
  ((fp_cont hφ t).comp (continuous_const.mul continuous_id)).continuousOn

theorem leg_seg (hφ : ContinuousOn φ (closure half)) (R a b : ℝ) : leg t φ (R * a) (R * b) = seg (big t φ R) a b := by
  let p : RawCurve := ⟨fun s => realPt (t.sign * (R * a) + s * (t.sign * (R * b) - t.sign * (R * a))),
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩
  have h1 : linePiece (t.sign * (R * a)) (t.sign * (R * b)) = Curve.ofRaw p := N17_2Chart.ofFun_eq fun _ => rfl
  unfold leg
  rw [h1, N17_2Chart.map_ofRaw isClosed_closure.isCompact (fun _ => N7_3Fin.realPt_mem _) hφ]
  symm
  refine N17_2Chart.ofFun_eq fun u => ?_
  show φ (realPt _) = φ (realPt _)
  congr 2; ring

/-- The pieces of a walk which only follows the flank. -/
theorem way_facts (G : Geo Φ) (hφ : ContinuousOn φ (closure half)) (hi : Function.Injective (fp t φ)) {r₀ ρ r₁ : ℝ} (h0 : 0 ≤ r₀) (h1 : r₀ < ρ)
    (h2 : ρ < r₁) (hW : fp t φ r₀ ∈ Φ.W Φ.a) (hf : ∀ q, 0 ≤ q → q < r₀ → fp t φ q ∉ Φ.W Φ.a) :
    let u := Φ.front (leg t φ 0 r₀)
    let c := way u (leg t φ r₀ r₁)
    c.trace = fp t φ '' Icc 0 r₁ ∧ c.start = fp t φ 0 ∧ (c.through {fp t φ ρ}).trace = fp t φ '' Icc 0 ρ ∧ u.1.finish = fp t φ r₀ := by
  intro u c
  have R0 : 0 < r₁ := h0.trans_lt (h1.trans h2)
  have cF := big_cont (t := t) hφ r₁
  have back : ∀ r : ℝ, r₁ * (r / r₁) = r := fun r => mul_div_cancel₀ _ R0.ne'
  have val : ∀ r : ℝ, big t φ r₁ (r / r₁) = fp t φ r := fun r => by unfold big; rw [back]
  have mem : ∀ r : ℝ, 0 ≤ r → r ≤ r₁ → r / r₁ ∈ I := fun r a b => ⟨div_nonneg a R0.le, (div_le_one R0).2 b⟩
  have m0 := mem r₀ h0 (h1.trans h2).le
  have mρ := mem ρ (h0.trans h1.le) h2.le
  have one : r₁ / r₁ = 1 := div_self R0.ne'
  have e0 : leg t φ 0 r₀ = seg (big t φ r₁) 0 (r₀ / r₁) := by rw [← leg_seg hφ, back, mul_zero]
  have e1 : leg t φ r₀ r₁ = seg (big t φ r₁) (r₀ / r₁) 1 := by rw [← leg_seg hφ, back, mul_one]
  have ep : Φ.path (leg t φ 0 r₀) = leg t φ 0 r₀ := by
    rw [e0]
    refine hit_up cF I0 m0 ⟨m0.1, le_rfl⟩ (G.W_closed _) (fun s hs hs0 hs1 => hf _ (mul_nonneg R0.le hs0) ?_) (by rw [val]; exact hW)
    have := mul_lt_mul_of_pos_left hs1 R0
    rwa [back] at this
  obtain ⟨σ, τ, C⟩ := N11_4Ssa.cut_front G (rfl : Φ.front (leg t φ 0 r₀) = u)
  have ej : u.2.join u.1 = seg (big t φ r₁) 0 (r₀ / r₁) := by rw [C.head, ← C.path, ep, e0]
  have ec : c = seg (big t φ r₁) 0 1 := by
    show (u.2.join u.1).join (leg t φ r₀ r₁) = _
    rw [ej, e1]; exact seg_join' cF I0 I1 m0
  have im : ∀ r, 0 ≤ r → r ≤ r₁ → (seg (big t φ r₁) 0 (r / r₁)).trace = fp t φ '' Icc 0 r := fun r a b => by
    rw [← leg_seg hφ, back, mul_zero]; exact (leg_facts t hφ 0 r).2.2 a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ec]; have := im r₁ R0.le le_rfl; rwa [one] at this
  · rw [ec, (seg_ends cF I0 I1).1]; unfold big; rw [mul_zero]
  · rw [← im ρ (h0.trans h1.le) h2.le, ec]
    congr 1
    refine hit_up cF I0 I1 mρ isClosed_singleton (fun s hs _ hs1 h => ?_) (by rw [val]; rfl)
    have h3 : r₁ * s = ρ := hi h
    rw [← h3, mul_div_cancel_left₀ _ R0.ne'] at hs1
    exact lt_irrefl _ hs1
  · rw [C.fin, ← C.fin', ej, (seg_ends cF I0 m0).2, val]

end IGBlueprint.Lib.N11_4She
