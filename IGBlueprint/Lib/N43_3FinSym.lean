import IGBlueprint.Lib.N43_3FinSame
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N6_5FinRev
import IGBlueprint.Lib.N3_2

/-!
# Node 43.3: the four symmetries of the half-plane

The identity, the mirror, `antiExchange` and `exchange` are isometric involutions of the sphere which preserve the half-plane and
act on the real points. `Symm` collects what the assembly uses, and `restore_sym` gives it for `restore`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

/-- A symmetry `ρ` of the sphere, which acts by `r` on the real points and by `τ` on the two rays. -/
structure Symm (ρ : SphereMap) (r : ℝ → ℝ) (τ : Side → Side) : Prop where
  iso : N1_1.Iso ρ
  invol : ∀ p, ρ (ρ p) = p
  hmap : ∀ p ∈ half, ρ p ∈ half
  real : ∀ y : ℝ, y ≠ 0 → ρ (realPt y) = realPt (r y)
  side : ∀ s : Side, ∀ y ∈ s.ray, r y ∈ (τ s).ray
  back : ∀ y : ℝ, y ≠ 0 → r (r y) = y
  atPole : ρ pole = pole ∨ ρ pole = pt 0
  atZero : ρ (pt 0) = pole ∨ ρ (pt 0) = pt 0

theorem ne_of_ray {s : Side} {y : ℝ} (h : y ∈ s.ray) : y ≠ 0 := by
  rintro rfl
  have h' : 0 < s.sign * 0 := h
  simp at h'

theorem inv_side {s : Side} {y : ℝ} (h : y ∈ s.ray) : y⁻¹ ∈ s.ray := by
  have := opp_ray (inv_ray h)
  rw [neg_neg] at this
  cases s <;> exact this

theorem sym_id : Symm id (fun y => y) id :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, .inl rfl, .inr rfl⟩

theorem mirror_realPt (y : ℝ) : mirror (realPt y) = realPt (-y) := by
  show pt (-star (y : ℂ)) = pt ((-y : ℝ) : ℂ)
  congr 1
  rw [show star (y : ℂ) = (starRingEnd ℂ) (y : ℂ) from rfl, Complex.conj_ofReal]; push_cast; rfl

theorem mirror_zero : mirror (pt 0) = pt 0 := by
  rw [N1_1.mirror_pt]; simp

theorem exchange_realPt {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  show exchange (pt (t : ℂ)) = pt ((-t⁻¹ : ℝ) : ℂ)
  rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 ht)]
  push_cast
  rfl

theorem sym_mirror : Symm mirror (fun y => -y) Side.opp where
  iso := N1_1.iso_mirror
  invol := N1_1.mirror_mirror
  hmap p := (N5_4.mirror_mem_half_iff p).2
  real y _ := mirror_realPt y
  side _ _ h := opp_ray h
  back y _ := neg_neg y
  atPole := .inl rfl
  atZero := .inr mirror_zero

theorem sym_exchange : Symm exchange (fun y => -y⁻¹) Side.opp where
  iso := N6_3.iso_exchange
  invol := N3_2.exchange_exchange
  hmap := N17_2Raw.mapsTo_exchange_half
  real _ h := exchange_realPt h
  side _ _ h := inv_ray h
  back y _ := by rw [inv_neg, neg_neg, inv_inv]
  atPole := .inr N6_3.exchange_pole
  atZero := .inl N6_3.exchange_zero

theorem anti_eq (p : Sph) : antiExchange p = mirror (exchange p) := rfl

theorem sym_anti : Symm antiExchange (fun y => y⁻¹) id where
  iso x y := (N1_1.iso_mirror _ _).trans (N6_3.iso_exchange x y)
  invol p := by
    rw [anti_eq, anti_eq, N6_5Fin.mirror_exchange, N1_1.mirror_mirror, N3_2.exchange_exchange]
  hmap p h := (N5_4.mirror_mem_half_iff _).2 (N17_2Raw.mapsTo_exchange_half h)
  real y h := by rw [anti_eq, exchange_realPt h, mirror_realPt, neg_neg]
  side _ _ h := inv_side h
  back y _ := inv_inv y
  atPole := .inr (by rw [anti_eq, N6_3.exchange_pole, mirror_zero])
  atZero := .inl (by rw [anti_eq, N6_3.exchange_zero]; rfl)

theorem mirror_anti (p : Sph) : mirror (antiExchange p) = exchange p := N1_1.mirror_mirror _

namespace Symm

variable {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (h : Symm ρ r τ)
include h

theorem inj : Function.Injective ρ := fun x y e => by rw [← h.invol x, e, h.invol]

theorem run (c : Curve) (t : ℝ) : (c.map ρ).run t = ρ (c.run t) := by rw [N1_1.map_eq_cmap h.iso, N1_3.run_cmap]

theorem start (c : Curve) : (c.map ρ).start = ρ c.start := h.run c 0
theorem finish (c : Curve) : (c.map ρ).finish = ρ c.finish := h.run c 1

theorem trace (c : Curve) : (c.map ρ).trace = ρ '' c.trace := by
  unfold Curve.trace
  rw [image_image]
  exact image_congr fun t _ => h.run c t

theorem openTrace (c : Curve) : (c.map ρ).openTrace = ρ '' c.openTrace := by
  unfold Curve.openTrace
  rw [image_image]
  exact image_congr fun t _ => h.run c t

theorem simple {c : Curve} (hc : c.Simple) : (c.map ρ).Simple := fun t ht u hu e => by
  rw [h.run, h.run] at e
  exact hc ht hu (h.inj e)

theorem map_map (c : Curve) : (c.map ρ).map ρ = c := by
  rw [N1_1.map_eq_cmap h.iso, N1_1.map_eq_cmap h.iso, N1_1.cmap_invol h.iso h.invol]

theorem nz {y : ℝ} (hy : y ≠ 0) : r y ≠ 0 := by
  obtain ⟨s, hs⟩ := side_of hy
  exact ne_of_ray (h.side s y hs)

/-- Joins and symmetries commute. -/
theorem join {a b : Curve} (hab : a.finish = b.start) : (a.join b).map ρ = (a.map ρ).join (b.map ρ) := by
  have hf : ContinuousOn ρ univ := h.iso.continuous.continuousOn
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  rw [WindSwap.join_eq hab, N17_2Chart.map_ofRaw hK (fun _ => mem_univ _) hf, N17_2Chart.map_eq hK (subset_univ _) hf,
    N17_2Chart.map_eq hK (subset_univ _) hf]
  refine (N8_2Fin.join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_).symm
  · show ρ (a.rep 1) = ρ (b.rep 0)
    rw [← N1_2.run_eq_rep a 1, ← N1_2.run_eq_rep b 0]
    exact congrArg ρ hab
  · have hm : 2 * (u : ℝ) ∈ unitInterval := ⟨by linarith [u.2.1], by linarith⟩
    show ρ _ = ρ _
    rw [N7_3Fin.pj_apply, if_pos hu, projIcc_of_mem _ hm, ← N1_2.run_eq_rep a ⟨_, hm⟩]
  · have hm : 2 * (u : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [u.2.2]⟩
    show ρ _ = ρ _
    rw [N7_3Fin.pj_apply, projIcc_of_mem _ hm, ← N1_2.run_eq_rep b ⟨_, hm⟩]
    split_ifs with h'
    · have h2 : (u : ℝ) = 1 / 2 := le_antisymm h' hu
      show ρ (a.run (2 * (u : ℝ))) = ρ (b.run (2 * (u : ℝ) - 1))
      rw [h2]
      norm_num
      exact congrArg ρ hab
    · rfl

end Symm

/-- Two symmetries one after the other. -/
theorem map_comp {ρ ρ' : SphereMap} (h : N1_1.Iso ρ) (h' : N1_1.Iso ρ') (c : Curve) : (c.map ρ).map ρ' = c.map (ρ' ∘ ρ) :=
  N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _) h.continuous.continuousOn
    (mapsTo_univ _ _) h'.continuous.continuousOn

theorem join_start {a b : Curve} (hab : a.finish = b.start) : (a.join b).start = a.start := by
  rw [WindSwap.join_eq hab, N4_3Rep.start_ofRaw, N7_3Fin.pj_apply, if_pos (by norm_num)]
  show a.run (2 * (0 : ℝ)) = a.run 0
  rw [mul_zero]

theorem join_finish {a b : Curve} (hab : a.finish = b.start) : (a.join b).finish = b.finish := by
  rw [WindSwap.join_eq hab, N4_3Rep.finish_ofRaw, N7_3Fin.pj_apply, if_neg (by norm_num)]
  show b.run (2 * (1 : ℝ) - 1) = b.run 1
  norm_num

end IGBlueprint.Lib.N43_3Fin
