import IGBlueprint.Lib.N78_MzvFlk
import IGBlueprint.Lib.N78_MzvMap
import IGBlueprint.Lib.N78_MzhCht
import IGBlueprint.Lib.N78_MzoStp

/-!
# Node 78.1, `RayFarStep`, 3: the values of a landed ray, seen from an inner wall

`link`: at a point of a run of `φ = F ∘ μ` on the side `d` the mean, corrected with the argument of `F`, has the value of the flank `d`. `far_of`: with the order of the images under `μ` of the
wall point and of the point of the run (`N78_Mvp.turn`) this gives `N78_Mzo.FarOff`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzv

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times bk_sub)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm)
open IGBlueprint.Lib.N78_Mvr
open IGBlueprint.Lib.N78_Mva (bar)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r k θ s t : ℝ} {m : ℂ → ℝ} {d : Side} {j : ℤ} {φ μ : ℂ → ℂ} {ρ : ℝ → ℝ}

/-- Two readings of one point in the cover differ by whole turns. -/
theorem exp_eq {e : PlaneRay} {q : ℝ} (he : Fine e) {y y' : ℂ} (hy : y ∈ QH) (hy' : y' ∈ QH) (h : cexp (Psi e q y) = cexp (Psi e q y')) :
    cexp (I * y) = cexp (I * y') := by
  have h1 := inv_exp he.gen (vis_of_pos he.gen q (show 0 < y.im from hy))
  have h2 := inv_exp he.gen (vis_of_pos he.gen q (show 0 < y'.im from hy'))
  rw [h, ← h2] at h1
  exact OnePoint.coe_injective ((gen_disk he.gen q).1.1.2.2.1.injOn ⟨_, exp_mem_D hy, rfl⟩ ⟨_, exp_mem_D hy', rfl⟩ h1)

theorem arg_exp (y : ℂ) : ArgOf y.re (cexp (I * y)) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- **The value at a point of a run.** -/
theorem link (h : Hyd z γ c x l r) (hS : Sit k θ z γ (H \ c.finiteTrace) m) (hj : (Passage.ray hWin z γ k θ).terminalIndex x j)
    (hμ : MapsTo μ H H) (hμc : ContinuousOn μ H) (he : ∀ u ∈ H, hf c (μ u) = φ u) (hφ : Cht z γ φ s t) (hT : Tm z γ φ d s t ρ) {x₁ p : ℝ} (hx : x₁ ∈ Ioo s t)
    (hp : p ∈ Ioo l r) (hl : Tendsto μ (𝓝[H] (x₁ : ℂ)) (𝓝[H] (p : ℂ))) :
    Tendsto (fun u => m (φ u) - chi k * c.hydroArg (μ u)) (𝓝[H] (x₁ : ℂ)) (𝓝 (vl k θ d (-j + d.select 0 1))) := by
  obtain ⟨q, e, a, b, gL, ζ, Z, hq, hq0, hF, hR, hO, hpab, hf', key⟩ := flank h hS hj hp (hT.mem x₁ hx)
  have hO' : Out z γ φ q := fun u hu => by rw [← he u hu]; exact hO _ (hμ hu)
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times hF q
  obtain ⟨a', b', gL', ζ', Z', hab', -, hf2, hb', -⟩ := bank_at hF hR hφ hO' hT hx hq0 ⟨hT1, hT2, hT3⟩
  obtain ⟨i, hi⟩ := arg_const (S := QH) N29_7Fin.convex_H.isPreconnected (x := fun u => (ζ (μ u)).re) (y := fun u => (ζ' u).re) (z := fun u => cexp (I * ζ' u))
    (Complex.continuous_re.comp_continuousOn (hf'.zd.continuousOn.comp hμc hμ)) (Complex.continuous_re.comp_continuousOn hf2.zd.continuousOn)
    (fun u hu => by
      have h1 : cexp (I * ζ (μ u)) = cexp (I * ζ' u) := exp_eq hF (hf'.zm (hμ hu)) (hf2.zm hu) (by
        rw [hf'.eq _ (hμ hu), hf'.ge _ (hμ hu), hf2.eq u hu, hf2.ge u hu, he u hu])
      simp only [← h1]; exact arg_exp _) fun u _ => arg_exp _
  have := real_ne x₁
  have l1 := (Complex.continuous_re.tendsto _).comp ((hf'.edge.lim p hpab).comp hl)
  have l2 := ((Complex.continuous_re.tendsto _).comp (hf2.edge.lim x₁ hab')).add_const ((i : ℝ) * (2 * π))
  have h3 : Z p = Z' x₁ + i * (2 * π) := by
    simpa using tendsto_nhds_unique (l1.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using hi u hu)) l2
  have h4 := key d (-i) (by rw [h3]; push_cast; rw [show Z' x₁ + i * (2 * π) + 2 * π * -(i : ℝ) = Z' x₁ by ring]; exact hb' x₁ hab')
  refine (h4.comp hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, he u hu]

/-- The corners with the two outer flanks. -/
structure Cor (z : ℂ) (γ : Ray) (c : Curve) (x l r : ℝ) : Prop extends Hyd z γ c x l r where
  left : BijOn (fun v : ℝ => (hf c v).re) (Iio l) (Iio x)
  right : BijOn (fun v : ℝ => (hf c v).re) (Ioi r) (Ioi x)

/-- The points over an inner wall point. -/
theorem Cor.side (h : Cor z γ c x l r) {v y : ℝ} (hv : hf c v = y) : (y < x → v < l) ∧ (x < y → r < v) := by
  have hne : ∀ y : ℝ, hf c v = y → v ∉ Ioo l r := fun y hv hh => by
    have h1 := h.inner v hh
    rw [hv] at h1; simp at h1
  have h2 := hne y hv
  have hre : (hf c v).re = y := by rw [hv]; simp
  have hl : v < l → y < x := fun h3 => hre ▸ h.left.mapsTo h3
  have hr : r < v → x < y := fun h3 => hre ▸ h.right.mapsTo h3
  have h4 : v = l ∨ v = r → y = x := fun h3 => by
    have h5 := (h.tip_iff v).2 h3
    rw [hv] at h5; exact_mod_cast h5
  constructor
  · intro h3
    by_contra h5
    rcases (not_lt.1 h5).eq_or_lt with h6 | h6
    · exact h3.ne (h4 (.inl h6.symm))
    · rcases lt_trichotomy v r with h7 | h7 | h7
      · exact h2 ⟨h6, h7⟩
      · exact h3.ne (h4 (.inr h7))
      · exact lt_asymm h3 (hr h7)
  · intro h3
    by_contra h5
    rcases (not_lt.1 h5).eq_or_lt with h6 | h6
    · exact h3.ne' (h4 (.inr h6))
    · rcases lt_trichotomy v l with h7 | h7 | h7
      · exact lt_asymm h3 (hl h7)
      · exact h3.ne' (h4 (.inl h7))
      · exact h2 ⟨h7, h6⟩

/-- Next to a real value away from the landing point the half plane is in the exterior. -/
theorem Cor.cover (h : Cor z γ c x l r) {y : ℝ} (hy : y ≠ x) : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∈ ext c := by
  have hmH : MapsTo (hf c) H H := fun w hw => (h.bij.mapsTo hw).1
  have go : ∀ {v u u' : ℝ}, v ∈ Ioo u u' → (∀ w ∈ Ioo u u', w < l ∨ r < w) → (hf c v).re = y → ∀ᶠ w in 𝓝[H] (y : ℂ), w ∈ ext c := by
    intro v u u' hv ho e
    obtain ⟨n, hn⟩ := N78_Mzh.wall_facts h.near.diff hmH h.near.inj h.lift.1 (hv.1.trans hv.2) (cht_hf h.toHyd u u').cont
      fun w hw => N62_1Fin.out_im h.toHyd (ho w hw)
    have h1 := (hn v hv).cov
    rw [e, h.bij.image_eq] at h1
    exact h1
  rcases lt_or_gt_of_ne hy with h1 | h1
  · obtain ⟨v, hv, e⟩ := h.left.surjOn h1
    have hv : v < l := hv
    exact go (u := v - 1) (u' := l) ⟨by linarith, hv⟩ (fun w hw => .inl hw.2) e
  · obtain ⟨v, hv, e⟩ := h.right.surjOn h1
    have hv : r < v := hv
    exact go (u := r) (u' := v + 1) ⟨hv, by linarith⟩ (fun w hw => .inr hw.1) e

end IGBlueprint.Lib.N78_Mzv
