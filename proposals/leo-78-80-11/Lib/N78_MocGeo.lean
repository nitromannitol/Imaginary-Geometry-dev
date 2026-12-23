import IGBlueprint.Lib.N78_MocInn
import IGBlueprint.Lib.N78_MocDef
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N62_1FinRes
import IGBlueprint.Lib.N42_1FinSkel

/-!
# Node 78.1, the continuation: the slit chart from a real point

`Fy L y = L.hydroChart ∘ translate y`, `Uy L y` its restriction to the half-plane. `off_eq`: what the seed line `L` and the image of a curve `c` leave
open is the part of `H \ L` outside the unbounded component together with the image of `H \ c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

/-- The chart of the slit from the real point `y`. -/
def Fy (L : Curve) (y : ℝ) : SphereMap := L.hydroChart ∘ translate (y : ℂ)
def Uy (L : Curve) (y : ℝ) : ℂ → ℂ := fun v => hf L (v + (y : ℂ))

/-- The bounded parts which the seed line cuts off. -/
def Dy (L : Curve) : Set ℂ := (H \ L.finiteTrace) \ ext L

theorem add_mem {v : ℂ} (y : ℝ) (hv : v ∈ H) : v + (y : ℂ) ∈ H := by
  show 0 < (v + (y : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv

variable {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit L z x e p) (y : ℝ)
include S

theorem Fy_cont : ContinuousOn (Fy L y) (closure half) :=
  S.contF.comp (N47_2Fin.turn_translate y).cont.continuousOn (N47_2Fin.turn_translate y).maps'

theorem Fy_map {c : Curve} (hc : c.trace ⊆ closure half) : (c.map (translate (y : ℂ))).map L.hydroChart = c.map (Fy L y) :=
  N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc (N47_2Fin.turn_translate y).cont.continuousOn
    (N47_2Fin.turn_translate y).maps' S.contF

theorem Fy_pt {v : ℂ} (hv : v ∈ H) : Fy L y (pt v) = pt (Uy L y v) := S.f_pt (le_of_lt (add_mem y hv))

theorem Fy_real (t : ℝ) : Fy L y (realPt t) = pt (hf L ((t + y : ℝ) : ℂ)) := by
  rw [← S.f_real]
  show L.hydroChart (pt ((t : ℂ) + (y : ℂ))) = L.hydroChart (pt ((t + y : ℝ) : ℂ))
  rw [Complex.ofReal_add]

theorem Fy_pole : Fy L y pole = pole := S.f_pole

theorem Uy_image : Uy L y '' H = ext L := by
  rw [← S.bij.image_eq]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, add_mem y hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v + ((-y : ℝ) : ℂ), add_mem (-y) hv, ?_⟩
    show hf L (v + ((-y : ℝ) : ℂ) + (y : ℂ)) = _
    rw [Complex.ofReal_neg, neg_add_cancel_right]

theorem Uy_conf : N42_1Fin.Conf (Uy L y) := by
  have h : N42_1Fin.Conf (hf L) := ⟨(N59_2Fin.conf_at S.hy).1, S.bij.injOn, fun v hv => (S.ext_sub_H (S.bij.mapsTo hv)).1⟩
  have h' := N42_1Fin.conf_shift y
  exact ⟨h.hol.comp h'.hol h'.maps, h.inj.comp h'.inj h'.maps, h.maps.comp h'.maps⟩

theorem Fy_half : Fy L y '' half = pt '' ext L := by
  rw [← Uy_image S y]
  ext p
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, (Fy_pt S y hv).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨pt v, ⟨v, hv, rfl⟩, Fy_pt S y hv⟩

theorem Fy_inj : InjOn (Fy L y) half := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
  rw [Fy_pt S y hv, Fy_pt S y hv'] at h
  exact congrArg pt ((Uy_conf S y).inj hv hv' (OnePoint.coe_injective h))

/-- The boundary goes to the pole, to the seed line or to the real line. -/
theorem Fy_bdry {q : Sph} (hq : q ∈ closure half) (hq' : q ∉ half) : Fy L y q = pole ∨ ∃ w : ℂ, Fy L y q = pt w ∧ w ∉ ext L ∧ w ∉ H \ L.finiteTrace := by
  rcases N7_3Fin.closed_cases hq with h | rfl | ⟨t, rfl⟩
  · exact absurd h hq'
  · exact .inl (Fy_pole S y)
  · refine .inr ⟨_, Fy_real S y t, S.real_notMem _, fun h => ?_⟩
    by_cases h1 : t + y ∈ Icc (e .left) (e .right)
    · have h2 := S.inner_mem h1
      rw [S.f_real] at h2
      exact h.2 h2
    · have h2 := (S.out_real h1).2
      have h3 : 0 < (hf L ((t + y : ℝ) : ℂ)).im := h.1
      rw [h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3

theorem Fy_off : ∀ q ∈ closure half, q ∉ half → Fy L y q ∉ Fy L y '' half := fun q hq hq' h => by
  rw [Fy_half S y] at h
  obtain ⟨w, hw, hw'⟩ := h
  rcases Fy_bdry S y hq hq' with h1 | ⟨w', h1, h2, -⟩
  · rw [h1] at hw'; exact OnePoint.coe_ne_infty _ hw'
  · rw [h1] at hw'; exact h2 (OnePoint.coe_injective hw' ▸ hw)

/-- **What is left open** by the seed line and the image of a curve. -/
theorem off_eq {c : Curve} (hc : c.trace ⊆ closure half) :
    H \ (L.finiteTrace ∪ (c.map (Fy L y)).finiteTrace) = Dy L ∪ Uy L y '' (H \ c.finiteTrace) := by
  have ht : (c.map (Fy L y)).trace = Fy L y '' c.trace := N19_2.trace_map_eq hc (Fy_cont S y)
  have hm : ∀ w : ℂ, w ∈ (c.map (Fy L y)).finiteTrace ↔ ∃ q ∈ c.trace, Fy L y q = pt w := fun w => by
    show pt w ∈ (c.map (Fy L y)).trace ↔ _
    rw [ht]; exact Iff.rfl
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : w ∈ H \ L.finiteTrace := ⟨h1, fun h => h2 (.inl h)⟩
    by_cases h4 : w ∈ ext L
    · right
      rw [← Uy_image S y] at h4
      obtain ⟨v, hv, rfl⟩ := h4
      exact ⟨v, ⟨hv, fun h => h2 (.inr ((hm _).2 ⟨pt v, h, Fy_pt S y hv⟩))⟩, rfl⟩
    · exact .inl ⟨h3, h4⟩
  · intro h
    have h3 : w ∈ H \ L.finiteTrace := by
      rcases h with h | ⟨v, hv, rfl⟩
      · exact h.1
      · exact S.ext_sub_H (Uy_image S y ▸ mem_image_of_mem _ hv.1)
    refine ⟨h3.1, ?_⟩
    rintro (h4 | h4)
    · exact h3.2 h4
    · obtain ⟨q, hq, hq'⟩ := (hm w).1 h4
      by_cases h5 : q ∈ half
      · obtain ⟨u, hu, rfl⟩ := h5
        rw [Fy_pt S y hu] at hq'
        have h6 : Uy L y u = w := OnePoint.coe_injective hq'
        rcases h with h | ⟨v, hv, h7⟩
        · exact h.2 (h6 ▸ Uy_image S y ▸ mem_image_of_mem _ hu)
        · have := (Uy_conf S y).inj hu hv.1 (h6.trans h7.symm)
          exact hv.2 (this ▸ hq)
      · rcases Fy_bdry S y (hc hq) h5 with h6 | ⟨w', h6, -, h7⟩
        · rw [h6] at hq'; exact OnePoint.coe_ne_infty _ hq'.symm
        · rw [h6] at hq'; exact h7 (OnePoint.coe_injective hq' ▸ h3)

theorem Dy_facts : IsOpen (Dy L) ∧ Disjoint (Dy L) (Uy L y '' H) ∧ Dy L ⊆ H ∧ Dy L ∪ Uy L y '' H = H \ L.finiteTrace := by
  refine ⟨N62_1Fin.isOpen_rest (N59_2Fin.isCompact_slit S.trace_sub).isClosed, ?_, fun w h => h.1.1, ?_⟩
  · rw [Uy_image S y]; exact disjoint_sdiff_left
  · rw [Uy_image S y]; exact sdiff_union_of_subset S.ext_sub_H

/-- The image of a curve from the origin starts at the landing point, when the point is a corner. -/
theorem Fy_start (s : Side) {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) : (c.map (Fy L (e s))).start = L.finish := by
  rw [(N43_4Fin.map_ends hc (Fy_cont S (e s))).1, h0, S.finish]
  have h : L.hydroChart (realPt (e s)) = realPt x := (S.corner _).2 (by cases s; exacts [.inl rfl, .inr rfl])
  rw [← h]
  show L.hydroChart (pt ((0 : ℂ) + (e s : ℂ))) = _
  rw [zero_add]; rfl

end IGBlueprint.Lib.N78_Moc
