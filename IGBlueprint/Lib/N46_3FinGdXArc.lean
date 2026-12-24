import IGBlueprint.Lib.N46_3FinGdXArb
import IGBlueprint.Lib.N46_3FinGdXLin

/-!
# Node 46.3, `GoodStep`: the arms at scale two

`ae_arm`: for almost every field the arms from `u` at scale two are, as sets, the halves of the arms from `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N46_2Fin

theorem same_sub {a b : OffRay} (ha : Continuous a.u) (hb : Continuous b.u) (h0 : ∀ t ≤ 0, a.u t = a.u 0) (h : a.same b) :
    range a.pos ⊆ range b.pos := by
  have key : ∀ s, 0 ≤ s → a.pos s ∈ range b.pos := fun s hs => by
    obtain ⟨t, ht, h1⟩ : a.front s ∈ b.front '' Ici 0 := h ▸ ⟨s, hs, rfl⟩
    exact ⟨t, (arc_finish (α := a.pos) (β := b.pos) hs ht (Complex.continuous_exp.comp ha).continuousOn (Complex.continuous_exp.comp hb).continuousOn h1.symm).symm⟩
  rintro _ ⟨s, rfl⟩
  rcases le_total 0 s with hs | hs
  · exact key s hs
  · have : a.pos s = a.pos 0 := congrArg Complex.exp (h0 s hs)
    rw [this]; exact key 0 le_rfl

theorem same_range {a b : OffRay} (ha : Continuous a.u) (hb : Continuous b.u) (h0 : ∀ t ≤ 0, a.u t = a.u 0) (h0' : ∀ t ≤ 0, b.u t = b.u 0)
    (h : a.same b) : range a.pos = range b.pos :=
  (same_sub ha hb h0 h).antisymm (same_sub hb ha h0' h.symm)

variable {p : Seed}

theorem t0 (a : OffRay) : a.translated 0 = a := by
  obtain ⟨u⟩ := a
  have : ∀ z, deck (0 : ℤ) z = z := fun z => by simp [deck]
  exact congrArg OffRay.mk (funext fun t => this (u t))

theorem start_rep (hr : 0 < p.r) (g : WPField p.r) (u : ℂ) (v : ℝ) : regularStart p g.rep u v = offGraph (.plane p.r) p u v g.rep := by
  have h1 := start_shift hr g 0 u v
  rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1
  rw [h1]
  have : ∀ z, deck (0 : ℤ) z = z := fun z => by simp [deck]
  rw [neg_zero, this]
  exact t0 _

/-- **An arm at scale two.** -/
theorem ae_arm (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ) : ∀ᵐ y ∂wpField p.r,
    range (regularStart p (dyadicField p y).rep (u + tw (mm p y)) v).pos = (fun z => z / 2) '' range (regularStart p y.rep u v).pos := by
  have hf := flowing_of hp hq
  have hr := N21_2.seed_r_pos hp
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hq
  have hv : v / (sd p.q).σ * (sd p.q).σ = v := div_mul_cancel₀ v hσ
  have h1 : ∀ w, ∀ᵐ y ∂wpField p.r, Gh hf hG F (v / (sd p.q).σ) w y.rep := fun w => by
    have := ae_gh frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hf (fits_conic hp) hG hF (v / (sd p.q).σ) w
    rw [N28_3.plane_background_law hp] at this
    exact ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable this
  have h2 : ∀ u, ∀ᵐ y ∂wpField p.r, (offGraph (.plane p.r) p u v y.rep).continuation p u v y.rep ∧
        ∀ a : OffRay, a.continuation p u v y.rep → (offGraph (.plane p.r) p u v y.rep).same a := fun u => by
    have := (part_one frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hq (fits_conic hp) (u := u) v trivial).2
    simp only [N28_3.plane_background_law hp] at this
    exact ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable this
  have h3 := (dy_mp hp).quasiMeasurePreserving.ae (h1 (Complex.exp u / 2))
  have h4 := (dy_mp hp).quasiMeasurePreserving.ae (ae_all_iff.2 fun m : ℤ => h2 (u + tw m))
  filter_upwards [h1 (Complex.exp u), ae_gh2 hp hf hG hF (v / (sd p.q).σ) (Complex.exp u), h2 u, h3, h4] with y a1 a2 a3 a4 a5
  rw [start_rep hr, start_rep hr]
  obtain ⟨b1, b2⟩ := a5 (mm p y)
  have hd : Gh hf hG F (v / (sd p.q).σ) (Complex.exp u / 2) (dil p y.rep) := by rw [dy_rep hp]; exact gh_shift a4 _
  have c1 := cont_deck hf (cont_half hv a1 a2 hd rfl a3.1) (-mm p y)
  have e1 : deck (-mm p y) (u - Real.log 2) = u + tw (mm p y) := by rw [deck_eq]; unfold tw; push_cast; ring
  have e2 : shift (dil p y.rep) ((-mm p y : ℤ) * p.r) = (dyadicField p y).rep := by
    rw [dy_rep hp, N25_2Pin.shift_shift]
    conv_rhs => rw [← N25_2Pin.shift_zero (dyadicField p y).rep]
    congr 1; push_cast; ring
  rw [e1, e2] at c1
  rw [same_range b1.1.1 c1.1.1 (fun t ht => (b1.1.2.1 t ht).trans (b1.1.2.1 0 le_rfl).symm) (fun t ht => (c1.1.2.1 t ht).trans (c1.1.2.1 0 le_rfl).symm)
    (b2 _ c1), translated_pos]
  rw [← range_comp]
  congr 1; funext t
  exact exp_hy _

end IGBlueprint.Lib.N46_3Fin
