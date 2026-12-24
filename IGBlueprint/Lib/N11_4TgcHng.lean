import IGBlueprint.Lib.N11_4TgmStp
import IGBlueprint.Lib.N11_4TgmTwo
import IGBlueprint.Lib.N11_4TgcLan

/-! # The common set of the lane hangs from the wall (node 11.4)

`hung_low₀`: what is cut out near the first end is, with the wall, a finite union of sets which hang from the wall: the slit, and for each side the closing with the first piece of its flank. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4F

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x x₀ : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {s α β r τ σ : Side → ℝ}

theorem cut_const (e : End) (z : Sph) : cutPoint e (Curve.const z) = z := by
  have h := cutPoint_mem_trace e (Curve.const z)
  rwa [N7_3Base.curve_trace_const] at h

/-- A piece of a flank is a clump. -/
theorem piece_clump {F : ℝ → Sph} (hF : ContinuousOn F I) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Clump (F '' Icc a b) := by
  have h0 := sub_nonneg.2 hab
  have e : F '' Icc a b = range fun u : I => F (a + u * (b - a)) := by
    ext p; constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hab.eq_or_lt with k | k
      · subst k
        exact ⟨⟨0, le_rfl, zero_le_one⟩, by show F (a + 0 * (a - a)) = F v; rw [zero_mul, add_zero, le_antisymm hv.2 hv.1]⟩
      · have h1 := sub_pos.2 k
        refine ⟨⟨(v - a) / (b - a), div_nonneg (by linarith [hv.1]) h0, (div_le_one h1).2 (by linarith [hv.2])⟩, ?_⟩
        show F (a + (v - a) / (b - a) * (b - a)) = F v
        rw [div_mul_cancel₀ _ h1.ne']; congr 1; ring
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩
  rw [e]
  refine clump_range (hF.comp_continuous (by fun_prop) fun u => ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩)

/-- **The common set of the lane hangs from the wall.** -/
theorem hung_low₀ (E : MidChord.Ends J₀ J₁) (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx₀ : HalfFlanks x₀) (hx : HalfFlanks x)
    (T : ∀ t, Times J₀ J₁ x t (s t) (α t) (β t) (r t) (τ t) (σ t)) {R : Curve} (hR : TrimFit J₀ J₁ .redraw x₀ R (trim J₀ J₁ .redraw x)) :
    ∃ (ι : Type) (_ : Finite ι) (Q : ι → Set Sph), (∀ i, Hangs (Q i)) ∧ halfᶜ ∪ low₀ (base₀ J₀ J₁ x₀ R x) (flk J₀ x) s α = halfᶜ ∪ ⋃ i, Q i := by
  set K : Side → Set Sph := fun t => closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) with hK
  have hV := (box_data E.ok₀ (κ := .redraw) trivial).1.valid
  have H : Hangs (N11_4Tgb.slitSet J₀ .redraw R x) := (N11_4F.hangs_midBase hV.1 hR.first hR.joinR hR.joinx).dilate (Real.exp_pos (J₀.e.sign * x.height₀ J₀ .redraw))
  have side : ∀ t, Hangs (flk J₀ x t '' Icc (s t) (α t) ∪ K t) := fun t => by
    have cP := piece_clump (flk_cont J₀ x t) (T t).s0 (T t).sα.le (T t).low₀.αI.2
    have ms : flk J₀ x t (s t) ∈ flk J₀ x t '' Icc (s t) (α t) := ⟨_, ⟨le_rfl, (T t).sα.le⟩, rfl⟩
    have hc : cutPoint J₀.e ((trim J₀ J₁ .redraw x).2.1 t) = cutPoint J₀.e (Curve.const (flk J₀ x t (s t))) := by
      rw [cut_const]; exact ((T t).trimmed E hx).2.1
    have hg : OnGates J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t (Curve.const (flk J₀ x t (s t))) := fun P hP => by
      have h := hR.gates₀ t P hP
      rw [hc] at h
      exact h
    have C : Clump (flk J₀ x t '' Icc (s t) (α t) ∪ K t) := by
      have h := clump_union_closing (flankBoxes E.ok₀ .redraw) hg cP (by rw [N7_3Base.curve_trace_const]; exact singleton_subset_iff.2 ms)
      rwa [← closing_congr _ _ _ hc] at h
    refine ⟨C.compact, C.connected, C.locConn, ?_⟩
    by_cases h : J₀.e.wallValue (J₀.p.wall t) = 0
    · refine ⟨_, Or.inl ms, ray_off t ((dn_ray J₀ x.D₀ t).1 ?_)⟩
      exact (T t).low₀.wall h (s t) ⟨(T t).s0, (T t).low₀.sτ.le⟩
    · exact ⟨_, Or.inr ((T t).clo₀ E ok₀ hx₀ hx h).tip, turn_off' _⟩
  refine ⟨Option Side, inferInstance, fun o => o.elim (N11_4Tgb.slitSet J₀ .redraw R x) fun t => flk J₀ x t '' Icc (s t) (α t) ∪ K t, ?_, ?_⟩
  · rintro (_ | t)
    exacts [H, side t]
  · rw [iUnion_option]
    simp only [Option.elim, iUnion_union_distrib]
    unfold low₀ base₀
    ext p
    simp only [mem_union, mem_inter_iff, hK]
    tauto

end IGBlueprint.Lib.N11_4Tgc
