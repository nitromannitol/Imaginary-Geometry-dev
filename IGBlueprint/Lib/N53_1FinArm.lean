import IGBlueprint.Lib.N53_1FinPas
import IGBlueprint.Lib.N46_2FinMeaF

/-!
# Node 53.1: the physical image of an arm

`exp_cont`: the exponential is continuous on the compact strip. `Arm`: an arm which starts at a logarithm of the label. `Arm.trace`: when it runs to
infinity its physical image is the ray with the pole. `arms_ae`: both arms of a label are such arms, in all sections.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N42_4Fin (r_pos)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N46_2Fin (Arcy)
open IGBlueprint.Lib.N62_7Fin (map_ofFun)

/-- The compact strip. -/
def Cst : Region := pt '' {w | w ∈ Diam ∨ w = 1 ∨ w = -1}

theorem exp_cont : ContinuousOn expPacked Cst := by
  rintro _ ⟨w, hw, rfl⟩
  have h1 := N42_4Fin.expPacked_cont w hw
  show Tendsto expPacked (𝓝[Cst] (pt w)) _
  rw [Cst, show 𝓝[pt '' {w | w ∈ Diam ∨ w = 1 ∨ w = -1}] (pt w) = map pt (𝓝[{w | w ∈ Diam ∨ w = 1 ∨ w = -1}] w) from
    (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
  exact h1

theorem packed_mem (w : ℂ) : packed w ∈ Cst := ⟨pk w, .inl (pk_mem w), rfl⟩

theorem sector_sub (p : Seed) (d : Walls) : packedSector p d ⊆ Cst := by
  rintro _ (rfl | rfl | ⟨w, -, rfl⟩)
  · exact ⟨-1, .inr (.inr rfl), rfl⟩
  · exact ⟨1, .inr (.inl rfl), rfl⟩
  · exact packed_mem w

/-- An arm which starts at `u`. -/
structure Arm (a : OffRay) (u : ℂ) : Prop where
  arcy : Arcy a
  base : ∀ t ≤ 0, a.u t = u

namespace Arm

variable {a : OffRay} {u : ℂ}

theorem tend_one : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (show t < 1 from ht)
  exact Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) h1

/-- The packed arc as a function. -/
def fn (a : OffRay) (t : ℝ) : Sph := if t < 1 then packed (a.u (t/(1-t))) else pt 1

theorem fn_lt {t : ℝ} (ht : t < 1) : fn a t = packed (a.u (t/(1-t))) := ite_eq_left ht

theorem fn_one : fn a 1 = pt 1 := ite_eq_right (lt_irrefl _)

theorem fn_mem (t : ℝ) : fn a t ∈ Cst := by
  unfold fn; split_ifs
  · exact packed_mem _
  · exact ⟨1, .inr (.inl rfl), rfl⟩

theorem fn_cont (h : Continuous a.u) (hi : a.toInfinity) : ContinuousOn (fn a) (Icc 0 1) := by
  intro t ht
  rcases ht.2.lt_or_eq with h1 | rfl
  · refine ContinuousAt.continuousWithinAt ?_
    have h2 : ContinuousAt (fun t : ℝ => t / (1 - t)) t := continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne'
    have h3 : ContinuousAt (fun t : ℝ => pt (pk (a.u (t / (1 - t))))) t :=
      ((OnePoint.continuous_coe.comp continuous_pk).comp h).continuousAt.comp h2
    refine h3.congr ?_
    filter_upwards [Iio_mem_nhds h1] with s hs
    exact (fn_lt hs).symm
  · have h1 : Tendsto (fn a) (𝓝[<] 1) (𝓝 (pt 1)) := by
      refine ((OnePoint.continuous_coe.tendsto 1).comp (tendsto_pk_right (g := fun t => a.u (t / (1 - t))) (hi.comp tend_one))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (fn_lt hs).symm
    have h2 : ContinuousWithinAt (fn a) (insert 1 (Iio 1)) 1 := continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, fn_one]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id

/-- **The physical image of an arm.** -/
theorem trace (h : Arm a u) (hi : a.toInfinity) : a.physical.trace = insert pole (pt '' range a.pos) := by
  have h1 := fn_cont h.arcy.1 hi
  have h2 : ContinuousOn (fun t => expPacked (fn a t)) (Icc 0 1) := exp_cont.comp h1 fun t _ => fn_mem t
  have h3 : a.physical = Curve.ofFun fun t => expPacked (fn a t) := map_ofFun h1 h2
  have e : ∀ {t : ℝ}, t < 1 → expPacked (fn a t) = pt (a.pos (t / (1 - t))) := fun ht => by
    rw [fn_lt ht, packed_eq, N34_5FinPrj.expPacked_pk]; rfl
  rw [h3, N5_2.trace_ofFun h2]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h4 | rfl
    · exact .inr ⟨_, ⟨_, rfl⟩, (e h4).symm⟩
    · left; show expPacked (fn a 1) = _; rw [fn_one, N42_4Fin.expPacked_one]
  · rintro (rfl | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by show expPacked (fn a 1) = _; rw [fn_one, N42_4Fin.expPacked_one]⟩
    · rcases le_total s 0 with hs | hs
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        show expPacked (fn a 0) = _
        rw [e zero_lt_one, zero_div]
        show pt (Complex.exp (a.u 0)) = pt (Complex.exp (a.u s))
        rw [h.base 0 le_rfl, h.base s hs]
      · have h5 : (0:ℝ) < 1 + s := by linarith
        have h6 : s / (1 + s) < 1 := (div_lt_one h5).2 (by linarith)
        refine ⟨s / (1 + s), ⟨div_nonneg hs h5.le, h6.le⟩, ?_⟩
        show expPacked (fn a _) = _
        rw [e h6]
        congr 2
        field_simp
        ring

/-- The points of an arm are on its physical image. -/
theorem sub (h : Arm a u) (hi : a.toInfinity) : range a.pos ⊆ pt ⁻¹' a.physical.trace := fun x hx => by
  show pt x ∈ a.physical.trace
  rw [h.trace hi]; exact .inr ⟨x, hx, rfl⟩

end Arm

variable {K : ℝ} {p : Seed}

theorem arm_ae (hp : p.sector K) (u : ℂ) (α : ℝ) (n : ℤ) : ∀ᵐ g ∂wpField p.r, Arm (regularStart p (shift g.rep (n * p.r)) u α) u := by
  have hg := hp.2.2.1
  obtain ⟨F, hG, φ, -, h1⟩ := N46_2Fin.ae_graph p hg (sector_q_lt hp) u α
  filter_upwards [h1] with g ⟨_, g2⟩
  have h2 := (g2 (-n)).1
  rw [N46_2Fin.start_shift (r_pos hp)]
  refine ⟨N46_2Fin.arcy_translated (N46_2Fin.arcy_of_cont h2) n, fun t ht => ?_⟩
  show deck n (OffRay.u _ t) = u
  rw [h2.1.2.1 t ht, N48_4Fin.deck_neg']

/-- **The arms start at the label.** -/
theorem arms_ae (hp : p.sector K) (v : ℂ) : ∀ᵐ g ∂wpField p.r, ∀ n j : ℤ,
    Arm (regularArms p (shift g.rep (n * p.r)) (deck j v.log)).1 (deck j v.log) ∧
    Arm (regularArms p (shift g.rep (n * p.r)) (deck j v.log)).2 (deck j v.log) :=
  ae_all_iff.2 fun n => ae_all_iff.2 fun _ => (arm_ae hp _ _ n).and (arm_ae hp _ _ n)

end IGBlueprint.Lib.N53_1Fin
