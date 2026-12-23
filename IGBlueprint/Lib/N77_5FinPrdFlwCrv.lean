import IGBlueprint.Lib.N77_5FinPrdFlwWin
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# 77.5, the law given the first path: cutting a path at the parameters of its lift

`clock`: the canonical run of a lifted path is the lift on another clock. `cut_curve`: if the last visit of `x` is at the parameter `p`
and the first visit of `y` at `q`, then `outerPart` and `pocketPart` are the pieces of the lift between, before and after.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin

local notation "𝕀" => unitInterval

variable {b : Passage} {Y : Curve}

/-- The path does not stand still. -/
theorem gg_move (h : b.lifts Y) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) : ∃ x ∈ Icc u v, gg b x ≠ gg b u := by
  by_contra hn
  push Not at hn
  have hI : ∀ x ∈ Ioo u v, x ∈ Ioo (0:ℝ) 1 := fun x hx => ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
  obtain ⟨m, hm⟩ := exists_between huv
  have hc : {w : ℂ | Complex.exp w = Complex.exp (b.pos (lt m))}.Countable := by
    refine (countable_range fun n : ℤ => b.pos (lt m) + n * (2 * π * Complex.I)).mono fun w hw => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    exact ⟨n, hn.symm⟩
  have hmap : MapsTo (fun x => b.pos (lt x)) (Ioo u v) {w : ℂ | Complex.exp w = Complex.exp (b.pos (lt m))} := fun x hx => by
    have h1 := (hn x (Ioo_subset_Icc_self hx)).trans (hn m (Ioo_subset_Icc_self hm)).symm
    rw [gg_mid (hI x hx), gg_mid (hI m hm)] at h1
    exact OnePoint.coe_injective h1
  have hinj : InjOn (fun x => b.pos (lt x)) (Ioo u v) := fun x hx y hy e =>
    lt_strictMono.injOn (hI x hx) (hI y hy) ((pl' h.1).inj e)
  have := hmap.countable_of_injOn hinj hc
  exact (Cardinal.Real.Ioo_countable_iff.1 this).not_gt huv

/-- **The run of a lifted path on the clock of the lift.** -/
theorem clock (h : b.lifts Y) : ∃ σ : ℝ → ℝ, ContinuousOn σ 𝕀 ∧ StrictMonoOn σ 𝕀 ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ MapsTo σ 𝕀 𝕀 ∧
    SurjOn σ 𝕀 𝕀 ∧ ∀ u ∈ 𝕀, Y.run (σ u) = gg b u := by
  obtain ⟨G, hG, hv⟩ := gg_raw h
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := N30_1RawClock.exists_raw_clock (p := G) fun u v huv => by
    obtain ⟨x, hx, hne⟩ := gg_move h u.2.1 v.2.2 huv
    exact ⟨⟨x, u.2.1.trans hx.1, hx.2.trans v.2.2⟩, ⟨hx.1, hx.2⟩, by rw [hv, hv]; exact hne⟩
  have he : ∀ u (hu : u ∈ 𝕀), projIcc 0 1 zero_le_one u = ⟨u, hu⟩ := fun u hu => projIcc_of_mem _ hu
  refine ⟨fun u => E (projIcc 0 1 zero_le_one u), by fun_prop, fun u hu v hv huv => ?_, ?_, ?_, fun u _ => (E _).2, fun t ht => ?_, fun u hu => ?_⟩
  · dsimp only; rw [he u hu, he v hv]; exact h1 huv
  · dsimp only; rw [he 0 ⟨le_rfl, zero_le_one⟩]; exact congrArg Subtype.val h3
  · dsimp only; rw [he 1 ⟨zero_le_one, le_rfl⟩]; exact congrArg Subtype.val h4
  · refine ⟨E.symm ⟨t, ht⟩, (E.symm ⟨t, ht⟩).2, ?_⟩
    dsimp only
    rw [he _ (E.symm ⟨t, ht⟩).2]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨t, ht⟩)
  · dsimp only; rw [he u hu, hG, h5, hv]

/-- **The pieces of a path cut at the last visit of `x` and the first visit of `y`.** -/
theorem cut_curve (h : b.lifts Y) {p q : ℝ} {x y : Sph} (hp : p ∈ 𝕀) (hq : q ∈ 𝕀) (hpq : p ≤ q) (ex : gg b p = x) (ey : gg b q = y)
    (hx : ∀ u ∈ 𝕀, gg b u = x → u ≤ p) (hy : ∀ u ∈ 𝕀, gg b u = y → q ≤ u) :
    Y.outerPart x y = Curve.ofFun (fun s => gg b (p + (q - p) * s)) ∧
      Y.pocketPart x y = (Curve.ofFun (fun s => gg b (0 + (p - 0) * s)), Curve.ofFun (fun s => gg b (q + (1 - q) * s))) := by
  obtain ⟨σ, c, m, z0, z1, mp, sj, r⟩ := clock h
  have h0 : (0:ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have el : Y.lastTime x = σ p := by
    refine IsGreatest.csSup_eq ⟨⟨mp hp, (r p hp).trans ex⟩, ?_⟩
    rintro t ⟨ht, e⟩
    obtain ⟨u, hu, rfl⟩ := sj ht
    exact m.monotoneOn hu hp (hx u hu ((r u hu).symm.trans e))
  have ef : Y.firstTime {y} = σ q := by
    refine IsLeast.csInf_eq ⟨.inr ⟨mp hq, (r q hq).trans ey⟩, ?_⟩
    rintro t (rfl | ⟨ht, e⟩)
    · exact (mp hq).2
    · obtain ⟨u, hu, rfl⟩ := sj ht
      exact m.monotoneOn hq hu (hy u hu ((r u hu).symm.trans e))
  have key : ∀ u v, u ∈ 𝕀 → v ∈ 𝕀 → u ≤ v → Y.part (σ u) (σ v) = Curve.ofFun fun s => gg b (u + (v - u) * s) := fun u v hu hv huv => by
    have hs : Icc u v ⊆ 𝕀 := Icc_subset_Icc hu.1 hv.2
    exact N47_2Fin.part_of huv (c.mono hs) (m.monotoneOn.mono hs) fun t ht => r t (hs ht)
  unfold Curve.outerPart Curve.pocketPart
  rw [el, ef]
  refine ⟨key p q hp hq hpq, ?_⟩
  have k1 := key 0 p h0 hp hp.1
  have k2 := key q 1 hq h1 hq.2
  rw [z0] at k1; rw [z1] at k2
  rw [k1, k2]

end IGBlueprint.Lib.N77_5FinPrd.Flw
