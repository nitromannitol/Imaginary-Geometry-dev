import IGBlueprint.Lib.N29_7FinRun
import MoT.S13C0Def

/-!
# 13.C0: which walls are good

Simple curves whose contacts with the rays progress outwards, and which run through no common arc in opposite
directions; and one curve on both sides, if its times of single visits are dense.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S13C0

variable {c c' : Curve}

theorem onceDense_of_simple (hc : c.Simple) : OnceDense c := fun a b ha hab hb => by
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  exact ⟨t, ht, fun u hu e => hc hu ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩ e⟩

/-- A curve does not run back through itself. -/
theorem noReverse_self (hc : OnceDense c) : NoReverse c c := by
  intro a b u v hab hu _ mu mv iu iv
  by_contra hcon
  push Not at hcon
  -- in every subinterval there is a point at which the two times agree
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → ∃ z ∈ Ioo x y, v z = u z := by
    intro x hx y hy hxy
    obtain ⟨t, ht, h⟩ := hc (u x) (u y) (iu hx).1 (mu hx hy hxy) (iu hy).2
    have hs : Icc x y ⊆ Ioo a b := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo hxy.le (hu.mono hs) ht
    have hz' := hs (Ioo_subset_Icc_self hz)
    exact ⟨z, hz, h _ (iv hz') (hcon z hz').symm⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hx.2
  obtain ⟨w, hw⟩ := nonempty_Ioo.2 hy.2
  have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
  have hw' : w ∈ Ioo a b := ⟨hy'.1.trans hw.1, hw.2⟩
  obtain ⟨z, hz, e⟩ := key x hx y hy' hy.1
  obtain ⟨z', hz', e'⟩ := key y hy' w hw' hw.1
  have m : z ∈ Ioo a b := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have m' : z' ∈ Ioo a b := ⟨hy'.1.trans hz'.1, hz'.2.trans hw.2⟩
  have h1 := mu m m' (hz.2.trans hz'.1)
  have h2 := mv m m' (hz.2.trans hz'.1)
  rw [e, e'] at h2
  exact lt_asymm h1 h2

/-- If the inner contacts of two curves have the same order on both, no arc is run through in opposite directions. -/
theorem noReverse_of_order (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Ioo (0 : ℝ) 1,
    c.run t = c'.run u → c.run t' = c'.run u' → t < t' → u < u') : NoReverse c c' := by
  intro a b u v hab _ _ mu mv iu iv
  by_contra hcon
  push Not at hcon
  have inner : ∀ x ∈ Ioo a b, u x ∈ Ioo (0 : ℝ) 1 ∧ v x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 hx.1
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 hx.2
    have hy' : y ∈ Ioo a b := ⟨hy.1, hy.2.trans hx.2⟩
    have hz' : z ∈ Ioo a b := ⟨hx.1.trans hz.1, hz.2⟩
    exact ⟨⟨(iu hy').1.trans_lt (mu hy' hx hy.2), (mu hx hz' hz.1).trans_le (iu hz').2⟩,
      ⟨(iv hz').1.trans_lt (mv hx hz' hz.1), (mv hy' hx hy.2).trans_le (iv hy').2⟩⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hx.2
  have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
  exact lt_asymm (h _ (inner x hx).1 _ (inner y hy').1 _ (inner x hx).2 _ (inner y hy').2 (hcon x hx) (hcon y hy')
    (mu hx hy' hy.1)) (mv hx hy' hy.1)

/-- If the times at which `c` is on `c'` contain no interval, no arc is run through in opposite directions. -/
theorem noReverse_of_sparse (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, c.run t ∉ c'.trace) :
    NoReverse c c' := by
  intro a b u v hab hu _ mu _ iu iv
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hx.2
  have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
  obtain ⟨t, ht, hn⟩ := h _ _ (iu hx).1 (mu hx hy' hy.1) (iu hy').2
  have hs : Icc x y ⊆ Ioo a b := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo hy.1.le (hu.mono hs) ht
  have hz' := hs (Ioo_subset_Icc_self hz)
  exact ⟨z, hz', fun e => hn (e ▸ mem_image_of_mem _ (iv hz'))⟩

/-! ## The real rays -/

theorem rayCurve_ofFun (s : Side) : rayCurve s = Curve.ofFun (Lib.N14_1.rayFun s) := by
  unfold rayCurve
  congr 1
  funext t; simp only [Lib.N14_1.rayFun, mul_div_assoc]

theorem rayFun_inj (s : Side) : InjOn (Lib.N14_1.rayFun s) (Icc 0 1) := fun u hu v hv h =>
  congrArg Subtype.val (Lib.N14_1.injective_rayRaw s (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) h)

/-- The ray is run outwards. -/
theorem ray_run (s : Side) : ∃ y : ℝ → ℝ, StrictMonoOn y (Ioo 0 1) ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, 0 < y u ∧ (rayCurve s).run u = realPt (s.sign * y u) := by
  obtain ⟨ψ, hψ, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (rayFun_inj s)
  refine ⟨fun u => ψ u / (1 - ψ u), fun u hu v hv huv => ?_, fun u hu => ⟨?_, ?_⟩⟩
  · have h1 := hψ.maps' hu
    have h2 := hψ.maps' hv
    have h3 := hψ.mono (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv
    show ψ u / (1 - ψ u) < ψ v / (1 - ψ v)
    rw [div_lt_div_iff₀ (by linarith [h1.2]) (by linarith [h2.2])]
    linarith [mul_comm (ψ u) (ψ v)]
  · have h1 := hψ.maps' hu
    exact div_pos h1.1 (by linarith [h1.2])
  · rw [rayCurve_ofFun, h u (Ioo_subset_Icc_self hu), Lib.N14_1.rayFun_lt s (hψ.maps' hu).2, mul_div_assoc]

theorem ray_simple (s : Side) : (rayCurve s).Simple := by
  obtain ⟨ψ, hψ, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (rayFun_inj s)
  intro u hu v hv e
  rw [rayCurve_ofFun, h u hu, h v hv] at e
  exact hψ.mono.injOn hu hv (rayFun_inj s (hψ.maps hu) (hψ.maps hv) e)

theorem ray_mem (s : Side) {y : ℝ} (hy : 0 < y) : s.sign * y ∈ s.ray ∧ |s.sign * y| = y := by
  constructor
  · show 0 < s.sign * (s.sign * y)
    cases s <;> simpa [Side.sign] using hy
  · rw [abs_mul, Lib.N14_1.abs_sign, one_mul, abs_of_pos hy]

theorem noReverse_ray_left (hc : Outwards c .left) : NoReverse (rayCurve .left) c := by
  obtain ⟨y, my, hy⟩ := ray_run .left
  refine noReverse_of_order fun t ht t' ht' u hu u' hu' e e' h => ?_
  rw [(hy t ht).2] at e
  rw [(hy t' ht').2] at e'
  have h1 := ray_mem .left (hy t ht).1
  have h2 := ray_mem .left (hy t' ht').1
  refine (hc _ h1.1 _ h2.1 u (Ioo_subset_Icc_self hu) u' (Ioo_subset_Icc_self hu') e.symm e'.symm).2 ?_
  rw [h1.2, h2.2]; exact my ht ht' h

theorem noReverse_ray_right (hc : Outwards c .right) : NoReverse c (rayCurve .right) := by
  obtain ⟨y, my, hy⟩ := ray_run .right
  refine noReverse_of_order fun t ht t' ht' u hu u' hu' e e' h => ?_
  rw [(hy u hu).2] at e
  rw [(hy u' hu').2] at e'
  have h1 := ray_mem .right (hy u hu).1
  have h2 := ray_mem .right (hy u' hu').1
  have := (hc _ h1.1 _ h2.1 t (Ioo_subset_Icc_self ht) t' (Ioo_subset_Icc_self ht') e e').1 h
  rw [h1.2, h2.2] at this
  exact (my.lt_iff_lt hu hu').1 this

theorem noReverse_rays : NoReverse (rayCurve .left) (rayCurve .right) := by
  obtain ⟨y, -, hy⟩ := ray_run .left
  obtain ⟨z, -, hz⟩ := ray_run .right
  refine noReverse_of_order fun t ht _ _ u hu _ _ e _ _ => ?_
  rw [(hy t ht).2, (hz u hu).2] at e
  have h1 : Side.left.sign * y t = Side.right.sign * z u := Complex.ofReal_injective (OnePoint.coe_injective e)
  simp only [Side.sign] at h1
  linarith [(hy t ht).1, (hz u hu).1]

/-! ## The walls of the sectors -/

/-- **The walls of the sectors of `n` curves are good** if the curves are simple, their contacts with the two rays
progress outwards, and neighbours run through no common arc in opposite directions. -/
theorem goodWalls_walls {n : ℕ} {c : Fin n → Curve} (hs : ∀ j, (c j).Simple) (ho : ∀ j s, Outwards (c j) s)
    (hn : ∀ j j' : Fin n, j.1 + 1 = j'.1 → NoReverse (c j) (c j')) (i : Fin (n + 1)) : GoodWalls (walls i c) := by
  refine ⟨fun s => onceDense_of_simple ?_, ?_⟩
  · cases s
    · show Curve.Simple (if h : 0 < i.1 then c ⟨i.1 - 1, by omega⟩ else rayCurve .left)
      split_ifs
      exacts [hs _, ray_simple _]
    · show Curve.Simple (if h : i.1 < n then c ⟨i.1, h⟩ else rayCurve .right)
      split_ifs
      exacts [hs _, ray_simple _]
  · show NoReverse (if h : 0 < i.1 then c ⟨i.1 - 1, by omega⟩ else rayCurve .left)
      (if h : i.1 < n then c ⟨i.1, h⟩ else rayCurve .right)
    split_ifs with h1 h2 h2
    · exact hn _ _ (by show i.1 - 1 + 1 = i.1; omega)
    · exact noReverse_ray_right (ho _ _)
    · exact noReverse_ray_left (ho _ _)
    · exact noReverse_rays

/-- The two sectors of one chord. -/
theorem goodWalls_chord {c : Fin 1 → Curve} (hs : (c 0).Simple) (ho : ∀ s, Outwards (c 0) s) (i : Fin 2) :
    GoodWalls (walls i c) :=
  goodWalls_walls (fun j => by rwa [Subsingleton.elim j 0]) (fun j => by rwa [Subsingleton.elim j 0])
    (fun j j' h => by omega) i

/-- The slit plane: both walls are the curve. -/
theorem goodWalls_slit {c : Fin 1 → Curve} (hc : OnceDense (c 0)) : GoodWalls (slitWalls c) :=
  ⟨fun _ => hc, noReverse_self hc⟩

end MoT.S13C0
