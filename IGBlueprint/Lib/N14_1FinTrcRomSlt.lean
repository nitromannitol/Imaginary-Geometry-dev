import IGBlueprint.Lib.N14_1FinTrcRomCir
import IGBlueprint.Lib.N14_1FinTrcFwdEmb
import IGBlueprint.Lib.N11_1FinGeo

/-!
# Node 14.1, room at a tip: the region behind a slit

`Φ` is the chart of the region which a slit `S` leaves between the ray of the side `σ` and a set `X`; the tip `τ` of the slit is at the origin of the chart,
the goal `0` is at its infinity (`Slt`). The side `j` of the chart is the side of the ray.

* `iv`, `zc`: the inverse chart. `stay`: a connected set off the slit and off `X` which meets the region is in the region.
* `path_set`: a path which leaves the region at its end, read in the chart, with its end.
* `bump`: a function which separates a compact set from the complement of an open set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (Zp)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- The chart of the region behind a slit. -/
structure Slt (Φ : SphereMap) (j σ : Side) (X S : Set Sph) (τ : Sph) : Prop where
  zp : Zp Φ
  zero : Φ (pt 0) = τ
  tip : ∀ p ∈ closure half, Φ p = τ → p = pt 0
  top : Φ pole = pt 0
  goal : ∀ p ∈ closure half, Φ p = pt 0 → p = pole
  offS : ∀ p ∈ half, Φ p ∉ S
  offX : ∀ p ∈ half, Φ p ∉ X
  free : ∀ x ∈ j.ray, Φ (realPt x) ∈ S ∨ Φ (realPt x) ∈ σ.physicalRay
  wall : ∀ x ∈ j.opp.ray, Φ (realPt x) ∈ S ∨ Φ (realPt x) ∈ X
  land : ∀ q ∈ σ.physicalRay, (∃ b, low b q ∧ ∀ p ∈ S, ¬ low b p) → ∃ x ∈ j.ray, Φ (realPt x) = q
  far : ∀ x ∈ j.ray, Φ (realPt x) ∉ S → ∀ x', j.sign * x ≤ j.sign * x' → ∀ h, low h (Φ (realPt x)) → low h (Φ (realPt x'))

/-- The inverse chart. -/
def iv (Φ : SphereMap) : SphereMap := InverseOn Φ half

/-- The inverse chart in the plane. -/
def zc (Φ : SphereMap) (z : ℂ) : ℂ := value (iv Φ (pt z))

variable {Φ : SphereMap} {j σ : Side} {X S : Set Sph} {τ : Sph}

theorem iv_spec {q : Sph} (hq : q ∈ Φ '' half) : iv Φ q ∈ half ∧ Φ (iv Φ q) = q := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact Classical.epsilon_spec (p := fun x => x ∈ half ∧ Φ x = Φ p) ⟨p, hp, rfl⟩

theorem iv_of (hΦ : Zp Φ) {p : Sph} (hp : p ∈ closure half) (h : Φ p ∈ Φ '' half) : iv Φ (Φ p) = p :=
  (hΦ.uni p hp _ (iv_spec h).1 (iv_spec h).2.symm).symm

theorem pt_val {q : Sph} (hq : q ∈ half) : pt (value q) = q := by obtain ⟨z, -, rfl⟩ := hq; rfl

theorem zc_spec {z : ℂ} (hz : pt z ∈ Φ '' half) : pt (zc Φ z) = iv Φ (pt z) ∧ 0 < (zc Φ z).im ∧ Φ (pt (zc Φ z)) = pt z := by
  have h1 := pt_val (iv_spec hz).1
  refine ⟨h1, ?_, by rw [show pt (zc Φ z) = _ from h1]; exact (iv_spec hz).2⟩
  have := (iv_spec hz).1
  rw [← h1] at this
  exact N17_2Chart.mem_half.1 this

theorem zc_inj {z z' : ℂ} (hz : pt z ∈ Φ '' half) (hz' : pt z' ∈ Φ '' half) (h : zc Φ z = zc Φ z') : z = z' := by
  have := (zc_spec hz).2.2; rw [h, (zc_spec hz').2.2] at this; exact (OnePoint.coe_injective this).symm

theorem zc_diff (hΦ : Zp Φ) : DifferentiableOn ℂ (zc Φ) {z | pt z ∈ Φ '' half} := by
  have h1 := IGBlueprint.Lib.N11_1FinGeo.inv_diff N1_1.isOpen_H hΦ.diff hΦ.injH
  have e : {z | pt z ∈ Φ '' half} = localCoord Φ '' H := by
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, OnePoint.coe_injective ((hΦ.pt_eq hw).symm.trans h)⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨pt w, ⟨w, hw, rfl⟩, hΦ.pt_eq hw⟩
  rw [e]
  refine h1.congr fun z hz => ?_
  have h2 := zc_spec (Φ := Φ) (e.symm.subset hz)
  refine hΦ.injH h2.2.1 (Function.invFunOn_mem hz) ?_
  rw [Function.invFunOn_eq hz]
  exact OnePoint.coe_injective ((hΦ.pt_eq h2.2.1).symm.trans h2.2.2)

namespace Slt
variable (h : Slt Φ j σ X S τ)
include h

/-- The points of the real line are not in the region. -/
theorem bdry {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : Φ p = τ ∨ Φ p = pt 0 ∨ Φ p ∈ S ∨ Φ p ∈ X ∨ Φ p ∈ σ.physicalRay := by
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact absurd h1 hn
  · exact .inr (.inl h.top)
  · rcases lt_trichotomy (j.sign * x) 0 with h1 | h1 | h1
    · have h2 : x ∈ j.opp.ray := by
        show 0 < j.opp.sign * x
        cases j <;> simp only [Side.sign, Side.opp] at h1 ⊢ <;> linarith
      rcases h.wall x h2 with h3 | h3
      exacts [.inr (.inr (.inl h3)), .inr (.inr (.inr (.inl h3)))]
    · have : x = 0 := by cases j <;> simp only [Side.sign] at h1 <;> linarith
      subst this; exact .inl (by rw [← h.zero]; simp [realPt])
    · rcases h.free x h1 with h3 | h3
      exacts [.inr (.inr (.inl h3)), .inr (.inr (.inr (.inr h3)))]

/-- **A connected set in the half-plane off the slit and off `X`.** -/
theorem stay (hτ : τ ∈ S) {C : Set Sph} (hC : IsPreconnected C) (hh : C ⊆ half) (hS : Disjoint C S) (hX : Disjoint C X)
    (hm : (C ∩ Φ '' half).Nonempty) : C ⊆ Φ '' half := by
  have h1 : IsClosed (Φ '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn h.zp.cont).isClosed
  have h2 : C ∩ Φ '' closure half ⊆ Φ '' half := by
    rintro _ ⟨hc, p, hp, rfl⟩
    by_contra hn
    have hp' : p ∉ half := fun h' => hn ⟨p, h', rfl⟩
    have h0 : ∀ x : ℝ, realPt x ∉ half := real_not
    rcases h.bdry hp hp' with e | e | e | e | ⟨x, -, e⟩
    · rw [e] at hc; exact disjoint_left.1 hS hc hτ
    · rw [e] at hc; exact h0 0 (by simpa [realPt] using hh hc)
    · exact disjoint_left.1 hS hc e
    · exact disjoint_left.1 hX hc e
    · rw [← e] at hc; exact h0 x (hh hc)
  intro q hq
  by_contra hn
  obtain ⟨p, hp, hp1, hp2⟩ := hC _ _ h.zp.isOpen_image h1.isOpen_compl (fun p hp => by
    by_cases h3 : p ∈ Φ '' closure half
    · exact .inl (h2 ⟨hp, h3⟩)
    · exact .inr h3) hm ⟨q, hq, fun h3 => hn (h2 ⟨hq, h3⟩)⟩
  exact hp2 (image_mono subset_closure hp1)

end Slt

/-- A connected set in the region, read in the chart. -/
theorem iv_conn (hΦ : Zp Φ) {C : Set Sph} (hC : IsPreconnected C) (hV : C ⊆ Φ '' half) : IsPreconnected (iv Φ '' C) :=
  hC.image _ (hΦ.continuousOn_inv.mono hV)

/-- **A path up to its end on the boundary**, read in the chart. -/
theorem path_set (hΦ : Zp Φ) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hin : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ Φ '' half) :
    ∃ p ∈ closure half, Φ p = γ 1 ∧ ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ p ∈ K ∧ iv Φ (γ 0) ∈ K ∧
      ∀ q ∈ K, Φ q ∈ γ '' Icc 0 1 := by
  obtain ⟨p, hp, e, hT⟩ := hΦ.lift_end zero_lt_one hγ fun t ht => hin t ⟨ht.1.le, ht.2⟩
  have h1 : IsPreconnected (iv Φ '' (γ '' Ico 0 1)) :=
    iv_conn hΦ (isPreconnected_Ico.image _ (hγ.mono Ico_subset_Icc_self)) (by rintro _ ⟨t, ht, rfl⟩; exact hin t ht)
  have h2 : p ∈ closure (iv Φ '' (γ '' Ico 0 1)) := by
    refine mem_closure_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using ⟨_, ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, rfl⟩
  refine ⟨p, hp, e, insert p (iv Φ '' (γ '' Ico 0 1)), h1.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure), ?_,
    mem_insert _ _, mem_insert_of_mem _ ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩, rfl⟩, ?_⟩
  · refine insert_subset hp ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact subset_closure (iv_spec (hin t ht)).1
  · rintro q (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, e.symm⟩
    · exact ⟨t, Ico_subset_Icc_self ht, (iv_spec (hin t ht)).2.symm⟩

/-- **A path which leaves the region**, read in the chart up to the first exit. -/
theorem exit_set (hΦ : Zp Φ) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∈ Φ '' half) (h1 : γ 1 ∉ Φ '' half) :
    ∃ p ∈ closure half, p ∉ half ∧ ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ p ∈ K ∧ iv Φ (γ 0) ∈ K ∧
      ∀ q ∈ K, Φ q ∈ γ '' Icc 0 1 := by
  set A : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (Φ '' half)ᶜ
  have hA : IsClosed A := hγ.preimage_isClosed_of_isClosed isClosed_Icc hΦ.isOpen_image.isClosed_compl
  have hne : A.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hbd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have hT := hA.csInf_mem hne hbd
  set T := sInf A
  have hT0 : 0 < T := lt_of_le_of_ne hT.1.1 fun e => hT.2 (by rw [← e]; exact h0)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, T * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hT0.le ht.1, (mul_le_mul hT.1.2 ht.2 ht.1 zero_le_one).trans (by norm_num)⟩
  obtain ⟨p, hp, e, K, k1, k2, k3, k4, k5⟩ := path_set hΦ (γ := fun t => γ (T * t)) (hγ.comp (by fun_prop) hm) fun t ht => by
    by_contra hn
    have : T ≤ T * t := csInf_le hbd ⟨hm t (Ico_subset_Icc_self ht), hn⟩
    nlinarith [ht.2]
  refine ⟨p, hp, fun h => hT.2 ?_, K, k1, k2, k3, by simpa using k4, fun q hq => ?_⟩
  · rw [mul_one] at e; rw [← e]; exact ⟨p, h, rfl⟩
  · obtain ⟨t, ht, e⟩ := k5 q hq; exact ⟨T * t, hm t ht, e⟩

/-- **The part in front of the tip**, read in the chart. -/
theorem Slt.front (h : Slt Φ j σ X S τ) {Q : Set Sph} (hQ : IsPreconnected Q) (hV : Q ⊆ Φ '' half) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1))
    (hin : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ Q) (h1 : γ 1 = τ) :
    ∃ I : Set Sph, IsPreconnected I ∧ I ⊆ closure half ∧ pt 0 ∈ I ∧ iv Φ '' Q ⊆ I ∧ ∀ p ∈ I, Φ p ∈ insert τ Q := by
  obtain ⟨p, hp, e, K, k1, k2, k3, k4, k5⟩ := path_set h.zp hγ fun t ht => hV (hin t ht)
  have h0 := h.tip p hp (e.trans h1)
  subst h0
  refine ⟨K ∪ iv Φ '' Q, k1.union _ k4 ⟨_, hin 0 ⟨le_rfl, zero_lt_one⟩, rfl⟩ (iv_conn h.zp hQ hV), union_subset k2 ?_, .inl k3, subset_union_right, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact subset_closure (iv_spec (hV hq)).1
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · obtain ⟨t, ht, e⟩ := k5 p hp
      rcases ht.2.eq_or_lt with rfl | h2
      · exact .inl (e.symm.trans h1)
      · exact .inr (e ▸ hin t ⟨ht.1, h2⟩)
    · rw [(iv_spec (hV hq)).2]; exact .inr hq

/-- A function which is `1` on a compact set and `0` off an open set. -/
theorem bump {C U : Set ℂ} (hC : IsCompact C) (hU : IsOpen U) (h : C ⊆ U) : ∃ (u : ℂ → ℝ) (E : ℝ), Tfn u E ∧ (∀ z ∈ C, u z = 1) ∧ ∀ z ∉ U, u z = 0 := by
  obtain ⟨K, hK, h1, h2⟩ := exists_compact_between hC hU h
  obtain ⟨u, hu, -, hs, h3⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior hC.isClosed h1
  refine ⟨u, _, ⟨hu, HasCompactSupport.of_support_subset_isCompact hK (hs ▸ interior_subset), le_rfl⟩, fun z hz => (h3 z).1 hz, fun z hz => ?_⟩
  by_contra hn
  exact hz (h2 (interior_subset (hs ▸ (Function.mem_support.2 hn))))

end IGBlueprint.Lib.N14_1FinTrcRom
