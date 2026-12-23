import IGBlueprint.Lib.N72_6FinHlrWlk
import IGBlueprint.Lib.N72_6FinClrNea
import IGBlueprint.Lib.N72_8FinRidDefs

/-!
# Node 72.6, the banks which ride: no extra turn before the seam

A ride gives the heights up to `n` full turns, and `n` does not change near the time. `Near α t`: near `t`, off countably many times, the bank has its heights without extra turns.
`ride_rd`: at a time over the half-plane at which the bank rides, `Near` gives `Rd 0` near the time, and if it fails, it fails near the time. `rdOn_of_rid`: so it holds on `(0, c)` if it
holds at one time, for a bank which rides over the half-plane, and has `Near` and `RdOn` near each real time. (Not random.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Hlr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N72_6Fin.Car
open IGBlueprint.Lib.N66_1Fin (Sided sided_carry cp reoff reoff_chart)
open IGBlueprint.Lib.N72_5Fin (SecantLift)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_8Fin (Rid Rig)
open IGBlueprint.Lib.N72_8Fin.Goi (plane proj_facts)

variable {k : ℝ} {W W' : Window} {p : ConeProfile} {x : DiskPair} {s : Side} {B : Curve} {α : ℝ → ℝ → ℝ} {t c : ℝ} {a : Passage}

/-- The heights in a smaller window. -/
theorem banked_restr {g : Fld W} (hW : W' ≤ W) (h : Banked k g a t) : Banked k (restrictField W' g) a t := by
  intro σ r Φ L α ρ S hΦ
  obtain ⟨r', hr', h1⟩ := h σ r Φ L α ρ S (hΦ.mono_right hW)
  refine ⟨r', hr', fun x hx y hy hxy => ?_⟩
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (N27_3Fin.pairLift_mono S.pair half_base) S.diag
  have hm := half_mono hr'.2
  have e : coordField (hCap r') Φ α (chi k) (restrictField W' g) = coordField (hCap r') Φ α (chi k) g :=
    N25_6Fin.pullAdd_restr (by rw [cap_pts]; exact S.diff.mono hm) (by rw [cap_pts]; exact (S.inj.mono half_base).mono hm) (by rw [cap_pts]; exact hΦ.mono_left hm) hW
      (by rw [cap_pts]; exact continuousOn_const.mul (hα.mono hm)) g
  rw [e]; exact h1 x hx y hy hxy

/-- Side charts in a smaller window. -/
theorem sided_restr {O V : Set ℂ} (hV : IsOpen V) (hB : ContinuousAt (pl B) t) (ht : t ∈ Ioo (0 : ℝ) 1) (htV : pl B t ∈ V) (h : Sided O (cp B α) t) : Sided V (cp B α) t := by
  refine sided_carry (k := 4) (c := 0) (V := V) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (I := {r | r ∈ Ioo (0 : ℝ) 1 ∧ pl B r ∈ V}) (t := id) (v := cp B α) hV
    differentiableOn_id (injOn_id _) (mapsTo_id _) ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩ (fun z _ => tendsto_const_nhds)
    ⟨fun r hr => hr.1, fun r hr => hr.1, strictMonoOn_id, continuousOn_id, fun r hr => ⟨hr.2, rfl⟩, fun r _ r' _ _ => by simp [cp]⟩ ?_ rfl h
  · simp only [id]
    rw [div_self (sub_ne_zero.2 hzw.symm)]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2, hB.eventually (hV.mem_nhds htV)] with r h1 h2 using ⟨h1, h2⟩

theorem plane_restr (hW : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (h : W' ≤ W) : restrictField W' (plane p x W) = plane p x W' := by
  obtain ⟨g1, g2⟩ := proj_facts hW
  exact N21_2.restrictField_pullAdd (U := dWin) h g1 hWi g2 (N72_8Fin.Goi.corr_cont.mono hW) (-x.2)

/-- **The heights at one time without extra turns**, in one window. -/
def Bk (p : ConeProfile) (x : DiskPair) (s : Side) (B : Curve) (α : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ P ∈ H, B.run t = pt P → ∃ W : Window, points W ⊆ H ∧ InjOn (localCoord coneProjection) (points W) ∧ P ∈ points W ∧
    Banked (dual p.K) (plane p x W) (reoff (cp B α) (-s.θ * chi (dual p.K))) t

theorem Bk0.bk (h : Bk0 p x s B α t) : Bk p x s B α t := fun P hP e => by
  obtain ⟨δ, hδ, h1, h2, h3⟩ := h P hP e
  have hpts : points (win (ball P δ)) = ball P δ := isOpen_ball.interior_eq
  exact ⟨win (ball P δ), by rwa [hpts], by rwa [hpts], by rw [hpts]; exact mem_ball_self hδ, h3 _ hpts.subset (by rw [hpts]; exact mem_ball_self hδ)⟩

/-- **Near `t`, off countably many times, the bank has its heights without extra turns.** -/
def Near (p : ConeProfile) (x : DiskPair) (s : Side) (B : Curve) (α : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ l < t, ∃ r > t, ∃ E : Set ℝ, E.Countable ∧ ∀ v ∈ Ioo l r, v ∉ E → Bk p x s B α v

theorem Near.at (h : Near p x s B α t) : ∀ᶠ v in 𝓝 t, Near p x s B α v := by
  obtain ⟨l, hl, r, hr, E, hE, h1⟩ := h
  filter_upwards [Ioo_mem_nhds hl hr] with v hv using ⟨l, hv.1, r, hv.2, E, hE, h1⟩

/-- Each interval has a time off a countable set. -/
theorem exists_off {l r : ℝ} (h : l < r) {E : Set ℝ} (hE : E.Countable) : ∃ v ∈ Ioo l r, v ∉ E := by
  by_contra hn
  push Not at hn
  exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 h)) (hE.mono hn)

variable {C : Set Sample}

/-- **One time at which the bank rides**: `Near` holds near `t`, and with the heights for all times near `t`; or it fails near `t`. -/
theorem ride_dich (hp : p.good) (hC : Rig (dual p.K) C) (hB : Arc0 B) (hα : SecantLift B α) (ht : t ∈ Ioo (0 : ℝ) 1) (hr : Rid C p x s B t) (hh : B.run t ∈ half) :
    (∀ᶠ v in 𝓝 t, B.run v ∈ half ∧ Bk p x s B α v) ∨ ∀ᶠ v in 𝓝 t, ¬Near p x s B α v := by
  obtain ⟨P, hP, e⟩ := hh
  obtain ⟨δ, hδ, h1, h2, h3⟩ := hr P hP e.symm
  have hpts : points (win (ball P δ)) = ball P δ := isOpen_ball.interior_eq
  set W := win (ball P δ) with hWd
  have hW : points W ⊆ H := by rwa [hpts]
  have hWi : InjOn (localCoord coneProjection) (points W) := by rwa [hpts]
  have hPW : P ∈ points W := by rw [hpts]; exact mem_ball_self hδ
  obtain ⟨w, X, h, φ, b, s₀, ρ, ε, κ, R⟩ := h3 W hpts.subset hPW
  obtain ⟨n, hn⟩ := ride_bank hC.carrier.2.1 hC.reads R hα.1
  have hk : 0 < chi (dual p.K) := chi_pos (N47_2Fin.dual_flowing hp.1)
  have hcont : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousAt (pl B) v := fun v hv => (arc_cont hB).continuousAt (Ico_mem_nhds hv.1 hv.2)
  have hPt : pl B t = P := by show value (B.run t) = P; rw [← e]; rfl
  have hev : ∀ᶠ v in 𝓝 t, v ∈ Ioo (0 : ℝ) 1 ∧ pl B v ∈ points W ∧ Banked (dual p.K) (plane p x W) (reoff (cp B α) (-s.θ * chi (dual p.K) + n * (2 * π * chi (dual p.K)))) v ∧
      Sided (points W) (cp B α) v := by
    filter_upwards [hn, Ioo_mem_nhds ht.1 ht.2, (hcont t ht).eventually (W.isOpen.mem_nhds (hPt ▸ hPW))] with v a1 a2 a3 using ⟨a2, a3, a1.1, a1.2⟩
  have hrun : ∀ v ∈ Ioo (0 : ℝ) 1, B.run v = pt (pl B v) := fun v hv => (N57_2Fin.pt_value (hB.fin v (Ioo_subset_Ico_self hv))).symm
  rcases eq_or_ne n 0 with h0 | h0
  · left
    filter_upwards [hev] with v hv
    obtain ⟨a1, a2, a3, -⟩ := hv
    refine ⟨⟨_, hW a2, (hrun v a1).symm⟩, fun P' hP' e' => ?_⟩
    have h4 : pl B v = P' := by show value (B.run v) = P'; rw [e']; rfl
    refine ⟨W, hW, hWi, h4 ▸ a2, ?_⟩
    rw [h0] at a3; simpa using a3
  · right
    obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff_ball.1 hev
    rw [Real.ball_eq_Ioo] at h4
    filter_upwards [Ioo_mem_nhds (show t - η < t by linarith) (show t < t + η by linarith)] with v hv
    rintro ⟨l, hl, r, hr, E, hE, h5⟩
    obtain ⟨u, hu, huE⟩ := exists_off (show max l (t - η) < min r (t + η) from (max_lt hl hv.1).trans (lt_min hr hv.2)) hE
    obtain ⟨a1, a2, a3, a4⟩ := h4 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩
    obtain ⟨W₁, b1, b2, b3, b4⟩ := h5 u ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩ huE (pl B u) (hW a2) (hrun u a1)
    have c1 := banked_restr (W' := W ⊓ W₁) inf_le_left a3
    have c2 := banked_restr (W' := W ⊓ W₁) inf_le_right b4
    rw [plane_restr hW hWi inf_le_left] at c1
    rw [plane_restr b1 b2 inf_le_right] at c2
    have c3 := sided_restr (W ⊓ W₁).isOpen (hcont u a1) a1 ⟨a2, b3⟩ a4
    have c4 := off_eq c1 c2 c3
    have c5 : (n : ℝ) * (2 * π * chi (dual p.K)) = 0 := by linarith
    have c6 : 2 * π * chi (dual p.K) ≠ 0 := by positivity
    exact h0 (by exact_mod_cast (mul_eq_zero.1 c5).resolve_right c6)

/-- **Before the seam a bank which rides gives the values of its side**, when it does so near one time. -/
theorem rdOn_of_rid {Z : BankPair} (hp : p.good) (hC : Rig (dual p.K) C) (h : shape p x Z) (hα : SecantLift (Z s) α) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hr : ∀ t ∈ Ioo 0 c, (Z s).run t ∈ half → Rid C p x s (Z s) t)
    (hre : ∀ t ∈ Ioo 0 c, ∀ y : ℝ, (Z s).run t = realPt y → Near p x s (Z s) α t ∧ ∃ l < t, ∃ r > t, RdOn p x Z s l r)
    (h0 : ∃ t ∈ Ioo 0 c, Near p x s (Z s) α t) : RdOn p x Z s 0 c := by
  have hB := arc_of h s
  have h01 : ∀ {t}, t ∈ Ioo 0 c → t ∈ Ioo (0 : ℝ) 1 := fun ht => ⟨ht.1, ht.2.trans hc.2⟩
  have hcase : ∀ t ∈ Ioo 0 c, (Z s).run t ∈ half ∨ ∃ y : ℝ, (Z s).run t = realPt y := fun t ht => by
    rcases N7_3Fin.closed_cases (hB.half ⟨t, Ioo_subset_Icc_self (h01 ht), rfl⟩) with h | h | h
    · exact Or.inl h
    · exact absurd h (hB.fin t (Ioo_subset_Ico_self (h01 ht)))
    · exact Or.inr h
  have hall : ∀ t ∈ Ioo 0 c, Near p x s (Z s) α t := by
    have o1 : IsOpen {t | Near p x s (Z s) α t} := isOpen_iff_mem_nhds.2 fun t ht => Near.at ht
    have o2 : IsOpen {t | ∀ᶠ v in 𝓝 t, ¬Near p x s (Z s) α v} := isOpen_iff_mem_nhds.2 fun t ht => eventually_eventually_nhds.2 ht
    refine isPreconnected_Ioo.subset_left_of_subset_union o1 o2 ?_ (fun t ht => ?_) h0
    · exact disjoint_left.2 fun t h1 h2 => h2.self_of_nhds h1
    · rcases hcase t ht with h1 | ⟨y, h1⟩
      · rcases ride_dich hp hC hB hα (h01 ht) (hr t ht h1) h1 with h2 | h2
        · obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
          rw [Real.ball_eq_Ioo] at h3
          exact Or.inl ⟨t - η, by linarith, t + η, by linarith, ∅, countable_empty, fun v hv _ => (h3 v hv).2⟩
        · exact Or.inr h2
      · exact Or.inl (hre t ht y h1).1
  refine rdOn_cover countable_empty (fun t ht _ => ?_) le_rfl hc.2.le
  rcases hcase t ht with h1 | ⟨y, h1⟩
  · rcases ride_dich hp hC hB hα (h01 ht) (hr t ht h1) h1 with h2 | h2
    · obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (Ioo_mem_nhds (h01 ht).1 (h01 ht).2))
      rw [Real.ball_eq_Ioo] at h3
      refine ⟨t - η, t + η, by linarith, by linarith, ∅, countable_empty, fun v hv _ => ?_⟩
      obtain ⟨⟨⟨P, hP, e⟩, h4⟩, h5⟩ := h3 v hv
      obtain ⟨W, a1, a2, a3, a4⟩ := h4 P hP e.symm
      exact rd_of_bank hp h hα h5 e.symm a3 a1 a2 a4
    · exact absurd (hall t ht) h2.self_of_nhds
  · obtain ⟨-, l, hl, r, hr, h2⟩ := hre t ht y h1
    exact ⟨l, r, hl, hr, h2⟩

/-- **A time at which a bank is seen** is good for `rdOn_of_rid`. -/
theorem near_of_clear {Z : BankPair} (hp : p.good) (h : shape p x Z) (hα : SecantLift (Z s) α) {l r : ℝ} (hl : 0 < l) (hr : r < 1) (ht : t ∈ Ioo l r)
    (hcl : Clear p (tameWalk (dual p.K)) x (s.θ+π) (Z s) l r) : Near p x s (Z s) α t ∧ ∃ l < t, ∃ r > t, RdOn p x Z s l r := by
  obtain ⟨E, hE, h1⟩ := bank_of_clear hp (arc_of h s) hα hl (ht.1.trans ht.2) hr hcl
  exact ⟨⟨l, ht.1, r, ht.2, E, hE, fun v hv hn => (h1 v hv hn).bk⟩, l, ht.1, r, ht.2, carry_rd p hp x Z h s l r hl (ht.1.trans ht.2) hr hcl⟩

end IGBlueprint.Lib.N72_6Fin.Hlr
