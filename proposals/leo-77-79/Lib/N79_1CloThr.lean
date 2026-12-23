import IGBlueprint.Lib.N79_1CloExt

/-!
# Node 79.1, `RayStep`, the curves: from a common piece just before a time to a piece through the time

`go_on`: `go_prefix` for pieces. `ray_near`: a simple piece of `R`, an inner time and an open set around the point. When just before the time a
piece of `R` is a piece of a curve `S` with the property `Q`, which does not branch from `R` and does not end in the open set, then a piece
of `R` through the time is a piece of `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (ApartRays subarc_eq)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

attribute [-instance] curveTopology

theorem go_on {C S : Curve} (hC : C.Simple) (hS : LocSimple S) {x y z p q : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y ≤ z) (hz : z ≤ 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (he : S.part p q = C.part x y)
    (hn : ∀ p' q' : ℝ, 0 ≤ p' → p' < q' → q' ≤ 1 → (S.part p' q').Simple → NoBranch (C.part x z) (S.part p' q'))
    {D : Set Sph} (hD : C.run '' Icc x z ⊆ D) (hf : S.finish ∉ D) : (C.part x z).subarc S := by
  have hxz : x < z := hxy.trans_le hyz
  have hp1 : p < 1 := hpq.trans_le hq
  obtain ⟨k, hk⟩ := part_clock (locSimple_of_simple hC) hx hxz hz
  obtain ⟨l, hl⟩ := part_clock hS hp hp1 le_rfl
  have mx : x ∈ Icc x z := ⟨le_rfl, hxz.le⟩
  have my : y ∈ Icc x z := ⟨hxy.le, hyz⟩
  have mp : p ∈ Icc p 1 := ⟨le_rfl, hp1.le⟩
  have mq : q ∈ Icc p 1 := ⟨hpq.le, hq⟩
  have m1 : (1:ℝ) ∈ Icc p 1 := ⟨hp1.le, le_rfl⟩
  have h1 := hk.part x mx y my hxy.le
  have h2 := hl.part p mp q mq hpq.le
  rw [hk.left] at h1
  rw [hl.left] at h2
  have ky : k y ∈ Ioc (0:ℝ) 1 := ⟨by rw [← hk.left]; exact hk.mono mx my hxy, (hk.mem y my).2⟩
  have lq : l q ∈ Ioc (0:ℝ) 1 := ⟨by rw [← hl.left]; exact hl.mono mp mq hpq, (hl.mem q mq).2⟩
  obtain ⟨b, hb, e⟩ := go_prefix (A := C.part x z) (S := S.part p 1) (N4_5B.simple_part hC hx hxz hz) (hl.loc hS hp hp1 le_rfl) ky lq
    (by rw [h1, h2, he]) (fun b hb hs => by
      obtain ⟨q', hq', rfl⟩ := hl.surj p mp 1 m1 hp1.le b (by rw [hl.left, hl.right]; exact Ioc_subset_Icc_self hb)
      have h3 := hl.part p mp q' hq' hq'.1
      rw [hl.left] at h3
      rw [h3] at hs ⊢
      have hlt : p < q' := (hl.mono.lt_iff_lt mp hq').1 (by rw [hl.left]; exact hb.1)
      exact hn p q' hp hlt hq'.2 hs) (D := D) (by rw [N15_1.trace_part C hx hxz.le hz]; exact hD) (by rw [N31_6.finish_part]; exact hf)
  obtain ⟨q', hq', rfl⟩ := hl.surj p mp 1 m1 hp1.le b (by rw [hl.left, hl.right]; exact Ioc_subset_Icc_self hb)
  have h3 := hl.part p mp q' hq' hq'.1
  rw [hl.left, e] at h3
  exact ⟨p, ⟨hp, hp1.le⟩, q', hq', h3.symm⟩

/-- **From a piece just before a time to a piece through the time.** -/
theorem ray_near {R : Curve} (hR : LocSimple R) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hC : (R.part u v).Simple)
    {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) {D : Set Sph} (hD : IsOpen D) (hin : (R.part u v).run τ ∈ D) {Q : Curve → Prop}
    (H : ∀ σ ∈ Ioo (0:ℝ) 1, R.run σ ∈ D → ∀ κ < σ, ∃ S, Q S ∧ LocSimple S ∧ S.finish ∉ D ∧ ApartRays R S ∧
      ∃ u' v', κ < u' ∧ u' < v' ∧ v' < σ ∧ (R.part u' v').subarc S) :
    ∃ S, Q S ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧ ((R.part u v).part a b).subarc S := by
  obtain ⟨k, hk⟩ := part_clock hR hu huv hv
  have mu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have mv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  obtain ⟨σ, hσ, rfl⟩ := hk.surj u mu v mv huv.le τ (by rw [hk.left, hk.right]; exact Ioo_subset_Icc_self hτ)
  have h1 : u < σ := (hk.mono.lt_iff_lt mu hσ).1 (by rw [hk.left]; exact hτ.1)
  have h2 : σ < v := (hk.mono.lt_iff_lt hσ mv).1 (by rw [hk.right]; exact hτ.2)
  rw [hk.run σ hσ] at hin
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run R).continuousAt.eventually (hD.mem_nhds hin))
  obtain ⟨S, hQ, hS, hf, hap, u', v', h3, h4, h5, h6⟩ := H σ ⟨hu.trans_lt h1, h2.trans_le hv⟩ hin (max u (σ - e / 2)) (max_lt h1 (by linarith))
  have h7 : u < u' := (le_max_left _ _).trans_lt h3
  have h8 : σ - e / 2 < u' := (le_max_right _ _).trans_lt h3
  set z := min v (σ + e / 2) with hz
  have h9 : σ < z := lt_min h2 (by linarith)
  have h10 : z ≤ σ + e / 2 := min_le_right _ _
  have mu' : u' ∈ Icc u v := ⟨h7.le, by linarith⟩
  have mv' : v' ∈ Icc u v := ⟨by linarith, by linarith⟩
  have mz : z ∈ Icc u v := ⟨by linarith, min_le_left _ _⟩
  have k0 := (hk.mem u' mu').1
  have k1 := (hk.mem z mz).2
  have k2 := hk.mono mu' mv' h4
  have k3 := hk.mono mv' hσ h5
  have k4 := hk.mono hσ mz h9
  have e1 := hk.part u' mu' v' mv' h4.le
  have e2 := hk.part u' mu' z mz (by linarith)
  rw [← e1] at h6
  obtain ⟨p, q, hp, hpq, hq, e3⟩ := subarc_eq hC k0 k2 (hk.mem v' mv').2 h6
  refine ⟨S, hQ, k u', k z, k0, k2.trans k3, k4, k1, go_on hC hS k0 k2 (k3.trans k4).le k1 hp hpq hq e3 (fun p' q' a1 a2 a3 a4 => ?_) (D := D) ?_ hf⟩
  · rw [e2]
    refine hap u' z p' q' (hu.trans h7.le) (by linarith) (mz.2.trans hv) a1 a2 a3 ?_ a4
    rw [← e2]; exact N4_5B.simple_part hC k0 (k2.trans (k3.trans k4)) k1
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hk.surj u' mu' z mz (by linarith) t ht
    rw [hk.run x ⟨h7.le.trans hx.1, hx.2.trans mz.2⟩]
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])

end IGBlueprint.Lib.N79_1Clo
