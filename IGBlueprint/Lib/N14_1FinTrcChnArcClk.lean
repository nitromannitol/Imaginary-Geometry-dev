import IGBlueprint.Lib.N14_1FinTrcTrfLowS

/-!
# The crossing of a lower part on a clock

`low_clock`: a lower part `ℓ` which passes the test, given on a clock `F`, is on its exterior part up to a time `u₁` and on its crossing from then on.
`SameArc`: two clocks of one arc; they run through its points in the same order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N11_3Fin (seg seg_rev seg_after seg_through seg_trace seg_ends run_cont)

local notation "I" => unitInterval

/-- The two clocks `F` on `[u₁, 1]` and `F'` on `[u₁', 1]` run through the same points in the same order. -/
structure SameArc (F F' : ℝ → Sph) (u₁ u₁' : ℝ) : Prop where
  pts : ∀ u ∈ Icc u₁ 1, ∃ u' ∈ Icc u₁' 1, F' u' = F u
  ord : ∀ u ∈ Icc u₁ 1, ∀ v ∈ Icc u₁ 1, ∀ u' ∈ Icc u₁' 1, ∀ v' ∈ Icc u₁' 1, F' u' = F u → F' v' = F v → u < v → u' < v'

theorem lin_mem₁ {u₁ x : ℝ} (hu : u₁ ∈ I) (hx : x ∈ I) : u₁ + (1 - u₁) * x ∈ Icc u₁ 1 :=
  ⟨by nlinarith [hu.2, hx.1], by nlinarith [hu.2, hx.2]⟩

theorem lin_inv {u₁ u : ℝ} (hu : u₁ < 1) (h : u ∈ Icc u₁ 1) : ∃ x ∈ I, u = u₁ + (1 - u₁) * x := by
  have h0 : 0 < 1 - u₁ := by linarith
  refine ⟨(u - u₁) / (1 - u₁), ⟨div_nonneg (by linarith [h.1]) h0.le, (div_le_one h0).2 (by linarith [h.2])⟩, ?_⟩
  field_simp; ring

theorem same_arc {F F' : ℝ → Sph} {u₁ u₁' : ℝ} (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) (hi : InjOn F I)
    (hu : u₁ ∈ Ico (0 : ℝ) 1) (hu' : u₁' ∈ Ico (0 : ℝ) 1) (e : seg F u₁ 1 = seg F' u₁' 1) : SameArc F F' u₁ u₁' := by
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hI : u₁ ∈ I := ⟨hu.1, hu.2.le⟩
  have hI' : u₁' ∈ I := ⟨hu'.1, hu'.2.le⟩
  have hsub : Icc u₁ 1 ⊆ I := Icc_subset_Icc_left hu.1
  have hc : ContinuousOn (fun x => F (u₁ + (1 - u₁) * x)) I := hF.comp (by fun_prop) fun x hx => hsub (lin_mem₁ hI hx)
  have hc' : ContinuousOn (fun x => F' (u₁' + (1 - u₁') * x)) I := hF'.comp (by fun_prop) fun x hx => Icc_subset_Icc_left hu'.1 (lin_mem₁ hI' hx)
  obtain ⟨φ, m, sj, r⟩ := N5_2Fin.exists_clock hc
  obtain ⟨φ', m', sj', r'⟩ := N5_2Fin.exists_clock hc'
  have ek : (Curve.ofFun fun x => F (u₁ + (1 - u₁) * x)).run = (Curve.ofFun fun x => F' (u₁' + (1 - u₁') * x)).run := congrArg Curve.run e
  refine ⟨?_, ?_⟩
  · intro u hu2
    have ht := seg_trace hF hI i1
    have ht' := seg_trace hF' hI' i1
    rw [e, ht', uIcc_of_le hu.2.le, uIcc_of_le hu'.2.le] at ht
    have h1 : F u ∈ F '' Icc u₁ 1 := ⟨u, hu2, rfl⟩
    rwa [← ht] at h1
  · intro u hu2 v hv u' hu3 v' hv' e1 e2 huv
    obtain ⟨x, hx, rfl⟩ := lin_inv hu.2 hu2
    obtain ⟨y, hy, rfl⟩ := lin_inv hu.2 hv
    obtain ⟨x', hx', rfl⟩ := lin_inv hu'.2 hu3
    obtain ⟨y', hy', rfl⟩ := lin_inv hu'.2 hv'
    by_contra hn
    have h1' : 0 < 1 - u₁' := by linarith [hu'.2]
    have h1 : 0 < 1 - u₁ := by linarith [hu.2]
    have hyx : y' ≤ x' := by nlinarith [not_lt.1 hn]
    have hxy : x < y := by nlinarith
    -- a point is met at one time of the clock
    have key : ∀ {x x' : ℝ} (hx : x ∈ I) (hx' : x' ∈ I), F' (u₁' + (1 - u₁') * x') = F (u₁ + (1 - u₁) * x) → (φ' ⟨x', hx'⟩ : ℝ) = φ ⟨x, hx⟩ := by
      intro x x' hx hx' h2
      obtain ⟨z, hz⟩ := sj (φ' ⟨x', hx'⟩)
      have h3 := r z
      rw [hz, ek, r' ⟨x', hx'⟩] at h3
      have h4 := hi (hsub (lin_mem₁ hI hx)) (hsub (lin_mem₁ hI z.2)) (h2.symm.trans h3)
      have h5 : x = z := mul_left_cancel₀ h1.ne' (add_left_cancel h4)
      rw [← hz]; congr 2; exact Subtype.ext h5.symm
    have k1 := key hx hx' e1
    have k2 := key hy hy' e2
    have k3 : (φ ⟨y, hy⟩ : ℝ) ≤ φ ⟨x, hx⟩ := by rw [← k1, ← k2]; exact m' (show (⟨y', hy'⟩ : I) ≤ ⟨x', hx'⟩ from hyx)
    have k4 : φ ⟨x, hx⟩ = φ ⟨y, hy⟩ := le_antisymm (m (show (⟨x, hx⟩ : I) ≤ ⟨y, hy⟩ from hxy.le)) k3
    have k5 := (r ⟨x, hx⟩).symm.trans ((congrArg (fun z : I => (Curve.ofFun fun x => F (u₁ + (1 - u₁) * x)).run z) k4).trans (r ⟨y, hy⟩))
    have k6 := hi (hsub (lin_mem₁ hI hx)) (hsub (lin_mem₁ hI hy)) k5
    nlinarith

variable {Q : Tst}

/-- **The clock of a lower part.** -/
theorem low_clock (hQ : Q.ok) {F : ℝ → Sph} (hF : ContinuousOn F I) {ℓ : Curve} (e : ℓ = Curve.ofFun F) (h : LowG Q ℓ) :
    ∃ u₁ ∈ Ico (0 : ℝ) 1, crs Q.E ℓ = seg F u₁ 1 ∧ (∀ u ∈ Icc 0 u₁, F u ∈ Q.U) ∧ (crs Q.E ℓ).trace = F '' Icc u₁ 1 ∧ F 1 ∈ Q.E.w ∧
      F u₁ ∈ Q.E.v := by
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have e1 : ℓ = seg F 0 1 := by rw [e]; unfold seg; simp
  have e2 : ℓ.rev = seg F 1 0 := by rw [e1, seg_rev hF i0 i1]
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through hF i1 i0 (N11_3Fin.v_closed hQ.box)
  have a4 := seg_after hF i1 i0 hx
  have hxI : 1 + (0 - 1) * x ∈ I := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hfin : F 1 ∈ Q.E.w := by have := h.stop; rwa [e1, (seg_ends hF i0 i1).2] at this
  have c1 : crs Q.E ℓ = seg F (1 + (0 - 1) * x) 1 := by unfold crs; rw [e2, a3, seg_rev hF i1 hxI]
  have c2 : pre Q.E ℓ = seg F 0 (1 + (0 - 1) * x) := by
    rw [pre_eq hQ, e2, a3]
    rw [show (seg F 1 0).after (seg F 1 (1 + (0 - 1) * x)) = seg F (1 + (0 - 1) * x) 0 from a4, seg_rev hF hxI i0]
  have hv : F (1 + (0 - 1) * x) ∈ Q.E.v := by have := h.ext.1; rwa [c2, (seg_ends hF i0 hxI).2] at this
  have hlt : 1 + (0 - 1) * x < 1 := by
    refine lt_of_le_of_ne hxI.2 fun h1 => ?_
    rw [h1] at hv
    obtain ⟨z, ⟨hz, e3⟩, e4⟩ := hv
    obtain ⟨z', ⟨hz', e5⟩, e6⟩ := hfin
    have := hQ.box.2.1 hz hz' (e4.trans e6.symm)
    rw [this, e5] at e3; norm_num at e3
  refine ⟨_, ⟨hxI.1, hlt⟩, c1, fun u hu => h.out ?_, ?_, hfin, hv⟩
  · rw [c2, seg_trace hF i0 hxI, uIcc_of_le hxI.1]; exact ⟨u, hu, rfl⟩
  · rw [c1, seg_trace hF hxI i1, uIcc_of_le hxI.2]

end IGBlueprint.Lib.N14_1FinTrc
