import IGBlueprint.Lib.N72_4FinLndLaw
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N15_1

/-!
# Node 72.4, `LandEnd`: the probe lands where the excursion ends

`follow`: a curve `D` which has a part in common with `A` passes the point `A.run t` before it passes later points of `A`. `lands_at`: if `(a, t)` is an
excursion of `A` which ends at `x` and `D = C + z` joins `A` before `t`, then `C` lands at `x - z` after a jump.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Lnd

open IGBlueprint IGBlueprint.Lib

theorem part_clock (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : ∃ φ, N62_7Fin.Clocked (fun s => c.run (a + (b-a)*s)) φ :=
  N62_7Fin.exists_clocked ((N1_2.continuousOn_run c).comp (by fun_prop) fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)

/-- A time of a part. -/
theorem part_time {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b) : (r - a) / (b - a) ∈ Icc (0 : ℝ) 1 ∧ a + (b - a) * ((r - a) / (b - a)) = r := by
  have h : 0 < b - a := sub_pos.2 hab
  exact ⟨⟨div_nonneg (by linarith [hr.1]) h.le, (div_le_one h).2 (by linarith [hr.2])⟩, by field_simp; ring⟩

/-- **The curve `D` follows `A`.** -/
theorem follow {D A : Curve} {σ σ' v b t : ℝ} (hσ : 0 ≤ σ) (hσσ : σ < σ') (hσ' : σ' ≤ 1) (hv : 0 ≤ v) (hvt : v < t) (htb : t < b) (hb : b ≤ 1)
    (h : D.part σ σ' = A.part v b) :
    ∃ τ ∈ Icc σ σ', D.run τ = A.run t ∧ ∀ r ∈ Icc σ τ, D.run r ≠ A.run t → D.run r ∈ A.run '' Ico v t := by
  have hvb := hvt.trans htb
  obtain ⟨φ, hφ⟩ := part_clock D hσ hσσ.le hσ'
  obtain ⟨ψ, hψ⟩ := part_clock A hv hvb.le hb
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, (A.part v b).run (φ s) = D.run (σ + (σ' - σ) * s) := fun s hs => by rw [← h]; exact hφ.run s hs
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, (A.part v b).run (ψ s) = A.run (v + (b - v) * s) := hψ.run
  obtain ⟨m0, k0⟩ := part_time hvb ⟨hvt.le, htb.le⟩
  set u₀ := (t - v) / (b - v)
  obtain ⟨u₁, m1, k1⟩ := hφ.surj (hψ.maps m0)
  have hs : 0 < σ' - σ := sub_pos.2 hσσ
  have hw : 0 < b - v := sub_pos.2 hvb
  have e3 : D.run (σ + (σ' - σ) * u₁) = A.run t := by rw [← e1 u₁ m1, k1, e2 u₀ m0, k0]
  refine ⟨σ + (σ' - σ) * u₁, ⟨by nlinarith [m1.1], by nlinarith [m1.2]⟩, e3, fun r hr hne => ?_⟩
  obtain ⟨m2, k2⟩ := part_time hσσ (r := r) ⟨hr.1, hr.2.trans (by nlinarith [m1.2])⟩
  set u := (r - σ) / (σ' - σ)
  have h21 : u ≤ u₁ := by
    have : (σ' - σ) * u ≤ (σ' - σ) * u₁ := by linarith [hr.2]
    exact le_of_mul_le_mul_left this hs
  obtain ⟨u₂, m3, k3⟩ := hψ.surj (hφ.maps m2)
  have e4 : D.run r = A.run (v + (b - v) * u₂) := by rw [← e2 u₂ m3, k3, e1 u m2, k2]
  have h3 : u₂ < u₀ := by
    by_contra hn
    have h4 := hψ.mono m0 m3 (not_lt.1 hn)
    have h5 := hφ.mono m2 m1 h21
    have h6 : ψ u₂ = ψ u₀ := le_antisymm (by rw [k3, ← k1]; exact h5) h4
    refine hne ?_
    rw [e4, ← e2 u₂ m3, h6, e2 u₀ m0, k0]
  exact ⟨v + (b - v) * u₂, ⟨by nlinarith [m3.1], by nlinarith [k0]⟩, e4.symm⟩

/-- The points between the ends of an excursion. -/
theorem open_mem {A : Curve} (hA : A.Simple) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) {S : Set Sph} (h : (A.part a t).openTrace ⊆ S)
    {r : ℝ} (hr : r ∈ Ioo a t) : A.run r ∈ S := by
  obtain ⟨φ, hφ⟩ := part_clock A ha hat.le ht
  obtain ⟨m, k⟩ := part_time hat (Ioo_subset_Icc_self hr)
  have hs : 0 < t - a := sub_pos.2 hat
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrI : r ∈ unitInterval := ⟨ha.trans hr.1.le, hr.2.le.trans ht⟩
  refine h ⟨φ ((r - a) / (t - a)), ⟨lt_of_le_of_ne (hφ.maps m).1 fun e => ?_, lt_of_le_of_ne (hφ.maps m).2 fun e => ?_⟩, ?_⟩
  · have h1 := hφ.run _ m
    rw [← e, ← hφ.zero, hφ.run 0 m0] at h1
    simp only [k, mul_zero, add_zero] at h1
    exact hr.1.ne (hA ⟨ha, hat.le.trans ht⟩ hrI h1)
  · have h1 := hφ.run _ m
    rw [e, ← hφ.one, hφ.run 1 m1] at h1
    simp only [k, mul_one, add_sub_cancel] at h1
    exact hr.2.ne' (hA ⟨ha.trans hat.le, ht⟩ hrI h1)
  · refine (hφ.run _ m).trans ?_
    simp only [k]

/-- **The landing.** -/
theorem lands_at {A C : Curve} {N : Set ℝ} {z x ε a t : ℝ} (hA : A.Simple) (hC : LandsOff N C) (ht : t < 1) (ha : 0 ≤ a) (hat : a < t)
    (hx : A.run t = realPt x) (hxz : x < z) (he : (A.part a t).openTrace ⊆ half) (hJ : Joins (C.map (translate (z : ℂ))) A x ε t) : x - z ∉ N := by
  obtain ⟨σ, hσ, v, hv, σ', hσ', b, hb, h1, -, h3, h4, -⟩ := hJ
  set F : SphereMap := translate (z : ℂ) with hF
  set D := C.map F with hD
  have hFi : Function.Injective F := N5_2L.translate_injective _
  have hFr : ∀ y : ℝ, F (realPt y) = realPt (y + z) := fun y => N5_2Fin.translate_realPt z y
  have hri := N43_3Fin.realPt_injective
  have htI : t ∈ unitInterval := ⟨ha.trans hat.le, ht.le⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F ∘ C.run) ((N5_2.continuous_translate _).comp_continuousOn (N1_2.continuousOn_run C))
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, D.run (φ u) = F (C.run u) := hφ.run
  obtain ⟨τ, hτ, hτx, hτK⟩ := follow hσ.1.le hσ'.1 hσ'.2.le hv.1.le hv.2 hb.1 hb.2.le h4
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le.trans hτ.1, hτ.2.trans hσ'.2.le⟩
  -- the set of the points before the landing
  set K : Set Sph := D.run '' Icc 0 σ ∪ A.run '' Icc 0 a with hK
  have hKc : IsClosed K := by
    refine (IsCompact.union ?_ ?_).isClosed
    · exact isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run D).mono (Icc_subset_Icc le_rfl hσ.2.le))
    · exact isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run A).mono (Icc_subset_Icc le_rfl (hat.le.trans ht.le)))
  have hD0 : ∀ r ∈ Icc 0 σ, D.run r ≠ realPt x := fun r hr e => by
    rcases hr.2.eq_or_lt with h | h
    · rw [h, h1, ← hx] at e
      exact hv.2.ne (hA ⟨hv.1.le, hv.2.le.trans ht.le⟩ htI e)
    · exact h3 r ⟨hr.1, h⟩ (e ▸ hx ▸ ⟨t, htI, rfl⟩)
  have hxK : realPt x ∉ K := by
    rintro (⟨r, hr, e⟩ | ⟨r, hr, e⟩)
    · exact hD0 r hr e
    · rw [← hx] at e
      have := hA ⟨hr.1, hr.2.trans (hat.le.trans ht.le)⟩ htI e
      linarith [hr.2]
  have hreal : ∀ r ∈ Icc 0 τ, ∀ y : ℝ, D.run r = realPt y → y ≠ x → realPt y ∈ K := fun r hr y e hy => by
    rcases le_total r σ with h | h
    · exact Or.inl ⟨r, ⟨hr.1, h⟩, e⟩
    · obtain ⟨q, hq, e2⟩ := hτK r ⟨h, hr.2⟩ (by rw [e, hx]; exact fun e => hy (hri e))
      refine Or.inr ⟨q, ⟨hv.1.le.trans hq.1, ?_⟩, e2.trans e⟩
      by_contra hn
      have h5 := open_mem hA ha hat ht.le he ⟨not_le.1 hn, hq.2⟩
      rw [e2, e] at h5
      exact N7_3Fin.realPt_not_half y h5
  -- the first visit of `C`
  have hcont := N1_2.continuousOn_run C
  set S : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | C.run u = realPt (x - z)} with hS
  have hSc : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun u hu => hu.1
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hxz' : F (realPt (x - z)) = realPt x := by rw [hFr, sub_add_cancel]
  obtain ⟨u₁, m1, k1⟩ := hφ.surj hτI
  have hu1 : u₁ ∈ S := ⟨m1, hFi (by rw [hxz', ← hrun u₁ m1, k1, hτx, hx])⟩
  obtain ⟨u, hu, hmin⟩ := hSc.exists_isLeast ⟨u₁, hu1⟩
  have hu0 : 0 < u := lt_of_le_of_ne hu.1.1 fun e => by
    have h5 := hrun u hu.1
    rw [hu.2, hxz', ← e, hφ.zero] at h5
    exact hD0 0 ⟨le_rfl, hσ.1.le⟩ h5
  have hφu : φ u ≤ τ := k1 ▸ hφ.mono hu.1 m1 (hmin hu1)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt)) x hxK
  refine hC.miss .left u (x - z) ⟨⟨hu0, hu.1.2⟩, hu.2, ?_, -(x - z) - δ, ?_, ?_⟩
  · show 0 < (-1 : ℝ) * (x - z); linarith
  · show -(x - z) - δ < (-1 : ℝ) * (x - z); linarith
  rintro y ⟨r, hr, e⟩
  show (-1 : ℝ) * y ≤ _
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le.trans hu.1.2⟩
  have hyx : y ≠ x - z := fun h => by
    have := hmin (show r ∈ S from ⟨hrI, h ▸ e⟩)
    linarith [hr.2]
  by_contra hn
  have h6 : realPt (y + z) ∈ K := hreal (φ r) ⟨(hφ.maps hrI).1, (hφ.mono hrI hu.1 hr.2.le).trans hφu⟩ _ (by rw [hrun r hrI, e, hFr]) fun h => hyx (by linarith)
  have h7 : y + z ≤ x - δ := by
    by_contra h8
    refine hball ?_ h6
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t', ht', e'⟩ := hC.order .left y (x - z) r (by show 0 < (-1 : ℝ) * (x - z); linarith) (by show (-1 : ℝ) * (x - z) < -1 * y; linarith) hrI e
    ⟨u, hu.1, hu.2⟩
  have := hmin (show t' ∈ S from ⟨⟨ht'.1, ht'.2.le.trans hrI.2⟩, e'⟩)
  linarith [ht'.2, hr.2]

end IGBlueprint.Lib.N72_4Fin.Lnd
