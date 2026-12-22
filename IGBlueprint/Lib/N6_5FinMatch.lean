import IGBlueprint.Lib.N6_5FinLate

/-!
# Node 6.5: two changed curves with the same ends off the shore

`match_ends`: let `x₁, x₂` have the same part up to the first visit of `K` and a common tail, and
let `x₁', x₂'` be obtained from them by a change between the visit of `K` and a point of the tail.
If the changed parts and the part of the tail between the two points are off the shore of `τ`,
then `x₁'` and `x₂'` agree at both ends with middle parts off that shore.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

variable {τ : Side} {K : Set Sph}

theorem opp_opp (τ : Side) : τ.opp.opp = τ := by cases τ <;> rfl

theorem first_run {x : Curve} (hx : x.Simple) {t : ℝ} (ht : t ∈ I) : x.firstTime {x.run t} = t :=
  have h := N17_2Step.firstTime_spec (mem_trace_of (z := x) ht)
  hx h.1 ht h.2

/-- One changed curve: the tail of `x` from the time `m` on is a tail of `x'`, and `x'` is off
the shore between its visit of `K` and this tail. -/
theorem one_end (hK : IsClosed K) (h0 : pt 0 ∉ K) {x x' : Curve} (hx : Good x) (hx' : Good x')
    {t m : ℝ} (ht0 : 0 < t) (htm : t ≤ m) (hm : m < 1)
    (he : ends K (x.run t) x' = ends K (x.run t) x)
    (hmid : Mid K (x.run t) (shore τ) x') (hoff : ∀ q ∈ Icc t m, x.run q ∉ shore τ) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ b < 1 ∧ x'.part 0 a = x.through K ∧ x'.part b 1 = x.part m 1 ∧
      Disjoint (x'.part a b).trace (shore τ) := by
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  have htI : t ∈ I := ⟨ht0.le, htm.trans hm.le⟩
  have hmI : m ∈ I := ⟨ht0.le.trans htm, hm.le⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have ht1 := htm.trans_lt hm
  set e := x'.firstTime {x.run t} with hedef
  have heI : e ∈ I := ft_mem _ _
  have he2' : x'.part e 1 = x.part t 1 := by
    have h2 : x'.part (x'.firstTime {x.run t}) 1 = x.part (x.firstTime {x.run t}) 1 := he2
    rwa [first_run hx.1 htI] at h2
  have hstart : x'.run e = x.run t := by
    have := congrArg Curve.start he2'
    rwa [N1_1J.part_start, N1_1J.part_start] at this
  have he1' : e < 1 := by
    refine lt_of_le_of_ne heI.2 fun h => ?_
    rw [h, show x'.run 1 = pole from hx'.2.2.1, ← show x.run 1 = pole from hx.2.2.1] at hstart
    exact ht1.ne (hx.1 htI h1I hstart.symm)
  obtain ⟨θ, hθ⟩ := share hx.1 hx'.1 ht0.le ht1 le_rfl heI.1 he1' le_rfl he2'.symm
  have hmem : m ∈ Icc t 1 := ⟨htm, hm.le⟩
  have h1m : (1 : ℝ) ∈ Icc t 1 := ⟨ht1.le, le_rfl⟩
  have hfK : x'.firstTime K < 1 := hmid.1.trans_le heI.2
  have ha0 : 0 < x'.firstTime K := by
    refine lt_of_le_of_ne (ft_mem K x').1 fun h => h0 ?_
    have := first_spec hK hfK
    rwa [← h, show x'.run 0 = pt 0 from hx'.2.1] at this
  have hθm : e ≤ θ m := (hθ.mem m hmem).1
  refine ⟨x'.firstTime K, θ m, ha0, hmid.1.le.trans hθm, ?_, he1, ?_, ?_⟩
  · have := hθ.mono hmem h1m hm
    rwa [hθ.right] at this
  · have := hθ.part hx.1 hx'.1 ht0.le le_rfl heI.1 le_rfl hmem h1m hm
    rw [this, hθ.right]
  · rw [N15_1.trace_part _ ha0.le (hmid.1.le.trans hθm) (hθ.mem m hmem).2, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hqS
    rcases le_total q e with h | h
    · refine disjoint_left.1 hmid.2 ?_ hqS
      rw [N15_1.trace_part _ ha0.le hmid.1.le heI.2]
      exact mem_image_of_mem _ ⟨hq.1, h⟩
    · obtain ⟨r, hr, rfl⟩ := hθ.surj q ⟨h, hq.2.trans (hθ.mem m hmem).2⟩
      rw [hθ.run r hr] at hqS
      exact hoff r ⟨hr.1, (hθ.mono.le_iff_le hr hmem).1 hq.2⟩ hqS

/-- **Two changed curves with the same ends.** -/
theorem match_ends (hK : IsClosed K) (h0 : pt 0 ∉ K) {x₁ x₂ x₁' x₂' : Curve} (h1 : Good x₁)
    (h2 : Good x₂) (h1' : Good x₁') (h2' : Good x₂') (hthr : x₁.through K = x₂.through K)
    {s s' : ℝ} (hs : 0 < s) (hs1 : s < 1) (hs' : 0 < s') (hs1' : s' < 1)
    (htail : x₁.part s 1 = x₂.part s' 1) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo s 1) (ht₂ : t₂ ∈ Ioo s 1)
    (hoff : ∀ q ∈ Icc (min t₁ t₂) (max t₁ t₂), x₁.run q ∉ shore τ)
    (e1 : ends K (x₁.run t₁) x₁' = ends K (x₁.run t₁) x₁)
    (e2 : ends K (x₁.run t₂) x₂' = ends K (x₁.run t₂) x₂)
    (m1 : Mid K (x₁.run t₁) (shore τ) x₁') (m2 : Mid K (x₁.run t₂) (shore τ) x₂') :
    SameEndsOff τ x₁' x₂' := by
  obtain ⟨θ, hθ⟩ := share h1.1 h2.1 hs.le hs1 le_rfl hs'.le hs1' le_rfl htail
  set m := max t₁ t₂ with hm
  have hm1 : m < 1 := max_lt ht₁.2 ht₂.2
  have i2 : t₂ ∈ Icc s 1 := Ioo_subset_Icc_self ht₂
  have im : m ∈ Icc s 1 := ⟨ht₁.1.le.trans (le_max_left _ _), hm1.le⟩
  have i1 : (1 : ℝ) ∈ Icc s 1 := ⟨hs1.le, le_rfl⟩
  obtain ⟨a, b, ha, hab, hb, p1, p2, p3⟩ := one_end (τ := τ) hK h0 h1 h1' (hs.trans ht₁.1)
    (le_max_left t₁ t₂) hm1 e1 m1 fun q hq => hoff q ⟨(min_le_left _ _).trans hq.1, hq.2⟩
  rw [← hθ.run t₂ i2] at e2 m2
  have hθ2 : 0 < θ t₂ := hs'.trans_le (hθ.mem t₂ i2).1
  have hθm1 : θ m < 1 := by
    have := hθ.mono im i1 hm1
    rwa [hθ.right] at this
  obtain ⟨u, v, hu, huv, hv, q1, q2, q3⟩ := one_end (τ := τ) hK h0 h2 h2' hθ2
    (hθ.mono.monotoneOn i2 im (le_max_right t₁ t₂)) hθm1 e2 m2 fun q hq hqS => by
      obtain ⟨r, hr, rfl⟩ := hθ.surj q ⟨(hθ.mem t₂ i2).1.trans hq.1, hq.2.trans hθm1.le⟩
      rw [hθ.run r hr] at hqS
      exact hoff r ⟨(min_le_right _ _).trans ((hθ.mono.le_iff_le i2 hr).1 hq.1),
        (hθ.mono.le_iff_le hr im).1 hq.2⟩ hqS
  refine ⟨a, b, u, v, ha, hab, hb, hu, huv, hv, by rw [p1, q1, hthr], ?_,
    disjoint_union_left.2 ⟨p3, q3⟩⟩
  rw [p2, q2, hθ.part h1.1 h2.1 hs.le le_rfl hs'.le le_rfl im i1 hm1, hθ.right]

end IGBlueprint.Lib.N6_5Fin
