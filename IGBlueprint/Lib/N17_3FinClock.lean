import IGBlueprint.Lib.N17_1FinBet
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N3_2Star

/-!
# Node 17.3: intervals of traversal under a change of clock

`Laid q A E u v`: the path `q` traverses the chambers `E i`, `i ∈ A`, during the disjoint dense intervals
`[u i, v i]`. This is preserved by homeomorphisms, by reversal and by monotone changes of clock.
`curve_eq`: a curve is determined by its pieces on such intervals and by their order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- The curve `c` is the path `q` read on the clock `φ`. -/
structure Clocked (c : Curve) (q : ℝ → Sph) (φ : ℝ → ℝ) : Prop where
  mono : MonotoneOn φ I
  maps : MapsTo φ I I
  surj : SurjOn φ I I
  run : ∀ s ∈ I, c.run (φ s) = q s

theorem clocked_fun {q : ℝ → Sph} (hq : ContinuousOn q I) : ∃ φ, Clocked (Curve.ofFun q) q φ := by
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock hq
  refine ⟨fun s => φ (projIcc 0 1 zero_le_one s), fun s _ t _ hst => ?_, fun s _ => (φ _).2, fun t ht => ?_,
    fun s hs => ?_⟩
  · exact Subtype.coe_le_coe.2 (h1 (monotone_projIcc _ hst))
  · obtain ⟨u, hu⟩ := h2 ⟨t, ht⟩
    refine ⟨u, u.2, ?_⟩
    show (φ (projIcc 0 1 zero_le_one (u : ℝ)) : ℝ) = t
    rw [projIcc_of_mem zero_le_one u.2]
    exact congrArg Subtype.val hu
  · show (Curve.ofFun q).run (φ (projIcc 0 1 zero_le_one s)) = q s
    rw [projIcc_of_mem zero_le_one hs]
    exact h3 ⟨s, hs⟩

namespace Clocked

variable {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ)
include h

theorem lt_of {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) (hne : q s ≠ q t) : φ s < φ t := by
  refine lt_of_le_of_ne (h.mono hs ht hst.le) fun e => hne ?_
  rw [← h.run s hs, ← h.run t ht, e]

theorem first {x : Sph} {s : ℝ} (hs : s ∈ I) (hx : q s = x) (hm : ∀ u ∈ I, q u = x → s ≤ u) :
    c.firstTime {x} = φ s := by
  refine le_antisymm (N16_1Fin.firstTime_le (h.maps hs) ((h.run s hs).trans hx))
    (N16_1Fin.le_firstTime (h.maps hs) fun r hr he => ?_)
  obtain ⟨u, hu, rfl⟩ := h.surj hr
  exact h.mono hs hu (hm u hu ((h.run u hu).symm.trans he))

theorem last {x : Sph} {s : ℝ} (hs : s ∈ I) (hx : q s = x) (hm : ∀ u ∈ I, q u = x → u ≤ s) :
    sSup (c.times x) = φ s := by
  have h1 : IsGreatest (c.times x) (φ s) := by
    refine ⟨⟨h.maps hs, (h.run s hs).trans hx⟩, ?_⟩
    rintro r ⟨hr, he⟩
    obtain ⟨u, hu, rfl⟩ := h.surj hr
    exact h.mono hu hs (hm u hu ((h.run u hu).symm.trans he))
  exact h1.csSup_eq

theorem image {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    c.run '' Icc (φ s) (φ t) ⊆ q '' Icc s t := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, rfl⟩ := h.surj ⟨(h.maps hs).1.trans hr.1, hr.2.trans (h.maps ht).2⟩
  have hm : max s (min u t) ∈ I :=
    ⟨hs.1.trans (le_max_left _ _), max_le hs.2 ((min_le_right _ _).trans ht.2)⟩
  refine ⟨max s (min u t), ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩, ?_⟩
  rw [← h.run _ hm]
  congr 1
  rcases le_total u t with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total s u with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2]; exact le_antisymm hr.1 (h.mono hu hs h2)
  · rw [min_eq_right h1, max_eq_right hst]
    exact le_antisymm (h.mono ht hu h1) hr.2

theorem image' {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : q '' Icc s t ⊆ c.run '' Icc (φ s) (φ t) := by
  rintro _ ⟨r, hr, rfl⟩
  have hr' : r ∈ I := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  exact ⟨φ r, ⟨h.mono hs hr' hr.1, h.mono hr' ht hr.2⟩, h.run r hr'⟩

/-- The part of the curve between two times of the path. -/
theorem part (hq : ContinuousOn q I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) (hlt : φ s < φ t) :
    c.part (φ s) (φ t) = Curve.ofFun fun r => q (s + (t - s) * r) := by
  have hin : ∀ u : I, s + (t - s) * u ∈ I := fun u => by
    have h0 := mul_nonneg (sub_nonneg.2 hst) u.2.1
    have h1 := mul_le_of_le_one_right (sub_nonneg.2 hst) u.2.2
    exact ⟨by linarith [hs.1], by linarith [ht.2]⟩
  have hin' : ∀ u : I, s ≤ s + (t - s) * u ∧ s + (t - s) * u ≤ t := fun u => by
    have h0 := mul_nonneg (sub_nonneg.2 hst) u.2.1
    have h1 := mul_le_of_le_one_right (sub_nonneg.2 hst) u.2.2
    exact ⟨by linarith, by linarith⟩
  have hφc : ContinuousOn φ I := by
    have hm : Monotone fun u : I => (⟨φ u, h.maps u.2⟩ : I) := fun u v huv =>
      Subtype.coe_le_coe.1 (h.mono u.2 v.2 huv)
    have hsur : Function.Surjective fun u : I => (⟨φ u, h.maps u.2⟩ : I) := fun v => by
      obtain ⟨u, hu, he⟩ := h.surj v.2
      exact ⟨⟨u, hu⟩, Subtype.ext he⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (hm.continuous_of_surjective hsur)
  have hq' : Continuous fun u : I => q (s + (t - s) * u) :=
    hq.comp_continuous (by fun_prop) hin
  let p : RawCurve := ⟨fun u => q (s + (t - s) * u), hq'⟩
  have hcr := N17_2Window.continuous_run c
  let r : RawCurve := ⟨fun u => c.run (φ s + (φ t - φ s) * u), by fun_prop⟩
  have e1 : Curve.ofFun (fun r => q (s + (t - s) * r)) = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun u => rfl
  have e2 : c.part (φ s) (φ t) = Curve.ofRaw r := N1_2.ofFun_eq_ofRaw (q := r) fun u => rfl
  rw [e1, e2]
  have hd : 0 < φ t - φ s := sub_pos.2 hlt
  have hmem : ∀ u : I, (φ (s + (t - s) * u) - φ s) / (φ t - φ s) ∈ I := fun u =>
    ⟨div_nonneg (sub_nonneg.2 (h.mono hs (hin u) (hin' u).1)) hd.le,
      (div_le_one hd).2 (sub_le_sub_right (h.mono (hin u) ht (hin' u).2) _)⟩
  symm
  refine N6_3.ofRaw_comp_mono (ψ := fun u => ⟨_, hmem u⟩) ?_ ?_ ?_ ?_ fun u => ?_
  · refine Continuous.subtype_mk ((Continuous.sub ?_ continuous_const).div_const _) _
    exact hφc.comp_continuous (by fun_prop) hin
  · intro u v huv
    refine Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right (sub_le_sub_right (h.mono (hin u) (hin v) ?_) _) hd.le)
    have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 huv) (sub_nonneg.2 hst)
    linarith
  · exact Subtype.ext (by
      show (φ (s + (t - s) * (0 : ℝ)) - φ s) / _ = 0
      rw [mul_zero, add_zero, sub_self, zero_div])
  · exact Subtype.ext (by
      show (φ (s + (t - s) * (1 : ℝ)) - φ s) / _ = 1
      rw [mul_one, add_sub_cancel, div_self hd.ne'])
  · show q (s + (t - s) * u) = c.run (φ s + (φ t - φ s) * ((φ (s + (t - s) * u) - φ s) / (φ t - φ s)))
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, h.run _ (hin u)]

end Clocked

/-! ### Traversal of a family of chambers -/

/-- The path `q` traverses the chambers `E i` during disjoint dense intervals. -/
structure Laid (q : ℝ → Sph) (A : Set ℕ) (E : ℕ → Chamber) (u v : ℕ → ℝ) : Prop where
  data : N17_2Glue.Data A u v
  enter : ∀ i ∈ A, q (u i) = (E i).enter
  leave : ∀ i ∈ A, q (v i) = (E i).leave
  inside : ∀ i ∈ A, q '' Icc (u i) (v i) ⊆ closure (E i).U
  rim : ∀ i ∈ A, frontier (E i).U ⊆ q '' Icc (u i) (v i)
  ne : ∀ i ∈ A, (E i).enter ≠ (E i).leave

namespace Laid

variable {q : ℝ → Sph} {A : Set ℕ} {E : ℕ → Chamber} {u v : ℕ → ℝ}

theorem mem_u (h : Laid q A E u v) {i : ℕ} (hi : i ∈ A) : u i ∈ I := by
  obtain ⟨h1, h2, h3⟩ := h.data.1 i hi
  exact ⟨h1, h2.le.trans h3⟩

theorem mem_v (h : Laid q A E u v) {i : ℕ} (hi : i ∈ A) : v i ∈ I := by
  obtain ⟨h1, h2, h3⟩ := h.data.1 i hi
  exact ⟨h1.trans h2.le, h3⟩

/-- The image under a homeomorphism of the sphere. -/
theorem move (h : Laid q A E u v) (T : Sph ≃ₜ Sph) : Laid (T ∘ q) A (fun i => (E i).image T) u v where
  data := h.data
  enter i hi := congrArg T (h.enter i hi)
  leave i hi := congrArg T (h.leave i hi)
  inside i hi := by
    show _ ⊆ closure (T '' (E i).U)
    rw [image_comp, ← T.image_closure]; exact image_mono (h.inside i hi)
  rim i hi := by
    show frontier (T '' (E i).U) ⊆ _
    rw [image_comp, ← T.image_frontier]; exact image_mono (h.rim i hi)
  ne i hi e := h.ne i hi (T.injective e)

/-- The reversed path. -/
theorem back (h : Laid q A E u v) :
    Laid (fun s => q (1 - s)) A (fun i => (E i).flip) (fun i => 1 - v i) fun i => 1 - u i := by
  have hset : ∀ a b : ℝ, (fun s => q (1 - s)) '' Icc (1 - b) (1 - a) = q '' Icc a b := by
    intro a b
    rw [show (fun s => q (1 - s)) = q ∘ fun s => 1 - s from rfl, image_comp, image_const_sub_Icc]
    simp
  refine ⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun a b ha hab hb => ?_⟩, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi e => h.ne i hi e.symm⟩
  · obtain ⟨h1, h2, h3⟩ := h.data.1 i hi
    exact ⟨by linarith, by linarith, by linarith⟩
  · rcases h.data.2.1 i hi j hj hij with h1 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · obtain ⟨i, hi, x, ⟨h1, h2⟩, h3, h4⟩ := h.data.2.2 (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
    exact ⟨i, hi, 1 - x, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · show q (1 - (1 - v i)) = _
    rw [sub_sub_cancel]; exact h.leave i hi
  · show q (1 - (1 - u i)) = _
    rw [sub_sub_cancel]; exact h.enter i hi
  · rw [hset]; exact h.inside i hi
  · rw [hset]; exact h.rim i hi

/-- The change of clock. -/
theorem clock (h : Laid q A E u v) {c : Curve} {φ : ℝ → ℝ} (hφ : Clocked c q φ) :
    Laid c.run A E (φ ∘ u) (φ ∘ v) := by
  have hlt : ∀ i ∈ A, φ (u i) < φ (v i) := fun i hi =>
    hφ.lt_of (h.mem_u hi) (h.mem_v hi) (h.data.1 i hi).2.1 (by
      rw [h.enter i hi, h.leave i hi]; exact h.ne i hi)
  refine ⟨⟨fun i hi => ⟨(hφ.maps (h.mem_u hi)).1, hlt i hi, (hφ.maps (h.mem_v hi)).2⟩, fun i hi j hj hij => ?_,
    fun a b ha hab hb => ?_⟩, fun i hi => (hφ.run _ (h.mem_u hi)).trans (h.enter i hi),
    fun i hi => (hφ.run _ (h.mem_v hi)).trans (h.leave i hi),
    fun i hi => (hφ.image (h.mem_u hi) (h.mem_v hi) (h.data.1 i hi).2.1.le).trans (h.inside i hi),
    fun i hi => (h.rim i hi).trans (hφ.image' (h.mem_u hi) (h.mem_v hi)), h.ne⟩
  · exact (h.data.2.1 i hi j hj hij).imp (hφ.mono (h.mem_v hi) (h.mem_u hj)) (hφ.mono (h.mem_v hj) (h.mem_u hi))
  · obtain ⟨a₁, ha₁, hab₁⟩ := exists_between hab
    obtain ⟨b₁, hb₁, hb₂⟩ := exists_between hab₁
    obtain ⟨s, hs, rfl⟩ := hφ.surj (show a₁ ∈ I from ⟨by linarith, by linarith⟩)
    obtain ⟨t, ht, rfl⟩ := hφ.surj (show b₁ ∈ I from ⟨by linarith, by linarith⟩)
    have hst : s < t := by
      by_contra hn
      exact absurd (hφ.mono ht hs (not_lt.1 hn)) (not_le.2 hb₁)
    obtain ⟨i, hi, x, ⟨h1, h2⟩, h3, h4⟩ := h.data.2.2 s t hs.1 hst ht.2
    have k1 : φ (u i) < b := (hφ.mono (h.mem_u hi) ht (h3.trans h2).le).trans_lt hb₂
    have k2 : a < φ (v i) := ha₁.trans_le (hφ.mono hs (h.mem_v hi) (h1.trans h4).le)
    obtain ⟨y, hy1, hy2⟩ := exists_between (show max a (φ (u i)) < min b (φ (v i)) from
      max_lt (lt_min hab k2) (lt_min k1 (hlt i hi)))
    exact ⟨i, hi, y, ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩,
      (le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩

/-- The change of clock keeps the order. -/
theorem clock_order (h : Laid q A E u v) {c : Curve} {φ : ℝ → ℝ} (hφ : Clocked c q φ) {i j : ℕ} (hi : i ∈ A)
    (hj : j ∈ A) (hij : i ≠ j) : φ (v i) ≤ φ (u j) ↔ v i ≤ u j := by
  refine ⟨fun h1 => ?_, hφ.mono (h.mem_v hi) (h.mem_u hj)⟩
  rcases h.data.2.1 i hi j hj hij with h2 | h2
  · exact h2
  · have h3 := ((h.clock hφ).data.1 i hi).2.1
    have h4 := ((h.clock hφ).data.1 j hj).2.1
    have h5 := hφ.mono (h.mem_v hj) (h.mem_u hi) h2
    exact absurd (h3.trans_le h1) (not_lt.2 (h4.le.trans h5))

/-- **A curve is determined by its pieces and their order.** -/
theorem curve_eq {c c' : Curve} {u' v' : ℕ → ℝ} (h : Laid c.run A E u v) (h' : Laid c'.run A E u' v')
    (ho : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i ≤ u j ↔ v' i ≤ u' j))
    (hp : ∀ i ∈ A, c.part (u i) (v i) = c'.part (u' i) (v' i)) : c = c' := by
  refine N1_2.eq_of_fd_eq_zero (le_antisymm ?_ (IGBlueprint.Lib.fd_nonneg _ _))
  refine N17_2Glue.fd_le_of_pieces h.data h'.data ho fun i hi => ?_
  rw [hp i hi]; exact N17_2Layout.fd_self_le _ le_rfl

end Laid

/-! ### Moved and reversed curves -/

theorem homeo_run {c : Curve} (T : Sph ≃ₜ Sph) : ContinuousOn (T ∘ c.run) I :=
  T.continuous.comp_continuousOn (N1_2.continuousOn_run c)

theorem back_run {q : ℝ → Sph} (hq : ContinuousOn q I) : ContinuousOn (fun s => q (1 - s)) I :=
  hq.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem map_fun (c : Curve) (T : SphereMap) : c.map T = Curve.ofFun (T ∘ c.run) := rfl

theorem rev_map_fun (c : Curve) (T : Sph ≃ₜ Sph) :
    c.rev.map T = Curve.ofFun fun s => (T ∘ c.run) (1 - s) := by
  rw [← N3_2.rev_map isCompact_univ (subset_univ _) T.continuous.continuousOn]
  let p : RawCurve := ⟨fun u => T (c.run u), by
    have := N17_2Window.continuous_run c; exact T.continuous.comp (by fun_prop)⟩
  have e : c.map T = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q := p) fun u => rfl
  rw [e, N17_2Rev.rev_ofRaw]
  exact (N1_2.ofFun_eq_ofRaw (q := N17_2Rev.revRaw p) fun u => rfl).symm

/-- A part of a curve, moved. -/
theorem part_move (c : Curve) (T : Sph ≃ₜ Sph) (a b : ℝ) :
    Curve.ofFun (fun r => (T ∘ c.run) (a + (b - a) * r)) = (c.part a b).map T := by
  let p : RawCurve := ⟨fun u => c.run (a + (b - a) * u), by
    have := N17_2Window.continuous_run c; fun_prop⟩
  have e : c.part a b = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q := p) fun u => rfl
  rw [e, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) T.continuous.continuousOn]
  exact N1_2.ofFun_eq_ofRaw fun u => rfl

/-- A part of a curve, reversed and moved. -/
theorem part_back (c : Curve) (T : Sph ≃ₜ Sph) (a b : ℝ) :
    Curve.ofFun (fun r => (T ∘ c.run) (1 - ((1 - b) + ((1 - a) - (1 - b)) * r))) = (c.part a b).rev.map T := by
  let p : RawCurve := ⟨fun u => c.run (a + (b - a) * u), by
    have := N17_2Window.continuous_run c; fun_prop⟩
  have e : c.part a b = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q := p) fun u => rfl
  rw [e, N17_2Rev.rev_ofRaw, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) T.continuous.continuousOn]
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  show T (c.run (a + (b - a) * (1 - (u : ℝ)))) = T (c.run _)
  congr 2; ring

end IGBlueprint.Lib.N17_3Fin
