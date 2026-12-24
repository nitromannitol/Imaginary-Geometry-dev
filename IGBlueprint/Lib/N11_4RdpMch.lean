import IGBlueprint.Lib.N11_4SideMatch

/-!
# Node 11.4, `DepPart`: a curve restored from its record matches where the record does

`Mat Z x x' p q p' q'`: the pieces of `x` on `[p, q]` and of `x'` on `[p', q']` match in `Z`, in order.
`restore_match`: two simple curves with the same missing ends whose records match in `Z` match in `Z`.
`through_match`: two curves which match in `Z` and reach a closed set within `Z` have the same path up to there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

/-- Matching of two pieces, by an increasing map of the times. -/
def Mat (Z : Region) (x x' : Curve) (p q p' q' : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc p q) ∧ φ '' Icc p q = Icc p' q' ∧
    ∀ t ∈ Icc p q, x.run t ∈ Z ∨ x'.run (φ t) ∈ Z → x.run t = x'.run (φ t)

variable {Z : Region} {x x' : Curve}

theorem ends_of {φ : ℝ → ℝ} {p q p' q' : ℝ} (hpq : p ≤ q) (h : StrictMonoOn φ (Icc p q)) (e : φ '' Icc p q = Icc p' q') :
    φ p = p' ∧ φ q = q' := by
  have hp : p ∈ Icc p q := ⟨le_rfl, hpq⟩
  have hq : q ∈ Icc p q := ⟨hpq, le_rfl⟩
  have mp : φ p ∈ Icc p' q' := e ▸ mem_image_of_mem φ hp
  have mq : φ q ∈ Icc p' q' := e ▸ mem_image_of_mem φ hq
  have h' : p' ≤ q' := mp.1.trans mp.2
  obtain ⟨a, ha, ea⟩ : p' ∈ φ '' Icc p q := e ▸ ⟨le_rfl, h'⟩
  obtain ⟨b, hb, eb⟩ : q' ∈ φ '' Icc p q := e ▸ ⟨h', le_rfl⟩
  exact ⟨le_antisymm (ea ▸ h.monotoneOn hp ha ha.1) mp.1, le_antisymm mq.2 (eb ▸ h.monotoneOn hb hq hb.2)⟩

theorem Mat.glue {p q r p' q' r' : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) (h1 : Mat Z x x' p q p' q') (h2 : Mat Z x x' q r q' r') :
    Mat Z x x' p r p' r' := by
  obtain ⟨φ, m1, e1, k1⟩ := h1
  obtain ⟨χ, m2, e2, k2⟩ := h2
  obtain ⟨a1, a2⟩ := ends_of hpq m1 e1
  obtain ⟨b1, b2⟩ := ends_of hqr m2 e2
  have hp' : p' ≤ q' := a1 ▸ a2 ▸ m1.monotoneOn ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  have hq' : q' ≤ r' := b1 ▸ b2 ▸ m2.monotoneOn ⟨le_rfl, hqr⟩ ⟨hqr, le_rfl⟩ hqr
  let ψ : ℝ → ℝ := fun t => if t ≤ q then φ t else χ t
  have lo : ∀ t, t ≤ q → ψ t = φ t := fun t ht => ite_eq_left ht
  have hi : ∀ t, q ≤ t → ψ t = χ t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [lo _ le_rfl, a2, b1]
    · exact ite_eq_right (not_le.2 ht)
  refine ⟨ψ, fun s hs t ht hst => ?_, ?_, fun t ht h => ?_⟩
  · rcases le_total t q with h | h
    · rw [lo s (hst.le.trans h), lo t h]
      exact m1 ⟨hs.1, hst.le.trans h⟩ ⟨ht.1, h⟩ hst
    · rcases le_total s q with h' | h'
      · rw [lo s h', hi t h]
        rcases h'.eq_or_lt with rfl | h''
        · rw [a2, ← b1]
          exact m2 ⟨le_rfl, hqr⟩ ⟨h, ht.2⟩ hst
        · calc φ s < φ q := m1 ⟨hs.1, h'⟩ ⟨hpq, le_rfl⟩ h''
            _ = χ q := a2.trans b1.symm
            _ ≤ χ t := m2.monotoneOn ⟨le_rfl, hqr⟩ ⟨h, ht.2⟩ h
      · rw [hi s h', hi t h]
        exact m2 ⟨h', hs.2⟩ ⟨h, ht.2⟩ hst
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_total t q with h | h
      · rw [lo t h]
        have : φ t ∈ Icc p' q' := e1 ▸ mem_image_of_mem φ ⟨ht.1, h⟩
        exact ⟨this.1, this.2.trans hq'⟩
      · rw [hi t h]
        have : χ t ∈ Icc q' r' := e2 ▸ mem_image_of_mem χ ⟨h, ht.2⟩
        exact ⟨hp'.trans this.1, this.2⟩
    · rcases le_total v q' with h | h
      · obtain ⟨t, ht, e⟩ : v ∈ φ '' Icc p q := e1 ▸ ⟨hv.1, h⟩
        exact ⟨t, ⟨ht.1, ht.2.trans hqr⟩, by rw [lo t ht.2]; exact e⟩
      · obtain ⟨t, ht, e⟩ : v ∈ χ '' Icc q r := e2 ▸ ⟨h, hv.2⟩
        exact ⟨t, ⟨hpq.trans ht.1, ht.2⟩, by rw [hi t ht.1]; exact e⟩
  · rcases le_total t q with h' | h'
    · rw [lo t h'] at h ⊢
      exact k1 t ⟨ht.1, h'⟩ h
    · rw [hi t h'] at h ⊢
      exact k2 t ⟨h', ht.2⟩ h

theorem along_image {a : Curve} {α : ℝ → ℝ} (h : Along x a α) : α '' I = Icc (α 0) (α 1) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one h.cont)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨h.mono.monotoneOn unitInterval.zero_mem hu hu.1, h.mono.monotoneOn hu unitInterval.one_mem hu.2⟩

theorem Mat.of_along {a a' : Curve} {α α' : ℝ → ℝ} (h : Along x a α) (h' : Along x' a' α') (m : OrderedMatch Z a a') :
    Mat Z x x' (α 0) (α 1) (α' 0) (α' 1) := by
  obtain ⟨u, hu⟩ := m
  let β : ℝ → ℝ := Function.invFunOn α I
  have b1 : ∀ t ∈ Icc (α 0) (α 1), β t ∈ I ∧ α (β t) = t := fun t ht => by
    rw [← along_image h] at ht
    exact ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  let U : ℝ → ℝ := fun t => (u (projIcc 0 1 zero_le_one t) : ℝ)
  have Uv : ∀ t (ht : t ∈ I), U t = u ⟨t, ht⟩ := fun t ht => by simp only [U, projIcc_of_mem _ ht]
  have UI : ∀ t, U t ∈ I := fun t => (u _).2
  have Um : StrictMonoOn U I := fun s hs t ht hst => by
    rw [Uv s hs, Uv t ht]
    exact Subtype.coe_lt_coe.2 (u.strictMono (Subtype.mk_lt_mk.2 hst))
  have bm : StrictMonoOn β (Icc (α 0) (α 1)) := fun s hs t ht hst => by
    by_contra hn
    have := h.mono.monotoneOn (b1 t ht).1 (b1 s hs).1 (not_lt.1 hn)
    rw [(b1 t ht).2, (b1 s hs).2] at this
    exact absurd hst (not_lt.2 this)
  refine ⟨fun t => α' (U (β t)), fun s hs t ht hst => h'.mono (UI _) (UI _) (Um (b1 s hs).1 (b1 t ht).1 (bm hs ht hst)), ?_,
    fun t ht hz => ?_⟩
  · rw [← along_image h']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, -, rfl⟩
      exact mem_image_of_mem _ (UI _)
    · rintro _ ⟨v, hv, rfl⟩
      set w : I := u.symm ⟨v, hv⟩ with hw
      have hm : α w ∈ Icc (α 0) (α 1) := along_image h ▸ mem_image_of_mem α w.2
      refine ⟨α w, hm, ?_⟩
      have e : β (α w) = w := h.mono.injOn (b1 _ hm).1 w.2 (b1 _ hm).2
      show α' (U (β (α w))) = α' v
      rw [e, Uv w w.2]
      congr 1
      show ((u w : I) : ℝ) = v
      rw [hw, OrderIso.apply_symm_apply]
  · obtain ⟨c1, c2⟩ := b1 t ht
    have e1 : x.run t = a.run (β t) := by rw [h.run _ c1, c2]
    have e2 : x'.run (α' (U (β t))) = a'.run (U (β t)) := (h'.run _ (UI _)).symm
    show x.run t = x'.run (α' (U (β t)))
    change x.run t ∈ Z ∨ x'.run (α' (U (β t))) ∈ Z at hz
    rw [e1, e2] at hz ⊢
    rw [Uv _ c1] at hz ⊢
    have := hu ⟨β t, c1⟩
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
    exact this hz

theorem Mat.ordered (h : Mat Z x x' 0 1 0 1) : OrderedMatch Z x x' := by
  obtain ⟨φ, m, e, k⟩ := h
  obtain ⟨u, hu⟩ := N12_1Fin.iso_of (φ := φ) (fun t ht => (e ▸ mem_image_of_mem φ ht : φ t ∈ Icc (0 : ℝ) 1)) m
    fun v hv => (e.symm ▸ hv : v ∈ φ '' Icc 0 1)
  refine ⟨u, fun t ht => ?_⟩
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, hu t] at ht ⊢
  exact k t t.2 ht

theorem ordered_refl (Z : Region) (x : Curve) : OrderedMatch Z x x := ⟨OrderIso.refl _, fun _ _ => rfl⟩

/-- The three pieces of a simple curve, on their clocks. -/
theorem three_pieces {x : Curve} (hx : x.Simple) (g : PairOfCuts) (θ : End → ℝ)
    (h : ∀ e, LastIn (e.outward x) (g e) (θ e))
    (hsep : ∀ u ∈ Icc 0 (θ .bottom), ∀ v ∈ Icc 0 (θ .top), x.run u ≠ x.rev.run v) :
    ∃ (s t : ℝ) (α β γ : ℝ → ℝ), 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ Along x (x.ends g .bottom) α ∧ Along x (x.betweenCuts g) β ∧
      Along x (x.ends g .top).rev γ ∧ α 0 = 0 ∧ α 1 = s ∧ β 0 = s ∧ β 1 = t ∧ γ 0 = t ∧ γ 1 = 1 := by
  obtain ⟨ψ, hψ, hs, hrun⟩ := rev_clock hx
  set s := θ .bottom with es
  set r := θ .top with er
  have hb : LastIn x (g .bottom) s := h .bottom
  have ht : LastIn x.rev (g .top) r := h .top
  have hr : r ∈ I := Ioo_subset_Icc_self ht.mem
  have hsI : s ∈ I := Ioo_subset_Icc_self hb.mem
  set t := 1 - ψ r with et
  have htI : t ∈ I := symm_mem (hψ.maps hr)
  have hst : s < t := by
    by_contra hn
    exact hsep t ⟨htI.1, not_lt.1 hn⟩ r ⟨hr.1, le_rfl⟩ (hrun r hr).symm
  have ht1 : t < 1 := by
    have := hψ.mono unitInterval.zero_mem hr ht.mem.1
    rw [hψ.zero] at this
    exact sub_lt_self _ this
  have eb : x.ends g .bottom = x.part 0 s := cut_eq hx hb
  have eu : x.ends g .top = x.rev.part 0 r := cut_eq hs ht
  have em : x.betweenCuts g = x.part s t := by
    unfold Curve.betweenCuts Curve.between
    rw [eb, eu, N1_1J.part_finish, N1_1J.part_finish, hrun r hr,
      N15_8Fin.firstTime_run hx hsI, N15_8Fin.firstTime_run hx htI]
  obtain ⟨α1, h1, p0, p1⟩ := along_part hx unitInterval.zero_mem hsI hb.mem.1
  obtain ⟨α2, h2, q0, q1⟩ := along_part hx hsI htI hst
  obtain ⟨α3, h3, a0, a1⟩ := along_rev_part hx unitInterval.zero_mem hr ht.mem.1 hψ hs hrun
  refine ⟨s, t, α1, α2, α3, hsI.1, hst.le, ht1.le, by rw [eb]; exact h1, by rw [em]; exact h2, by rw [eu]; exact h3, p0, p1, q0, q1, a0, ?_⟩
  rw [a1, hψ.zero, sub_zero]

/-- **Two simple curves with the same missing ends match where their records do.** -/
theorem restore_match (hx : x.Simple) (hx' : x'.Simple) (g g' : PairOfCuts) (θ θ' : End → ℝ)
    (h : ∀ e, LastIn (e.outward x) (g e) (θ e)) (h' : ∀ e, LastIn (e.outward x') (g' e) (θ' e))
    (hsep : ∀ u ∈ Icc 0 (θ .bottom), ∀ v ∈ Icc 0 (θ .top), x.run u ≠ x.rev.run v)
    (hsep' : ∀ u ∈ Icc 0 (θ' .bottom), ∀ v ∈ Icc 0 (θ' .top), x'.run u ≠ x'.rev.run v)
    (he : x.ends g = x'.ends g') (hm : OrderedMatch Z (x.betweenCuts g) (x'.betweenCuts g')) : OrderedMatch Z x x' := by
  obtain ⟨s, t, α, β, γ, s0, st, t1, a1, a2, a3, e1, e2, e3, e4, e5, e6⟩ := three_pieces hx g θ h hsep
  obtain ⟨s', t', α', β', γ', -, -, -, b1, b2, b3, f1, f2, f3, f4, f5, f6⟩ := three_pieces hx' g' θ' h' hsep'
  have m1 := Mat.of_along (Z := Z) a1 b1 (by rw [he]; exact ordered_refl _ _)
  have m2 := Mat.of_along (Z := Z) a2 b2 hm
  have m3 := Mat.of_along (Z := Z) a3 b3 (by rw [he]; exact ordered_refl _ _)
  rw [e1, e2, f1, f2] at m1
  rw [e3, e4, f3, f4] at m2
  rw [e5, e6, f5, f6] at m3
  exact ((m1.glue s0 st m2).glue (s0.trans st) t1 m3).ordered

end IGBlueprint.Lib.N11_4Rdp
