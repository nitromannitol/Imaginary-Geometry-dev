import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 36.2, targets: from a dense set of targets to each target

`det`: if the projections of the curve `a` to a dense set of targets `y` are the curves `b y`, and the curve `β` agrees with `b y` as long as
the targets `v` and `y` are in one component, then `β` is the projection of `a` to `v`. The visits of `a` to the open half-plane are dense in
time; without this the statement is false at a boundary target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part)

local notation "I" => unitInterval

/-- `β` and `c` agree up to the split of `v` and `w`. -/
structure Link (β c : Curve) (v w : Sph) (σ σ' : ℝ) : Prop where
  s : σ ∈ I
  s' : σ' ∈ I
  run : ∀ u ∈ I, β.run (σ * u) = c.run (σ' * u)
  len : σ * Lc β = σ' * Lc c
  le : ∀ t ∈ I, availableTogether half v w β t → t ≤ σ
  le' : ∀ t ∈ I, availableTogether half v w c t → t ≤ σ'

theorem split_facts (c : Curve) (v w : Sph) :
    sSup (insert 0 {t ∈ I | availableTogether half v w c t}) ∈ I ∧
      ∀ t ∈ I, availableTogether half v w c t → t ≤ sSup (insert 0 {t ∈ I | availableTogether half v w c t}) := by
  set A : Set ℝ := insert 0 {t ∈ I | availableTogether half v w c t} with hA
  have hAI : A ⊆ I := by
    rintro t (rfl | ht)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ht.1
  have hb : BddAbove A := ⟨1, fun t ht => (hAI ht).2⟩
  have hn : A.Nonempty := ⟨0, Or.inl rfl⟩
  exact ⟨⟨le_csSup hb (Or.inl rfl), csSup_le hn fun t ht => (hAI ht).2⟩, fun t ht h => le_csSup hb (Or.inr ⟨ht, h⟩)⟩

theorem exists_link {β c : Curve} {v w : Sph} (h : β.toSplit half v w = c.toSplit half v w) : ∃ σ σ', Link β c v w σ σ' := by
  obtain ⟨h1, h2⟩ := split_facts β v w
  obtain ⟨h1', h2'⟩ := split_facts c v w
  refine ⟨_, _, h1, h1', fun u hu => ?_, ?_, h2, h2'⟩
  · have := congrArg (fun d : Curve => d.run u) h
    simp only [Curve.toSplit] at this
    rwa [N1_1.part_run β h1 hu, N1_1.part_run c h1' hu] at this
  · have := congrArg Lc h
    simp only [Curve.toSplit] at this
    rwa [Lc_part β h1, Lc_part c h1'] at this

theorem avail {c : Curve} {t : ℝ} (ht : t ∈ I) {v w : Sph} {V : Set Sph} (h : Cell (Past c t) v V) (hw : w ∈ V) :
    availableTogether half v w c t := by
  have e : (c.part 0 t).trace = Past c t := N15_1.trace_part c le_rfl ht.1 ht.2
  unfold availableTogether
  simp only [e]
  obtain ⟨z, h1, h2⟩ := h.comp
  exact ⟨h.off, (h.sub hw).2, V, ⟨z, h.sub h1, h2⟩, h.mem_closure, subset_closure hw⟩

theorem past_scale (c : Curve) {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) : Past c (σ * u) = (fun x => c.run (σ * x)) '' Icc 0 u := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hσ.eq_or_lt with rfl | h
    · refine ⟨0, ⟨le_rfl, hu⟩, ?_⟩
      have : r = 0 := le_antisymm (by simpa using hr.2) hr.1
      rw [this]; simp
    · exact ⟨r / σ, ⟨div_nonneg hr.1 hσ, by rw [div_le_iff₀ h, mul_comm]; exact hr.2⟩, by
        show c.run (σ * (r / σ)) = _
        rw [mul_div_cancel₀ _ h.ne']⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨σ * x, ⟨mul_nonneg hσ hx.1, mul_le_mul_of_nonneg_left hx.2 hσ⟩, rfl⟩

theorem Link.past {β c : Curve} {v w : Sph} {σ σ' : ℝ} (h : Link β c v w σ σ') {u : ℝ} (hu : u ∈ I) : Past β (σ * u) = Past c (σ' * u) := by
  rw [past_scale β h.s.1 hu.1, past_scale c h.s'.1 hu.1]
  exact image_congr fun x hx => h.run x ⟨hx.1, hx.2.trans hu.2⟩

theorem exists_scale {σ r : ℝ} (h0 : 0 ≤ r) (h : r ≤ σ) : ∃ u ∈ I, r = σ * u := by
  rcases h0.eq_or_lt with rfl | h1
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · have h2 : 0 < σ := h1.trans_le h
    exact ⟨r / σ, ⟨div_nonneg h0 h2.le, div_le_one_of_le₀ h h2.le⟩, by field_simp⟩

theorem pick {S : Set ℂ} (hS : H ⊆ closure S) {V : Set Sph} (hV : IsOpen V) (hn : V.Nonempty) (hs : V ⊆ half) :
    ∃ y ∈ S, pt y ∈ V := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨w, hw, rfl⟩ := hs hp
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hS hw) (pt ⁻¹' V) (hV.preimage OnePoint.continuous_coe) hp
  exact ⟨y, hy', hy⟩

/-- Near a visit the curve is in the open half-plane. -/
theorem visit_near {a : Curve} (hd : I ⊆ closure {t | t ∈ I ∧ a.run t ∈ half}) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {N : Set Sph}
    (hN : IsOpen N) (h : a.run s ∈ N) : ∃ r, 0 ≤ r ∧ r ≤ s ∧ a.run r ∈ N ∩ half := by
  have h1 : IsOpen (a.run ⁻¹' N) := hN.preimage (N17_2Window.continuous_run a)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 s h
  set m := max (s / 2) (s - δ / 2) with hm
  have hm1 : m < s := max_lt (by linarith) (by linarith)
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hm2 : s - δ < m := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨r, ⟨⟨h3, h3'⟩, h4⟩, -, h5⟩ := mem_closure_iff.1 (hd ⟨hm0.le, hm1.le.trans hs1⟩) (Ioo 0 s ∩ Metric.ball s δ)
    (isOpen_Ioo.inter Metric.isOpen_ball) ⟨⟨hm0, hm1⟩, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  exact ⟨r, h3.le, h3'.le, h2 h4, h5⟩

section Main

variable {a β : Curve} {b : ℂ → Curve} {S : Set ℂ} {v : Sph}

/-- The hypotheses of `det`. -/
structure Setup (a β : Curve) (b : ℂ → Curve) (S : Set ℂ) (v : Sph) (Qy : ℂ → ℝ → ℝ) (σ σ' : ℂ → ℝ) : Prop where
  st : a.run 0 = pt 0
  tr : a.trace = closure half
  dn : I ⊆ closure {t | t ∈ I ∧ a.run t ∈ half}
  sub : S ⊆ H
  dS : H ⊆ closure S
  vm : v ∈ closure half
  v0 : v ≠ pt 0
  prj : ∀ y ∈ S, Prj a (b y) (pt y) (a.firstTime {pt y}) (Qy y)
  link : ∀ y ∈ S, Link β (b y) v (pt y) (σ y) (σ' y)
  one : β.run 1 = v
  only : ∀ t ∈ I, β.run t = v → t = 1

variable {Qy : ℂ → ℝ → ℝ} {σ σ' : ℂ → ℝ} (h : Setup a β b S v Qy σ σ')
include h

theorem Setup.not_mem {ρ : ℝ} (hρ : ρ < 1) : v ∉ Past β ρ := by
  rintro ⟨r, hr, e⟩
  have := h.only r ⟨hr.1, hr.2.trans hρ.le⟩ e
  linarith [hr.2]

theorem Setup.cellβ {ρ : ℝ} (hρ : v ∉ Past β ρ) : Cell (Past β ρ) v (Sv (Past β ρ) v) := exists_cell (isClosed_past β ρ) h.vm hρ

theorem Setup.pick {C : Set Sph} (hC : IsClosed C) (hc : Cell C v (Sv C v)) : ∃ y ∈ S, pt y ∈ Sv C v :=
  N36_2Fin.pick h.dS (hc.isOpen hC) hc.nonempty fun _ hp => (hc.sub hp).1

theorem Setup.half {y : ℂ} (hy : y ∈ S) : pt y ∈ closure half := subset_closure ⟨y, h.sub hy, rfl⟩

/-- A time of `β` before the split, read in the curve to `y` and in `a`. -/
theorem Setup.read {ρ : ℝ} (hρ : ρ ∈ I) (hv : v ∉ Past β ρ) {y : ℂ} (hy : y ∈ S) (hyV : pt y ∈ Sv (Past β ρ) v) :
    ∃ u ∈ I, ρ = σ y * u ∧ ∃ t ∈ Icc 0 (a.firstTime {pt y}), Qy y t = σ' y * u ∧ Sv (Past a t) (pt y) = Sv (Past β ρ) v := by
  have hc := h.cellβ hv
  have L := h.link y hy
  have P := h.prj y hy
  obtain ⟨u, hu, e⟩ := exists_scale hρ.1 (L.le ρ hρ (avail hρ hc hyV))
  have hr : σ' y * u ∈ I := unitInterval.mul_mem L.s' hu
  have hp : Past β ρ = Past (b y) (σ' y * u) := by rw [e]; exact L.past hu
  obtain ⟨t, ht, et⟩ : σ' y * u ∈ Qy y '' Icc 0 (a.firstTime {pt y}) := by rw [P.img]; exact hr
  refine ⟨u, hu, e, t, ht, et, ?_⟩
  rw [P.sv t ht, et, ← hp]
  exact hc.eq_of (isClosed_past _ _) (h.half hy) (hc.sub hyV).2 (subset_closure hyV)

/-- **The component of `v` decreases strictly along `β`.** -/
theorem Setup.strict {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h12 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 1) (hv : v ∉ Past β ρ₂) :
    Sv (Past β ρ₁) v ≠ Sv (Past β ρ₂) v := by
  intro e
  have hv1 : v ∉ Past β ρ₁ := fun h' => hv (past_mono β h12.le h')
  obtain ⟨y, hy, hyV⟩ := h.pick (isClosed_past β ρ₂) (h.cellβ hv)
  obtain ⟨u₂, hu₂, e₂, t₂, ht₂, q₂, s₂⟩ := h.read ⟨h1.trans h12.le, h2⟩ hv hy hyV
  obtain ⟨u₁, hu₁, e₁, t₁, ht₁, q₁, s₁⟩ := h.read ⟨h1, h12.le.trans h2⟩ hv1 hy (e ▸ hyV)
  have h3 := ((h.prj y hy).inj t₁ ht₁ t₂ ht₂).2 (by rw [s₁, s₂, e])
  rw [q₁, q₂] at h3
  have L := h.link y hy
  have hne : u₁ ≠ u₂ := fun h' => by rw [e₁, e₂, h'] at h12; exact lt_irrefl _ h12
  have hσ' : σ' y = 0 := by
    by_contra h'
    exact hne (mul_left_cancel₀ h' h3)
  have hσ : σ y ≠ 0 := fun h' => by rw [e₁, e₂, h', zero_mul, zero_mul] at h12; exact lt_irrefl _ h12
  have hL := L.len
  rw [hσ', zero_mul, mul_eq_zero] at hL
  have h4 := N10_9Fin.run_const (hL.resolve_left hσ) 0 1
  rw [h.one] at h4
  exact hv ⟨0, ⟨le_rfl, h1.trans h12.le⟩, h4⟩

theorem Setup.injβ {ρ₁ ρ₂ : ℝ} (h1 : ρ₁ ∈ I) (h2 : ρ₂ ∈ I) (hv1 : v ∉ Past β ρ₁) (hv2 : v ∉ Past β ρ₂)
    (e : Sv (Past β ρ₁) v = Sv (Past β ρ₂) v) : ρ₁ = ρ₂ := by
  rcases lt_trichotomy ρ₁ ρ₂ with h' | h' | h'
  · exact absurd e (h.strict h1.1 h' h2.2 hv2)
  · exact h'
  · exact absurd e.symm (h.strict h2.1 h' h1.2 hv1)

/-- While the curve is outside the component of `v` it has not been at `v`. -/
theorem Setup.not_yet {t : ℝ} (ht : t ∈ I) {C V : Set Sph} (hc : Cell C v V) (hd : ∀ p ∈ Past a t, p ∉ V) : v ∉ Past a t := by
  rintro ⟨s, hs, e⟩
  obtain ⟨N, h1, h2, h3⟩ := hc.near
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h' => h.v0 (by rw [← e, ← h', h.st])
  obtain ⟨r, hr0, hr, hr1⟩ := visit_near h.dn hs0 (hs.2.trans ht.2) h1 (by rw [e]; exact h2)
  exact hd _ (mem_past a hr0 (hr.trans hs.2)) (h3 hr1)

/-- **Each time of `a` before the first visit of `v` is a time of `β`.** -/
theorem Setup.time {t : ℝ} (ht0 : 0 ≤ t) (hvt : v ∉ Past a t) :
    ∃ ρ ∈ I, v ∉ Past β ρ ∧ Sv (Past a t) v = Sv (Past β ρ) v ∧ ∃ y ∈ S, pt y ∈ Sv (Past a t) v ∧ t ∈ Icc 0 (a.firstTime {pt y}) ∧
      Sv (Past a t) (pt y) = Sv (Past a t) v ∧ β.run ρ = (b y).run (Qy y t) := by
  have hc := exists_cell (isClosed_past a t) h.vm hvt
  obtain ⟨y, hy, hyV⟩ := h.pick (isClosed_past a t) hc
  have P := h.prj y hy
  have L := h.link y hy
  have htI : t ∈ Icc 0 (a.firstTime {pt y}) := by
    refine ⟨ht0, not_lt.1 fun h' => (hc.sub hyV).2 ?_⟩
    have := mem_past a P.pos.le h'.le
    rwa [P.at_] at this
  have e1 : Sv (Past a t) (pt y) = Sv (Past a t) v :=
    hc.eq_of (isClosed_past _ _) (h.half hy) (hc.sub hyV).2 (subset_closure hyV)
  have hr := P.mapsQ htI
  have hvr : v ∉ Past (b y) (Qy y t) := fun h' => hvt (P.past_sub htI h')
  have e2 := P.sv t htI
  rw [e1] at e2
  have hyr : pt y ∉ Past (b y) (Qy y t) := fun h' => by
    rw [sv_empty h'] at e2; rw [e2] at hyV; exact hyV
  have hc2 := exists_cell (isClosed_past (b y) (Qy y t)) (h.half hy) hyr
  rw [← e2] at hc2
  have hc3 : Cell (Past (b y) (Qy y t)) v (Sv (Past a t) v) := ⟨h.vm, hvr, hc2.comp, hc.near⟩
  obtain ⟨u, hu, eu⟩ := exists_scale hr.1 (L.le' _ hr (avail hr hc3 hyV))
  have hp : Past β (σ y * u) = Past (b y) (Qy y t) := by rw [eu]; exact L.past hu
  refine ⟨σ y * u, unitInterval.mul_mem L.s hu, by rw [hp]; exact hvr, ?_, y, hy, hyV, htI, e1, by rw [eu]; exact L.run u hu⟩
  rw [hp]
  exact (hc3.eq_of (isClosed_past _ _) h.vm hvr hc3.mem_closure).symm

end Main

end IGBlueprint.Lib.N36_2Fin
