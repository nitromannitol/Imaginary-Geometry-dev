import IGBlueprint.Lib.N36_2FinTarDet

/-!
# Node 44.2, `TargetStep`: the setup with boundary targets

The argument of 36.2 (`N36_2FinTarDet`) with a countable family of targets `y i` which may lie on the boundary: each component of the
future of the curve `a` at the target `v` has a target `y i` in its closure which is not in the past (`Setup.pk`). The same then holds
for the curve `β` (`Setup.pickβ`): the times of `a` before `v` reach each time of `β` before the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_2Fin.Tar

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc)
open IGBlueprint.Lib.N36_2Fin (Past Prj Sv Cell Link isClosed_past past_mono mem_past exists_cell sv_anti sv_empty first_facts exists_scale)

local notation "I" => unitInterval

/-- Two targets in the closure of the component, both not visited, are available together. -/
theorem avail {c : Curve} {t : ℝ} (ht : t ∈ I) {v w : Sph} {V : Set Sph} (h : Cell (Past c t) v V) (hw : w ∈ closure V) (hw' : w ∉ Past c t) :
    availableTogether half v w c t := by
  have e : (c.part 0 t).trace = Past c t := N15_1.trace_part c le_rfl ht.1 ht.2
  unfold availableTogether
  simp only [e]
  obtain ⟨z, h1, h2⟩ := h.comp
  exact ⟨h.off, hw', V, ⟨z, h.sub h1, h2⟩, h.mem_closure, hw⟩

/-- Shortly before a visit the curve is in the open half-plane. -/
theorem visit_near {a : Curve} (hd : I ⊆ closure {t | t ∈ I ∧ a.run t ∈ half}) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {N : Set Sph}
    (hN : IsOpen N) (h : a.run s ∈ N) : ∃ r, 0 ≤ r ∧ r < s ∧ a.run r ∈ N ∩ half := by
  have h1 : IsOpen (a.run ⁻¹' N) := hN.preimage (N17_2Window.continuous_run a)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 s h
  set m := max (s / 2) (s - δ / 2) with hm
  have hm1 : m < s := max_lt (by linarith) (by linarith)
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hm2 : s - δ < m := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨r, ⟨⟨h3, h3'⟩, h4⟩, -, h5⟩ := mem_closure_iff.1 (hd ⟨hm0.le, hm1.le.trans hs1⟩) (Ioo 0 s ∩ Metric.ball s δ)
    (isOpen_Ioo.inter Metric.isOpen_ball) ⟨⟨hm0, hm1⟩, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  exact ⟨r, h3.le, h3', h2 h4, h5⟩

variable {ι : Type} {a β : Curve} {y : ι → Sph} {b : ι → Curve} {v : Sph}

/-- The hypotheses of `det`. -/
structure Setup (a β : Curve) (y : ι → Sph) (b : ι → Curve) (v : Sph) (Qy : ι → ℝ → ℝ) (σ σ' : ι → ℝ) : Prop where
  st : a.run 0 = pt 0
  tr : a.trace = closure half
  dn : I ⊆ closure {t | t ∈ I ∧ a.run t ∈ half}
  sub : ∀ i, y i ∈ closure half
  pk : ∀ t, 0 ≤ t → v ∉ Past a t → ∃ i, y i ∈ closure (Sv (Past a t) v) ∧ y i ∉ Past a t
  vm : v ∈ closure half
  v0 : v ≠ pt 0
  prj : ∀ i, Prj a (b i) (y i) (a.firstTime {y i}) (Qy i)
  link : ∀ i, Link β (b i) v (y i) (σ i) (σ' i)
  one : β.run 1 = v
  only : ∀ t ∈ I, β.run t = v → t = 1

variable {Qy : ι → ℝ → ℝ} {σ σ' : ι → ℝ} (h : Setup a β y b v Qy σ σ')
include h

theorem Setup.not_mem {ρ : ℝ} (hρ : ρ < 1) : v ∉ Past β ρ := by
  rintro ⟨r, hr, e⟩
  have := h.only r ⟨hr.1, hr.2.trans hρ.le⟩ e
  linarith [hr.2]

theorem Setup.cellβ {ρ : ℝ} (hρ : v ∉ Past β ρ) : Cell (Past β ρ) v (Sv (Past β ρ) v) := exists_cell (isClosed_past β ρ) h.vm hρ

/-- A time of `β` before the split, read in the curve to `y i` and in `a`. -/
theorem Setup.read {ρ : ℝ} (hρ : ρ ∈ I) (hv : v ∉ Past β ρ) {i : ι} (hy : y i ∈ closure (Sv (Past β ρ) v)) (hy' : y i ∉ Past β ρ) :
    ∃ u ∈ I, ρ = σ i * u ∧ ∃ t ∈ Icc 0 (a.firstTime {y i}), Qy i t = σ' i * u ∧ Sv (Past a t) (y i) = Sv (Past β ρ) v := by
  have hc := h.cellβ hv
  have L := h.link i
  have P := h.prj i
  obtain ⟨u, hu, e⟩ := exists_scale hρ.1 (L.le ρ hρ (avail hρ hc hy hy'))
  have hr : σ' i * u ∈ I := unitInterval.mul_mem L.s' hu
  have hp : Past β ρ = Past (b i) (σ' i * u) := by rw [e]; exact L.past hu
  obtain ⟨t, ht, et⟩ : σ' i * u ∈ Qy i '' Icc 0 (a.firstTime {y i}) := by rw [P.img]; exact hr
  refine ⟨u, hu, e, t, ht, et, ?_⟩
  rw [P.sv t ht, et, ← hp]
  exact hc.eq_of (isClosed_past _ _) (h.sub i) hy' hy

/-- **Each time of `a` before the first visit of `v` is a time of `β`.** -/
theorem Setup.time {t : ℝ} (ht0 : 0 ≤ t) (hvt : v ∉ Past a t) :
    ∃ ρ ∈ I, v ∉ Past β ρ ∧ Sv (Past a t) v = Sv (Past β ρ) v ∧ ∃ i, y i ∈ closure (Sv (Past a t) v) ∧ y i ∉ Past β ρ ∧
      t ∈ Icc 0 (a.firstTime {y i}) ∧ Sv (Past a t) (y i) = Sv (Past a t) v ∧ β.run ρ = (b i).run (Qy i t) := by
  have hc := exists_cell (isClosed_past a t) h.vm hvt
  obtain ⟨i, hy, hy'⟩ := h.pk t ht0 hvt
  have P := h.prj i
  have L := h.link i
  have htI : t ∈ Icc 0 (a.firstTime {y i}) := by
    refine ⟨ht0, not_lt.1 fun h' => hy' ?_⟩
    have := mem_past a P.pos.le h'.le
    rwa [P.at_] at this
  have e1 : Sv (Past a t) (y i) = Sv (Past a t) v := hc.eq_of (isClosed_past _ _) (h.sub i) hy' hy
  have hr := P.mapsQ htI
  have hvr : v ∉ Past (b i) (Qy i t) := fun h' => hvt (P.past_sub htI h')
  have hyr : y i ∉ Past (b i) (Qy i t) := fun h' => hy' (P.past_sub htI h')
  have e2 := P.sv t htI
  rw [e1] at e2
  have hc2 := exists_cell (isClosed_past (b i) (Qy i t)) (h.sub i) hyr
  rw [← e2] at hc2
  have hc3 : Cell (Past (b i) (Qy i t)) v (Sv (Past a t) v) := ⟨h.vm, hvr, hc2.comp, hc.near⟩
  obtain ⟨u, hu, eu⟩ := exists_scale hr.1 (L.le' _ hr (avail hr hc3 hy hyr))
  have hp : Past β (σ i * u) = Past (b i) (Qy i t) := by rw [eu]; exact L.past hu
  refine ⟨σ i * u, unitInterval.mul_mem L.s hu, by rw [hp]; exact hvr, ?_, i, hy, by rw [hp]; exact hyr, htI, e1,
    by rw [eu]; exact L.run u hu⟩
  rw [hp]
  exact (hc3.eq_of (isClosed_past _ _) h.vm hvr hc3.mem_closure).symm

/-- **The times of `a` before `v` reach each time of `β` before the end.** Otherwise the component of `v` in the future of `β` at `ρ` is
not visited by `a` before `v`, but `a` visits the half-plane near `v` shortly before. -/
theorem Setup.reach {ρ : ℝ} (h1 : ρ < 1) : ∃ t, 0 ≤ t ∧ v ∉ Past a t ∧ ∃ r ∈ I, ρ ≤ r ∧ v ∉ Past β r ∧
    Sv (Past a t) v = Sv (Past β r) v ∧ ∃ i, y i ∈ closure (Sv (Past a t) v) ∧ y i ∉ Past β r := by
  by_contra hno
  obtain ⟨p1, p2, p3, p4⟩ := first_facts (h.tr ▸ h.vm : v ∈ a.trace) (fun e => h.v0 (e.trans h.st))
  obtain ⟨N, n1, n2, n3⟩ := (h.cellβ (h.not_mem h1)).near
  obtain ⟨r, r0, r1, r2⟩ := visit_near h.dn p1 p2.2 n1 (by rw [p3]; exact n2)
  have hvr : v ∉ Past a r := by
    rintro ⟨s, hs, e⟩
    exact p4 s hs.1 (hs.2.trans_lt r1) e
  obtain ⟨q, q1, q2, q3, i, i1, i2, -⟩ := h.time r0 hvr
  have hq : q < ρ := by
    by_contra h'
    exact hno ⟨r, r0, hvr, q, q1, not_lt.1 h', q2, q3, i, i1, i2⟩
  have h2 : Sv (Past β ρ) v ⊆ Sv (Past a r) v := by
    rw [q3]
    exact sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono β hq.le) h.vm
  exact ((exists_cell (isClosed_past a r) h.vm hvr).sub (h2 (n3 r2))).2 (mem_past a r0 le_rfl)

/-- A target in the closure of the component of `v` in the future of `β`. -/
theorem Setup.pickβ {ρ : ℝ} (hρ : ρ ∈ I) (hv : v ∉ Past β ρ) : ∃ i, y i ∈ closure (Sv (Past β ρ) v) ∧ y i ∉ Past β ρ := by
  have h1 : ρ < 1 := lt_of_le_of_ne hρ.2 fun e => hv (by rw [e]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.one⟩)
  obtain ⟨t, -, -, r, -, hr, -, e, i, i1, i2⟩ := h.reach h1
  rw [e] at i1
  exact ⟨i, closure_mono (sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono β hr) h.vm) i1, fun h' => i2 (past_mono β hr h')⟩

/-- **The component of `v` decreases strictly along `β`.** -/
theorem Setup.strict {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h12 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 1) (hv : v ∉ Past β ρ₂) :
    Sv (Past β ρ₁) v ≠ Sv (Past β ρ₂) v := by
  intro e
  have hv1 : v ∉ Past β ρ₁ := fun h' => hv (past_mono β h12.le h')
  obtain ⟨i, hy, hy'⟩ := h.pickβ ⟨h1.trans h12.le, h2⟩ hv
  obtain ⟨u₂, hu₂, e₂, t₂, ht₂, q₂, s₂⟩ := h.read ⟨h1.trans h12.le, h2⟩ hv hy hy'
  obtain ⟨u₁, hu₁, e₁, t₁, ht₁, q₁, s₁⟩ := h.read ⟨h1, h12.le.trans h2⟩ hv1 (e ▸ hy) fun h' => hy' (past_mono β h12.le h')
  have h3 := ((h.prj i).inj t₁ ht₁ t₂ ht₂).2 (by rw [s₁, s₂, e])
  rw [q₁, q₂] at h3
  have L := h.link i
  have hne : u₁ ≠ u₂ := fun h' => by rw [e₁, e₂, h'] at h12; exact lt_irrefl _ h12
  have hσ' : σ' i = 0 := by
    by_contra h'
    exact hne (mul_left_cancel₀ h' h3)
  have hσ : σ i ≠ 0 := fun h' => by rw [e₁, e₂, h', zero_mul, zero_mul] at h12; exact lt_irrefl _ h12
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
  exact hd _ (mem_past a hr0 (hr.le.trans hs.2)) (h3 hr1)

end IGBlueprint.Lib.N44_2Fin.Tar
