import IGBlueprint.Lib.N11_1FinStpNew
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6FieldRead

/-! # Node 11.1, `Step`: the twin after a common trace is a twin with fewer separators -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar)
open scoped Classical
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim

variable {k : ℝ} {s : Twin} {P : Set ℂ} {l r p : ℝ} {w' : Bool → Word} {ω : Bool → ℝ} {θ : Bool → ℂ → ℝ}

theorem lift_shift {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift H f a) (p c : ℝ) :
    Lift H (fun z => f (z + p) - c) fun z => a (z + p) := by
  have hc : Continuous fun z : ℂ => z + p := by fun_prop
  refine ⟨h.1.comp hc.continuousOn fun z hz => shift_mem hz, fun z hz => ?_⟩
  have e : deriv (fun z => f (z + p) - c) z = deriv f (z + p) := by
    rw [deriv_sub_const, deriv_comp_add_const]
  rw [e]
  exact h.2 _ (shift_mem hz)

theorem mem_M {m : ℝ} (hm : m ∈ s.M) (ho : Out l r m) : bv (Kc P) m - p ∈ (next s P l r p w' ω θ).M :=
  Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨hm, ho⟩, rfl⟩

namespace Cut

variable (h : Cut k s P l r p w' ω θ)
include h

theorem gaps {y z : ℝ} (hy : y ∈ (next s P l r p w' ω θ).G) (hz : z ∈ (next s P l r p w' ω θ).G) (_ : y < z) :
    Icc y z ⊆ (next s P l r p w' ω θ).G ∨ ∃ m ∈ (next s P l r p w' ω θ).M, y < m ∧ m < z := by
  have hE := h.blob.edge
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨e, he, heG⟩ := Set.not_subset.1 h1
  have heJ : e + p ∉ J s P l r := heG
  have hyJ : y + p ∈ J s P l r := hy
  have hzJ : z + p ∈ J s P l r := hz
  have hye : y + p < e + p := by
    refine lt_of_le_of_ne (by linarith [he.1]) fun hh => heJ (hh ▸ hyJ)
  have hez : e + p < z + p := by
    refine lt_of_le_of_ne (by linarith [he.2]) fun hh => heJ (hh ▸ hzJ)
  have hmid : e + p ∉ Icc (lo (Kc P) l) (hi (Kc P) r) := fun hh => heJ (Or.inl hh)
  apply h2
  rcases lt_or_ge (hi (Kc P) r) (e + p) with h3 | h3
  · obtain ⟨m₀, hm₀, hm₀e⟩ := hE.exists_hi h3
    have hm₀G : m₀ ∉ s.G := fun hh => heJ (hm₀e ▸ (mem_J_iff h.blob (Or.inr hm₀)).2 hh)
    obtain ⟨q', hq', hq'e⟩ := hE.exists_hi (h3.trans hez)
    have hq'G : q' ∈ s.G := (mem_J_iff h.blob (Or.inr hq')).1 (hq'e ▸ hzJ)
    have hmq' : m₀ < q' := (hE.monoR.lt_iff_lt hm₀ hq').1 (by rw [hm₀e, hq'e]; exact hez)
    obtain ⟨q, hqG, hrq, hqm, hq⟩ : ∃ q ∈ s.G, r ≤ q ∧ q < m₀ ∧ ∀ m, q < m → y + p < bv (Kc P) m := by
      rcases le_or_gt (y + p) (hi (Kc P) r) with h4 | h4
      · exact ⟨r, rG h.blob h.sub, le_rfl, hm₀, fun m hm => h4.trans_lt (hE.hi_lt hm)⟩
      · obtain ⟨q, hq, hqe⟩ := hE.exists_hi h4
        refine ⟨q, (mem_J_iff h.blob (Or.inr hq)).1 (hqe ▸ hyJ), hq.le,
          (hE.monoR.lt_iff_lt hq hm₀).1 (by rw [hqe, hm₀e]; exact hye), fun m hqm => ?_⟩
        rw [← hqe]; exact hE.monoR hq (hq.trans hqm) hqm
    rcases h.ok.gaps q hqG q' hq'G (hqm.trans hmq') with h5 | ⟨m, hm, h5, h6⟩
    · exact absurd (h5 ⟨hqm.le, hmq'.le⟩) hm₀G
    · refine ⟨bv (Kc P) m - p, mem_M hm (Or.inr (hrq.trans_lt h5)), by linarith [hq m h5], ?_⟩
      have := hE.monoR (hrq.trans_lt h5) hq' h6
      rw [hq'e] at this
      linarith
  · have h3' : e + p < lo (Kc P) l := by
      by_contra hh
      exact hmid ⟨not_lt.1 hh, h3⟩
    obtain ⟨m₀, hm₀, hm₀e⟩ := hE.exists_lo h3'
    have hm₀G : m₀ ∉ s.G := fun hh => heJ (hm₀e ▸ (mem_J_iff h.blob (Or.inl hm₀)).2 hh)
    obtain ⟨q', hq', hq'e⟩ := hE.exists_lo (hye.trans h3')
    have hq'G : q' ∈ s.G := (mem_J_iff h.blob (Or.inl hq')).1 (hq'e ▸ hyJ)
    have hmq' : q' < m₀ := (hE.monoL.lt_iff_lt hq' hm₀).1 (by rw [hm₀e, hq'e]; exact hye)
    obtain ⟨q, hqG, hrq, hqm, hq⟩ : ∃ q ∈ s.G, q ≤ l ∧ m₀ < q ∧ ∀ m, m < q → bv (Kc P) m < z + p := by
      rcases le_or_gt (lo (Kc P) l) (z + p) with h4 | h4
      · exact ⟨l, lG h.blob h.sub, le_rfl, hm₀, fun m hm => (hE.lt_lo hm).trans_le h4⟩
      · obtain ⟨q, hq, hqe⟩ := hE.exists_lo h4
        refine ⟨q, (mem_J_iff h.blob (Or.inl hq)).1 (hqe ▸ hzJ), hq.le,
          (hE.monoL.lt_iff_lt hm₀ hq).1 (by rw [hqe, hm₀e]; exact hez), fun m hqm => ?_⟩
        rw [← hqe]; exact hE.monoL (hqm.trans hq) hq hqm
    rcases h.ok.gaps q' hq'G q hqG (hmq'.trans hqm) with h5 | ⟨m, hm, h5, h6⟩
    · exact absurd (h5 ⟨hmq'.le, hqm.le⟩) hm₀G
    · refine ⟨bv (Kc P) m - p, mem_M hm (Or.inl (h6.trans_le hrq)), ?_, by linarith [hq m h6]⟩
      have := hE.monoL hq' (h6.trans_le hrq) h5
      rw [hq'e] at this
      linarith

/-- **The twin after the trace.** -/
theorem next_ok : (next s P l r p w' ω θ).Ok k where
  ready := h.ready
  diff := fun t => by
    have hc : Differentiable ℂ fun z : ℂ => z + p := by fun_prop
    exact ((F_diff h.ok h.blob h.sub t).comp hc.differentiableOn fun z hz => shift_mem hz).sub_const _
  inj := fun t z hz z' hz' e => by
    have e' : F s P t (z + p) - ω t = F s P t (z' + p) - ω t := e
    exact add_right_cancel (F_inj h.ok h.blob h.sub t (shift_mem hz) (shift_mem hz') (sub_left_injective e'))
  maps := fun t z hz => by
    have : 0 < (F s P t (z + p)).im := F_maps h.ok h.blob h.sub t (shift_mem hz)
    show 0 < (F s P t (z + p) - ω t).im
    rwa [sub_im, ofReal_im, sub_zero]
  lift := fun t => lift_shift (ang_lift h.ok h.blob h.sub t (h.lift t) (isAl h.blob).1) p _
  op := (isOpen_J h.ok h.blob h.sub).preimage (continuous_id.add_const p)
  zero := by
    show 0 + p ∈ J s P l r
    rw [zero_add]; exact h.pJ
  base := fun t => by
    show bd (F s P t) (0 + p) - ω t = 0
    rw [zero_add, h.base, sub_self]
  ext := fun t y hy => by
    have := (((rim h.ok h.blob h.sub h.mid t).tend hy).comp (tendsto_shift p y)).sub_const ((ω t : ℝ) : ℂ)
    rw [← ofReal_sub] at this
    exact this
  mono := fun t y hy z hz hyz => sub_lt_sub_right (h.mono t hy hz (by linarith)) _
  arg := fun t y hy => by
    obtain ⟨h1, h2, n, h3⟩ := isAl h.blob
    exact (ang_zero h.ok h.blob h.sub h.mid t (h.lift t) (h.arg t) h1 h2 h3 hy).comp (tendsto_shift p y)
  heights := fun y hy => h.heights hy
  off := fun m hm hmG => by
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm₀
    have h3 : bv (Kc P) m₀ - p + p ∈ J s P l r := hmG
    rw [sub_add_cancel] at h3
    exact h.ok.off m₀ h1 ((mem_J_iff h.blob h2).1 h3)
  gaps := fun y hy z hz hyz => h.gaps hy hz hyz

theorem next_card : (next s P l r p w' ω θ).M.card < s.M.card := by
  obtain ⟨m, hm, h1, h2⟩ := h.sep
  refine Finset.card_image_le.trans_lt (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨m, hm, ?_⟩))
  rintro (h3 | h3)
  · exact absurd h1 (not_le.2 h3)
  · exact absurd h2 (not_le.2 h3)

/-- **The field after the trace** is a function of the field in the common coordinate. -/
theorem next_read {t : Bool} {u : ℂ → ℂ} (hu : MapsTo u H H) (hud : DifferentiableOn ℂ u H) (hui : InjOn u H)
    (hur : ∀ z ∈ H \ Kt s P t, u (mapOut (Kt s P t) z - ω t) = z)
    (huc : ContinuousOn (fun z => θ t (u z)) H) (g : HField) :
    (next s P l r p w' ω θ).read k t (pullAdd hWin u (fun z => chi k * θ t (u z)) g) =
      coordField hWin (fun z => inv (Kc P) (z + p)) (fun z => Al P l r (z + p)) (chi k) (s.read k t g) := by
  have hN := h.next_ok
  have hE := h.blob.edge
  have hs : Differentiable ℂ fun z : ℂ => z + p := by fun_prop
  have hcd : DifferentiableOn ℂ (fun z => inv (Kc P) (z + p)) H :=
    (differentiableOn_inv hE.hull).comp hs.differentiableOn fun z hz => shift_mem hz
  have hcm : ∀ z ∈ H, inv (Kc P) (z + p) ∈ H \ Kc P := fun z hz => (inv_spec hE.hull (shift_mem hz)).1
  have hci : InjOn (fun z => inv (Kc P) (z + p)) H := fun z hz z' hz' e => by
    have := (rim_inv hE).inj (shift_mem hz) (shift_mem hz') e
    exact add_right_cancel this
  have hA : ContinuousOn (fun z => -chi k * Al P l r (z + p)) H :=
    continuousOn_const.mul ((isAl h.blob).1.1.comp hs.continuous.continuousOn fun z hz => shift_mem hz)
  have e1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := u) (g := (next s P l r p w' ω θ).f t)
    (a := fun z => chi k * θ t (u z)) (b := fun z => -chi k * (next s P l r p w' ω θ).a t z)
    hud hui hu (continuousOn_const.mul huc) (hN.diff t) (hN.inj t) (hN.maps t)
    (continuousOn_const.mul (hN.lift t).1) g
  have e2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := s.f t)
    (g := fun z => inv (Kc P) (z + p)) (a := fun z => -chi k * s.a t z) (b := fun z => -chi k * Al P l r (z + p))
    (h.ok.diff t) (h.ok.inj t) (h.ok.maps t) (continuousOn_const.mul (h.ok.lift t).1) hcd hci (fun z hz => (hcm z hz).1) hA g
  refine e1.trans (Eq.trans ?_ e2.symm)
  have key : ∀ z ∈ H, u ((next s P l r p w' ω θ).f t z) = s.f t (inv (Kc P) (z + p)) := fun z hz =>
    hur _ (maps h.ok h.blob h.sub t (hcm z hz))
  refine N4_6FieldRead.pullAdd_congr_on g key fun z hz => ?_
  show chi k * θ t (u ((next s P l r p w' ω θ).f t z)) + -chi k * ang s P t (θ t) (Al P l r) (z + p) =
    -chi k * s.a t (inv (Kc P) (z + p)) + -chi k * Al P l r (z + p)
  rw [key z hz, ang]
  ring

end Cut

end IGBlueprint.Lib.N11_1FinStpLeg
