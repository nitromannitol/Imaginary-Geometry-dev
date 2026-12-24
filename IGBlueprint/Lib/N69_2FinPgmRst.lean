import IGBlueprint.Lib.N69_2FinPgmFlw

/-!
# Node 69.2, `PortGerm`: the restarts of a flow stage without bounds on the weights

`Flw.restart`, `Flw.go`: `N59_1Fin.Flow.restart`, `N59_1Fin.Flow.go` at a point which is no change of the data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK turnW)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {g : HField} {S A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {y : ℝ}

namespace Flw

variable (h : Flw k C b i r g S A t₀ t₁ F q w l f θ X κ)
include h

/-- A landing of the walk is a landing of the strand. -/
theorem landing (ht : t ∈ Ioo t₀ t₁) (hl : LandsAt A t) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r))
    (hyc : y ∉ b.changes) : ∃ m, X.landingEnd (turnW k w (i.θ - l)) σ m (κ t) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit htI ht1 hy hσ
  have hTl := h.time_le htI ht1
  have hT0 := h.clk.pos htI ht1
  obtain ⟨a, ha, hup⟩ := (landsAt_iff h.simple ht1.le).1 hl
  have hre : (X.η (κ t)).re = x := by rw [h1, Complex.ofReal_re]
  refine ⟨_, h.clk.lt t ⟨ht.1.le, ht.2⟩, new_record h.test.reg hTl hx h1, ?_, rfl, κ (max a t₀), ?_, fun u hu h0 => ?_⟩
  · rw [hre]
    intro hm
    rw [N42_1Fin.turnW_marks] at hm
    have h7 : f x = y := by have := h.pos.real_iff.1 h2; rwa [sub_add_cancel] at this
    have h8 := h.pos.marks hm (N7_2Fin.ray_ne hx) fun h9 => h3 ((h.pos.mem_iff (real_mem x)).1 h9)
    rw [h7, Complex.ofReal_re] at h8
    exact hyc h8
  · exact h.clk.mono _ ⟨le_max_right _ _, (max_lt ha.2 ht.1).le.trans ht.2.le⟩ t ⟨ht.1.le, ht.2.le⟩ (max_lt ha.2 ht.1) ht1
  · obtain ⟨s, hs, rfl⟩ := h.clk.surj u ((ENNReal.coe_lt_coe.2 hu.2).trans_le hTl)
    have hsI : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le⟩
    have hs1 : s < 1 := hs.2.trans_le h.clk.le_one
    have h4 := h.clk.inv ⟨le_max_right _ _, (max_lt ha.2 ht.1).le.trans ht.2.le⟩ hsI ((max_lt ha.2 ht.1).trans ht1) hu.1
    have h5 := h.clk.inv hsI ⟨ht.1.le, ht.2.le⟩ hs1 hu.2
    obtain ⟨-, z, -, y', -, h6, -⟩ := h.hit_real ⟨(le_max_right a t₀).trans_lt h4, hs.2.le⟩ hs1 h0
    exact real_not_half y' (h6 ▸ hup s ⟨(le_max_left _ _).trans_lt h4, h5⟩)

/-- **The restart at a landing.** -/
theorem restart (ht : t ∈ Ioo t₀ t₁) (hl : LandsAt A t) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hyc : y ∉ b.changes) :
    Restart C k b g r S A σ t y t₁ ∧ Near b k i.θ σ y (fun v => -2 < v) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨m, hm⟩ := h.landing ht hl hy hσ hyc
  obtain ⟨R, hR, hw, hC⟩ := h.test.land σ m _ hm
  have hP := h.at_ htI ht1
  have hT := h.tip htI ht1 hy hσ
  have hTl := h.time_le htI ht1
  have hg := h.test.reg.geo (h.clk.pos htI ht1) hTl
  have hc : ContinuousOn (translate (r : ℂ) ∘ (F ∘ X.zipChart (κ t))) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hP.fit.geo.cont
  obtain ⟨h1, h2⟩ := h.clk.tail h.simple h.test.reg R hR ⟨ht.1.le, ht.2⟩ rfl hc hg.inf h.inj
  refine ⟨⟨_, _, _, _, _, _, hT, hC, N27_4Fin.active_pocket h.test.reg hTl h.pos.plate k g, ?_, N4_1.trace_path_subset hR.gen,
    fun z hz => (hP.eq z hz).symm, hc, h1, h2, fun x hx h0 hn => hP.marks hx h0 hn⟩, hP.near h.hk.1 hT ?_⟩
  · have := N4_3Start.path_start hR.gen; rw [this]; rfl
  · rw [sub_self, turn_zero]; exact (N42_1Fin.ready_iff.1 hw).2 σ

/-- **The walk goes on as a flow line.** -/
theorem go (hy' : y ∉ b.changes) (hbv : b.valid) (ht : t ∈ Ioo t₀ t₁) (hy : A.run t = realPt y)
    (hσ : 0 < σ.sign * (y - r)) : Near b k i.θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → Restart C k b g r S A σ u x q) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  have hre := re_cont A hy
  have e1 : ∀ᶠ u in 𝓝 t, 0 < σ.sign * ((value (A.run u)).re - r) ∧ (value (A.run u)).re ∉ b.changes :=
    (hre.eventually ((isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ)).and
      (hre.eventually (b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hy'))
  have hacc : ∀ u ∈ Ioo t₀ t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → 0 < σ.sign * ((value (A.run u)).re - r) ∧ (value (A.run u)).re ∉ b.changes →
      Restart C k b g r S A σ u x t₁ ∧ Near b k i.θ σ x (fun v => -2 < v) := fun u hu hl x hx h1 => by
    rw [hx] at h1
    exact h.restart ⟨hu.1, hu.2.trans ht.2⟩ hl hx h1.1 h1.2
  have hnear : Near b k i.θ σ y (fun v => -2 < v) := by
    rcases h.arr htI ht1 with hl | hl
    · exact (h.restart ht hl hy hσ hy').2
    · have e2 : ∀ᶠ z in 𝓝 y, b.value z = b.value y := hbv y hy'
      have key : -2 < b.reading k i.θ σ y := by
        by_contra hc
        obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) (e1.and (hre.eventually (eventually_eventually_nhds.2 e2))))
        obtain ⟨u, hu, hl', x, hx⟩ := hl (max a t₀) (max_lt ha ht.1)
        obtain ⟨h2, h3⟩ := h1 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
        have h4 := (hacc u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hl' x hx h2).2
        rw [hx] at h3
        refine near_absurd (P := fun v => -2 < v) (Q := fun v => ¬ -2 < v) (fun v h5 h6 => h6 h5) h4 (nhdsWithin_le_nhds ?_)
        filter_upwards [show ∀ᶠ z in 𝓝 x, b.value z = b.value y from h3] with z hz
        unfold Steps.reading at hc ⊢
        rwa [hz]
      refine nhdsWithin_le_nhds ?_
      filter_upwards [e2] with z hz
      unfold Steps.reading at key ⊢
      rwa [hz]
  refine ⟨hnear, t₁, ⟨ht.2, h.clk.le_one⟩, fun hl => ?_, fun hl => ⟨hy', ?_⟩⟩
  · rcases hl with hl | hl
    · exact (h.restart ht hl hy hσ hy').1
    · rcases h.arr htI ht1 with h1 | h1
      · exact absurd h1 (line_not_lands h.simple ht1.le hl)
      · exact absurd h1 (line_not_acc h.simple ht1.le hl)
  · obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) e1)
    refine ⟨max a t₀, max_lt ha ht.1, fun u hu hl' x hx => ?_⟩
    exact (hacc u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hl' x hx (h1 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩)).1

end Flw

end IGBlueprint.Lib.N69_2Fin
