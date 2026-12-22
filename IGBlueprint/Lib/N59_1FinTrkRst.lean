import IGBlueprint.Lib.N59_1FinTrkFlw
import IGBlueprint.Lib.N59_1FinAsm

/-!
# Node 59.1, Step 1: the restarts of a flow stage

`Flow.restart`: at a landing the walk goes on as the path of a sample of the carrier. `Flow.no_change`: the visits are not at changes of the
data. `Flow.go`: the continuation of the walk at a visit of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK turnW)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {g : HField} {S A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {y : ℝ}

theorem turn_zero (k : ℝ) (w : Word) (σ : Side) : (turnW k w 0).cum σ 0 = w.cum σ 0 := by
  have key : ∀ (l : Marks) (e : ℝ), e = 0 → (∑ j : Fin ((0, e) :: l).length, if |(((0, e) :: l).get j).1| ≤ 0 then (((0, e) :: l).get j).2 else 0) =
      ∑ j : Fin l.length, if |(l.get j).1| ≤ 0 then (l.get j).2 else 0 := fun l e he => by
    refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
    simp [he]
  cases σ
  · exact key w.left _ (by simp)
  · exact key w.right _ (by simp)

/-- Real parts along the walk. -/
theorem re_cont (A : Curve) {t y : ℝ} (hy : A.run t = realPt y) : Tendsto (fun u => (value (A.run u)).re) (𝓝 t) (𝓝 y) := by
  have h1 : ContinuousAt value (A.run t) := by rw [hy]; exact N1_1.continuousAt_value _
  have h2 := (Complex.continuous_re.continuousAt.comp (h1.comp (N17_2Window.continuous_run A).continuousAt)).tendsto
  have h3 : (value (A.run t)).re = y := by rw [hy]; rfl
  rwa [← h3]

/-- The walk goes on as the strand itself. -/
theorem restart_self (h : Pos k b i r S A t₀ F q w l f θ) (hX : Tested k C (turnW k w (i.θ - l)) X (coordField hWin f θ (chi k) g))
    (hi : InjOn (translate (r : ℂ) ∘ F) X.path.trace) (hm : X.path.map (translate (r : ℂ) ∘ F) = A.part t₀ t₁)
    (ht : Tip r σ (seen S A t₀) y f θ) : Restart C k b g r S A σ t₀ y t₁ := by
  refine ⟨f, θ, _, X.path, _, translate (r : ℂ) ∘ F, ht, hX.self, rfl, ?_, N4_1.trace_path_subset hX.reg.gen, fun z hz => (h.eq z hz).symm,
    (N5_2.continuous_translate _).comp_continuousOn h.fit.geo.cont, hi, hm, fun x hx h0 hn => ?_⟩
  · have := N4_3Start.path_start hX.reg.gen; rw [this]; rfl
  · rw [N42_1Fin.turnW_marks] at hx; exact h.marks hx h0 hn

namespace Flow

variable (h : Flow k C b i r g S A t₀ t₁ F q w l f θ X κ)
include h

/-- A landing of the walk is a landing of the strand. -/
theorem landing (ht : t ∈ Ioo t₀ t₁) (hl : LandsAt A t) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) :
    ∃ m, X.landingEnd (turnW k w (i.θ - l)) σ m (κ t) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit htI ht1 hy hσ
  have hTl := h.time_le htI ht1
  have hT0 := h.clk.pos htI ht1
  obtain ⟨a, ha, hup⟩ := (landsAt_iff h.simple ht1.le).1 hl
  have hre : (X.η (κ t)).re = x := by rw [h1, Complex.ofReal_re]
  refine ⟨_, h.clk.lt t ⟨ht.1.le, ht.2⟩, new_record h.ok.reg hTl hx h1, ?_, rfl, κ (max a t₀), ?_, fun u hu h0 => ?_⟩
  · rw [hre]
    exact fun hm => (h.ok.visit _ hT0 hTl σ x hx h1).1 (N42_1Fin.site_of_mark h.ord hx hm)
  · exact h.clk.mono _ ⟨le_max_right _ _, (max_lt ha.2 ht.1).le.trans ht.2.le⟩ t ⟨ht.1.le, ht.2.le⟩ (max_lt ha.2 ht.1) ht1
  · obtain ⟨s, hs, rfl⟩ := h.clk.surj u ((ENNReal.coe_lt_coe.2 hu.2).trans_le hTl)
    have hsI : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le⟩
    have hs1 : s < 1 := hs.2.trans_le h.clk.le_one
    have h4 := h.clk.inv ⟨le_max_right _ _, (max_lt ha.2 ht.1).le.trans ht.2.le⟩ hsI ((max_lt ha.2 ht.1).trans ht1) hu.1
    have h5 := h.clk.inv hsI ⟨ht.1.le, ht.2.le⟩ hs1 hu.2
    obtain ⟨-, z, -, y', -, h6, -⟩ := h.hit_real ⟨(le_max_right a t₀).trans_lt h4, hs.2.le⟩ hs1 h0
    exact real_not_half y' (h6 ▸ hup s ⟨(le_max_left _ _).trans_lt h4, h5⟩)

/-- **The restart at a landing.** -/
theorem restart (ht : t ∈ Ioo t₀ t₁) (hl : LandsAt A t) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) :
    Restart C k b g r S A σ t y t₁ ∧ Near b k i.θ σ y (fun v => -2 < v) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨m, hm⟩ := h.landing ht hl hy hσ
  obtain ⟨R, hR, hw, hC⟩ := h.test.land σ m _ hm
  have hP := h.at_ htI ht1
  have hT := h.tip htI ht1 hy hσ
  have hTl := h.time_le htI ht1
  have hg := h.ok.reg.geo (h.clk.pos htI ht1) hTl
  have hc : ContinuousOn (translate (r : ℂ) ∘ (F ∘ X.zipChart (κ t))) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hP.fit.geo.cont
  obtain ⟨h1, h2⟩ := h.clk.tail h.simple h.ok.reg R hR ⟨ht.1.le, ht.2⟩ rfl hc hg.inf (inj_path h.hk h.pos h.ok)
  refine ⟨⟨_, _, _, _, _, _, hT, hC, N27_4Fin.active_pocket h.ok.reg hTl h.pos.plate k g, ?_, N4_1.trace_path_subset hR.gen,
    fun z hz => (hP.eq z hz).symm, hc, h1, h2, fun x hx h0 hn => hP.marks hx h0 hn⟩, hP.near h.hk.1 hT ?_⟩
  · have := N4_3Start.path_start hR.gen; rw [this]; rfl
  · rw [sub_self, turn_zero]; exact (N42_1Fin.ready_iff.1 hw).2 σ

/-- **The visits are not at changes of the data.** -/
theorem no_change (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1)
    (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) : y ∉ b.changes := by
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit ht ht1 hy hσ
  have hfx : f x = y := by have := h.pos.real_iff.1 h2; rwa [sub_add_cancel] at this
  have hyT : (y : ℂ) ∉ seen S A t₀ := fun hm => h3 ((h.pos.mem_iff (real_mem x)).1 (by rwa [hfx]))
  obtain ⟨G, δ, hδ, hGc, hGy, hG, -⟩ := near_free h.pos.slit hfx hyT
  obtain ⟨S₀, hS₀, hv⟩ := h.pos.fit.vis
  have hm : x ∉ w.marks := fun hm => (h.ok.visit _ (h.clk.pos ht ht1) (h.time_le ht ht1) σ x hx h1).1
    (N42_1Fin.site_of_mark h.ord hx (by rw [N42_1Fin.turnW_marks]; exact hm))
  have e1 := N42_1Fin.heights_near k w hm
  have e2 : ∀ᶠ z in 𝓝 x, z ∈ σ.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have e3 : ∀ᶠ z in 𝓝 x, z ∉ S₀ \ {x} := (hS₀.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hGt : Tendsto (fun v : ℝ => (G v).re) (𝓝 y) (𝓝 x) := by have := hGc.tendsto; rwa [hGy] at this
  have e4 : ∀ᶠ v : ℝ in 𝓝 y, v ∈ Ioo (y - δ) (y + δ) := Ioo_mem_nhds (by linarith) (by linarith)
  have e5 : ∀ᶠ v : ℝ in 𝓝 y, (v : ℂ) ∉ seen S A t₀ :=
    Complex.continuous_ofReal.continuousAt.eventually (Pos.closed.isOpen_compl.mem_nhds hyT)
  refine hb y (w.heights k x - l * chi k) (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [hGt.eventually (e1.and (e2.and e3)), e4, e5] with v ⟨a1, a2, a3⟩ a4 a5 a6
  obtain ⟨b1, b2⟩ := hG v a4
  have b3 : f (((G v).re : ℝ) : ℂ) = v := by rw [← b1]; exact b2
  have b4 : (G v).re ≠ x := fun e => a6 (by
    rw [e, hfx] at b3; exact (Complex.ofReal_injective b3).symm)
  have b5 : F (realPt (G v).re) = realPt (v - r) := h.pos.real_iff.2 (by rw [b3, sub_add_cancel])
  have b6 := hv σ _ a2 (fun hS => a3 ⟨hS, b4⟩) _ b5 fun hq => a5 (by
    rw [← b3, h.pos.mem_iff (real_mem _)]
    show F (realPt _) ∈ _
    rw [b5]; exact hq)
  rw [← a1, b6]
  show b.value v = b.value (v - r + r)
  rw [sub_add_cancel]

/-- **The walk goes on as a flow line.** -/
theorem go (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (hbv : b.valid) (ht : t ∈ Ioo t₀ t₁) (hy : A.run t = realPt y)
    (hσ : 0 < σ.sign * (y - r)) : Near b k i.θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → Restart C k b g r S A σ u x q) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  have hy' := h.no_change hb htI ht1 hy hσ
  have hre := re_cont A hy
  have e1 : ∀ᶠ u in 𝓝 t, 0 < σ.sign * ((value (A.run u)).re - r) :=
    hre.eventually ((isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ)
  have hacc : ∀ u ∈ Ioo t₀ t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → 0 < σ.sign * ((value (A.run u)).re - r) →
      Restart C k b g r S A σ u x t₁ ∧ Near b k i.θ σ x (fun v => -2 < v) := fun u hu hl x hx h1 => by
    rw [hx] at h1
    exact h.restart ⟨hu.1, hu.2.trans ht.2⟩ hl hx h1
  have hnear : Near b k i.θ σ y (fun v => -2 < v) := by
    rcases h.arr htI ht1 with hl | hl
    · exact (h.restart ht hl hy hσ).2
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
    · exact (h.restart ht hl hy hσ).1
    · rcases h.arr htI ht1 with h1 | h1
      · exact absurd h1 (line_not_lands h.simple ht1.le hl)
      · exact absurd h1 (line_not_acc h.simple ht1.le hl)
  · obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) e1)
    refine ⟨max a t₀, max_lt ha ht.1, fun u hu hl' x hx => ?_⟩
    exact (hacc u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hl' x hx (h1 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩)).1

end Flow

end IGBlueprint.Lib.N59_1Fin
