import IGBlueprint.Lib.N65_1FinArmEnd
import IGBlueprint.Lib.N65_1FinArmHln

/-!
# Node 65.1, `ArmStep`: the window at a contact

`Rdy.window`: at a contact of a bank at a good fusion there is a window which satisfies the conditions `Win` for every first point `ξ` between the images of two
earlier contacts; so the line from `ξ` contains the bank on both sides of the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd nlyr Rep Str)
open IGBlueprint.Lib.N65_3Fin (yr)
open IGBlueprint.Lib.N62_6Fin (hdat)

variable {U : Set (Word × (Curve × HField))} {d : Fusion} {t : Side}

/-- The height at a contact is one of the heights `hn`. -/
theorem gap_hn {K : ℝ} (hK : narrow K) (s t : Side) {l : ℤ} (hl : 0 ≤ l) (h0 : 0 < gp K s t l) (h2 : gp K s t l < 2 * lam K) :
    ∃ n : ℕ, hn K s n = s.sign * (lam (dual K) - gp K s t l) ∧ |hn K s n| < lam (dual K) := by
  obtain ⟨p1, p2, -⟩ := N64_4Fin.per_facts hK
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hl
  have hlK := N64_4Fin.lam_dual hK
  have key : ∃ n : ℕ, (n:ℝ) * (period (dual K) / 2) = gp K s t (m:ℤ) := by
    unfold gp N64_4Fin.mt
    split_ifs
    · exact ⟨2 * m + 2, by push_cast; ring⟩
    · exact ⟨2 * m + 1, by push_cast; ring⟩
  obtain ⟨n, hn'⟩ := key
  refine ⟨n, by unfold hn; rw [hn'], ?_⟩
  unfold hn
  rw [hn', abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_lt]
  constructor <;> linarith

/-- The image of a small half-disk is in a small half-disk. -/
theorem near_map {Ψ : SphereMap} (hΨ : N63_1Fin.Inc Ψ) {x₀ y₀ : ℝ} (h : Ψ (realPt x₀) = realPt y₀) {q : ℝ} (hq : 0 < q) :
    ∃ R > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z - x₀‖ < R → Ψ (pt z) ∈ pt '' hdat y₀ q := by
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half hz
  have hO : IsOpen (pt '' ball (y₀:ℂ) q) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h1 : ContinuousWithinAt (fun z : ℂ => Ψ (pt z)) {z | 0 ≤ z.im} x₀ :=
    ContinuousWithinAt.comp (g := Ψ) (f := fun z : ℂ => pt z) (t := closure half) (hΨ.cont (pt (x₀:ℂ)) (hcl _ (by simp)))
      OnePoint.continuous_coe.continuousWithinAt fun z hz => hcl z hz
  have h2 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (x₀:ℂ), Ψ (pt z) ∈ pt '' ball (y₀:ℂ) q :=
    h1.eventually (hO.mem_nhds (by show Ψ (realPt x₀) ∈ _; rw [h]; exact ⟨y₀, mem_ball_self hq, rfl⟩))
  obtain ⟨R, hR, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨R, hR, fun z hz hzR => ?_⟩
  obtain ⟨w, hw, e⟩ := h3 ⟨by rw [mem_ball, dist_eq_norm]; exact hzR, hz⟩
  refine ⟨w, ⟨N59_2Fin.closure_half_im (by rw [show pt w = Ψ (pt z) from e]; exact hΨ.maps (hcl z hz)), ?_⟩, e⟩
  rw [← dist_eq_norm]; exact (mem_ball.1 hw).le

variable {T v y₀ : ℝ} {Λ : ℂ → ℂ} {Θ : ℝ → ℝ} {κ : ℕ → ℝ → ℝ} {j : ℕ} {τ x₀ R : ℝ} {ψ : ℝ → ℝ}

/-- **The window at a contact.** -/
theorem Rdy.window (H : Rdy U d t) (hK : narrow d.K) (P : Spot d t T v y₀ Λ Θ κ j τ x₀ R ψ) (hv : (intrinsic d t).run T = realPt v)
    (hy : coverOut Complex.I (realPt v) = realPt y₀) (hS : y₀ ∈ Shr d) {n : ℕ} {b R₁ : ℝ} (hn1 : hn d.K (Fusion.side d) n = (Fusion.side d).sign * (lam (dual d.K) - b))
    (hn2 : |hn d.K (Fusion.side d) n| < lam (dual d.K)) (hR₁ : 0 < R₁)
    (hF : Flat (dual d.K) (nwrd (farr d t) j) x₀ R₁ ((Fusion.side d).sign * (lam (dual d.K) - b))) {T₁ : ℝ} (hT₁ : T < T₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, α < β ∧ Ioo α β ⊆ Prior d y₀ ε ∧ ∀ ξ ∈ Ioo α β ∩ Entries d, ∃ ρ > 0, ∃ D, |ξ - y₀| + ρ < ε ∧ Line U d b ξ ρ D ∧
      ∃ p ∈ Ioo 0 T, ∃ q ∈ Ioc T T₁, (((intrinsic d t).part p q).map (coverOut Complex.I)).subarc (spread ξ ρ D) := by
  have hk : 0 < dual d.K := (N56_9Fin.flowing_dual hK.1).1
  have h := H.known
  have hj := P.cnt.hj
  have hτ := P.cnt.hτ
  have hτI := Ioo_subset_Icc_self hτ
  have A := H.arm hj
  have hcu := H.rep.sub j hj
  have hΨ := nmap_inc h.slit j
  have e1 : yr (farr d t) j = nrun (farr d t) j := ite_eq_left hj
  have hcov : ∀ r ∈ Icc (0:ℝ) 1, coverOut Complex.I ((intrinsic d t).run (Θ (j + 1 + r))) = nmap (farr d t) j ((nrun (farr d t) j).run r) := fun r hr => by
    rw [← seed_cov d t]; exact P.time.proj j hj r hr
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show 0 < ε / 4 by linarith)
  obtain ⟨R₂, hR₂, hbox⟩ := near_map hΨ P.cnt.img (show (0:ℝ) < q / 2 by linarith)
  have hRm : 0 < min R (min R₁ R₂) := lt_min P.loc.pos (lt_min hR₁ hR₂)
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show 0 < min R (min R₁ R₂) / 5 by linarith)
  have hrR : 5 * (r:ℝ) < R := by linarith [min_le_left R (min R₁ R₂)]
  have hrR₁ : 5 * (r:ℝ) < R₁ := by linarith [(min_le_right R (min R₁ R₂)).trans (min_le_left _ _)]
  have hrR₂ : 5 * (r:ℝ) < R₂ := by linarith [(min_le_right R (min R₁ R₂)).trans (min_le_right _ _)]
  obtain ⟨x₁, hx1, hx2⟩ := exists_rat_btwn (show x₀ - r/2 < x₀ by linarith)
  have hx3 : |(x₁:ℝ) - x₀| < r/2 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  have hx4 : ‖((x₁:ℝ):ℂ) - x₀‖ < r/2 := by rw [← ofReal_sub, norm_real]; exact hx3
  obtain ⟨θ, hθ, hnear⟩ := near_run hcu P.cnt.run (show (0:ℝ) < r/2 by linarith)
  -- three earlier contacts
  have hlo : max 0 (τ - θ) < τ := max_lt hτ.1 (by linarith)
  have hδ : 0 < min R R₂ := lt_min P.loc.pos hR₂
  obtain ⟨τ₁, t1, x₁', a1, a2, a3⟩ := H.prev P hS (le_max_left _ _) hlo hδ (min_le_left _ _)
  have t10 : 0 ≤ τ₁ := (le_max_left _ _).trans t1.1.le
  obtain ⟨τ₂, t2, x₂', b1, b2, b3⟩ := H.prev P hS t10 t1.2 hδ (min_le_left _ _)
  have t20 : 0 ≤ τ₂ := t10.trans t2.1.le
  obtain ⟨τ₃, t3, x₃', c1, c2, c3⟩ := H.prev P hS t20 t2.2 hδ (min_le_left _ _)
  have t30 : 0 ≤ τ₃ := t20.trans t3.1.le
  have him : ∀ x', |x' - x₀| < min R R₂ → |ψ x' - y₀| ≤ q/2 := fun x' hx' => by
    obtain ⟨z, hz, e⟩ := hbox x' (by simp) (by rw [← ofReal_sub, norm_real]; exact hx'.trans_le (min_le_right _ _))
    have e2 : z = (ψ x':ℂ) := OnePoint.coe_injective (e.trans (P.loc.real x' (hx'.trans_le (min_le_left _ _))))
    have := hz.2; rw [e2, ← ofReal_sub, norm_real] at this; exact this
  have hne : ψ x₁' ≠ ψ x₂' := fun e => by
    have e2 : x₁' = x₂' := P.loc.mono.injOn (a2.trans_le (min_le_left _ _)) (b2.trans_le (min_le_left _ _)) e
    have := A.simple ⟨t10, t1.2.le.trans hτ.2.le⟩ ⟨t20, t2.2.le.trans hτ.2.le⟩ (by rw [a1, b1, e2])
    linarith [t2.1]
  -- the times of the window
  obtain ⟨η, hη, hΘ⟩ : ∃ η > 0, ∀ s ∈ Icc (0:ℝ) 1, |s - τ| < η → Θ (j + 1 + s) < T₁ := by
    have hc : ContinuousWithinAt (fun s : ℝ => Θ (j + 1 + s)) (Icc 0 1) τ :=
      (P.time.cont _ (tim_mem hj hτI)).comp (by fun_prop) fun s hs => tim_mem hj hs
    have h1 : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] τ, Θ (j + 1 + s) < T₁ := hc.eventually (gt_mem_nhds (by show Θ (j + 1 + τ) < T₁; rw [P.cnt.time]; exact hT₁))
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨η, hη, fun s hs hsτ => h2 ⟨by rw [mem_ball, Real.dist_eq]; exact hsτ, hs⟩⟩
  obtain ⟨p₀, hp1, hp2⟩ := exists_rat_btwn t1.1
  obtain ⟨p, hp3, hp4⟩ := exists_rat_btwn t3.1
  obtain ⟨p', hp5, hp6⟩ := exists_rat_btwn (show τ < min 1 (min (τ + θ) (τ + η)) from lt_min hτ.2 (lt_min (by linarith) (by linarith)))
  have hp7 := hp6.trans_le (min_le_left _ _)
  have hp8 := hp6.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp9 := hp6.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp00 : (0:ℝ) ≤ p₀ := (le_max_left _ _).trans hp1.le
  have hp01 : τ - θ < p₀ := (le_max_right _ _).trans_lt hp1
  have h01 : (p₀:ℝ) ≤ p := by linarith [t2.1]
  have hpτ : (p:ℝ) < τ := hp4.trans t3.2
  have hpp : (p:ℝ) < p' := hpτ.trans hp5
  have hpI : (p:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hp00.trans h01, (hpp.trans hp7).le⟩
  have hp'I : (p':ℝ) ∈ Icc (0:ℝ) 1 := ⟨hpI.1.trans hpp.le, hp7.le⟩
  have htr : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ((nrun (farr d t) j).part a b).trace = (nrun (farr d t) j).run '' Icc a b := fun a b h1 h2 h3 => N15_1.trace_part _ h1 h2 h3
  -- the images of the contacts are on the curve
  have htc : ∀ s x', s ∈ Icc (p₀:ℝ) p → (nrun (farr d t) j).run s = realPt x' → |x' - x₀| < min R R₂ →
      realPt (ψ x') ∈ (((nrun (farr d t) j).part p₀ p).map (nmap (farr d t) j)).trace := fun s x' hs hs' hx' => by
    rw [map_tr _ _ (hΨ.cont.mono (by rw [htr _ _ hp00 h01 hpI.2]; rintro _ ⟨s, hs, rfl⟩; exact hcu ⟨s, ⟨hp00.trans hs.1, hs.2.trans hpI.2⟩, rfl⟩)), htr _ _ hp00 h01 hpI.2]
    exact ⟨_, ⟨s, hs, rfl⟩, by rw [hs', P.loc.real x' (hx'.trans_le (min_le_left _ _))]⟩
  have i1 := htc τ₁ x₁' ⟨hp2.le, by linarith [t2.1]⟩ a1 a2
  have i2 := htc τ₂ x₂' ⟨by linarith [t2.1], hp3.le⟩ b1 b2
  have hmin := min_choice (ψ x₁') (ψ x₂')
  have hmax := max_choice (ψ x₁') (ψ x₂')
  have d1 := him x₁' a2
  have d2 := him x₂' b2
  have hclose : ∀ y ∈ Ioo (min (ψ x₁') (ψ x₂')) (max (ψ x₁') (ψ x₂')), |y - y₀| ≤ q/2 ∧ 0 < (Fusion.side d).sign * (y - y₀) := fun y hy' => by
    rw [abs_le] at d1 d2 ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases hmin with h1 | h1 <;> rw [h1] at hy' <;> linarith [hy'.1, d1.1, d2.1]
    · rcases hmax with h1 | h1 <;> rw [h1] at hy' <;> linarith [hy'.2, d1.2, d2.2]
    · cases hs : Fusion.side d <;> rw [hs] at a3 b3 <;> simp only [Side.sign] at a3 b3 ⊢
      · rcases hmax with h1 | h1 <;> rw [h1] at hy' <;> linarith [hy'.2]
      · rcases hmin with h1 | h1 <;> rw [h1] at hy' <;> linarith [hy'.1]
  refine ⟨min (ψ x₁') (ψ x₂'), max (ψ x₁') (ψ x₂'), min_lt_max.2 hne, fun y hy' => ⟨(hclose y hy').2, (hclose y hy').1.trans_lt (by linarith)⟩, ?_⟩
  rintro ξ ⟨hξ, m, α', β', -, rfl⟩
  set ξ := entry d m α' β' with hξd
  have hξc := (hclose ξ hξ).1
  have W : Win (dual d.K) (nwrd (farr d t) j) (nmap (farr d t) j) (yr (farr d t) j) ξ (hn d.K (Fusion.side d) n) x₁ r q p₀ p p' := by
    rw [e1, hn1]
    refine ⟨hF.mono (by linarith) (by linarith), fun a b hb hz => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · have h1 : ‖((a:ℝ) + (b:ℝ) * I : ℂ) - x₀‖ < R₂ := by
        have := norm_add_le (((a:ℝ) + (b:ℝ) * I : ℂ) - (x₁:ℝ)) (((x₁:ℝ):ℂ) - x₀)
        rw [sub_add_sub_cancel] at this; linarith
      exact image_mono (hdat_sub (by rw [abs_sub_comm]; linarith)) (hbox _ (by simpa using hb) h1)
    · have h1 : |(a:ℝ) - x₀| < R := by
        have := abs_add_le ((a:ℝ) - x₁) (x₁ - x₀)
        rw [sub_add_sub_cancel] at this; linarith
      rw [P.loc.real _ h1]; exact Complex.ofReal_im _
    · rw [htr _ _ hp00 (h01.trans hpp.le) hp7.le]
      rintro _ ⟨s, hs, rfl⟩
      refine image_mono (hdat_sub ?_) (hnear s ⟨hp00.trans hs.1, hs.2.trans hp7.le⟩ (by rw [abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]))
      rw [abs_sub_comm]; linarith
    · rcases hmin with h1 | h1
      · exact ⟨_, h1 ▸ hξ.1.le, i1⟩
      · exact ⟨_, h1 ▸ hξ.1.le, i2⟩
    · rcases hmax with h1 | h1
      · exact ⟨_, h1 ▸ hξ.2.le, i1⟩
      · exact ⟨_, h1 ▸ hξ.2.le, i2⟩
  have hit := H.evt (Fusion.side d) n j x₁ q p₀ p p' r m α' β' hn2 hp00 h01 hpp hp7 W
  rw [e1, hn1] at hit
  have hfield : (farr d t).h = shift (Fusion.unsigned d) (-(π * chi (dual d.K))) := N64_3Fin.centered_root _
  rw [show (N64_4Fin.arr d.K (Fusion.side d) t (rootSigned d.K 0 (Fusion.unsigned d))).h = _ from hfield] at hit
  obtain ⟨D, hL, hsub⟩ := hit.line hk hq0
  refine ⟨2*q, by linarith, D, by linarith, hL, Θ (j + 1 + p), ⟨P.time.pos j hj _ hpI, ?_⟩, Θ (j + 1 + p'), ⟨?_, ?_⟩, ?_⟩
  · -- the beginning is before the contact
    have t3I : τ₃ ∈ Icc (0:ℝ) 1 := ⟨t30, t3.2.le.trans hτ.2.le⟩
    refine lt_of_le_of_lt (P.time.mono (tim_mem hj hpI) (tim_mem hj t3I) (by linarith)) (lt_of_le_of_ne ?_ fun e => ?_)
    · rw [← P.cnt.time]; exact P.time.mono (tim_mem hj t3I) (tim_mem hj hτI) (by linarith [t3.2])
    · have h1 := hcov τ₃ t3I
      rw [e, hv, hy, c1, P.loc.real x₃' (c2.trans_le (min_le_left _ _))] at h1
      rw [← inj_real h1, sub_self, mul_zero] at c3; exact lt_irrefl _ c3
  · refine lt_of_le_of_ne ?_ fun e => ?_
    · rw [← P.cnt.time]; exact P.time.mono (tim_mem hj hτI) (tim_mem hj hp'I) (by linarith)
    · have h1 := hcov p' hp'I
      rw [← e, hv, hy] at h1
      obtain ⟨z, hz, ez⟩ := hnear p' hp'I (by rw [abs_sub_lt_iff]; constructor <;> linarith)
      rw [← ez, ← P.cnt.img] at h1
      have h2 := P.loc.inj x₀ z (by simp) hz.1 (by simpa using P.loc.pos) (hz.2.trans_lt (by linarith)) h1
      have h3 := A.simple hp'I hτI (by rw [← ez, P.cnt.run, ← h2]; rfl)
      linarith
  · exact (hΘ p' hp'I (by rw [abs_sub_lt_iff]; constructor <;> linarith)).le
  · have h1 := P.time.part j hj p p' hpI.1 hpp.le hp'I.2
    rw [seed_cov] at h1
    rw [h1]; exact hsub

end IGBlueprint.Lib.N65_1Fin.ArmS
