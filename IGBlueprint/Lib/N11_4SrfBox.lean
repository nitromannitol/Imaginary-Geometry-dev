import IGBlueprint.Lib.N11_4SrfMid
import IGBlueprint.Lib.N11_4SraBox

/-! # Node 11.4, the middle of a walk, `OrderStepBox`: from the end of the crossing over `C` to the line on the other side

`box_path`: a path from the end `q₀` of the crossing in the box: straight on to the line `re = 4`, along a member of the family of the label to the level `-20L`, along
this level to the ray on the other side. It lies in `C`, and misses the crossing (but for `q₀`) and the middle between its last `v` and its first point at `-20L`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sqg (Sound offs inner outer)
open IGBlueprint.Lib.N11_4Sdj (dir dir_cont dir_inj out_zoom mem_I)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff near_anti level_near)

local notation "I" => unitInterval

/-- The rim of the neighbourhood of an end is the level. -/
theorem rim_level {e : End} {d : ℝ} {p : Sph} (h : p ∈ closure (e.near d)) (h' : p ∉ e.near d) : p ∈ extendedLevel e d := by
  have k : p ∉ N11_4Rfl.bey e d := fun k => by
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 h _ (N11_4Rfl.isOpen_bey e d) k
    exact N11_4Rfl.near_bey h2 h1
  cases e
  · have e1 : End.bottom.sign * d = -d := by simp [End.sign]
    show p ∈ atLevel (End.bottom.sign * d)
    rw [e1]; exact ⟨k, h'⟩
  · have e1 : End.top.sign * d = d := by simp [End.sign]
    show p ∈ atLevel (End.top.sign * d)
    rw [e1]
    refine ⟨fun q => h' (near_top.2 q), fun q => k ?_⟩
    show high (-d) (exchange p)
    exact N10_8Fin.high_exch.2 (by rwa [neg_neg])

/-- A point of the closed half plane as a point of the closed strip. -/
theorem log_mem {p : Sph} (h : p ∈ closure half) (h0 : p ≠ pt 0) (h1 : p ≠ pole) : ∃ w ∈ Sclosed, logPoint w = p ∧ w.re = level p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z =>
    have hz : z ≠ 0 := fun k => h0 (by rw [k]; rfl)
    refine ⟨Complex.log z, ⟨?_, ?_⟩, congrArg pt (Complex.exp_log hz), Complex.log_re z⟩
    · rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 (N9_3.im_nonneg_of_mem_closure_half h)
    · rw [Complex.log_im]; exact Complex.arg_le_pi z

/-- Separated curves have no common point in the band. -/
theorem sep_off {a b : Curve} {r δ : ℝ} (hδ : 0 < δ) (h : separation (inBand r a) (inBand r b) δ) {p : Sph} (hp : p ∈ closure half) (h0 : p ≠ pt 0) (h1 : p ≠ pole)
    (hr : |level p| ≤ r) (ha : p ∈ a.trace) (hb : p ∈ b.trace) : False := by
  obtain ⟨w, w1, w2, w3⟩ := log_mem hp h0 h1
  have m : ∀ c : Curve, p ∈ c.trace → w ∈ inBand r c := fun c hc => ⟨⟨w1, w2 ▸ hc⟩, by show |w.re| ≤ r; rw [w3]; exact hr⟩
  have := h w (m a ha) w (m b hb)
  rw [sub_self, norm_zero] at this; linarith

/-- Along the level to the line. -/
theorem level_joined (t : Side) {d : ℝ} {e : End} {p : Sph} (hp : p ∈ closure half) (hl : p ∈ extendedLevel e d) :
    ∃ q ∈ realPt '' t.ray, JoinedIn (closure half ∩ extendedLevel e d) p q := by
  obtain ⟨h0, h1, h2⟩ := level_iff.1 hl
  obtain ⟨w, w1, w2, w3⟩ := log_mem hp h0 h1
  have key : ∀ y ∈ Icc 0 Real.pi, logPoint ⟨w.re, y⟩ ∈ closure half ∩ extendedLevel e d := fun y hy => by
    have hre : level (logPoint ⟨w.re, y⟩) = level p := by
      rw [← w3]; show Real.log ‖Complex.exp _‖ = _
      rw [Complex.norm_exp, Real.log_exp]
    refine ⟨N4_5.pt_mem_closure_half ?_, level_iff.2 ⟨fun k => ?_, OnePoint.coe_ne_infty _, by rw [hre]; exact h2⟩⟩
    · rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
    · exact Complex.exp_ne_zero _ (OnePoint.coe_injective k)
  have cont : Continuous logPoint := OnePoint.continuous_coe.comp Complex.continuous_exp
  obtain ⟨y, hy, hyt⟩ : ∃ y ∈ Icc 0 Real.pi, logPoint ⟨w.re, y⟩ ∈ realPt '' t.ray := by
    cases t
    · refine ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, -Real.exp w.re, by show 0 < -1 * -Real.exp w.re; linarith [Real.exp_pos w.re], congrArg pt ?_⟩
      apply Complex.ext
      · rw [Complex.exp_re]; simp [Complex.exp_ofReal_re]
      · rw [Complex.exp_im]; simp
    · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.exp w.re, by show 0 < 1 * Real.exp w.re; linarith [Real.exp_pos w.re], congrArg pt ?_⟩
      apply Complex.ext
      · rw [Complex.exp_re]; simp [Complex.exp_ofReal_re]
      · rw [Complex.exp_im]; simp
  refine ⟨_, hyt, ?_⟩
  have c1 : Continuous fun y : ℝ => logPoint ⟨w.re, y⟩ := by
    refine cont.comp ?_
    have : (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) = fun y : ℝ => (w.re : ℂ) + (y : ℂ) * Complex.I := by funext y; apply Complex.ext <;> simp
    show Continuous (fun y : ℝ => (⟨w.re, y⟩ : ℂ))
    rw [this]; fun_prop
  have h3 : JoinedIn (Icc 0 Real.pi) w.im y := JoinedIn.of_segment_subset ((convex_Icc _ _).segment_subset w1 hy)
  have h4 := h3.map (f := fun y : ℝ => logPoint ⟨w.re, y⟩) c1.continuousOn
  have h5 : logPoint ⟨w.re, w.im⟩ = p := w2
  simp only [h5] at h4
  exact h4.mono (by rintro _ ⟨y', hy', rfl⟩; exact key y' hy')

variable {A : Scheme} {Φ : Strand A} {x : Curve} {N C : Set Sph} {σ β : ℝ}

/-- The strip of the crossings. -/
def cross (F : BoxData) : Set Sph := F.box.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2}

/-- Where the path may be. -/
def Wy (Φ : Strand A) (x : Curve) (C : Set Sph) (σ β : ℝ) (q₀ : Sph) : Set Sph :=
  {p | p ∈ closure half ∧ p ∈ C ∧ p ∈ Φ.a.near (-(40 * Φ.L)) ∧ (p ∈ cross (Φ.J₀.edge Φ.J₀.h Φ.s) → p = q₀) ∧ ∀ r ∈ Ioo σ β, p ≠ X Φ x r}

theorem box_path (S : Sound Φ) (H : Got Φ.J₀ Φ.s N C) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (M : MidT Φ x N C σ β) (t : Side) {z₀ : ℂ} (h0 : z₀ ∈ EndBox.strip) (h2 : z₀.re = 2) :
    ∃ q ∈ realPt '' t.ray, JoinedIn (Wy Φ x C σ β ((Φ.J₀.edge Φ.J₀.h Φ.s).box.F z₀)) ((Φ.J₀.edge Φ.J₀.h Φ.s).box.F z₀) q := by
  have L0 := pos_of S
  have J := S.b₀.ok
  have ae := S.b₀.at_
  have aL := S.b₀.len
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [S.b₀.prof, ae]; exact (N11_4Sdj.act_box hb).2
  set F := Φ.J₀.edge Φ.J₀.h Φ.s with hF
  have eB : F.box = (Φ.J₀.A.edge Φ.J₀.h Φ.s).B := (J.models.edgeBox Φ.J₀.h Φ.s hw').box
  have val := J.valid.2.1 Φ.J₀.h Φ.s hw'
  have hB : F.box.valid := by rw [eB]; exact val.1
  have area : F.box.area ⊆ band 0 (Φ.L / 2) := by rw [eB, ← aL]; exact val.2.1
  have boxnear : ∀ p ∈ F.box.area, p ∈ Φ.a.near (-Φ.L) := fun p hp => N11_4.band_near Φ.a (by linarith) (area hp)
  have areah : F.box.area ⊆ half := hB.2.2
  have cr : cross F ⊆ F.box.area := image_mono fun z hz => hz.1.1
  obtain ⟨y, hyK, hy⟩ := M.fam
  -- a member of the family of the label
  obtain ⟨c₀, uc⟩ := S.b₀.edge Φ.s hw'
  obtain ⟨t₁, ht₁, k1, k2, -⟩ := J.central.edgeArc _ _ hw' c₀ uc
  obtain ⟨hh, hs, u1, -, -⟩ := uc
  have Gc := N11_3Fin.run_cont (Φ.J₀.e.outward c₀)
  have Gs := seg_run (Φ.J₀.e.outward c₀)
  rw [Gs] at u1
  obtain ⟨s, T, a1, a2, a3, -, -, -, a7⟩ := passes_times val.1 Gc u1
  have sI : s ∈ I := mem_I I0 a2 a1
  have ec : centralPart (Φ.J₀.A.edge Φ.J₀.h Φ.s) Φ.J₀.e c₀ = seg (Φ.J₀.e.outward c₀).run s 1 := by
    unfold centralPart EndBox.fromV
    conv_lhs => rw [Gs]
    rw [a7, rest_up Gc I0 I1 sI]
  rw [ec] at k1 k2
  set c₁ := seg (Φ.J₀.e.outward c₀).run s 1 with hc₁
  have c1c := N11_3Fin.run_cont c₁
  rw [N11_4Ssn.part_run] at k1
  set c := seg c₁.run 0 t₁ with hc
  have cc := N11_3Fin.run_cont c
  have ce := seg_ends c1c I0 ht₁
  have cend : c.run 1 ∉ Φ.a.near (-(20 * Φ.L)) := by
    have : c.run 1 = c₁.run t₁ := ce.2
    rw [this, ← ae, ← aL]; exact k2
  have cst : c.start ∈ F.box.v := by
    rw [ce.1, eB]
    have : c₁.run 0 = (Φ.J₀.e.outward c₀).run s := (seg_ends Gc sI I1).1
    rw [this]; exact a3
  have ch : ∀ r ∈ I, c.run r ∈ closure half := fun r hr => by
    have h3 : c.run r ∈ c.trace := ⟨r, hr, rfl⟩
    obtain ⟨u, hu, e1⟩ := (seg_mem c1c I0 ht₁ ht₁.1).1 h3
    have h4 : c₁.run u ∈ c₁.trace := ⟨u, ⟨hu.1, hu.2.trans ht₁.2⟩, rfl⟩
    obtain ⟨v, hv, e2⟩ := (seg_mem Gc sI I1 sI.2).1 h4
    rw [← e1, ← e2]
    refine hh.2.2 ?_
    rw [← N12_2Fin.out_trace Φ.J₀.e c₀]; exact ⟨v, ⟨sI.1.trans hv.1, hv.2⟩, rfl⟩
  obtain ⟨-, k3⟩ := J.central.edgeCompact Φ.J₀.h Φ.s hw'
  obtain ⟨-, -, -, st, stra⟩ := k3 c k1
  rw [← eB] at stra
  -- the two parts of the clause `Straight`
  obtain ⟨u, hu, ⟨z₁, ⟨hz₁, hz4⟩, e1⟩, hstr⟩ := stra.1
  have cst' := cst
  obtain ⟨zs, ⟨hzs, hzs0⟩, e0⟩ := cst
  have hz1 : |z₁.im| < 1 := by
    obtain ⟨z, ⟨hz, hz1⟩, ez⟩ := hstr u ⟨hu.1, le_rfl⟩
    rwa [hB.2.1 hz hz₁ (ez.trans e1.symm)] at hz1
  obtain ⟨_, ⟨a, ha, rfl⟩, h94⟩ := N11_4Sra.meets_line hB (N11_4Sra.run_conn c le_rfl hu.2)
    (by rintro _ ⟨v, hv, rfl⟩; exact image_mono (fun _ h => h.1) (hstr v hv)) (x := 9 / 4) hzs hz₁
    (e0 ▸ mem_image_of_mem c.run ⟨le_rfl, hu.1⟩) (e1 ▸ mem_image_of_mem _ ⟨hu.1, le_rfl⟩) (by rw [show zs.re = 0 from hzs0]; norm_num) (by rw [show z₁.re = 4 from hz4]; norm_num)
  have after : ∀ r ∈ Icc u 1, c.run r ∉ F.box.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := fun r hr =>
    stra.2 a ⟨ha.1, ha.2.trans hu.2⟩ r ⟨hu.1.trans hr.1, hr.2⟩ (ha.2.trans hr.1) h94
  -- up to the level
  obtain ⟨T', ⟨hT', hTn⟩, hTm⟩ : ∃ T' ∈ Icc u 1 ∩ c.run ⁻¹' (Φ.a.near (-(20 * Φ.L)))ᶜ, ∀ r ∈ Icc u 1 ∩ c.run ⁻¹' (Φ.a.near (-(20 * Φ.L)))ᶜ, T' ≤ r :=
    (isCompact_Icc.of_isClosed_subset ((cc.mono (Icc_subset_Icc_left hu.1)).preimage_isClosed_of_isClosed isClosed_Icc
      (N12_2Fin.near_open _ _).isClosed_compl) inter_subset_left).exists_isLeast ⟨1, ⟨hu.2, le_rfl⟩, cend⟩
  have near : ∀ r ∈ Ico u T', c.run r ∈ Φ.a.near (-(20 * Φ.L)) := fun r hr => by
    by_contra k
    exact absurd (hTm r ⟨⟨hr.1, hr.2.le.trans hT'.2⟩, k⟩) (not_le.2 hr.2)
  have un : c.run u ∈ Φ.a.near (-(20 * Φ.L)) := near_anti (by linarith) (boxnear _ (e1 ▸ ⟨z₁, hz₁, rfl⟩))
  have uT : u < T' := lt_of_le_of_ne hT'.1 fun k => hTn (k ▸ un)
  have sub : Icc u T' ⊆ I := Icc_subset_Icc hu.1 hT'.2
  have Tl : c.run T' ∈ extendedLevel Φ.a (-(20 * Φ.L)) := by
    refine rim_level ?_ hTn
    have h3 : ContinuousWithinAt c.run (Ico u T') T' := (cc T' (sub ⟨uT.le, le_rfl⟩)).mono (Ico_subset_Icc_self.trans sub)
    exact closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact near r hr) (h3.mem_closure_image (by rw [closure_Ico uT.ne]; exact ⟨uT.le, le_rfl⟩))
  have lev : ∀ p, p ∈ closure half → p ∈ extendedLevel Φ.a (-(20 * Φ.L)) → p ∈ Wy Φ x C σ β (F.box.F z₀) := fun p hp hl => by
    refine ⟨hp, H.far ⟨hp, fun k => ?_⟩, level_near (by linarith) hl, fun k => ?_, fun r hr k => ?_⟩
    · rw [ae, aL] at k; exact not_level' hl (near_anti (by linarith) k)
    · exact absurd (near_anti (by linarith) (boxnear p (cr k))) (not_level' hl)
    · exact not_level' hl (k ▸ M.near r ⟨M.pos.le.trans hr.1.le, hr.2⟩)
  -- 1. in the box
  have j1 : JoinedIn (Wy Φ x C σ β (F.box.F z₀)) (F.box.F z₀) (c.run u) := by
    set G : Set ℂ := {z | z ∈ EndBox.frame ∧ (2 ≤ z.re ∧ z.re ≤ 4) ∧ |z.im| < 1 ∧ (z.re = 2 → z = z₀)} with hG
    have g1 : JoinedIn G z₀ z₁ := by
      refine JoinedIn.of_segment_subset ?_
      rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
      have r1 : (p • z₀ + q • z₁).re = p * z₀.re + q * z₁.re := by simp
      have r2 : (p • z₀ + q • z₁).im = p * z₀.im + q * z₁.im := by simp
      have hz4 : z₁.re = 4 := hz4
      have b0 := abs_lt.1 h0.2
      have b1 := abs_lt.1 hz1
      have m1 : |(p • z₀ + q • z₁).im| < 1 := by
        rw [r2, abs_lt]
        rcases hp.eq_or_lt with rfl | hp'
        · have : q = 1 := by linarith
          subst this; constructor <;> linarith [b1.1, b1.2]
        · constructor <;> nlinarith [mul_pos hp' (sub_pos.2 b0.1), mul_pos hp' (sub_pos.2 b0.2), mul_nonneg hq (sub_pos.2 b1.1).le, mul_nonneg hq (sub_pos.2 b1.2).le]
      have m2 : 2 ≤ (p • z₀ + q • z₁).re ∧ (p • z₀ + q • z₁).re ≤ 4 := by rw [r1, h2, hz4]; constructor <;> nlinarith
      refine ⟨⟨⟨by linarith [m2.1], by linarith [m2.2]⟩, by linarith⟩, m2, m1, fun k => ?_⟩
      rw [r1, h2, hz4] at k
      have q0 : q = 0 := by nlinarith
      have p1 : p = 1 := by linarith
      rw [q0, p1]; simp
    have g2 := g1.map (f := F.box.F) (hB.1.mono fun z hz => hz.1)
    rw [e1] at g2
    refine g2.mono ?_
    rintro _ ⟨z, ⟨f1, f2, f3, f4⟩, rfl⟩
    have fa : F.box.F z ∈ F.box.area := ⟨z, f1, rfl⟩
    refine ⟨subset_closure (areah fa), H.box ⟨z, ⟨f1, by linarith [f2.1], f2.2, by linarith⟩, rfl⟩, near_anti (by linarith) (boxnear _ fa), ?_, fun r hr k => ?_⟩
    · rintro ⟨w, hw, ew⟩
      have := hB.2.1 hw.1.1 f1 ew
      subst this
      exact congrArg _ (f4 (le_antisymm hw.2.2 f2.1))
    · obtain ⟨-, -, -, -, d5, -⟩ := J.central.mixed _ _ _ _ _ J.fits Φ.s hw' y hyK c k1
      refine disjoint_left.1 d5 (hy r (Ioo_subset_Icc_self hr)) ?_
      rw [← k, ← eB]
      refine ⟨_, fa, ?_⟩
      rw [mul_zero, Real.exp_zero]
      show dilation 1 (F.box.F z) = _
      generalize F.box.F z = p
      induction p using OnePoint.rec with
      | infty => rfl
      | coe w => show pt (((1 : ℝ) : ℂ) * w) = pt w; rw [Complex.ofReal_one, one_mul]
  -- 2. along the member
  have j2 : JoinedIn (Wy Φ x C σ β (F.box.F z₀)) (c.run u) (c.run T') := by
    have g1 : JoinedIn (Icc u T') u T' := JoinedIn.of_segment_subset ((convex_Icc _ _).segment_subset ⟨le_rfl, uT.le⟩ ⟨uT.le, le_rfl⟩)
    refine (g1.map (cc.mono sub)).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with rfl | hlt
    · exact lev _ (ch _ (sub hr)) Tl
    have rn := near r ⟨hr.1, hlt⟩
    refine ⟨ch r (sub hr), ?_, near_anti (by linarith) rn, fun k => ?_, fun r' hr' k => ?_⟩
    · have hin : c.run u ∈ inner F := ⟨z₁, ⟨hz₁, by rw [show z₁.re = 4 from hz4]; norm_num, le_of_eq hz4, by linarith⟩, e1⟩
      have h3 : ∀ r ∈ Icc 0 T', c.run r ∈ closure half := fun r hr => ch r ⟨hr.1, hr.2.trans hT'.2⟩
      have h4 : ∀ r ∈ Icc u T', c.run r ∉ outer F := fun r hr k => by
        obtain ⟨z, hz, ez⟩ := interior_subset k
        exact after r ⟨hr.1, hr.2.trans hT'.2⟩ ⟨z, ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩, ez⟩
      have h5 : c.run T' ∉ Φ.J₀.e.near (-(20 * Φ.J₀.L)) := by rw [ae, aL]; exact hTn
      exact H.cen c k1 cst' u hu T' hT' hin h5 h3 h4 (mem_image_of_mem _ hr)
    · obtain ⟨z, hz, ez⟩ := k
      have h6 : |z.im| < 1 := hz.1.2
      exact absurd ⟨z, ⟨hz.1.1, hz.2.2, by linarith⟩, ez⟩ (after r ⟨hr.1, hr.2.trans hT'.2⟩)
    · obtain ⟨d1, -⟩ := J.central.mixed _ _ _ _ _ J.fits Φ.s hw' y hyK c k1
      have n5 : c.run r ∉ Φ.a.near (20 * Φ.L) := fun k5 => by
        refine disjoint_left.1 st.1 ⟨r, sub hr, rfl⟩ (subset_closure ?_)
        rw [ae, aL]; exact near_anti (by linarith) k5
      have hl : |level (c.run r)| ≤ 20 * Φ.L := N11_4Sra.lies_of n5 rn
      have tips : c.run r ≠ pt 0 ∧ c.run r ≠ pole := by
        have ne : ∀ {p : Sph}, p ∉ Φ.a.near (20 * Φ.L) → p ∈ Φ.a.near (-(20 * Φ.L)) → p ≠ pt 0 ∧ p ≠ pole := fun {p} g1 g2 => by
          rcases near_iff.1 g2 with g3 | ⟨g3, g4, -⟩
          · exact absurd (near_iff.2 (Or.inl g3)) g1
          · exact ⟨g3, g4⟩
        exact ne n5 rn
      rw [aL] at d1
      refine sep_off J.central.pos d1 (ch r (sub hr)) tips.1 tips.2 hl (by have := hy r' (Ioo_subset_Icc_self hr'); rw [← k] at this; unfold offs at this; rwa [aL] at this) ⟨r, sub hr, rfl⟩
  obtain ⟨q, hq, j3⟩ := level_joined t (ch T' (sub ⟨uT.le, le_rfl⟩)) Tl
  exact ⟨q, hq, (j1.trans j2).trans (j3.mono fun p hp => lev p hp.1 hp.2)⟩

end IGBlueprint.Lib.N11_4Srf
