import IGBlueprint.Lib.N72_6FinHlrCon
import IGBlueprint.Lib.N72_6FinClrAsm
import IGBlueprint.Lib.N72_8FinHelFin

/-!
# Node 72.6: `ReadStep` from the parts of 72.8

`open_time`: a wall is not always on the real line, by the list of its visits; so before the seam a bank is once in the image of the open half-plane. `before_ae`: before the seam the
banks give the right values, at the increasing collision, from `InnerStep'` and `InnerOpen`. `readStep_of_inner`, `readStep_of_open`: **`ReadStep`**. `ShiftStep` and `AnchorStep` are not
used. `n72_6_of_rides`, `n72_1_of_rides`: 72.6 and 72.1 without these two parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Hlr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good reflected reverseDriver collisionTime flipB)
open IGBlueprint.Lib.N72_5Fin (Reflects SecantLift WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur seam banks_clear map_tr)
open IGBlueprint.Lib.N72_8Fin

variable {p : ConeProfile} {x : DiskPair} {S : WalkTests} {d : IGBlueprint.ConeCollision} {s : Side} {c : ℝ}

/-- **A wall is once over the open half-plane.** On the real line it visits only the copies of the lap, and there are gaps between them. -/
theorem wall_open (hd : Cur p S x d) (s : Side) : ∃ w ∈ Ioo (0 : ℝ) 1, (d.walls s).run w ∈ half := by
  obtain ⟨hf, hR, hL, h1, -, -, -, -, -, -, -, -, -, -, hv⟩ := hd.rcd.2.1
  obtain ⟨h0, hs, -⟩ := h1 s
  by_contra hn
  push Not at hn
  have hW : (d.walls s).trace ⊆ closure half := (hd.root.walls s).2.2.1.trans hd.root.sub
  have hne : ∀ w ∈ Ioc (0 : ℝ) 1, (d.walls s).run w ≠ pole := fun w hw e => hw.1.ne' (hs ⟨hw.1.le, hw.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))
  have hre : ∀ w ∈ Ioo (0 : ℝ) 1, (d.walls s).run w = realPt (d.reading s w) := fun w hw => by
    rcases N7_3Fin.closed_cases (hW ⟨w, Ioo_subset_Icc_self hw, rfl⟩) with h | h | ⟨y, h⟩
    · exact absurd h (hn w hw)
    · exact absurd h (hne w ⟨hw.1, hw.2.le⟩)
    · show _ = realPt (value ((d.walls s).run w)).re
      rw [h]; rfl
  have hpl : ∀ w ∈ Ioo (0 : ℝ) 1, (∃ j : ℕ, 1 ≤ j ∧ d.reading s w ∈ Ioo ((j : ℝ) - 1) (j + d.foot)) ∨ d.reading s w ∈ Icc 0 (1 + d.foot) := fun w hw => by
    rcases hv s w hw ⟨_, (hre w hw).symm⟩ with ⟨j, hj, -, y, hy, h⟩ | h
    · refine Or.inl ⟨j, hj, ?_⟩
      show (value ((d.walls s).run w)).re ∈ _
      rw [← h]; exact hy
    · exact Or.inr h.2.2
  have hc : ContinuousOn (d.reading s) (Ioc 0 1) := fun w hw =>
    (Complex.continuous_re.continuousAt.comp ((N59_2Fin.continuousAt_value' (hne w hw)).comp (N17_2Window.continuous_run _).continuousAt)).continuousWithinAt
  have h1' : d.reading s 1 ≤ 0 := by
    show (value ((d.walls s).run 1)).re ≤ 0
    cases s with
    | left => rw [show (d.walls .left).run 1 = realPt 0 from hL]; simp [value, realPt, pt]
    | right => rw [show (d.walls .right).run 1 = realPt d.foot from hR]; simpa [value, realPt, pt] using hf.2.le
  -- the wall begins far away
  obtain ⟨w₀, hw₀, hbig⟩ : ∃ w ∈ Ioo (0 : ℝ) 1, 2 < d.reading s w := by
    have h2 : IsOpen ((((↑) : ℂ → Sph) '' Metric.closedBall 0 2)ᶜ) := ((isCompact_closedBall (0 : ℂ) 2).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have h3 : (d.walls s).run 0 ∈ (((↑) : ℂ → Sph) '' Metric.closedBall 0 2)ᶜ := by
      rw [show (d.walls s).run 0 = pole from h0]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((N17_2Window.continuous_run (d.walls s)).continuousAt.eventually (h2.mem_nhds h3))
    have hm : 0 < min (δ / 2) (1 / 2) := by positivity
    have hw : min (δ / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨hm, (min_le_right _ _).trans_lt (by norm_num)⟩
    refine ⟨_, hw, ?_⟩
    have h5 := h4 (min (δ / 2) (1 / 2)) (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith [min_le_left (δ / 2) (1 / 2)]⟩)
    rw [hre _ hw] at h5
    have h6 : 2 < |d.reading s (min (δ / 2) (1 / 2))| := by
      by_contra h7
      exact h5 ⟨_, by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact not_lt.1 h7, rfl⟩
    have h7 : 0 ≤ d.reading s (min (δ / 2) (1 / 2)) := by
      rcases hpl _ hw with ⟨j, hj, h8⟩ | h8
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        linarith [h8.1]
      · exact h8.1
    rwa [abs_of_nonneg h7] at h6
  -- so it passes the gap below `1`
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hw₀.2.le (hc.mono fun w hw => ⟨hw₀.1.trans_le hw.1, hw.2⟩) (show 1 + d.foot / 2 ∈ Icc (d.reading s 1) (d.reading s w₀) from
    ⟨by linarith [hf.1], by linarith [hf.2]⟩)
  have hu1 : u ≠ 1 := fun h => by rw [h] at e; linarith [hf.1]
  rcases hpl u ⟨hw₀.1.trans_le hu.1, lt_of_le_of_ne hu.2 hu1⟩ with ⟨j, hj, h8⟩ | h8
  · rw [e] at h8
    rcases hj.eq_or_lt with h9 | h9
    · rw [← h9] at h8; push_cast at h8; linarith [h8.2, hf.2]
    · have : (2 : ℝ) ≤ j := by exact_mod_cast h9
      linarith [h8.1, hf.2]
  · rw [e] at h8; linarith [h8.2, hf.2]

/-- **Before the seam a bank is once in the image of the open half-plane.** -/
theorem open_time (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) :
    ∃ t ∈ Ioo (0 : ℝ) c, (banks p x s).run t ∈ d.embed '' half := by
  obtain ⟨hb, hh⟩ := bank_half hs s
  obtain ⟨θ, hθ, e1, e2⟩ := wall_part hg hp hs hd s
  obtain rfl : θ = c := hb (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hc) (e1.trans e.symm)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := hd.rcd.1
  have hW : (d.walls s).trace ⊆ closure half := (hd.root.walls s).2.2.1.trans hd.root.sub
  obtain ⟨w, hw, h4⟩ := wall_open hd s
  have h5 : d.embed ((d.walls s).run w) ∈ ((banks p x s).part 0 θ).trace := by
    rw [e2, map_tr (h1.2.mono hW)]; exact ⟨_, ⟨w, Ioo_subset_Icc_self hw, rfl⟩, rfl⟩
  rw [N15_1.trace_part _ le_rfl hc.1.le hc.2.le] at h5
  obtain ⟨t, ht, h6⟩ := h5
  have h7 : (banks p x s).run t ∈ d.embed '' half := ⟨_, h4, h6.symm⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, h7⟩
  · rw [← h, show (banks p x s).run 0 = pt 0 from hh.1] at h7
    obtain ⟨z, hz, h8⟩ := h3 h7
    rw [OnePoint.coe_injective h8] at hz; exact lt_irrefl (0 : ℝ) hz
  · obtain ⟨-, -, -, -, k1, k2, -⟩ := hd.lap
    have h8 : seam d s ∈ d.lap.trace := by
      cases s with
      | left => exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      | right => obtain ⟨-, -, -, -, -, -, -, h9, -⟩ := hd.glu; exact h9.1
    rw [← k1] at h8
    rw [h, e] at h7
    exact disjoint_left.1 k2 h8.1 h7

/-- A clear walk brings a secant lift of the curve: it is part of the calibration. -/
theorem lift_of_clear {B : Curve} {θ l r : ℝ} (h : Clear p S x θ B l r) : ∃ α, SecantLift B α := by
  obtain ⟨U, f, a, b, u, O, V, G, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n, -, -, c, -, q, -, w, -, -, -, -, α, β, hα, -⟩ := h
  exact ⟨α, hα⟩

/-- Before the seam the banks give the right values, at each disk of the increasing collision. -/
def Bef' (p : ConeProfile) (x : DiskPair) : Prop :=
  shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, d.record p x → glued d p x → N72_3Fin.Rec4.Rt p d → ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1,
    (banks p x s).run c = seam d s → RdOn p x (banks p x) s 0 c

/-- **Before the seam**, from the parts of 72.8. -/
theorem before_ae (h42 : N72_2Fin.Open42_2L) (b : InnerStep') (b0 : InnerOpen) (hp : Fit p) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Bef' p x := by
  obtain ⟨C, hC⟩ := exists_rig (N47_2Fin.dual_flowing hp.1.1)
  have hS : Full (dual p.K) (tameWalk (dual p.K)) := tame_full walkStep hp.1.1
  filter_upwards [facts_all h42 hp hS, b p hp C hC _ hS, b0 p hp _ hS] with x a0 a1 a2 hf hs d hr hg hrt s c hc e
  have hd : Cur p (tameWalk (dual p.K)) x d := ⟨hr, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep (a0 hf) hr, hg, hrt⟩
  have hB := (bank_half hs s).1
  obtain ⟨t₀, ht₀, h0⟩ := open_time (a0 hf).good hp hs hd hc e
  obtain ⟨l₀, hl₀, r₀, hr₀, hcl₀⟩ := a2 hf hs d hd s c hc e t₀ ht₀ h0
  obtain ⟨α, hα⟩ := lift_of_clear hcl₀
  refine rdOn_of_rid hp.1 hC hs hα hc (fun t ht _ => (a1 hf hs d hd s c hc e t ht).1) (fun t ht y hy => ?_)
    ⟨t₀, ht₀, (near_of_clear hp.1 hs hα hl₀.1 hr₀.2 ⟨hl₀.2, hr₀.1⟩ hcl₀).1⟩
  obtain ⟨l, hl, r, hr', hcl⟩ := (seenP_iff hB mvs_tame).1 ((a1 hf hs d hd s c hc e t ht).2 y hy)
  exact near_of_clear hp.1 hs hα hl.1 hr'.2 ⟨hl.2, hr'.1⟩ hcl

/-- **The whole bank at the increasing collision** (not random). -/
theorem whole_rd' (hp : p.good) (h : Bef' p x) (hs : shape p x (banks p x)) (hb : N72_7Fin.BeyondSeam (tameWalk (dual p.K)) p x) (s : Side) : RdOn p x (banks p x) s 0 1 := by
  obtain ⟨d, hd, h1⟩ := hb
  obtain ⟨c, hc, e, E, hE, h2⟩ := h1 s
  exact rdOn_glue (h hs d hd.rcd hd.glu hd.root s c hc e) (beyond_rd hp hs s hc hE h2)

/-- **Almost surely the banks give the right values**, at both collisions. -/
theorem near_ae' (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (b : InnerStep') (b0 : InnerOpen) (hp : Fit p) :
    ∀ᵐ x ∂markedLaw p, ∀ s, RdOn p x (banks p x) s 0 1 := by
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g →
      shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) ∧
        ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) → Bef' (reflected p) (reverseDriver p x.1, g)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (((seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1).and (before_ae h42 b b0 hf))] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [seamed h42 N72_3Fin.used72 hO hR p hp, banks_clear h42 hO hR p hp _ (tame_full walkStep hp.1.1), before_ae h42 b b0 hp, hq] with x ⟨h0, _⟩ h1 h2 h3 s
  rcases h1 with ⟨a, hb⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, hb⟩
  · exact whole_rd' hp.1 (h2 a) h0 hb s
  · obtain ⟨h4, h5⟩ := h3 b1 g hφ
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨E, hE, h6⟩ := whole_rd' b1 (h5 (by rw [e]; exact b3)) h4 hb s.opp
    have e1 : banks (reflected p) (reverseDriver p x.1, g) = flipB (banks p x) := funext b5
    rw [e1] at h4 h6
    exact ⟨E, hE, fun t ht hn => Mir.mirRead p hp x g hφ _ h0 h4 s t (h6 t ht hn)⟩

end IGBlueprint.Lib.N72_6Fin.Hlr

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin (ReadStep)

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **`ReadStep`** from the ground inputs, `InnerStep'` and `InnerOpen`. -/
theorem readStep_of_inner (b : InnerStep') (b0 : InnerOpen) : ReadStep := fun p hp => by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hO := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hR := N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep
  have h42' := N72_2Fin.legal_of_42 h42
  exact N72_6Fin.readAt_of_near N72_6Fin.genStep hp.1 ((N72_6Fin.seamed h42' N72_3Fin.used72 hO hR p hp).mono fun x hx => hx.1)
    (N72_6Fin.Hlr.near_ae' h42' hO hR b b0 hp)

/-- **`ReadStep`** from the ground inputs and the open parts. -/
theorem readStep_of_open (o : Open') : ReadStep :=
  readStep_of_inner hs h2 h3 h4 h25 h35 h42 h46 (innerStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.inner o.land o.copy o.real) o.inner

/-- **72.6** from the ground inputs and the open parts, without `ShiftStep` and `AnchorStep`. -/
theorem n72_6_of_rides (o : Open') : N72_6Fin.Statement :=
  n72_6_of' hs h2 h3 h4 h25 h35 h42 h46 (readStep_of_open hs h2 h3 h4 h25 h35 h42 h46 o) fun _ hp =>
    exitClause'_of hs h2 h3 h4 h25 h35 h42 h46 o.seen (goStep'_of o.go goReal') (seamStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.start o.foot o.crit)
      (innerStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.inner o.land o.copy o.real) mirStep' hp.1 hp.2.1

/-- **72.1** from the ground inputs, the open parts, `InnerVisit` and the three parts of 72.7, without `ShiftStep` and `AnchorStep`. -/
theorem n72_1_of_rides (o : Open') (b : InnerVisit) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) : N72_1Fin.Statement :=
  n72_1_of' hs h2 h3 h4 h25 h35 h42 h46
    (fun _ hp hr _ => graphClause'_of hs h2 h3 h4 h25 h35 h42 h46 f1 f2 f3 b hp hr)
    (fun _ hp hr => exitClause'_of hs h2 h3 h4 h25 h35 h42 h46 o.seen (goStep'_of o.go goReal') (seamStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.start o.foot o.crit)
      (innerStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.inner o.land o.copy o.real) mirStep' hp hr)
    (readStep_of_open hs h2 h3 h4 h25 h35 h42 h46 o)
    (fun _ hp hr _ => starts hs h2 h3 h4 h25 h35 h42 h46 (startStep hs h2 h3 h4 h25 h35 h42 h46) hp hr)

end IGBlueprint.Lib.N72_8Fin
