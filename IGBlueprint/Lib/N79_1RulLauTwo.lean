import IGBlueprint.Lib.N79_1RulLauFib
import IGBlueprint.Lib.N79_1RulCalLin

/-!
# `HeightsStep`: the window off a line of the edge determines the line

`off_box`: next to a line of the edge a point of the strip off the line is in the window off the line. `clock_of`: two lines of the edge with the same
beginning and the same window are the same up to the clock. `field_clock`: so the heights of a field pass from one to the other. `ae_thin`: a line of the
edge has no arc on the inner edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N79_1Clo (InHalf lineIn edgeLine_rot rot_run)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {L L' : Curve} {c ε : ℝ} {σ : ℝ → ℝ} {h : Fld I.window}

/-- No arc on the inner edge. -/
def Thin (L : Curve) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Ioo a b, 0 < (value (L.run r)).re

theorem Hug.closed (h : Hug I L c ε) : IsClosed ((fun t => value (L.run t)) '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn h.cont).isClosed

theorem Hug.strip (h : Hug I L c ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : 0 < (value (L.run t)).re) : value (L.run t) ∈ I.openStrip :=
  ⟨h0, (h.val ht).2.2.1⟩

/-- **The window off a line of the edge, in its box.** -/
theorem off_box (hI : I.marked) (h : Hug I L c ε) {w : ℂ} (hws : w ∈ I.openStrip) (hwc : |w.im - c| ≤ ε)
    (hoff : w ∉ (fun t => value (L.run t)) '' Icc (0 : ℝ) 1) : look I w ∈ points (off I L) := by
  set K := (fun t => value (L.run t)) '' Icc (0 : ℝ) 1 with hK
  set O := Metric.ball w 1 ∩ I.openStrip ∩ Kᶜ with hO
  have hOo : IsOpen O := (Metric.isOpen_ball.inter (isOpen_strip I)).inter h.closed.isOpen_compl
  have him : ∀ x ∈ O, |x.im - w.im| < 1 := fun x hx => by
    have h1 := hx.1.1
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt h1
  have h3 := Real.pi_gt_three
  have hOi : InjOn (E I) O := N79_1Pos.inj_near hI (fun x hx => hx.1.2) fun x hx y hy => by
    have h1 := abs_lt.1 (him x hx); have h2 := abs_lt.1 (him y hy)
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hd : DifferentiableOn ℂ (E I) O := (map_facts hI).1.mono fun x hx => hx.1.2
  have hG : IsOpen (E I '' O) := (N79_1Cut.isOpen_image_and_inverse hOo hd hOi).1
  have hGU : E I '' O ⊆ points I.window := by rintro _ ⟨x, hx, rfl⟩; exact maps_window hI hx.1.2
  refine (Loc.sub_off hG hGU L).2 ?_ ⟨w, ⟨⟨mem_ball_self one_pos, hws⟩, hoff⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, e⟩
  have h1 : I.logPoint (value (L.run t)) ∈ I.region := by
    rw [← e]; exact interior_subset (s := pt ⁻¹' I.region) (maps_window hI hx.1.2)
  have h2 := Loc.strip_of_region hI h1
  have h4 : E I x = E I (value (L.run t)) := OnePoint.coe_injective (e.trans (pt_look hI h2).symm)
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 _ hx.1.2 _ h2 h4
  have h5 := abs_lt.1 (him x hx)
  have h6 := abs_le.1 (h.val ht).2.2.2
  have h6' := abs_le.1 hwc
  have h6'' := h.small
  have h7 := congrArg Complex.im hj
  simp at h7
  have h9 : j = 0 := Int.abs_lt_one_iff.1 (by
    have h10 : |(j : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2, h6'.1, h6'.2]
    exact_mod_cast h10)
  refine hx.2 ⟨t, ht, ?_⟩
  show value (L.run t) = x
  rw [hj, h9]; simp

/-- The line in the clock of another line with the same window. -/
theorem clock_of (hI : I.marked) (h : Hug I L c ε) (h' : Hug I L' c ε) (ht : Thin L) (h0 : L.run 0 = L'.run 0) (he : off I L = off I L') :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 1) ∧ StrictMonoOn σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (Icc 0 1) ∧ σ 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, value (L.run t) = value (L'.run (σ t)) := by
  set K' := (fun t => value (L'.run t)) '' Icc (0 : ℝ) 1 with hK'
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (value (L.run t)).re → value (L.run t) ∈ K' := fun t ht' hp => by
    by_contra h1
    have h2 := off_box hI h' (h.strip ht' hp) (h.val ht').2.2.2 h1
    rw [← he] at h2
    exact notMem_off hI ht' (h.strip ht' hp) h2
  have m2 : ∀ t ∈ Icc (0 : ℝ) 1, value (L.run t) ∈ K' := fun t ht' => by
    have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t => value (L.run t)) ⁻¹' K') := h.cont.preimage_isClosed_of_isClosed isClosed_Icc h'.closed
    have h1 : t ∈ closure (Icc (0 : ℝ) 1 ∩ (fun t => value (L.run t)) ⁻¹' K') := by
      refine Metric.mem_closure_iff.2 fun δ hδ => ?_
      obtain ⟨a, b, hab, ha, hb, hs⟩ : ∃ a b : ℝ, a < b ∧ 0 ≤ a ∧ b ≤ 1 ∧ ∀ r ∈ Ioo a b, dist t r < δ := by
        rcases lt_or_ge t 1 with h2 | h2
        · refine ⟨t, min 1 (t + δ), lt_min h2 (by linarith), ht'.1, min_le_left _ _, fun r hr => ?_⟩
          rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith [hr.1])]
          linarith [hr.2, min_le_right 1 (t + δ)]
        · refine ⟨max 0 (t - δ), t, max_lt (by linarith) (by linarith), le_max_left _ _, ht'.2, fun r hr => ?_⟩
          rw [Real.dist_eq, abs_of_pos (by linarith [hr.2])]
          linarith [hr.1, le_max_right 0 (t - δ)]
      obtain ⟨r, hr, hp⟩ := ht a b ha hab hb
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
      exact ⟨r, ⟨hr', m1 r hr' hp⟩, hs r hr⟩
    rw [hcl.closure_eq] at h1
    exact h1.2
  choose! σ hσ1 hσ2 using m2
  have hσ2' : ∀ t ∈ Icc (0 : ℝ) 1, value (L'.run (σ t)) = value (L.run t) := hσ2
  have hσc : ContinuousOn σ (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨(fun t => value (L'.run t)) '' (Icc 0 1 ∩ C) |> fun Z => Icc (0:ℝ) 1 ∩ (fun t => value (L.run t)) ⁻¹' Z, ?_, ?_⟩
    · exact h.cont.preimage_isClosed_of_isClosed isClosed_Icc
        ((isCompact_Icc.inter_right hC).image_of_continuousOn (h'.cont.mono inter_subset_left)).isClosed
    · ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2, σ t, ⟨hσ1 t h2, h1⟩, hσ2' t h2⟩, h2⟩
      · rintro ⟨⟨h2, a, ⟨h3, h4⟩, h5⟩, -⟩
        have h6 : a = σ t := h'.inj h3 (hσ1 t h2) (h5.trans (hσ2' t h2).symm)
        exact ⟨show σ t ∈ C from h6 ▸ h4, h2⟩
  have hσi : InjOn σ (Icc 0 1) := fun a ha b hb e => h.inj ha hb (by
    show value (L.run a) = value (L.run b)
    rw [← hσ2' a ha, ← hσ2' b hb, e])
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσ0 : σ 0 = 0 := h'.inj (hσ1 0 z0) z0 ((hσ2' 0 z0).trans (by rw [h0]))
  refine ⟨σ, hσc, ?_, hσ1, hσ0, fun t ht' => (hσ2' t ht').symm⟩
  rcases hσc.strictMonoOn_of_injOn_Icc' zero_le_one hσi with h1 | h1
  · exact h1
  · have := h1 z0 z1 one_pos
    rw [hσ0] at this
    exact absurd (hσ1 1 z1).1 (not_le.2 this)

/-- **The heights of a field, in another clock.** -/
theorem field_clock (h' : Hug I L' c ε) (he : off I L = off I L') (hc : ContinuousOn σ (Icc 0 1)) (hm : StrictMonoOn σ (Icc 0 1))
    (hs : MapsTo σ (Icc 0 1) (Icc 0 1)) (h0 : σ 0 = 0) (hv : ∀ t ∈ Icc (0 : ℝ) 1, value (L.run t) = value (L'.run (σ t))) {k : Fld I.window}
    (H : FieldAt p I s L' k) : FieldAt p I s L k := by
  obtain ⟨S, hS, hS0, hl⟩ := H
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs1 : MapsTo σ (Ico 0 1) (Ico 0 1) := fun t ht =>
    ⟨(hs ⟨ht.1, ht.2.le⟩).1, (hm ⟨ht.1, ht.2.le⟩ z1 ht.2).trans_le (hs z1).2⟩
  have hs2 : MapsTo σ (Ioo 0 1) (Ioo 0 1) := fun t ht => ⟨by have := hm z0 ⟨ht.1.le, ht.2.le⟩ ht.1; rwa [h0] at this, (hs1 ⟨ht.1.le, ht.2⟩).2⟩
  have hmap : MapsTo (fun z : ℝ × ℝ => (σ z.1, σ z.2)) (secantDomain (Ico 0 1)) (secantDomain (Ico 0 1)) :=
    fun z hz => ⟨hs1 hz.1, hs1 hz.2.1, hm ⟨hz.1.1, hz.1.2.le⟩ ⟨hz.2.1.1, hz.2.1.2.le⟩ hz.2.2⟩
  have hσo : ContinuousOn σ (Ico 0 1) := hc.mono Ico_subset_Icc_self
  refine ⟨fun x y => S (σ x) (σ y), ⟨hS.1.comp ((hσo.comp continuousOn_fst fun z hz => hz.1).prodMk
    (hσo.comp continuousOn_snd fun z hz => hz.2.1)) hmap, fun z hz => ?_⟩, fun t ht => ?_, fun e r f T α hf hT => ?_⟩
  · have h1 := hS.2 _ (hmap hz)
    have e1 := hv z.1 ⟨hz.1.1, hz.1.2.le⟩
    have e2 := hv z.2 ⟨hz.2.1.1, hz.2.1.2.le⟩
    show ArgOf _ (value (L.run z.2) - value (L.run z.1))
    rw [e1, e2]; exact h1
  · show |S (σ 0) (σ t)| ≤ _
    rw [h0]; exact hS0 _ (hs2 ht)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hf
    have back : ∀ x ∈ Icc (-r) r, ∀ t ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value (L'.run t) → ∃ t' ∈ Ioo (0 : ℝ) 1, t = σ t' ∧ f (x : ℝ) = value (L.run t') :=
      fun x hx t ht e1 => by
        obtain ⟨t', ht', e2⟩ := a6 x hx
        refine ⟨t', ht', h'.inj ⟨ht.1.le, ht.2.le⟩ (hs ⟨ht'.1.le, ht'.2.le⟩) ?_, e2⟩
        show value (L'.run t) = value (L'.run (σ t'))
        rw [← e1, e2, hv t' ⟨ht'.1.le, ht'.2.le⟩]
    refine hl e r f T α ⟨a1, a2, a3, a4, fun z hz => ⟨(a5 hz).1, he ▸ (a5 hz).2⟩, fun x hx => ?_, fun x hx y hy hxy t ht t₁ ht₁ e1 e2 => ?_⟩
      ⟨hT.1, hT.2.1, fun x hx y hy t ht t₁ ht₁ e1 e2 h12 => ?_⟩
    · obtain ⟨t, ht, e1⟩ := a6 x hx
      exact ⟨σ t, hs2 ht, by rw [e1, hv t ⟨ht.1.le, ht.2.le⟩]⟩
    · obtain ⟨x', hx', rfl, e1'⟩ := back x hx t ht e1
      obtain ⟨y', hy', rfl, e2'⟩ := back y hy t₁ ht₁ e2
      have h4 := a7 x hx y hy hxy x' hx' y' hy' e1' e2'
      cases e
      · exact hm (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') h4
      · exact hm (Ioo_subset_Icc_self hy') (Ioo_subset_Icc_self hx') h4
    · obtain ⟨x', hx', rfl, e1'⟩ := back x hx t ht e1
      obtain ⟨y', hy', rfl, e2'⟩ := back y hy t₁ ht₁ e2
      exact hT.2.2 x hx y hy x' hx' y' hy' e1' e2' ((hm.lt_iff_lt (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy')).1 h12)

end IGBlueprint.Lib.N79_1Rul.Lau
