import IGBlueprint.Lib.N64_7FinMrk

/-!
# Node 64.7: a point which is not in the past of `i` (deterministic)

`ρ` is the branch to `w`, `r` the branch to `i`. The branch to `w` separates `i` at a time `σ` at which the mark is apart from the tip, and before `σ`
the cuts of the two branches are the same. Then the region of `w` at the time `σ` is off the whole path `r`, and it contains the points near the mark of
a cut of `r`. At this mark two lifts of the path `r` meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N49_2Fin (FineR ix gq bk)
open IGBlueprint.Lib.N49_1Fin (Cu FF ff)
open IGBlueprint.Lib.N33_1Fin (dh hd one_sub_ne)
open IGBlueprint.Lib.N57_2Fin (wp lc ph)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N36_2Fin (swl)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N64_8Fin (Dm dm_open dm_conn dm_sub dm_anti in_dm u_mem tail past_closed)
open IGBlueprint.Lib.N65_2Fin (I_mem)

/-- The cut of the path `r` to `u` at the time `t`. -/
abbrev ct (s : Side) (u : ℂ) (r : Radial) (t : ℝ≥0) : OneCut := ⟨u, r, ix s, t⟩

/-- The two cuts are equal up to a scale. -/
def Eqv (a b : OneCut) : Prop := b.separated ∧ b.U = a.U ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ H, b.f (pt z) = a.f (pt (c * z))

/-- Each cut of `ρ` at a time of `S`, with `i` in its domain, is a cut of `r`. -/
def Shared (s : Side) (w : ℂ) (ρ r : Radial) (S : Set ℝ≥0) : Prop :=
  ∀ q ∈ S, (ct s w ρ q).separated → pt Complex.I ∈ (ct s w ρ q).U → ∃ t : ℝ≥0, Eqv (ct s w ρ q) (ct s Complex.I r t)

variable {s : Side} {w u ζ : ℂ} {ρ r : Radial} {S : Set ℝ≥0}

theorem dm_eq (t : ℝ≥0) : (ct s u r t).U = Dm u r t := image_image _ _ _

theorem swl_pos (F : FineR s w ρ) (hg : gq (ix s) ρ (swl ρ ζ) ∈ Ioo 0 (2 * π)) : 0 < swl ρ ζ := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ swl ρ ζ from zero_le) with h | h
  · rw [← h, gq_zero F] at hg
    cases s
    · exact absurd hg.2 (lt_irrefl _)
    · exact absurd hg.1 (lt_irrefl _)
  · exact h

/-- What holds near `σ` holds at a time of `S` shortly before `σ`. -/
theorem pick {σ : ℝ≥0} (hS : Dense S) {p : ℝ≥0 → Prop} (hp : ∀ᶠ t in 𝓝 σ, p t) {v : ℝ≥0} (hv : v < σ) : ∃ q ∈ S, v < q ∧ q < σ ∧ p q := by
  obtain ⟨l, hl, h1⟩ := exists_Ioc_subset_of_mem_nhds hp ⟨v, hv⟩
  obtain ⟨q, hq, h2⟩ := hS.exists_between (max_lt hv hl)
  exact ⟨q, hq, (le_max_left _ _).trans_lt h2.1, h2.2, h1 ⟨(le_max_right _ _).trans_lt h2.1, h2.2.le⟩⟩

section

variable (hw : w ∈ H) (Fw : FineR s w ρ) (Aw : AllGen ρ.W) (Fi : FineR s Complex.I r) (Ai : AllGen r.W) (hS : Dense S) (hs : Shared s w ρ r S)
  (hζ : ζ ∈ D) (e : toH w ζ = pt Complex.I) (hd : ∃ t, ζ ∉ ρ.dom t) (hg : gq (ix s) ρ (swl ρ ζ) ∈ Ioo 0 (2 * π))

include hw Fw e hd in
theorem out_i : pt Complex.I ∉ Dm w ρ (swl ρ ζ) := by
  rintro ⟨x, hx, e'⟩
  have h1 : x = ζ := N51_1Fin.Tre.toH_inj hw (e'.trans e.symm)
  exact swl_dead Fw.whole hd (h1 ▸ hx)

include hs e in
theorem shared_at {q : ℝ≥0} (hq : q ∈ S) (hqσ : q < swl ρ ζ) (hsep : gq (ix s) ρ q ∈ Ioo 0 (2 * π)) :
    ∃ t : ℝ≥0, Eqv (ct s w ρ q) (ct s Complex.I r t) ∧ Dm Complex.I r t = Dm w ρ q := by
  obtain ⟨t, h⟩ := hs q hq hsep (by rw [dm_eq]; exact ⟨ζ, alive_of_lt hqσ, e⟩)
  exact ⟨t, h, by rw [← dm_eq (s := s), ← dm_eq (s := s)]; exact h.2.1⟩

include hw Fw Fi Ai hS hs e hd hg in
/-- **The region of `w` is off the whole path to `i`.** -/
theorem off_path (v : ℝ≥0) : toH Complex.I (r.tip v) ∉ Dm w ρ (swl ρ ζ) := by
  set σ := swl ρ ζ with hσ
  have hσ0 : 0 < σ := swl_pos Fw hg
  have hWw := Fw.whole
  have hWi := Fi.whole
  have hgc : Continuous (gq (ix s) ρ) := (Fw.cV _).sub Fw.cW
  have hev : ∀ᶠ t in 𝓝 σ, gq (ix s) ρ t ∈ Ioo 0 (2 * π) := hgc.continuousAt.eventually (isOpen_Ioo.mem_nhds hg)
  by_cases hA : ∃ q ∈ S, q < σ ∧ gq (ix s) ρ q ∈ Ioo 0 (2 * π) ∧ ∃ t, v ≤ t ∧ Dm Complex.I r t = Dm w ρ q
  · obtain ⟨q, -, hqσ, -, t, hvt, ht⟩ := hA
    intro h
    have h1 := dm_anti hWw hw hqσ.le h
    rw [← ht] at h1
    exact (dm_sub hWi I_mem t h1).2 ⟨_, ⟨v, ⟨bot_le, hvt⟩, rfl⟩, rfl⟩
  push Not at hA
  have h2 : ∀ q ∈ S, q < σ → gq (ix s) ρ q ∈ Ioo 0 (2 * π) → Dm Complex.I r v ⊆ Dm w ρ q := fun q hq hqσ hsep => by
    obtain ⟨t, -, ht⟩ := shared_at hs e hq hqσ hsep
    have h3 : t ≤ v := by
      by_contra h4; exact hA q hq hqσ hsep t (not_le.1 h4).le ht
    rw [← ht]; exact dm_anti hWi I_mem h3
  have h3 : ∀ a < σ, toH w (ρ.tip a) ∉ Dm Complex.I r v := fun a ha h => by
    obtain ⟨q, hq, haq, hqσ, hsep⟩ := pick hS hev ha
    exact (dm_sub hWw hw q (h2 q hq hqσ hsep h)).2 ⟨_, ⟨a, ⟨bot_le, haq.le⟩, rfl⟩, rfl⟩
  have h4 : toH w (ρ.tip σ) ∉ Dm Complex.I r v := fun h => by
    have h5 : ContinuousAt (fun a => toH w (ρ.tip a)) σ := ((N49_3Fin.continuous_toH hw).comp hWw.tip_cont).continuousAt
    obtain ⟨q, -, -, hqσ, h6⟩ := pick dense_univ (h5.eventually ((dm_open hWi I_mem v).mem_nhds h)) hσ0
    exact h3 q hqσ h6
  have h5 : Dm Complex.I r v ⊆ half \ toH w '' ρ.trace σ := fun x hx => by
    refine ⟨(dm_sub hWi I_mem v hx).1, ?_⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rcases ha.2.eq_or_lt with h | h
    · rw [h] at hx; exact h4 hx
    · exact h3 a h hx
  have h6 : Disjoint (Dm Complex.I r v) (Dm w ρ σ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hn
    exact out_i hw Fw e hd (in_dm hWw hw (dm_conn hWi I_mem v) h5 (nonempty_iff_ne_empty.2 hn) (u_mem hWi I_mem v))
  intro h
  exact (h6.closure_left (dm_open hWw hw σ)).le_bot ⟨tail hWi Ai I_mem le_rfl, h⟩

include hw Fw Aw Fi Ai hS hs e hg in
/-- **The points near the mark of a cut.** -/
theorem near_cut : ∃ (t : ℝ≥0) (ε : ℝ), 0 < ε ∧ ε < 2 * π ∧
    ∀ y : ℂ, 0 < y.im → ‖y - gq (ix s) r t‖ < ε → coverIn Complex.I (wp (ph r.W t y)) ∈ Dm w ρ (swl ρ ζ) := by
  set σ := swl ρ ζ with hσ
  have hσ0 : 0 < σ := swl_pos Fw hg
  have hgc : Continuous (gq (ix s) ρ) := (Fw.cV _).sub Fw.cW
  set g := gq (ix s) ρ σ with hgd
  set δ := min g (2 * π - g) / 4 with hδ
  have hm : 0 < min g (2 * π - g) := lt_min hg.1 (by linarith [hg.2])
  have m1 : min g (2 * π - g) ≤ g := min_le_left _ _
  have m2 : min g (2 * π - g) ≤ 2 * π - g := min_le_right _ _
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hev : ∀ᶠ t in 𝓝 σ, gq (ix s) ρ t ∈ Ioo (2 * δ) (2 * π - 2 * δ) :=
    hgc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by rw [← hgd, hδ]; linarith, by rw [← hgd, hδ]; linarith⟩)
  obtain ⟨q, hq, -, hqσ, hq1, hq2⟩ := pick hS (hev.and (near_end Aw σ hδ0)) hσ0
  have hsep : gq (ix s) ρ q ∈ Ioo 0 (2 * π) := ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
  obtain ⟨t, ⟨hb, -, c, hc, hf⟩, -⟩ := shared_at hs e hq hqσ hsep
  have Ca : Cu (ct s w ρ q) := Fw.cu hw hsep
  have Cb : Cu (ct s Complex.I r t) := Fi.cu I_mem hb
  have hR := N61_2Fin.whole_rest Fw.whole Aw q
  have hRA : AllGen (ρ.rest q).W := N28_1Fin.allGen_shift Aw q
  have hV : ρ.V (ix s) q = ρ.W q + gq (ix s) ρ q := by unfold gq; ring
  have h1 : ∀ᶠ p in 𝓝 (cis (ρ.V (ix s) q)), p ∈ D → p ∈ (ρ.rest q).dom (σ - q) :=
    mark_dom hR hRA (a := ρ.W q) (δ := δ) (fun u hu => hq2 hqσ.le u hu) (by linarith [hq1.1]) (by linarith [hq1.2])
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 := mark_near Ca Cb hc hη
  have h4 : ContinuousAt (fun y : ℂ => Complex.exp (Complex.I * (y + r.W t))) (gq (ix s) r t : ℂ) := by fun_prop
  have h5 : Complex.exp (Complex.I * ((gq (ix s) r t : ℂ) + r.W t)) = cis (ct s Complex.I r t).V := by
    show _ = Complex.exp (((r.V (ix s) t : ℝ) : ℂ) * Complex.I)
    congr 1; unfold gq; push_cast; ring
  have h6 := h4.eventually (h5 ▸ h3)
  obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 h6
  refine ⟨t, min ε π, lt_min hε Real.pi_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun y hy hyε => ?_⟩
  have hp : Complex.exp (Complex.I * (y + r.W t)) ∈ D := mem_ball_zero_iff.2 (exp_norm_lt (by simpa using hy))
  obtain ⟨z, hz, k1, k2, k3⟩ := h7 y (mem_ball.2 (by rw [dist_eq_norm]; exact hyε.trans_le (min_le_left _ _))) hp
  have k4 := h2 _ (mem_ball.2 (by rw [dist_eq_norm]; exact k3)) k2
  rw [cov_ph Ai Fi.start hy.le, ← k1]
  have k5 : toH Complex.I (r.inv t (FF (ct s Complex.I r t) z)) = (ct s Complex.I r t).f (pt z) := by
    rw [Cb.f_pt hz]
    exact N33_1Fin.diskToHalf_pt fun h => one_sub_ne (Cb.inv_lt (Cb.FF_lt hz)) (by rw [h, sub_self])
  have hcz := N49_2Fin.smul_H hc hz
  have k6 : (ct s w ρ q).f (pt (c * z)) = toH w (ρ.inv q (FF (ct s w ρ q) (c * z))) := by
    rw [Ca.f_pt hcz]
    exact (N33_1Fin.diskToHalf_pt fun h => one_sub_ne (Ca.inv_lt (Ca.FF_lt hcz)) (by rw [h, sub_self])).symm
  rw [k5, hf z hz, k6]
  refine ⟨_, ?_, rfl⟩
  have hc' := RadSew.contW Aw.cont q
  have k7 : ρ.inv q (FF (ct s w ρ q) (c * z)) ∈ radialDomain ρ.W q := (RadGen.bijOn_radialInv hc').mapsTo k2
  have k8 : radialMap ρ.W q (ρ.inv q (FF (ct s w ρ q) (c * z))) = FF (ct s w ρ q) (c * z) := (RadGen.invOn_radial hc').1 k2
  have k9 := (RadSew.mem_radialDomain_add_iff (W := ρ.W) (s := q) (r := σ - q)).2 ⟨k7, by rw [k8]; exact k4⟩
  rw [add_tsub_cancel_of_le hqσ.le] at k9
  exact k9

include hw Fw Aw Fi Ai hS hs e hd hg in
/-- **A point which is not in the past.** -/
theorem dn_of {z : ℂ} (hz : exchange (pt z) = pt w) : Dn s r z := by
  obtain ⟨t, ε, hε, hε2, h1⟩ := near_cut hw Fw Aw Fi Ai hS hs e hg
  have hWw := Fw.whole
  set U : Set Sph := exchange ⁻¹' Dm w ρ (swl ρ ζ) with hU
  have hmem : ∀ x : Sph, x ∈ U ↔ exchange x ∈ Dm w ρ (swl ρ ζ) := fun _ => Iff.rfl
  have hUi : U = exchange '' Dm w ρ (swl ρ ζ) := by
    ext x; constructor
    · exact fun hx => ⟨_, hx, N3_2.exchange_exchange x⟩
    · rintro ⟨y, hy, rfl⟩; rwa [hmem, N3_2.exchange_exchange]
  have hX : Continuous exchange := N17_2Rev.continuous_exchange
  have hin : ∀ x : Sph, coverOut Complex.I x ∈ U ↔ coverIn Complex.I x ∈ Dm w ρ (swl ρ ζ) := fun x => by
    rw [hmem, out_eq, N3_2.exchange_exchange]
  have hlab : ∀ y : ℝ, gq (ix s) r t - 2 * π < y → y < gq (ix s) r t → ph r.W t y ∈ Ye s r := fun y a1 a2 => by
    have := ye_label Fi Ai (t := t) (y := y + r.W t) (by linarith) (by linarith)
    unfold ph; push_cast at this; exact this
  refine ⟨U, t, gq (ix s) r t, ε, (dm_open hWw hw _).preimage hX, ?_, fun x hx => ?_, ?_, ?_, fun v => ?_, hε, fun y hy hyε => ?_,
    fun y a1 a2 => hlab y (by linarith) a2, fun y a1 a2 => ?_⟩
  · rw [hUi]; exact (dm_conn hWw hw _).image _ hX.continuousOn
  · have h2 := N17_2Raw.mapsTo_exchange_half (dm_sub hWw hw _ hx).1
    rwa [N3_2.exchange_exchange] at h2
  · rw [hmem, hz]; exact u_mem hWw hw _
  · rw [hmem]
    have h3 : exchange (pt Complex.I) = pt Complex.I := by
      rw [N59_2Fin.exchange_of_ne Complex.I_ne_zero]; congr 1; simp
    rw [h3]; exact out_i hw Fw e hd
  · rw [hin, cov_lc Ai Fi.start]; exact off_path hw Fw Fi Ai hS hs e hd hg v
  · rw [hin]; exact h1 y hy hyε
  · have h2 := hlab (y - 2 * π) (by linarith) (by linarith)
    have h3 : ph r.W t ((y - 2 * π : ℝ) : ℂ) = ph r.W t y - 2 * π := by
      have h4 := (N23_1.radialCoverInv_spec Ai.cont (Ai.gen0 t)).2.2.2.2.2.2 (y + r.W t) (-1)
      unfold ph
      rw [show ((y - 2 * π : ℝ) : ℂ) + r.W t = y + r.W t + 2 * π * ((-1 : ℤ) : ℂ) by push_cast; ring, h4]
      push_cast; ring
    rw [h3] at h2; exact h2

end

end IGBlueprint.Lib.N64_7Fin
