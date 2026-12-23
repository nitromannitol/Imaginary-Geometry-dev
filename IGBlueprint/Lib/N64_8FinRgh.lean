import IGBlueprint.Lib.N64_8FinDen
import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N61_2FinTrn
import IGBlueprint.Lib.N57_1FinSpl
import IGBlueprint.Lib.N6_4FinFollow

/-!
# Node 64.8: pieces on simple arcs, the deterministic part

`arc_map`: a connected part of a simple arc has a simple image. `RW`: no short early piece of the path is on a simple arc. `rw_rot`: this does not
depend on the root. `rw_chord`: it holds if the path begins as a chord without simple pieces. `rough_of_rest`: if it holds for the rest of the path
after the times of a dense set, then the path is `Rough`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

local notation "I" => unitInterval

/-- **A connected part of a simple arc has a simple image.** -/
theorem arc_map {c : Curve} (hc : c.Simple) {E : Set Sph} (hE : IsCompact E) (hEc : IsConnected E) (hEn : E.Nontrivial) (hs : E ⊆ c.trace)
    {Φ : SphereMap} (h1 : ContinuousOn Φ E) (h2 : InjOn Φ E) : ∃ d : Curve, d.Simple ∧ d.trace = Φ '' E := by
  have hr := N17_2Window.continuous_run c
  have : CompactSpace (unitInterval : Set ℝ) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hemb : IsClosedEmbedding ((unitInterval : Set ℝ).domRestrict c.run) :=
    (continuousOn_iff_continuous_domRestrict.1 hr.continuousOn).isClosedEmbedding (injOn_iff_injective.1 hc)
  set P : Set (unitInterval : Set ℝ) := ((unitInterval : Set ℝ).domRestrict c.run) ⁻¹' E
  have hP : IsPreconnected P := by
    have h3 : ((unitInterval : Set ℝ).domRestrict c.run) '' P = E := by
      refine image_preimage_eq_of_subset fun x hx => ?_
      obtain ⟨t, ht, e⟩ := hs hx; exact ⟨⟨t, ht⟩, e⟩
    exact hemb.isEmbedding.isInducing.isPreconnected_image.1 (by rw [h3]; exact hEc.2)
  set Q : Set ℝ := Subtype.val '' P
  have hQ : Q = {t ∈ I | c.run t ∈ E} := by
    ext t; constructor
    · rintro ⟨s, hs', rfl⟩; exact ⟨s.2, hs'⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨t, h3⟩, h4, rfl⟩
  have hQc : IsCompact Q := by
    rw [hQ]; exact isCompact_Icc.inter_right (hE.isClosed.preimage hr)
  have hQi : c.run '' Q = E := by
    rw [hQ]; ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ht.2
    · intro hx; obtain ⟨t, ht, rfl⟩ := hs hx; exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have hQn : Q.Nonempty := by
    obtain ⟨x, hx⟩ := hEc.1; rw [← hQi] at hx; exact hx.imp fun _ h => h.1
  have hQe := eq_Icc_of_connected_compact ⟨hQn, hP.image _ continuous_subtype_val.continuousOn⟩ hQc
  set α := sInf Q
  set β := sSup Q
  have hα : α ∈ Q := hQc.sInf_mem hQn
  have hβ : β ∈ Q := hQc.sSup_mem hQn
  have hαI : α ∈ I := (hQ ▸ hα : α ∈ {t ∈ I | c.run t ∈ E}).1
  have hβI : β ∈ I := (hQ ▸ hβ : β ∈ {t ∈ I | c.run t ∈ E}).1
  have hαβ : α < β := by
    refine lt_of_le_of_ne (hQe ▸ hα : α ∈ Icc α β).2 fun e => ?_
    rw [← hQi, hQe, e, Icc_self, image_singleton] at hEn
    exact not_nontrivial_singleton hEn
  have ht : (c.part α β).trace = E := by rw [N15_1.trace_part c hαI.1 hαβ.le hβI.2, ← hQe, hQi]
  refine ⟨(c.part α β).map Φ, N7_4Fin.simple_map' (N4_5B.simple_part hc hαI.1 hαβ hβI.2) (by rw [ht]; exact h1) (by rw [ht]; exact h2), ?_⟩
  rw [N6_4Fin.trace_map_on (N37_3.isCompact_trace _) subset_rfl (by rw [ht]; exact h1), ht]

/-- No early piece on a simple arc. -/
def RW (W : Angle) : Prop := ∃ n : ℕ, ∀ p q : ℝ≥0, p < q → (q:ℝ) ≤ 1 / ((n:ℝ) + 1) → ∀ c : Curve, c.Simple →
  ¬ (fun s => pt (radialTip W s)) '' Icc p q ⊆ c.trace

variable {W : Angle} {r : Radial}

/-- The tip is not constant on an interval. -/
theorem tip_moves (hA : AllGen W) {p q : ℝ≥0} (hpq : p < q) : ∃ s ∈ Icc p q, radialTip W s ≠ radialTip W p := by
  by_contra hn
  push Not at hn
  refine hpq.ne (N51_1Fin.Tre.dom_of_tips hA hA ?_).1
  apply Subset.antisymm (image_mono (Icc_subset_Icc_right hpq.le))
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total s p with h | h
  · exact ⟨s, ⟨hs.1, h⟩, rfl⟩
  · rw [hn s ⟨h, hs.2⟩]; exact ⟨p, ⟨bot_le, le_rfl⟩, rfl⟩

theorem piece_nt (hA : AllGen W) {p q : ℝ≥0} (hpq : p < q) : ((fun s => pt (radialTip W s)) '' Icc p q).Nontrivial := by
  obtain ⟨s, hs, h⟩ := tip_moves hA hpq
  exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨p, ⟨le_rfl, hpq.le⟩, rfl⟩, fun e => h (OnePoint.coe_injective e)⟩

/-- **The root does not matter.** -/
theorem rw_rot (hA : AllGen W) (hc : Continuous (radialTip W)) (θ : ℝ) (h : RW W) : RW fun s => θ + W s := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun p q hpq hq c hcs hsub => ?_⟩
  have e : (fun s => pt (radialTip (fun s => θ + W s) s)) = fun s => pt (cis θ * radialTip W s) :=
    funext fun s => by rw [N61_2Fin.tip_rot hA.cont (hA.gen0 s) θ]
  rw [e] at hsub
  set E := (fun s => pt (cis θ * radialTip W s)) '' Icc p q with hE
  have hθ := N60_2Fin.cis_ne θ
  have hcE : Continuous fun s => pt (cis θ * radialTip W s) := OnePoint.continuous_coe.comp (continuous_const.mul hc)
  have hne : ∀ x ∈ E, x ≠ pole := by rintro _ ⟨s, -, rfl⟩; exact OnePoint.coe_ne_infty _
  obtain ⟨d, hd, hdt⟩ := arc_map hcs (E := E) (isCompact_Icc.image hcE) ((isConnected_Icc hpq.le).image _ hcE.continuousOn)
    (by
      obtain ⟨s, hs, h1⟩ := tip_moves hA hpq
      exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨p, ⟨le_rfl, hpq.le⟩, rfl⟩, fun e => h1 (mul_left_cancel₀ hθ (OnePoint.coe_injective e))⟩)
    hsub (Φ := fun x => pt ((cis θ)⁻¹ * value x))
    (fun x hx => (OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (N59_2Fin.continuousAt_value' (hne x hx)))).continuousWithinAt)
    (by
      rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ e
      exact congrArg pt (mul_left_cancel₀ (inv_ne_zero hθ) (OnePoint.coe_injective e)))
  refine h p q hpq hq d hd ?_
  rw [hdt]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, ⟨s, hs, rfl⟩, congrArg pt (inv_mul_cancel_left₀ hθ _)⟩

/-- **The rest of the path.** -/
theorem rough_of_rest (hw : Whole r) (hA : AllGen r.W) (h : ∀ p q : ℝ≥0, p < q → ∃ T, p ≤ T ∧ T < q ∧ RW (RadSew.shiftW r.W T)) : Rough r := by
  intro p q hpq c hc hsub
  obtain ⟨T, hpT, hTq, n, hn⟩ := h p q hpq
  have hr := N61_2Fin.whole_rest hw hA T
  have hA' : AllGen (RadSew.shiftW r.W T) := N28_1Fin.allGen_shift hA T
  set σ : ℝ≥0 := min (q - T) (1 / ((n:ℝ≥0) + 1)) with hσ
  have hσ0 : 0 < σ := lt_min (tsub_pos_of_lt hTq) (by positivity)
  -- the rest enters the disc
  obtain ⟨s0, hs0, hD⟩ : ∃ s0 < σ, (r.rest T).tip s0 ∈ D := by
    by_contra hno
    push Not at hno
    have e : ∀ s < σ, radialDomain (RadSew.shiftW r.W T) s = connectedComponentIn D 0 := fun s hs => by
      rw [(hA'.gen0 s).2.2.2.2.2]
      congr 1
      refine sdiff_eq_left.2 (disjoint_left.2 fun x hx => ?_)
      rintro ⟨v, hv, rfl⟩
      exact hno v (hv.2.trans_lt hs) hx
    have h2 : (0:ℝ≥0) < σ / 2 := half_pos hσ0
    exact h2.ne (N49_1Fin.dom_maps hA'.cont hA'.cont ((e 0 hσ0).trans (e _ (NNReal.half_lt_self hσ0.ne')).symm)).1
  -- a short interval in the disc
  have hO : IsOpen ((r.rest T).tip ⁻¹' D) := isOpen_ball.preimage hr.tip_cont
  obtain ⟨s1, h1, h2⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds hD) ⟨σ, hs0⟩
  obtain ⟨s2, h3, h4⟩ := exists_between (lt_min h1 hs0)
  have hin : ∀ s ∈ Icc s0 s2, (r.rest T).tip s ∈ D := fun s hs => h2 ⟨hs.1, hs.2.trans_lt (h4.trans_le (min_le_left _ _))⟩
  have hs2 : s2 < σ := h4.trans_le (min_le_right _ _)
  have hstep : ∀ s, r.tip (T + s) = r.inv T ((r.rest T).tip s) := fun s => RadSew.radialTip_add hA.cont (hA.gen0 T).1 (hA'.gen0 s).1
  set E := (fun s => pt (r.tip s)) '' Icc (T + s0) (T + s2) with hE
  have hEd : ∀ x ∈ E, ∃ s ∈ Icc s0 s2, x = pt (r.tip (T + s)) ∧ r.tip (T + s) ∈ radialDomain r.W T ∧ radialMap r.W T (r.tip (T + s)) = (r.rest T).tip s := by
    rintro _ ⟨s, hs, rfl⟩
    have h5 : T + (s - T) = s := add_tsub_cancel_of_le (le_self_add.trans hs.1)
    have h6 : s - T ∈ Icc s0 s2 := ⟨le_tsub_of_add_le_left hs.1, tsub_le_iff_left.2 hs.2⟩
    refine ⟨s - T, h6, by rw [h5], ?_, ?_⟩
    · rw [hstep]; exact (hA.gen0 T).2.2.1.mapsTo (hin _ h6)
    · rw [hstep]; exact (hA.gen0 T).2.2.2.1.1 (hin _ h6)
  have hlt : T + s0 < T + s2 := add_lt_add_right h3 T
  have hsub' : E ⊆ c.trace := (image_mono (Icc_subset_Icc (hpT.trans le_self_add) (by
    have h5 : s2 ≤ q - T := hs2.le.trans (min_le_left _ _)
    calc T + s2 ≤ T + (q - T) := add_le_add_right h5 T
      _ = q := add_tsub_cancel_of_le hTq.le))).trans hsub
  have hcont : ContinuousOn (radialMap r.W T) (radialDomain r.W T) := fun z hz =>
    (N21_1Pair.radialMap_deriv_inverse (RadSew.contW hA.cont T) hz).differentiableAt.continuousAt.continuousWithinAt
  have hopen : IsOpen (radialDomain r.W T) := RadGen.isOpen_radialDomain (RadSew.contW hA.cont T)
  obtain ⟨d, hd, hdt⟩ := arc_map hc (E := E) (isCompact_Icc.image (OnePoint.continuous_coe.comp hw.tip_cont))
    ((isConnected_Icc hlt.le).image _ (OnePoint.continuous_coe.comp hw.tip_cont).continuousOn) (piece_nt hA hlt) hsub'
    (Φ := fun x => pt (radialMap r.W T (value x)))
    (fun x hx => by
      obtain ⟨s, -, rfl, h5, -⟩ := hEd x hx
      have h6 : ContinuousAt (radialMap r.W T) (value (pt (r.tip (T + s)))) := (hcont _ h5).continuousAt (hopen.mem_nhds h5)
      exact (OnePoint.continuous_coe.continuousAt.comp (h6.comp N59_2Fin.continuousAt_value)).continuousWithinAt)
    (fun x hx y hy e => by
      obtain ⟨s, -, rfl, h5, -⟩ := hEd x hx
      obtain ⟨t, -, rfl, h6, -⟩ := hEd y hy
      have h7 := congrArg (radialInv r.W T) (OnePoint.coe_injective e)
      rw [show value (pt (r.tip (T + s))) = r.tip (T + s) from rfl, show value (pt (r.tip (T + t))) = r.tip (T + t) from rfl,
        (hA.gen0 T).2.2.2.1.2 h5, (hA.gen0 T).2.2.2.1.2 h6] at h7
      rw [h7])
  refine hn s0 s2 h3 ?_ d hd ?_
  · have h5 : s2 ≤ 1 / ((n:ℝ≥0) + 1) := hs2.le.trans (min_le_right _ _)
    exact_mod_cast h5
  · rw [hdt]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨pt (r.tip (T + s)), ⟨T + s, ⟨add_le_add_right hs.1 T, add_le_add_right hs.2 T⟩, rfl⟩, ?_⟩
    dsimp only
    rw [show value (pt (r.tip (T + s))) = r.tip (T + s) from rfl, hstep]
    exact congrArg pt ((hA.gen0 T).2.2.2.1.1 (hin s hs))

/-- **The beginning of a path which begins as a chord.** -/
theorem rw_chord (hw : Whole r) (hA : AllGen r.W) {v : ℂ} (hv : v ∈ H) {c : Curve} (hc0 : c.run 0 = pt 0) (hc : NoSimplePiece c)
    (hag : agreeToSplit half pole (pt v) c (r.path.map (diskToHalf v))) : RW r.W := by
  obtain ⟨-, σ, hσ, τ, hτ, he, -⟩ := N57_1Fin.split_pos hv hc0 hag
  have hT := N59_2Fin.continuous_diskToHalf v hv
  set F0 : ℝ → Sph := fun t => diskToHalf v (N47_2Fin.pathF r t) with hF0
  have hF0c : ContinuousOn F0 (Icc 0 1) := hT.comp_continuousOn hw.cont_path
  have hX : r.path.map (diskToHalf v) = Curve.ofFun F0 := by
    rw [N47_2Fin.path_def, N62_7Fin.map_ofFun hw.cont_path hF0c]
  rw [hX] at he
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF0c
  have hφc := hφ.toClk.cont
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a short time
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hφc 0 h0I) τ hτ.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun p q hpq hq d hd hsub => ?_⟩
  -- the clock of the path
  let g : ℝ≥0 → ℝ := fun s => (s:ℝ) / (1 + s)
  have hgI : ∀ s, g s ∈ Ico (0:ℝ) 1 := fun s => ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hgI' : ∀ s, g s ∈ Icc (0:ℝ) 1 := fun s => ⟨(hgI s).1, (hgI s).2.le⟩
  have hgm : StrictMono g := fun s t hst => by
    have : (s:ℝ) < t := hst
    show (s:ℝ) / (1 + s) < (t:ℝ) / (1 + t)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hgs : ∀ x ∈ Icc (g p) (g q), ∃ s ∈ Icc p q, g s = x := fun x hx => by
    have hx1 : x < 1 := hx.2.trans_lt (hgI q).2
    have hx0 : 0 ≤ x := (hgI p).1.trans hx.1
    have h2 : 0 < 1 - x := sub_pos.2 hx1
    let s : ℝ≥0 := ⟨x / (1 - x), div_nonneg hx0 h2.le⟩
    have hs : g s = x := by
      show x / (1 - x) / (1 + x / (1 - x)) = x
      have h3 : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
      rw [h3, div_div_div_cancel_right₀ h2.ne', div_one]
    exact ⟨s, ⟨hgm.le_iff_le.1 (by rw [hs]; exact hx.1), hgm.le_iff_le.1 (by rw [hs]; exact hx.2)⟩, hs⟩
  have hFg : ∀ s, F0 (g s) = diskToHalf v (pt (r.tip s)) := fun s => by
    show diskToHalf v (N47_2Fin.pathF r (g s)) = _
    unfold N47_2Fin.pathF
    rw [ite_eq_left (hgI s).2]
    have h2 : (0:ℝ) < 1 + s := by positivity
    have h3 : g s / (1 - g s) = s := by
      show (s:ℝ) / (1 + s) / (1 - s / (1 + s)) = s
      have h4 : 1 - (s:ℝ) / (1 + s) = 1 / (1 + s) := by field_simp; ring
      rw [h4, div_div_div_cancel_right₀ h2.ne', div_one]
    rw [h3, Real.toNNReal_coe]
  have hφτ : φ (g q) < τ := by
    have h2 : g q < δ := lt_of_le_of_lt (div_le_self q.coe_nonneg (by linarith [q.coe_nonneg])) (hq.trans_lt hn)
    have h3 := h1 (hgI' q) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgI q).1]; exact h2)
    rw [Real.dist_eq, hφ.toClk.zero, sub_zero] at h3
    exact lt_of_abs_lt h3
  have hφm := hφ.mono (hgI' p) (hgI' q) (hgm hpq).le
  have hφp : 0 ≤ φ (g p) := (hφ.maps (hgI' p)).1
  -- the piece in the half-plane
  set E := (fun s => pt (radialTip r.W s)) '' Icc p q with hE
  have hEd : E ⊆ closure disc := by rintro _ ⟨s, -, rfl⟩; exact N47_2Fin.mem_cdisc.2 (hw.tip_mem s)
  obtain ⟨d', hd', hdt⟩ := arc_map hd (E := E) (isCompact_Icc.image (OnePoint.continuous_coe.comp hw.tip_cont))
    ((isConnected_Icc hpq.le).image _ (OnePoint.continuous_coe.comp hw.tip_cont).continuousOn) (piece_nt hA hpq) hsub
    hT.continuousOn ((N47_2Fin.injOn_dth hv).mono hEd)
  have hval : ∀ y ∈ Icc (φ (g p)) (φ (g q)), ∃ s ∈ Icc p q, (Curve.ofFun F0).run y = diskToHalf v (pt (r.tip s)) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (hgm hpq).le (hφc.mono (Icc_subset_Icc (hgI p).1 (hgI q).2.le)) hy
    obtain ⟨s, hs, rfl⟩ := hgs x hx
    exact ⟨s, hs, by rw [hφ.run _ (hgI' s), hFg]⟩
  have hlt : φ (g p) < φ (g q) := by
    refine lt_of_le_of_ne hφm fun e => ?_
    obtain ⟨s, hs, hne⟩ := tip_moves hA hpq
    have h2 : φ (g s) = φ (g p) := le_antisymm (e ▸ hφ.mono (hgI' s) (hgI' q) (hgm.monotone hs.2)) (hφ.mono (hgI' p) (hgI' s) (hgm.monotone hs.1))
    have h3 := hφ.run _ (hgI' s)
    rw [h2, hφ.run _ (hgI' p), hFg, hFg] at h3
    exact hne (OnePoint.coe_injective (N47_2Fin.injOn_dth hv (hEd ⟨p, ⟨le_rfl, hpq.le⟩, rfl⟩) (hEd ⟨s, hs, rfl⟩) h3)).symm
  have hστ : 0 < σ / τ := div_pos hσ.1 hτ.1
  have hb : σ / τ * φ (g q) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hτ.1]
    calc σ * φ (g q) ≤ 1 * φ (g q) := mul_le_mul_of_nonneg_right hσ.2 (hφp.trans hφm)
      _ < τ := by rw [one_mul]; exact hφτ
  refine hc (σ / τ * φ (g p)) (σ / τ * φ (g q)) (mul_nonneg hστ.le hφp) (mul_lt_mul_of_pos_left hlt hστ) hb d' hd' ?_
  rw [N15_1.trace_part c (mul_nonneg hστ.le hφp) (mul_lt_mul_of_pos_left hlt hστ).le hb.le, hdt]
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : x / (σ / τ) ∈ Icc (φ (g p)) (φ (g q)) := ⟨(le_div_iff₀' hστ).2 hx.1, (div_le_iff₀' hστ).2 hx.2⟩
  obtain ⟨s, hs, e⟩ := hval _ hx1
  have h2 : x / σ ∈ I := ⟨div_nonneg ((mul_nonneg hστ.le hφp).trans hx.1) hσ.1.le, by
    have h3 : x / (σ / τ) < τ := hx1.2.trans_lt hφτ
    rw [div_lt_iff₀ hστ, mul_div_cancel₀ _ hτ.1.ne'] at h3
    exact (div_le_one hσ.1).2 h3.le⟩
  have h3 := he _ h2
  rw [mul_div_cancel₀ _ hσ.1.ne', show τ * (x / σ) = x / (σ / τ) by field_simp, e] at h3
  exact ⟨_, ⟨s, hs, rfl⟩, h3.symm⟩

end IGBlueprint.Lib.N64_8Fin
