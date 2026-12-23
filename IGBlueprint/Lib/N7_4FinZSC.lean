import IGBlueprint.Lib.N7_4FinZSB

/-!
# Node 7.4: the values of a pass do not see the zero steps

`val_zero`: from two states with the same arc and the same chart, whose words differ by zero steps, the values
with at most `n` pieces interlace. `sup_zero`: their suprema agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_1Fin (St sit nxt val conS actS arcOf outS rdr bk bk_congr fill_bk ch ch_cont)
open IGBlueprint.Lib.N3_2 (fillChart)

variable {k : ℝ} {s : Side} {Φ : Curve → ℝ≥0∞}

theorem val_end (n : ℕ) {x : St} (hr : ¬ x.2.1.ready) (hE : sit s x.2.1 = ∅) :
    val k s Φ (n + 1) x = Φ (arcOf x (alongRay s)) := (ite_eq_right hr).trans (ite_eq_left hE)

theorem val_con (n : ℕ) {x : St} (hr : ¬ x.2.1.ready) (hE : sit s x.2.1 ≠ ∅) :
    val k s Φ (n + 1) x = val k s Φ n (conS k s x) := (ite_eq_right hr).trans (ite_eq_right hE)

theorem val_rdy (n : ℕ) {x : St} (hr : x.2.1.ready) :
    val k s Φ (n + 1) x = ∫⁻ c, outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1 := ite_eq_left hr

/-- More pieces give a larger value. -/
theorem val_step (n : ℕ) : ∀ x : St, val k s Φ n x ≤ val k s Φ (n + 1) x := by
  induction n with
  | zero => exact fun _ => zero_le
  | succ n ih =>
    intro x
    by_cases hr : x.2.1.ready
    · rw [val_rdy n hr, val_rdy (n + 1) hr]
      refine lintegral_mono fun c => ?_
      unfold outS
      split_ifs
      · exact le_rfl
      · exact ih _
    · by_cases hE : sit s x.2.1 = ∅
      · rw [val_end n hr hE, val_end (n + 1) hr hE]
      · rw [val_con n hr hE, val_con (n + 1) hr hE]
        exact ih _

/-- **The two connectors of a stop at a zero step are one connector.** -/
theorem con_con (hk : ordinary k) {x x' : St} (hx : Inw k s x) (hx' : Inw k s x') (h1 : x.1 = x'.1)
    (h2 : x.2.2 = x'.2.2) (h : Zrel k s x.2.1 x'.2.1) (hr : ¬ x.2.1.ready) (hE : sit s x.2.1 ≠ ∅)
    (hn : nxt s x.2.1 ∉ sit s x'.2.1) (n : ℕ) :
    val k s Φ (n + 1) (conS k s x) = val k s Φ (n + 1) x' := by
  have hc : x.2.1.cum s 0 ≤ -2 := hx.rel.low hk hr
  have hr' : ¬ x'.2.1.ready := h.ready_iff.not.1 hr
  obtain ⟨a1, a2, a3⟩ := skip hk.1 h hc hE hn
  obtain ⟨hpos, hi⟩ := inw_con hk hx hr hE
  have htip : N8_2Fin.Tipped x := hx.trav.tip
  have hT := N8_2Fin.emb_translate (nxt s x.2.1)
  have arc : ∀ {c : Curve}, N8_2Fin.Cont c → arcOf (conS k s x) c =
      arcOf x ((linePiece 0 (nxt s x.2.1)).join (c.map (translate (nxt s x.2.1 : ℂ)))) := fun {c} hc =>
    N8_2Fin.arc_arc htip (N8_2Fin.cont_line _) hc hT.cont hT.maps (N8_2Fin.finish_line _) _
  have harc : ∀ c, arcOf x c = arcOf x' c := fun c => by unfold arcOf; rw [h1, h2]
  by_cases hE' : sit s x'.2.1 = ∅
  · rw [val_end n (x := conS k s x) a1 (a2.2 hE'), val_end n hr' hE',
      arc ⟨N8_1Fin.along_sub s, alongRay_start s⟩, ray_rest hpos, harc]
  · have hE2 : sit s (conS k s x).2.1 ≠ ∅ := fun h => hE' (a2.1 h)
    obtain ⟨hpos2, hi2⟩ := inw_con hk hi a1 hE2
    obtain ⟨hpos', hi'⟩ := inw_con hk hx' hr' hE'
    have hs := a3 hE'
    set y := nxt s x.2.1 with hy
    set z := nxt s (conS k s x).2.1 with hz
    change y + z = nxt s x'.2.1 at hs
    rw [val_con n (x := conS k s x) a1 hE2, val_con n hr' hE']
    refine (N8_2Fin.val_congr hk (N8_1Fin.aeFit hk s) Φ n ?_ ?_ ?_).1
    · show arcOf (conS k s x) (linePiece 0 z) = arcOf x' (linePiece 0 (nxt s x'.2.1))
      rw [arc (N8_2Fin.cont_line z), line_join hpos hpos2, harc, hs]
    · show bk (fillChart (bk (fillChart x.2.2 ∘ translate (y : ℂ))) ∘ translate (z : ℂ)) =
        bk (fillChart x'.2.2 ∘ translate (nxt s x'.2.1 : ℂ))
      refine bk_congr fun p hp => ?_
      have h7 := fill_bk (g := fillChart x.2.2 ∘ translate (y : ℂ)) ((ch_cont x).comp hT.cont hT.maps)
        ((N8_2Fin.emb_translate z).maps hp)
      rw [Function.comp_apply, h7, ← hs, ← h2]
      show fillChart x.2.2 (translate (y : ℂ) (translate (z : ℂ) p)) = fillChart x.2.2 (translate ((y + z : ℝ) : ℂ) p)
      congr 1
      induction p using OnePoint.rec with
      | infty => rfl
      | coe v =>
        show pt (v + z + y) = pt (v + ((y + z : ℝ) : ℂ))
        push_cast
        congr 1
        ring
    · have e1 : (conS k s (conS k s x)).2.1 = wdOf k ((wdOf k (x.2.1.heights k) y).heights k) z := by
        show (x.2.1.atNewRoot k y).atNewRoot k z = _
        rw [root_eq, root_eq]
      have e2 : (conS k s x').2.1 = wdOf k (x'.2.1.heights k) (nxt s x'.2.1) := root_eq _ _ _
      have h5 := wdOf_again hk.1 (stp_heights k x.2.1) y 0 z
      simp only [add_zero] at h5
      have h6 := hi2.rel.opp
      rw [e1] at h6
      rw [e1, e2, ← N14_1.heights_eq_of_cum h.ord h.ord' h.cum, ← hs]
      exact rel_of_heights hk.1 (wdOf_ordered _ _ _) (wdOf_ordered _ _ _) (gen_wdOf hk.1 _ _) (gen_wdOf hk.1 _ _)
        h5 h6

/-- **The values interlace.** -/
theorem val_zero (hk : ordinary k) (n : ℕ) : ∀ {x x' : St}, Inw k s x → Inw k s x' → x.1 = x'.1 →
    x.2.2 = x'.2.2 → Zrel k s x.2.1 x'.2.1 →
    val k s Φ n x ≤ val k s Φ n x' ∧ val k s Φ n x' ≤ val k s Φ (n + 1) x := by
  induction n with
  | zero => exact fun _ _ _ _ _ => ⟨le_rfl, zero_le⟩
  | succ n ih =>
    intro x x' hx hx' h1 h2 h
    have harc : ∀ c, arcOf x c = arcOf x' c := fun c => by unfold arcOf; rw [h1, h2]
    by_cases hr : x.2.1.ready
    · obtain ⟨he, hae⟩ := h.stages hk hr
      have key : ∀ᵐ c ∂chordal k x.2.1,
          outS Φ (val k s Φ n) x (rdr k x.2.1 c) ≤ outS Φ (val k s Φ n) x' (rdr k x'.2.1 c) ∧
          outS Φ (val k s Φ n) x' (rdr k x'.2.1 c) ≤ outS Φ (val k s Φ (n + 1)) x (rdr k x.2.1 c) := by
        filter_upwards [hae] with c ⟨c1, c2, c3, c4, c5⟩
        unfold outS
        by_cases hl : (rdr k x.2.1 c).life = ⊤
        · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left (c3.1 ▸ hl), c1, c2, harc]
          exact ⟨le_rfl, le_rfl⟩
        · have hl' : (rdr k x'.2.1 c).life ≠ ⊤ := c3.1 ▸ hl
          rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl']
          refine ih (inw_act hk hx c4 hl) (inw_act hk hx' c5 hl') ?_ ?_ (h.act hk c4 c5 c3 hl)
          · show arcOf x _ = arcOf x' _
            rw [c1, c2, harc]
          · show bk _ = bk _
            rw [← c3.1, N8_2Fin.zip_congr c3, h2]
      rw [val_rdy n hr, val_rdy n (h.ready_iff.1 hr), val_rdy (n + 1) hr, ← he]
      exact ⟨lintegral_mono_ae (key.mono fun _ h => h.1), lintegral_mono_ae (key.mono fun _ h => h.2)⟩
    · have hr' : ¬ x'.2.1.ready := h.ready_iff.not.1 hr
      by_cases hE : sit s x.2.1 = ∅
      · have hE' : sit s x'.2.1 = ∅ := subset_empty_iff.1 (hE ▸ h.sub)
        rw [val_end n hr hE, val_end n hr' hE', val_end (n + 1) hr hE, harc]
        exact ⟨le_rfl, le_rfl⟩
      · rw [val_con n hr hE, val_con (n + 1) hr hE]
        by_cases hn : nxt s x.2.1 ∈ sit s x'.2.1
        · have e : nxt s x'.2.1 = nxt s x.2.1 := nxt_uniq hn fun z hz => (nxt_mem hE).2 z (h.sub hz)
          have e2 : conS k s x' = conS k s x := by
            unfold conS
            rw [e, ← harc, ← N8_2Fin.atNewRoot_congr hk.1 h.ord h.ord' h.cum, h2]
          rw [val_con n hr' (Set.Nonempty.ne_empty ⟨_, hn⟩), e2]
          exact ⟨le_rfl, val_step n _⟩
        · rw [← con_con hk hx hx' h1 h2 h hr hE hn n]
          exact ⟨val_step n _, le_rfl⟩

/-- **The value of a pass does not see the zero steps of its wall.** -/
theorem sup_zero (hk : ordinary k) {u : Wall} (hu : u.valid) :
    ⨆ n, val k s Φ n (st0 (passWord k s u)) = ⨆ n, val k s Φ n (st0 (passWord k s (nzw u))) := by
  have h := fun n => val_zero (Φ := Φ) hk n (inw_ini (s := s) hk hu) (inw_ini hk (nzw_valid hu)) rfl rfl
    (zrel_pass hk hu)
  exact le_antisymm (iSup_mono fun n => (h n).1) (iSup_le fun n => le_iSup_of_le (n + 1) (h n).2)

end IGBlueprint.Lib.N7_4Fin
