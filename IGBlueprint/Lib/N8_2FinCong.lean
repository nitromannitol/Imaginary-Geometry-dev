import IGBlueprint.Lib.N8_1FinKey
import IGBlueprint.Lib.N8_3FinFini
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 8.2: values depend on the word through its cumulatives

`Rel k s w w'`: two ordered words with the same cumulatives on both sides, the same next sites on the
side `s` except for marks up to which the word stays above the threshold.
`val_congr`: the values of a pass from two states with related words, the same arc and the same chart
agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts pushed loc atSide_pushed Drv)

/-! ### Sums over initial intervals -/

/-- Equal cumulatives give equal sums over every initial set of distances. -/
theorem sum_down {l l' : List (ℝ × ℝ)}
    (h : ∀ r : ℝ, 0 ≤ r → (l.map fun p => if |p.1| ≤ r then p.2 else 0).sum =
      (l'.map fun p => if |p.1| ≤ r then p.2 else 0).sum) {D : ℝ → Prop}
    (hD : ∀ x y : ℝ, x ∈ (l ++ l').map Prod.fst → y ∈ (l ++ l').map Prod.fst → |x| ≤ |y| → D y → D x) :
    (l.map fun p => if D p.1 then p.2 else 0).sum = (l'.map fun p => if D p.1 then p.2 else 0).sum ∧
      ((∀ p ∈ l, ¬ D p.1) ∨ ∃ p ∈ l ++ l', D p.1 ∧
        (l.map fun p => if D p.1 then p.2 else 0).sum =
          (l.map fun q => if |q.1| ≤ |p.1| then q.2 else 0).sum) := by
  set F : Finset (ℝ × ℝ) := (l ++ l').toFinset.filter fun p => D p.1 with hF
  by_cases hE : F.Nonempty
  · obtain ⟨p, hp, hmax⟩ := F.exists_max_image (fun p => |p.1|) hE
    rw [hF, Finset.mem_filter, List.mem_toFinset] at hp
    have key : ∀ q ∈ l ++ l', (D q.1 ↔ |q.1| ≤ |p.1|) := fun q hq =>
      ⟨fun h1 => hmax q (by rw [hF, Finset.mem_filter, List.mem_toFinset]; exact ⟨hq, h1⟩),
        fun h1 => hD _ _ (List.mem_map_of_mem hq) (List.mem_map_of_mem hp.1) h1 hp.2⟩
    have e1 : (l.map fun p => if D p.1 then p.2 else 0) =
        l.map fun q => if |q.1| ≤ |p.1| then q.2 else 0 := List.map_congr_left fun q hq =>
      if_congr (key q (List.mem_append_left _ hq)) rfl rfl
    have e2 : (l'.map fun p => if D p.1 then p.2 else 0) =
        l'.map fun q => if |q.1| ≤ |p.1| then q.2 else 0 := List.map_congr_left fun q hq =>
      if_congr (key q (List.mem_append_right _ hq)) rfl rfl
    exact ⟨by rw [e1, e2, h _ (abs_nonneg _)], Or.inr ⟨p, hp.1, hp.2, by rw [e1]⟩⟩
  · have key : ∀ q ∈ l ++ l', ¬ D q.1 := fun q hq h1 => hE ⟨q, by
      rw [hF, Finset.mem_filter, List.mem_toFinset]; exact ⟨hq, h1⟩⟩
    have e1 : (l.map fun p => if D p.1 then p.2 else 0) = l.map fun _ => 0 :=
      List.map_congr_left fun q hq => ite_eq_right (key q (List.mem_append_left _ hq))
    have e2 : (l'.map fun p => if D p.1 then p.2 else 0) = l'.map fun _ => 0 :=
      List.map_congr_left fun q hq => ite_eq_right (key q (List.mem_append_right _ hq))
    exact ⟨by rw [e1, e2]; simp, Or.inl fun p hp => key p (List.mem_append_left _ hp)⟩

/-! ### Related words -/

/-- Words with the same cumulatives, seen by a pass along `s`. -/
structure Rel (k : ℝ) (s : Side) (w w' : Word) : Prop where
  ord : w.ordered
  ord' : w'.ordered
  cum : ∀ σ r, 0 ≤ r → w.cum σ r = w'.cum σ r
  opp : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r
  site : ∀ x ∈ s.ray, (x ∈ w.sites s ↔ x ∈ w'.sites s) ∨ ∀ r, 0 ≤ r → r ≤ |x| → -2 < w.cum s r

variable {k : ℝ} {s : Side} {w w' : Word}

theorem Rel.symm (h : Rel k s w w') : Rel k s w' w :=
  ⟨h.ord', h.ord, fun σ r hr => (h.cum σ r hr).symm, fun r hr => h.cum _ r hr ▸ h.opp r hr,
    fun x hx => (h.site x hx).imp Iff.symm fun h1 r hr hrx => h.cum _ r hr ▸ h1 r hr hrx⟩

theorem Rel.refl (h : w.ordered) (ho : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r) : Rel k s w w :=
  ⟨h, h, fun _ _ _ => rfl, ho, fun _ _ => Or.inl Iff.rfl⟩

theorem Rel.ready_iff (h : Rel k s w w') : w.ready ↔ w'.ready := by
  rw [N42_1Fin.ready_iff, N42_1Fin.ready_iff]
  exact and_congr ⟨fun _ => h.ord', fun _ => h.ord⟩ (forall_congr' fun σ => by rw [h.cum σ 0 le_rfl])

theorem Rel.low (h : Rel k s w w') (hk : ordinary k) (hr : ¬ w.ready) : w.cum s 0 ≤ -2 := by
  by_contra hcon
  refine hr (N42_1Fin.ready_iff.2 ⟨h.ord, fun σ => ?_⟩)
  rcases side_cases s σ with rfl | rfl
  · exact not_le.1 hcon
  · refine lt_of_lt_of_le ?_ (h.opp 0 le_rfl)
    unfold avoid
    linarith [hk.1]

theorem Rel.sit_eq (h : Rel k s w w') (hk : ordinary k) (hr : ¬ w.ready) : sit s w = sit s w' := by
  have h0 := h.low hk hr
  ext x
  unfold sit
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases h.site x h2 with h3 | h3
    · exact h3.1 h1
    · exact absurd (h3 0 le_rfl (abs_nonneg _)) (not_lt.2 h0)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases h.site x h2 with h3 | h3
    · exact h3.2 h1
    · exact absurd (h3 0 le_rfl (abs_nonneg _)) (not_lt.2 h0)

theorem breaks_eq (w : Word) : w.breaks = N7_1H.marksF w := by
  unfold Word.breaks N7_1H.marksF
  rw [List.map_append, List.toFinset_append]

/-- The word read at a new root depends only on the cumulatives. -/
theorem atNewRoot_congr (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered)
    (hc : ∀ σ r, 0 ≤ r → w.cum σ r = w'.cum σ r) (x : ℝ) : w.atNewRoot k x = w'.atNewRoot k x := by
  have he := N14_1.heights_eq_of_cum (k := k) hw hw' hc
  unfold Word.atNewRoot
  rw [breaks_eq, breaks_eq, N14_1.word_congr_jumps (N14_1.jumpSet_eq hk he), he]

/-! ### Images -/

theorem loc_nonneg {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) (s : Side) (m : ℝ) : 0 ≤ s.sign * loc s W t m := by
  cases s
  · rw [N7_3Fin.Drv.loc_left]
    have := InteractingSLE.MartChar.RealFlow.le_rightImg h.neg.cont (-m) h.pos.le
    simp only [Side.sign]
    show 0 ≤ -1 * -(rightImg (fun s => -W s) (-m) t - -W t)
    linarith
  · have := InteractingSLE.MartChar.RealFlow.le_rightImg h.cont m h.pos.le
    simp only [Side.sign, one_mul]
    show 0 ≤ rightImg W m t - W t
    linarith

theorem loc_mono {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) (s : Side) {m m' : ℝ} (hm : s.sign * m ≤ s.sign * m') :
    s.sign * loc s W t m ≤ s.sign * loc s W t m' := by
  cases s
  · rw [N7_3Fin.Drv.loc_left, N7_3Fin.Drv.loc_left]
    simp only [Side.sign, neg_mul, one_mul, neg_neg, neg_le_neg_iff] at hm ⊢
    exact sub_le_sub_right (rightImg_mono_index h.neg.cont h.pos.le (neg_le_neg hm)) _
  · simp only [Side.sign, one_mul] at hm ⊢
    exact sub_le_sub_right (rightImg_mono_index h.cont h.pos.le hm) _

theorem abs_of_side {x : ℝ} (h : 0 ≤ s.sign * x) : |x| = s.sign * x := by
  cases s
  · simp only [Side.sign, neg_mul, one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)
  · simp only [Side.sign, one_mul] at h ⊢
    exact abs_of_nonneg h

theorem mark_side (hw : w.ordered) {p : ℝ × ℝ} (hp : p ∈ w.atSide s) : 0 ≤ s.sign * p.1 := by
  cases s
  · have := N14_1.left_nonpos hw (m := p) hp
    simp only [Side.sign]
    linarith
  · have := N14_1.right_nonneg hw (m := p) hp
    simp only [Side.sign]
    linarith

theorem abs_loc_mono {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {m m' : ℝ} (hm : 0 ≤ s.sign * m)
    (hm' : 0 ≤ s.sign * m') (hmm : |m| ≤ |m'|) : |loc s W t m| ≤ |loc s W t m'| := by
  rw [abs_of_side (loc_nonneg h s m), abs_of_side (loc_nonneg h s m')]
  rw [abs_of_side hm, abs_of_side hm'] at hmm
  exact loc_mono h s hmm

theorem cum_pushed {W : ℝ → ℝ} {t : ℝ} (σ : Side) (r : ℝ) : (pushed w W t).cum σ r =
    ((w.atSide σ).map fun p => if |loc σ W t p.1| ≤ r then p.2 else 0).sum := by
  rw [N14_1.cum_list', atSide_pushed, List.map_map]
  rfl

/-- Equal cumulatives stay equal under a chain. -/
theorem pushed_cum {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) (hw : w.ordered) (hw' : w'.ordered)
    (hc : ∀ σ r, 0 ≤ r → w.cum σ r = w'.cum σ r) (σ : Side) (r : ℝ) :
    (pushed w W t).cum σ r = (pushed w' W t).cum σ r ∧
      ((∀ p ∈ w.atSide σ, r < |loc σ W t p.1|) ∨ ∃ p ∈ w.atSide σ ++ w'.atSide σ,
        |loc σ W t p.1| ≤ r ∧ (pushed w W t).cum σ r = w.cum σ |p.1|) := by
  have hs : ∀ x ∈ (w.atSide σ ++ w'.atSide σ).map Prod.fst, 0 ≤ σ.sign * x := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_append.1 hp with h1 | h1
    · exact mark_side hw h1
    · exact mark_side hw' h1
  have h1 := sum_down (l := w.atSide σ) (l' := w'.atSide σ) (D := fun x => |loc σ W t x| ≤ r)
    (fun r hr => by rw [← N14_1.cum_list', ← N14_1.cum_list', hc σ r hr])
    fun x y hx hy hxy hDy => (abs_loc_mono h (hs x hx) (hs y hy) hxy).trans hDy
  rw [cum_pushed, cum_pushed]
  refine ⟨h1.1, h1.2.imp (fun h2 p hp => not_le.1 (h2 p hp)) ?_⟩
  rintro ⟨p, hp, h2, h3⟩
  exact ⟨p, hp, h2, by rw [N14_1.cum_list']; exact h3⟩

/-- **Related words stay related when the piece dies.** -/
theorem Rel.act (h : Rel k s w w') (hk : ordinary k) {W : ℝ → ℝ} {t x : ℝ} (hd : Drv W t)
    (hl : N7_3Fin.Lnd s W t x) (ho : (pushed w W t).ordered) (ho' : (pushed w' W t).ordered) :
    Rel k s (pushed w W t) (pushed w' W t) := by
  have hc := pushed_cum hd h.ord h.ord' h.cum
  have hall : ∀ p ∈ w.atSide s ++ w'.atSide s, 0 ≤ s.sign * p.1 := fun p hp => by
    rcases List.mem_append.1 hp with h1 | h1
    · exact mark_side h.ord h1
    · exact mark_side h.ord' h1
  refine ⟨ho, ho', fun σ r _ => (hc σ r).1, fun r hr => ?_, fun y hy => ?_⟩
  · rcases (hc s.opp r).2 with h1 | ⟨p, -, -, h1⟩
    · rw [cum_pushed, show ((w.atSide s.opp).map fun p => if |loc s.opp W t p.1| ≤ r then p.2 else 0) =
        (w.atSide s.opp).map fun _ => 0 from List.map_congr_left fun p hp =>
          ite_eq_right (not_le.2 (h1 p hp))]
      simp only [List.map_const', List.sum_replicate, smul_zero]
      unfold avoid
      linarith [hk.2]
    · rw [h1]
      exact h.opp _ (abs_nonneg _)
  · -- a mark seen in one word only
    have key : ∀ m : ℝ, 0 ≤ s.sign * m → loc s W t m = y →
        (∀ r, 0 ≤ r → r ≤ |m| → -2 < w.cum s r) → ∀ r, 0 ≤ r → r ≤ |y| → -2 < (pushed w W t).cum s r := by
      intro m hm hmy h3 r hr hry
      rcases (hc s r).2 with h1 | ⟨p, hp, h4, h1⟩
      · rw [cum_pushed, show ((w.atSide s).map fun p => if |loc s W t p.1| ≤ r then p.2 else 0) =
          (w.atSide s).map fun _ => 0 from List.map_congr_left fun p hp =>
            ite_eq_right (not_le.2 (h1 p hp))]
        simp
      · rw [h1]
        refine h3 _ (abs_nonneg _) ?_
        have hp0 := hall p hp
        by_contra hlt
        rw [abs_of_side hm, abs_of_side hp0, not_le] at hlt
        have hy' : 0 < s.sign * y := hy
        have hxm : s.sign * x < s.sign * m := by
          by_contra hn
          rw [(hl.iff m).2 (not_lt.1 hn)] at hmy
          rw [← hmy, mul_zero] at hy'
          exact lt_irrefl _ hy'
        have h5 := hd.mono (hl.pos.trans hxm) hlt (hl.beyond hd hxm) (hl.beyond hd (hxm.trans hlt))
        rw [← hd.loc_self (hl.pos.trans hxm) (hl.beyond hd hxm),
          ← hd.loc_self (hl.pos.trans (hxm.trans hlt)) (hl.beyond hd (hxm.trans hlt)), hmy,
          ← abs_of_side hy'.le, ← abs_of_side (loc_nonneg hd s p.1)] at h5
        linarith
    have hmem : ∀ {v : Word}, y ∈ (pushed v W t).sites s ↔ ∃ m ∈ v.sites s, loc s W t m = y := by
      intro v
      unfold Word.sites
      simp only [mem_ofPred_eq, atSide_pushed, List.mem_map, Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨b, m, b', h1, h2, h3⟩
        exact ⟨m, ⟨b', h1⟩, h2⟩
      · rintro ⟨m, ⟨b, h1⟩, h2⟩
        exact ⟨b, m, b, h1, h2, rfl⟩
    have hray : ∀ m : ℝ, 0 ≤ s.sign * m → loc s W t m = y → m ∈ s.ray := fun m hm hmy => by
      refine lt_of_le_of_ne hm fun e => ?_
      rw [(hl.iff m).2 (by rw [← e]; exact hl.pos.le)] at hmy
      have hy' : 0 < s.sign * y := hy
      rw [← hmy, mul_zero] at hy'
      exact lt_irrefl _ hy'
    by_cases h1 : y ∈ (pushed w W t).sites s ↔ y ∈ (pushed w' W t).sites s
    · exact Or.inl h1
    · refine Or.inr ?_
      rw [hmem, hmem] at h1
      by_cases h2 : ∃ m ∈ w.sites s, loc s W t m = y
      · have h3 : ¬ ∃ m ∈ w'.sites s, loc s W t m = y := fun h3 => h1 (iff_of_true h2 h3)
        obtain ⟨m, hm, hmy⟩ := h2
        obtain ⟨b, hb⟩ := hm
        have hm0 := mark_side h.ord hb
        refine key m hm0 hmy ?_
        rcases h.site m (hray m hm0 hmy) with h4 | h4
        · exact absurd ⟨m, h4.1 ⟨b, hb⟩, hmy⟩ h3
        · exact h4
      · obtain ⟨m, hm, hmy⟩ : ∃ m ∈ w'.sites s, loc s W t m = y := by
          by_contra h3
          exact h1 (iff_of_false h2 h3)
        obtain ⟨b, hb⟩ := hm
        have hm0 := mark_side h.ord' hb
        refine key m hm0 hmy ?_
        rcases h.site m (hray m hm0 hmy) with h4 | h4
        · exact absurd ⟨m, h4.2 ⟨b, hb⟩, hmy⟩ h2
        · exact h4

/-! ### Values -/

/-- The stages read off the same path of two related words. -/
theorem Rel.stages (h : Rel k s w w') (hk : ordinary k) (hF : AeFit k s) (hr : w.ready) :
    chordal k w = chordal k w' ∧ ∀ᵐ c ∂chordal k w, (rdr k w c).path = c ∧ (rdr k w' c).path = c ∧
      N8_3Fin.Same (rdr k w c) (rdr k w' c) ∧ ((rdr k w c).life ≠ ⊤ →
        Rel k s ((rdr k w c).reword w (rdr k w c).life.toNNReal)
          ((rdr k w' c).reword w' (rdr k w' c).life.toNNReal)) := by
  have hr' := h.ready_iff.1 hr
  have he := N14_1.chordal_eq_of_cum hk.1 h.ord h.ord' h.cum
  refine ⟨he, ?_⟩
  have key : ∀ {v : Word}, v.ready → (∀ r, 0 ≤ r → avoid k ≤ v.cum s.opp r) →
      ∀ᵐ c ∂chordal k v, (rdr k v c).path = c ∧ Facts v (rdr k v c) ∧ Fit s v (rdr k v c) := by
    intro v hv hv2
    obtain ⟨h1, h2, h3, -⟩ := rdr_spec hk hv
    have h4 := hF v hv hv2
    rw [← h2] at h4
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6 using ⟨h5.1, h5.2, h6⟩
  have h2 := key hr' h.symm.opp
  rw [← he] at h2
  filter_upwards [key hr h.opp, h2] with c hc hc'
  have hS := N8_3Fin.same_of_path hc.2.1 hc'.2.1 (hc.1.trans hc'.1.symm)
  refine ⟨hc.1, hc'.1, hS, fun hl => ?_⟩
  have hl' : (rdr k w' c).life ≠ ⊤ := hS.1 ▸ hl
  obtain ⟨x, Sa, wa, oa⟩ := hc.2.2.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨x', Sb, wb, ob⟩ := hc'.2.2.stop_at (lt_top_iff_ne_top.2 hl')
  have ed : (rdr k w' c).toDrive.realDriver = (rdr k w c).toDrive.realDriver := by
    unfold Drive.realDriver
    rw [hS.2.2]
  have o1 := oa h.ord
  have o2 := ob h.ord'
  rw [wa] at o1 ⊢
  rw [wb, ed, ← hS.1] at o2 ⊢
  exact h.act hk Sa.drv Sa.lnd o1 o2

theorem zip_congr {a b : Stage} (h : N8_3Fin.Same a b) (t : ℝ≥0) : a.zipChart t = b.zipChart t := by
  have ed : a.toDrive.realDriver = b.toDrive.realDriver := by
    unfold Drive.realDriver
    rw [h.2.2]
  unfold Stage.zipChart Stage.unzip
  rw [ed]

/-- **The values depend on the word through its cumulatives.** -/
theorem val_congr (hk : ordinary k) (hF : AeFit k s) (Φ : Curve → ℝ≥0∞) (n : ℕ) :
    ∀ {x x' : St}, x.1 = x'.1 → x.2.2 = x'.2.2 → Rel k s x.2.1 x'.2.1 →
      val k s Φ n x = val k s Φ n x' ∧ ∀ m, m + 1 = n → x.2.1.ready →
        (fun c => outS Φ (val k s Φ m) x (rdr k x.2.1 c)) =ᵐ[chordal k x.2.1]
          fun c => outS Φ (val k s Φ m) x' (rdr k x'.2.1 c) := by
  induction n with
  | zero => exact fun _ _ _ => ⟨rfl, fun m hm => absurd hm (by omega)⟩
  | succ n ih =>
    rintro ⟨P, w, F⟩ ⟨P', w', F'⟩ hP hF' hR
    simp only at hP hF' hR
    subst hP hF'
    have hae : w.ready → (fun c => outS Φ (val k s Φ n) (P, w, F) (rdr k w c)) =ᵐ[chordal k w]
        fun c => outS Φ (val k s Φ n) (P, w', F) (rdr k w' c) := by
      intro hr
      filter_upwards [(hR.stages hk hF hr).2] with c hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      unfold outS
      by_cases hl : (rdr k w c).life = ⊤
      · rw [ite_eq_left hl, ite_eq_left (h3.1 ▸ hl), h1, h2]
        rfl
      · rw [ite_eq_right hl, ite_eq_right (h3.1 ▸ hl)]
        refine (ih ?_ ?_ (h4 hl)).1
        · show arcOf _ _ = arcOf _ _
          rw [h1, h2]
          rfl
        · show bk _ = bk _
          rw [← h3.1, zip_congr h3]
    refine ⟨?_, fun m hm hr => ?_⟩
    · unfold val
      by_cases hr : w.ready
      · rw [ite_eq_left (show (P, w, F).2.1.ready from hr),
          ite_eq_left (show (P, w', F).2.1.ready from hR.ready_iff.1 hr)]
        show ∫⁻ c, _ ∂chordal k w = ∫⁻ c, _ ∂chordal k w'
        rw [← (hR.stages hk hF hr).1]
        exact lintegral_congr_ae (hae hr)
      · rw [ite_eq_right (show ¬ (P, w, F).2.1.ready from hr),
          ite_eq_right (show ¬ (P, w', F).2.1.ready from hR.ready_iff.not.1 hr)]
        have hs := hR.sit_eq hk hr
        show (if sit s w = ∅ then _ else _) = if sit s w' = ∅ then _ else _
        rw [← hs]
        split_ifs with hE
        · rfl
        · congr 1
          have hn : nxt s w = nxt s w' := by unfold nxt; rw [hs]
          unfold conS
          simp only
          rw [← hn, atNewRoot_congr hk.1 hR.ord hR.ord' hR.cum]
          rfl
    · obtain rfl : m = n := by omega
      exact hae hr

end IGBlueprint.Lib.N8_2Fin
