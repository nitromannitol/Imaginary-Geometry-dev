import IGBlueprint.Lib.N72_4FinPrbJoi
import IGBlueprint.Lib.N72_4FinMrgTur

/-!
# Node 72.4: `ProbeStep` from `Merge`

`graph_b`: from one probe the ordinary graph `adjacent h 0` from all landings near an accumulation, with the same end. `dense_one`: the statement for one wall and
one cell. `u3_of`: `ProbeStep` from `Merge` and the fact `Rst` on the restarts of the flat word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec hK0)

/-- **The graph from the landings near `t`**, from one probe which joins the wall. -/
theorem Prb.graph_b {k h : ℝ} {T : TestFamily} {c : ℝ} {A : Curve} {t z R : ℝ} {f : Fld (hb z R)} {C : Curve} {G : HField} {B : Curve} {v b c₁ c₂ : ℝ} {θ : ℝ → ℝ}
    (hJ : Prb.Jn k h T c A t z R f C G B v b c₁ c₂ θ) (hR : 0 < R) {x : ℝ} (hx : A.run t = realPt x) (hxz : x < z) :
    ∃ r ∈ Ioo t 1, ∃ e < t, ∀ a a' y, e < a → a < a' → a' < t → A.run a' = realPt y → y < z → (∀ r ∈ Ioo a a', A.run r ∈ half) →
      Rg k T f (.adjacent h 0) (A.part a' r) fun _ _ _ _ => True := by
  have hM := hJ.mv
  have mt : t ∈ Icc v b := ⟨hJ.vt.le, hJ.tb.le⟩
  have mv : v ∈ Icc v b := ⟨le_rfl, (hJ.vt.trans hJ.tb).le⟩
  have mb : b ∈ Icc v b := ⟨(hJ.vt.trans hJ.tb).le, le_rfl⟩
  set τ := θ t with hτ
  have h1 : c₁ < τ := hM.left ▸ hM.mono mv mt hJ.vt
  have h2 : τ < c₂ := hM.right ▸ hM.mono mt mb hJ.tb
  have hτ0 : 0 < τ := hM.pos.trans h1
  have hτ1 : τ < 1 := h2.trans hM.lt
  have hsm : (C.part 0 τ).trace ⊆ pt '' Metric.ball 0 (R/c) := by
    refine Subset.trans ?_ hJ.small
    rw [N60_4Fin.part_tr C le_rfl hτ0.le hτ1.le, N60_4Fin.part_tr C le_rfl (hτ0.trans h2).le hM.lt.le]
    exact image_mono (Icc_subset_Icc le_rfl h2.le)
  obtain ⟨η, hη, hη1, hL⟩ := hJ.good.fine.land z R f hR hJ.field τ ⟨hτ0, hτ1⟩
    ⟨x - z, by linarith, Prb.tr_real ((hM.run t mt).trans hx)⟩ hsm
  obtain ⟨r, hr, er⟩ := hM.surj (show min (τ + η) c₂ ∈ Icc c₁ c₂ from ⟨le_min (by linarith) hJ.lt.le, min_le_right _ _⟩)
  obtain ⟨e, he, ee⟩ := hM.surj (show max (τ - η) c₁ ∈ Icc c₁ c₂ from ⟨le_max_right _ _, max_le (by linarith) hJ.lt.le⟩)
  have htr : t < r := (hM.mono.lt_iff_lt mt hr).1 (by rw [er]; exact lt_min (by linarith) h2)
  have het : e < t := (hM.mono.lt_iff_lt he mt).1 (by rw [ee]; exact max_lt (by linarith) h1)
  refine ⟨r, ⟨htr, hr.2.trans_lt hJ.b1⟩, e, het, fun a a' y hea haa hat ha' hyz ho => ?_⟩
  have ma : a ∈ Icc v b := ⟨he.1.trans hea.le, (haa.trans hat).le.trans hJ.tb.le⟩
  have ma' : a' ∈ Icc v b := ⟨ma.1.trans haa.le, hat.le.trans hJ.tb.le⟩
  have k1 : θ a < θ a' := hM.mono ma ma' haa
  have k2 : θ a' < τ := hM.mono ma' mt hat
  have k3 : τ - η < θ a' := (le_max_left _ _).trans_lt (ee ▸ hM.mono he ma' (hea.trans haa))
  have k4 : θ a' < θ r := hM.mono ma' hr (hat.trans htr)
  have k0 : 0 < θ a := hM.pos.trans_le (hM.mem ma).1
  have k5 : θ r ≤ τ + η := er ▸ min_le_left _ _
  have hland : LandsNeg C (θ a') := by
    refine ⟨⟨y - z, by linarith, Prb.tr_real ((hM.run a' ma').trans ha')⟩, θ a, ⟨k0.le, k1⟩, fun q hq => ?_⟩
    obtain ⟨q', hq', rfl⟩ := hM.surj ⟨(hM.mem ma).1.trans hq.1.le, hq.2.le.trans (hM.mem ma').2⟩
    refine Prb.tr_half (z := z) ?_
    rw [hM.run q' hq']
    exact ho q' ⟨(hM.mono.lt_iff_lt ma hq').1 hq.1, (hM.mono.lt_iff_lt hq' ma').1 hq.2⟩
  have hRg := hL (θ a') ⟨k3, k2.le⟩ hland
  have hFc : Continuous (translate (z : ℂ)) := N5_2.continuous_translate _
  have hFi : Function.Injective (translate (z : ℂ)) := N5_2L.translate_injective _
  obtain ⟨φ, p1, p2, -, p4⟩ := Prb.clk_map hJ.good.goes.simple hFc hFi
  have hD := Prb.map_simple hJ.good.goes.simple hFc hFi
  have i1 : θ a' ∈ Icc (0:ℝ) 1 := ⟨(k0.trans k1).le, (k2.trans hτ1).le⟩
  have i2 : θ r ∈ Icc (0:ℝ) 1 := ⟨i1.1.trans k4.le, k5.trans hη1.le⟩
  have i3 : τ + η ∈ Icc (0:ℝ) 1 := ⟨by linarith, hη1.le⟩
  rw [← p4 _ _ i1.1 (k4.le.trans k5) i3.2] at hRg
  have := Prb.rg_short hD (p2.maps i1).1 (p1 i1 i2 k4) (p2.mono i2 i3 k5) (p2.maps i3).2 hRg
  rwa [p4 _ _ i1.1 k4.le i2.2, hM.part a' ma' r hr (hat.trans htr)] at this

/-- **One wall and one cell.** -/
theorem Prb.dense_one {p : ConeProfile} {u : DiskPair} {d : ConeCollision} (hF : Fit p) (hd : Fut p u d) {s : Side} {j : ℕ} (hj : 1 ≤ j) (hg : 0 < gap p s j)
    {T T' : TestFamily} {c : ℝ} (hc : 1 < c) {zz : ℕ → ℝ} (hQ : ∀ q : ℚ, ∃ i, zz i = q)
    (hT' : ∀ v : Curve × HField, (Word.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2)), v) ∈ T' →
      Prb.Good (dual p.K) (gap p s j / lam (dual p.K) - 2) T c v.1 v.2)
    (hm : ∀ t ∈ d.trueVisits s j, ∀ ε > 0, ∃ δ > 0, ∀ i, zz i ∈ Ioo (d.reading s t) (d.reading s t + δ) →
      realPt (zz i) ∉ (d.walls s).trace → ∃ C G,
        Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) T' (zz i) (rad (zz i)) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G ∧
          Joins (C.map (translate (zz i))) (d.walls s) (d.reading s t) ε t)
    {t : ℝ} (ht : t ∈ d.trueVisits s j) (hcl : t ∈ closure (d.trueVisits s j ∩ Iio t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧ a ∈ d.trueVisits s j ∧ b ∈ d.trueVisits s j ∧
      ((d.walls s).part a b).openTrace ⊆ half ∧ d.reading s b < d.reading s a ∧
      (∃ r ∈ Ioo t 1, recordGraph d p T s (.adjacent (gap p s j / lam (dual p.K) - 2) 0) ((d.walls s).part b r) (fun _ _ _ => True)) ∧
      ∀ i, zz i ∈ Ioo (d.reading s b) (d.reading s a) → ∃ (B : Curve), ∃ v ∈ Ioo a b, ∃ r ∈ Ioo t 1,
        B.start = realPt (zz i) ∧ B.finish = (d.walls s).run v ∧ B.trace ⊆ closure half ∧
        recordGraph d p T s (.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2)))
          (B.join ((d.walls s).part v r)) (fun _ _ _ => True) := by
  set h := gap p s j / lam (dual p.K) - 2 with hh
  set A := d.walls s with hAd
  obtain ⟨hs, hA, -⟩ := hd.root.walls s
  have hAh := wall_sub hd s
  obtain ⟨q, hq, hqe⟩ := wall_end hd s
  -- the wall does not run along the line
  have hn : ∀ c < t, ∃ q ∈ Ioo c t, q ∉ d.trueVisits s j := by
    refine Prb.not_run hd hj hg (fun t' ht' => ?_) ht
    obtain ⟨δ, hδ, h1⟩ := hm t' ht' 1 one_pos
    refine ⟨δ, hδ, fun y hy hoff => ?_⟩
    obtain ⟨i, hi⟩ := hQ y
    obtain ⟨C, G, hP, hJ⟩ := h1 i (hi ▸ hy) (hi ▸ hoff)
    rw [hi] at hJ
    exact Prb.run_off (hT' (C, G) hP.mem) hJ
  -- the small disc
  set x := d.reading s t with hx
  have hcx : x ∈ Ioo ((j:ℝ) - 1) (j + d.foot) := Prb.cell ht
  set m := (j + d.foot - x)/2 with hmd
  have hm0 : 0 < m := by rw [hmd]; linarith [hcx.2]
  set ρ := min (x - (j - 1)) m / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (lt_min (by linarith [hcx.1]) hm0)
  have hc0 : 0 < c := one_pos.trans hc
  set ε' := ρ / c / 2 with hε'
  have hε0 : 0 < ε' := half_pos (div_pos hρ0 hc0)
  obtain ⟨δ, hδ, h1⟩ := hm t ht ε' hε0
  set δ₁ := min δ (min m ε') with hδ₁
  have hδ0 : 0 < δ₁ := lt_min hδ (lt_min hm0 hε0)
  have hrad : ∀ y ∈ Ioo x (x + δ₁), ρ ≤ rad y := fun y hy =>
    Prb.rad_low hd.root.foot.2 hcx ⟨hy.1, hy.2.trans_le (by linarith [(min_le_right δ (min m ε')).trans (min_le_left m ε')])⟩
  have key : ∀ i, zz i ∈ Ioo x (x + δ₁) → realPt (zz i) ∉ A.trace → ∃ C G B v b c₁ c₂ θ,
      Prb.Jn (dual p.K) h T c A t (zz i) (rad (zz i)) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G B v b c₁ c₂ θ := fun i hi hoff => by
    obtain ⟨C, G, hP, hJ⟩ := h1 i ⟨hi.1, hi.2.trans_le (by linarith [min_le_left δ (min m ε')])⟩ hoff
    have h2 : 2*ε' ≤ rad (zz i) / c := by
      rw [hε', mul_div_cancel₀ _ two_ne_zero]; exact div_le_div_of_nonneg_right (hrad _ hi) hc0.le
    exact ⟨C, G, Prb.joined hT' hA (by
      rw [abs_lt]; exact ⟨by linarith [hi.1], by linarith [hi.2, (min_le_right δ (min m ε')).trans (min_le_right m ε')]⟩) h2 hP hJ⟩
  have pull : ∀ (y : ℝ) (W : Word) (B : Curve), Rg (dual p.K) T (shift (dfl p (u.1.W 0) u.2 s (hb y (rad y))) (period (dual p.K))) W B (fun _ _ _ _ => True) →
      recordGraph d p T s W B fun _ _ _ => True := fun y W B hR => by
    replace hR := Mg.rg_turn (n := 1) (by rwa [Int.cast_one, one_mul])
    rw [← hd.W, ← hd.field] at hR
    exact pullStep d p T s W B _ (fun _ _ _ => True) (hb_H _ _) (raw_hb (Prb.rad_half y)) hF hR
  -- the graph from the landings
  obtain ⟨y₀, hy₀, hoff₀⟩ := Prb.off_right hd hj hg ht hn hδ0
  obtain ⟨i₀, hi₀⟩ := hQ y₀
  rw [← hi₀] at hy₀ hoff₀
  obtain ⟨C₀, G₀, B₀, v₀, b₀, c₁, c₂, θ₀, hJ₀⟩ := key i₀ hy₀ hoff₀
  obtain ⟨r, hr, e, het, hland⟩ := Prb.graph_b hJ₀ (hρ0.trans_le (hrad _ hy₀)) (visit_real ht) hy₀.1
  -- the excursion
  obtain ⟨e₁, he₁, hnear⟩ := Prb.read_near ht (sub_pos.2 hy₀.1)
  obtain ⟨a, b, h2, hab, hbt, ha, hb, ho⟩ := Prb.exc hd hj hg ht hn hcl (max_lt (sub_lt_self t hε) (max_lt het he₁))
  have h3 : e < a := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h2
  have h4 : e₁ < a := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h2
  have hra : d.reading s a < zz i₀ := by have := (abs_lt.1 (hnear a ⟨h4, (hab.trans hbt).le⟩)).2; linarith
  have hba := anti hd s hj ha hb hab
  have hxb := anti hd s hj hb ht hbt
  refine ⟨a, b, (le_max_left _ _).trans_lt h2, hab, hbt, ha, hb, ?_, hba, ⟨r, hr, pull _ _ _ (hland a b _ h3 hab hbt (visit_real hb) (hba.trans hra) ho)⟩, fun i hi => ?_⟩
  · rw [N15_1.openTrace_part' hA ha.1.1.le hab hb.1.2.le]
    rintro _ ⟨r, hr, rfl⟩; exact ho r hr
  have hzi : zz i ∈ Ioo x (x + δ₁) := ⟨hxb.trans hi.1, (hi.2.trans hra).trans hy₀.2⟩
  obtain ⟨C, G, B, v, b', c₁', c₂', θ, hJ⟩ := key i hzi (Prb.off_btw hd hj hg ha hb ho hi)
  refine ⟨B, v, hJ.on hs hA hAh hqe ha.1.1 hab hb.1.2 (visit_real ha) (visit_real hb) ho (hq.trans_lt (visit_pos hj hb)) hi.1 hi.2, b', ⟨hJ.tb, hJ.b1⟩, hJ.start,
    hJ.finish, hJ.sub, pull (zz i) _ _ ?_⟩
  rw [← hJ.whole]
  exact hJ.good.fine.start (zz i) _ _ (hρ0.trans_le (hrad _ hzi)) hJ.field c₂' ⟨hJ.mv.pos.trans hJ.lt, hJ.mv.lt⟩ hJ.small

/-- **`ProbeStep` from `Merge`** and the fact on the restarts of the flat word. -/
theorem u3_of (hR : Rst) (hM : Merge) : ProbeStep := by
  intro p hF w T hT z _
  obtain ⟨c, hc, hfine⟩ := hR
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ ⊕ ℚ)
  set zz : ℕ → ℝ := fun n => Sum.elim z (fun q : ℚ => (q:ℝ)) (e n) with hzz
  have hQ : ∀ q : ℚ, ∃ i, zz i = q := fun q => by obtain ⟨i, hi⟩ := he (.inr q); exact ⟨i, by simp only [hzz, hi, Sum.elim_inr]⟩
  have hZ : ∀ n, ∃ i, zz i = z n := fun n => by obtain ⟨i, hi⟩ := he (.inl n); exact ⟨i, by simp only [hzz, hi, Sum.elim_inl]⟩
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have hall : ∀ (s : Side) (j : ℕ), ∀ᵐ u ∂one p w, ∀ d, Fut p u d → 1 ≤ j → 0 < gap p s j → ∀ t ∈ d.trueVisits s j, t ∈ closure (d.trueVisits s j ∩ Iio t) →
      ∀ ε > 0, ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧ a ∈ d.trueVisits s j ∧ b ∈ d.trueVisits s j ∧
        ((d.walls s).part a b).openTrace ⊆ half ∧ d.reading s b < d.reading s a ∧
        (∃ r ∈ Ioo t 1, recordGraph d p T s (.adjacent (gap p s j / lam (dual p.K) - 2) 0) ((d.walls s).part b r) (fun _ _ _ => True)) ∧
        ∀ i, zz i ∈ Ioo (d.reading s b) (d.reading s a) → ∃ (B : Curve), ∃ v ∈ Ioo a b, ∃ r ∈ Ioo t 1,
          B.start = realPt (zz i) ∧ B.finish = (d.walls s).run v ∧ B.trace ⊆ closure half ∧
          recordGraph d p T s (.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2)))
            (B.join ((d.walls s).part v r)) (fun _ _ _ => True) := by
    intro s j
    set h := gap p s j / lam (dual p.K) - 2 with hh
    have hT' : ∃ T', Full (dual p.K) T' ∧ ((Word.adjacent h (-2-h)).ready → ∀ v : Curve × HField, (Word.adjacent h (-2-h), v) ∈ T' →
        Prb.Good (dual p.K) h T c v.1 v.2) := by
      by_cases hr : (Word.adjacent h (-2-h)).ready
      · obtain ⟨T', h1, h2⟩ := Lnd.full_one (Prb.ae_good (flow hF) hr (hfine _ h T (flow hF) hr hT))
        exact ⟨T', h1, fun _ => h2⟩
      · exact ⟨univ, ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩, fun a => absurd a hr⟩
    obtain ⟨T', h1, h2⟩ := hT'
    filter_upwards [hM p hF w zz T' h1] with u hu d hd hj hg t ht hcl ε hε
    by_cases hr : (Word.adjacent h (-2-h)).ready
    · exact Prb.dense_one hF hd hj hg hc hQ (h2 hr) (fun t ht => hu d hd s j t hj hg ht) ht hcl hε
    · exact Prb.dense_one hF hd hj hg hc (T' := ∅) hQ (fun v hv => absurd hv (notMem_empty _)) (fun t ht ε hε => by
        obtain ⟨δ, hδ, h3⟩ := hu d hd s j t hj hg ht ε hε
        exact ⟨δ, hδ, fun i hi ho => by obtain ⟨C, G, hP, -⟩ := h3 i hi ho; exact absurd hP.ready hr⟩) ht hcl hε
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun j => hall s j] with u hu d hd s j hj hg t ht hcl
  intro h ε hε
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hu s j d hd hj hg t ht hcl ε hε
  refine ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8, fun n hn => ?_⟩
  obtain ⟨i, hi⟩ := hZ n
  rw [← hi] at hn ⊢
  exact h9 i hn

end IGBlueprint.Lib.N72_4Fin
