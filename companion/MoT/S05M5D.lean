import MoT.S05M5E
import MoT.S05M4D
import MoT.S05M4C
import MoT.S08LA
import MoT.S04L5
import MoT.S15O1C

/-!
# 5.M5, part D: almost every chain is good, and a good chain has at most one record

`Nice γ h`: the sizes of the field `h` follow all dilations, the gauge has exactly one radius, the left bank has positive length. For such a bead the normal form of part B is the bead in the gauge
(`nf_mk`). `Fit γ r`: all beads are nice, prefix sums finite, labels different. `ae_fit`: almost every decorated chain is fit; the facts about finite beads (5.M4b) and about the labels (4.C2a) are hypotheses here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

variable {γ : ℝ} {n : ℕ}

/-! ## One bead -/

/-- What is used of one field. -/
structure Nice (γ : ℝ) (h : HField) : Prop where
  len : ∀ a : ℝ, 0 < a → bankTotal γ (chg γ hWin (mulChart a) h) .left = bankTotal γ h .left
  ball : ∀ a : ℝ, 0 < a → ∀ x, qArea γ (chg γ hWin (mulChart a) h) (Metric.ball 0 x) = qArea γ h (Metric.ball 0 (a * x))
  tot : ∀ a : ℝ, 0 < a → qArea γ (chg γ hWin (mulChart a) h) univ = qArea γ h univ
  gauge : ∃ a : ℝ, 0 < a ∧ qArea γ h (Metric.ball 0 a) = goal γ h ∧ ∀ b, 0 < b → qArea γ h (Metric.ball 0 b) = goal γ h → b = a
  pos : 0 < bankTotal γ h .left

theorem Nice.goal_dil {h : HField} (H : Nice γ h) {a : ℝ} (ha : 0 < a) : goal γ (chg γ hWin (mulChart a) h) = goal γ h := by
  unfold goal; rw [H.tot a ha]

/-- The gauge holds exactly in the chart of the radius `rad`. -/
theorem Nice.gauged_dil {h : HField} (H : Nice γ h) {a : ℝ} (ha : 0 < a) : Anc.Gauged γ (chg γ hWin (mulChart a) h) ↔ a = rad γ h := by
  obtain ⟨b, hb, h1, h2⟩ := H.gauge
  rw [gauged_iff, H.goal_dil ha, H.ball a ha, mul_one, rad_eq hb h1 h2]
  exact ⟨h2 a ha, fun e => e ▸ h1⟩

theorem Nice.rad_dil {h : HField} (H : Nice γ h) {a : ℝ} (ha : 0 < a) : rad γ (chg γ hWin (mulChart a) h) = rad γ h / a := by
  obtain ⟨b, hb, h1, h2⟩ := H.gauge
  rw [rad_eq hb h1 h2]
  refine rad_eq (div_pos hb ha) ?_ fun c hc h3 => ?_
  · rw [H.goal_dil ha, H.ball a ha, mul_div_cancel₀ b ha.ne', h1]
  · rw [H.goal_dil ha, H.ball a ha] at h3
    rw [eq_div_iff ha.ne', mul_comm]; exact h2 _ (mul_pos ha hc) h3

/-- For a nice bead every chart leads to the same normal form. -/
theorem norm_act {p : Dec hWin n} (H : Nice γ p.1) (x : ℝ) : norm γ (act γ x p) = norm γ p := by
  have h0 := Real.exp_pos x
  have hr : rad γ (act γ x p).1 = rad γ p.1 / Real.exp x := H.rad_dil h0
  unfold norm
  rw [hr]
  unfold act
  rw [mulDec_mul γ (Complex.ofReal_ne_zero.2 h0.ne') (Complex.ofReal_ne_zero.2 (div_pos (rad_pos _) h0).ne') (conf_mul_half h0)
    (conf_mul_half (div_pos (rad_pos _) h0)), ← Complex.ofReal_mul, mul_div_cancel₀ _ h0.ne']

theorem nf_mk {p : Dec hWin n} (H : Nice γ p.1) : DBead.mk γ p ∈ Fine γ ∧ nf γ (DBead.mk γ p) = norm γ p := by
  have h1 : avg γ p = norm γ p := avg_eq (ae_of_all _ fun x => norm_act H x)
  have h2 : Even γ p := ae_of_all _ fun x => (norm_act H x).trans h1.symm
  have h3 : nf γ (DBead.mk γ p) = norm γ p := (ite_eq_left h2 : nf0 γ p = avg γ p).trans h1
  refine ⟨⟨h2, ?_⟩, h3⟩
  rw [h3]; exact (H.gauged_dil (rad_pos _)).2 rfl

/-- The length of the left bank of a decorated field. -/
def lft (γ : ℝ) (p : Dec hWin n) : ℝ≥0∞ := bankTotal γ p.1 .left

theorem ell_mk {p : Dec hWin n} (H : Nice γ p.1) : ell γ (DBead.mk γ p) = lft γ p := by
  unfold ell; rw [(nf_mk H).2]; exact H.len _ (rad_pos _)

/-! ## Chains -/

/-- All beads are nice, lengths positive, prefix sums finite, labels different. -/
def Fit (γ : ℝ) (r : RawChain (Dec hWin n)) : Prop := (∀ i : Occ r, Nice γ (ob r i).1) ∧ Tidy (lft γ) r

theorem Fit.neat {r : RawChain (Dec hWin n)} (H : Fit γ r) : beads γ r ∈ Neat γ n := by
  show (∀ i : Occ (r.map (DBead.mk γ)), ob (r.map (DBead.mk γ)) i ∈ Fine γ) ∧ Tidy (ell γ) (r.map (DBead.mk γ))
  refine ⟨fun i => ?_, tidy_map _ r (fun j => (ell_mk (H.1 j)).symm) H.2⟩
  obtain ⟨j, rfl⟩ := (occMap (DBead.mk γ) r).surjective i
  rw [ob_map]; exact (nf_mk (H.1 j)).1

theorem record_forget {s : RawChain (Dec hWin n)} (hs : Anc.IsRecord γ (forget s)) (i : Occ s) :
    Anc.Gauged γ (ob s i).1 ∧ ENNReal.ofReal (lab s i) = pre (lft γ) s i ∧ 0 ≤ lab s i ∧ First (lft γ) s i i := by
  let e : Occ s ≃ Occ (forget s) := occMap Prod.fst s
  have hL : ∀ j, lft γ (ob s j) = (fun h => bankTotal γ h .left) (ob (forget s) (e j)) := fun j =>
    congrArg (fun h => bankTotal γ h .left) (ob_map Prod.fst s j).symm
  have hl : ∀ j, lab (forget s) j = lab s j := lab_map Prod.fst s
  have hlt : ∀ i j : Occ s, lab s i < lab s j ↔ lab (forget s) (e i) < lab (forget s) (e j) := fun i j => by
    rw [hl, hl]; exact Iff.rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs i (e i).2
  have f1 : fieldAt (forget s) i = (ob s i).1 := (fieldAt_occ (forget s) (e i)).trans (ob_map Prod.fst s i)
  have f2 : ∀ m, Anc.Holds γ (forget s) i m ↔ Hit (lft γ) s i m := fun m =>
    (holds_iff γ (forget s) (e i) m).trans (hit_iso e hL hlt i m).symm
  rw [f1] at h1
  rw [hl] at h2 h3
  refine ⟨h1, h2.trans ?_, h3, i.2, (f2 _).1 h4, fun m hm h => h5 m hm ((f2 m).2 h)⟩
  rw [prefixLen_eq]; exact (pre_iso e hL hlt i).symm

/-- **A fit chain has at most one record**: it is given by a formula. -/
theorem record_eq {r s : RawChain (Dec hWin n)} (H : Fit γ r) (h : beads γ s = beads γ r) (hs : Anc.IsRecord γ (forget s)) :
    s = recd (lft γ) (norm γ) r := by
  obtain ⟨e, h1, h2⟩ : ∃ e : Occ s ≃ Occ r, (∀ j, DBead.mk γ (ob s j) = DBead.mk γ (ob r (e j))) ∧
      ∀ i j : Occ s, lab s i < lab s j ↔ lab r (e i) < lab r (e j) := by
    obtain ⟨e, h1, h2⟩ := exists_iso (Quotient.exact h : SameChain (s.map (DBead.mk γ)) (r.map (DBead.mk γ)))
    refine ⟨((occMap _ s).trans e).trans (occMap _ r).symm, fun j => ?_, fun i j => ?_⟩
    · have := h1 (occMap _ s j)
      rw [ob_map] at this
      rw [this, ← ob_map (DBead.mk γ) r]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    · have h3 := h2 (occMap _ s i) (occMap _ s j)
      rw [lab_map, lab_map, lab_map, lab_map] at h3
      exact h3
  have key : ∀ j, ∃ a : ℝ, 0 < a ∧ ob s j = mulDec γ (a : ℂ) (ob r (e j)) := fun j => by
    obtain ⟨x, hx⟩ := mk_eq_act (h1 j).symm
    exact ⟨_, Real.exp_pos x, hx⟩
  have hL : ∀ j, lft γ (ob s j) = lft γ (ob r (e j)) := fun j => by
    obtain ⟨a, ha, hx⟩ := key j
    rw [hx]; exact (H.1 (e j)).len a ha
  have hf : ∀ j : Occ s, First (lft γ) r j (e j) := fun j => (first_iso e hL h2 j j).1 (record_forget hs j).2.2.2
  funext m
  by_cases hm : (s m).isSome
  · obtain ⟨g1, g2, g3, -⟩ := record_forget hs ⟨m, hm⟩
    have hu : ∃! i, First (lft γ) r m i := ⟨_, hf ⟨m, hm⟩, fun j hj => first_unique H.2 hj (hf ⟨m, hm⟩)⟩
    rw [recd_eq hu (hf ⟨m, hm⟩), show s m = _ from eq_some s ⟨m, hm⟩]
    obtain ⟨a, ha, hx⟩ := key ⟨m, hm⟩
    rw [hx] at g1
    have ha' : a = rad γ (ob r (e ⟨m, hm⟩)).1 := ((H.1 _).gauged_dil ha).1 g1
    rw [hx, ← pre_iso e hL h2, ← g2, ENNReal.toReal_ofReal g3, ha']; rfl
  · have hn : ¬ ∃! i, First (lft γ) r m i := by
      rintro ⟨i, hi, -⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi.1⟩
      have h3 := hf j
      rw [hj] at h3
      exact hm (first_index hi h3 ▸ j.2)
    unfold recd
    rw [dite_eq_right hn, Option.not_isSome_iff_eq_none.1 hm]

/-! ## Almost every field is nice -/

theorem total_dil (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankTotal γ (chg γ hWin (mulChart a) h) s = bankTotal γ h s := by
  have key : ∀ (k : HField) (b : ℝ), 0 < b → bankTotal γ k s = ⨆ m : ℕ, bankLen γ k s (Ioc 0 (b * m)) := fun k b hb => by
    have hm : Monotone fun m : ℕ => Ioc (0 : ℝ) (b * m) := fun i j hij => Ioc_subset_Ioc_right (by gcongr)
    have e : ⋃ m : ℕ, Ioc (0 : ℝ) (b * m) = Ioi 0 := by
      ext x
      simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      refine ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_ge (x / b)
      exact ⟨m, h, by rwa [div_le_iff₀' hb] at hm⟩
    rw [← hm.measure_iUnion, e]
    unfold bankTotal bankLen
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply measurableSet_Ioi, inter_self]
  rw [key _ 1 one_pos, key h a ha]
  refine iSup_congr fun m => ?_
  rw [S05M4.len_dil hγ H ha, one_mul]

theorem nice_of (hγ : γ ∈ Ioo 0 2) {h : HField} (HA : Sk03.AreaGood γ h) (HE : Sk03.EdgeGood γ {0}ᶜ h)
    (hg : ∃! a : ℝ, 0 < a ∧ qArea γ h (Metric.ball 0 a) = goal γ h) (hp : 0 < bankTotal γ h .left) : Nice γ h where
  len a ha := total_dil hγ HE ha .left
  ball a ha := (S05M4.half_dil hγ HA ha).1
  tot a ha := (S05M4.half_dil hγ HA ha).2
  gauge := by obtain ⟨a, ⟨h1, h2⟩, h3⟩ := hg; exact ⟨a, h1, h2, fun b hb e => h3 b ⟨hb, e⟩⟩
  pos := hp

theorem ae_thick (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ h ∂thickField γ W, Nice γ h := by
  obtain ⟨c1, c2⟩ := (S03S2.fields hγ).2.2.2.2.2.1 W hW
  filter_upwards [S08L.good_area hγ c1, S08L.good_edge hγ S08L.flat_zero c2, (S04L5.two_ends hγ).1 W hW] with h h1 h2 h3
  have ht : qArea γ h univ = ⊤ := top_le_iff.1 (le_of_tendsto' h3.1.top fun x => measure_mono (subset_univ _))
  have hg : goal γ h = 1 := by unfold goal; rw [ht]; exact ite_eq_right (lt_irrefl _)
  refine nice_of hγ h1 h2 ?_ ?_
  · rw [hg]
    obtain ⟨x, hx⟩ := S05M4.root_grows h3.1 one_pos ENNReal.one_lt_top
    exact hx.existsUnique
  · have h4 : bankLen γ h .left (Ioc 0 (1 / 2)) < bankLen γ h .left (Ioc 0 1) :=
      (h3.2 .left).mono (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0) (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num)
    exact (zero_le.trans_lt h4).trans_le (measure_mono (subset_univ _))

theorem ae_bead (HB : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (c : ℝ) (hc : 0 < c),
    AEMeasurable (MoT.Anc.halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ Anc.Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ MoT.Anc.Gauged γ (MoT.Anc.halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → MoT.Anc.halfChart γ (chg γ hWin (mulChart s) h) = MoT.Anc.halfChart γ h)) (HC : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (Min.min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤)) (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ h ∂beadMeasure γ c, Nice γ h := by
  obtain ⟨c1, c2⟩ := (S03S2.fields hγ).2.2.2.2.2.2.1 c hc
  filter_upwards [S08L.good_area hγ c1, S08L.good_edge hγ S08L.flat_zero c2, (HB hγ c hc).2, ((HC hγ).2.1 c hc).1] with h h1 h2 h3 h4
  refine nice_of hγ h1 h2 ?_ (h4.2.2 .left).1
  have hg : goal γ h = qArea γ h univ / 2 := ite_eq_left h4.2.1
  rw [hg]
  simpa only [S05M4.size_area] using h3.1

/-! ## Almost every chain is fit -/

/-- The same for a labelled collection of fields. -/
def Fit0 (γ : ℝ) (r : RawChain HField) : Prop := (∀ i : Occ r, Nice γ (ob r i)) ∧ Tidy (fun h => bankTotal γ h .left) r

theorem fit_of_forget {r : RawChain (Dec hWin n)} (H : Fit0 γ (forget r)) : Fit γ r := by
  let e : Occ r ≃ Occ (forget r) := occMap Prod.fst r
  have he : ∀ j, ob (forget r) (e j) = (ob r j).1 := ob_map Prod.fst r
  have hl : ∀ j, lab (forget r) j = lab r j := lab_map Prod.fst r
  refine ⟨fun i => he i ▸ H.1 (e i), tidy_iso e.symm (fun j => ?_) (fun i j => ?_) H.2⟩
  · obtain ⟨k, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply, he]; rfl
  · rw [hl, hl]; exact Iff.rfl

theorem ae_fit0 (HB : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (c : ℝ) (hc : 0 < c),
    AEMeasurable (MoT.Anc.halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ Anc.Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ MoT.Anc.Gauged γ (MoT.Anc.halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → MoT.Anc.halfChart γ (chg γ hWin (mulChart s) h) = MoT.Anc.halfChart γ h)) (HC : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (Min.min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤)) (HL : (∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g : Anc.Gauge, 0 < g.total γ (fieldAt r i) ∧ g.total γ (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g : Anc.Gauge, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then g.total γ (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then g.total γ (fieldAt r i) else 0) = ⊤)) (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    ∀ᵐ r ∂rawWedge γ W, Fit0 γ r := by
  unfold rawWedge
  split_ifs with h
  · -- one bead: its field is read off by a measurable map
    let g : RawChain HField → HField := fun r => (r 0).elim 0 Prod.snd
    have hg : Measurable g := (S04J0.measurable_elim 0 measurable_snd).comp (measurable_pi_apply 0)
    have h1 : ((thickField γ W).map RawChain.single).map g = thickField γ W := by
      rw [Measure.map_map hg RawChain.measurable_single]
      exact Measure.map_id
    have h2 : ∀ᵐ r ∂(thickField γ W).map RawChain.single, Nice γ (g r) := by
      refine ae_of_ae_map hg.aemeasurable ?_
      rw [h1]; exact ae_thick hγ h
    have h3 : ∀ᵐ r ∂(thickField γ W).map RawChain.single, ∀ i, i ≠ 0 → ¬ (r i).isSome := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : i = 0
      · exact ae_of_all _ fun _ h => absurd hi h
      refine (ae_map_iff RawChain.measurable_single.aemeasurable ?_).2 (ae_of_all _ fun x _ => by simp [RawChain.single, hi])
      simp only [ne_eq, hi, not_false_eq_true, forall_true_left]
      exact (measurableSet_occ i).compl
    filter_upwards [h2, h3] with r a1 a2
    have b0 : ∀ i : Occ r, (i : ℕ) = 0 := fun i => by_contra fun hi => a2 i hi i.2
    have b1 : ∀ i : Occ r, ob r i = g r := fun i => by
      have := eq_some r i
      rw [b0 i] at this
      show _ = (r 0).elim 0 Prod.snd
      rw [this]; rfl
    refine ⟨fun i => b1 i ▸ a1, ⟨fun i => b1 i ▸ a1.pos, fun i => ?_, fun i j _ => Subtype.ext ((b0 i).trans (b0 j).symm)⟩⟩
    rw [pre_occ]
    have : ∀ j : Occ r, (if lab r j < lab r i then bankTotal γ (ob r j) .left else 0) = 0 := fun j => by rw [b0 i, b0 j]; simp
    simp only [this, tsum_zero, ENNReal.zero_lt_top]
  · have hW' := not_le.1 h
    filter_upwards [HL hγ hW hW', S08L.ae_thin hγ hW' fun c hc => ae_bead HB HC hγ hc] with r h1 h2
    obtain ⟨-, a2, -, a4⟩ := h1
    have hN : ∀ i : Occ r, Nice γ (ob r i) := fun i => h2 i _ _ (eq_some r i)
    refine ⟨hN, ⟨fun i => (hN i).pos, fun i => ?_, fun i j hij => Subtype.ext (a2 i j i.2 j.2 hij)⟩⟩
    refine lt_of_le_of_lt ?_ ((a4 (.len .left)).1 (lab r i))
    rw [← prefixLen_eq]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : (r j).isSome ∧ lab r j < lab r i
    · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.le⟩]; exact le_rfl
    · rw [ite_eq_right hj]; exact zero_le

theorem ae_fit (HB : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (c : ℝ) (hc : 0 < c),
    AEMeasurable (MoT.Anc.halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ Anc.Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ MoT.Anc.Gauged γ (MoT.Anc.halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → MoT.Anc.halfChart γ (chg γ hWin (mulChart s) h) = MoT.Anc.halfChart γ h)) (HC : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (Min.min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤)) (HL : (∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g : Anc.Gauge, 0 < g.total γ (fieldAt r i) ∧ g.total γ (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g : Anc.Gauge, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then g.total γ (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then g.total γ (fieldAt r i) else 0) = ⊤)) (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W)
    (μ : Measure (Fin n → Curve)) : ∀ᵐ r ∂rawDecorated γ W μ, Fit γ r := by
  have hf : Measurable (forget : RawChain (Dec hWin n) → RawChain HField) := RawChain.measurable_map measurable_fst
  have e : (rawDecorated γ W μ).map forget = rawWedge γ W := by
    unfold rawDecorated
    rw [Measure.map_map hf S15O1.measurable_attach]
    have h1 : (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst := by
      funext ⟨r, c⟩; funext i; simp [forget, attach, RawChain.map, Function.comp_def]
    rw [h1, Measure.map_fst_prod, measure_univ, one_smul]
  have h := ae_fit0 HB HC HL hγ hW
  rw [← e] at h
  exact (ae_of_ae_map hf.aemeasurable h).mono fun r hr => fit_of_forget hr

end MoT.S05M5
