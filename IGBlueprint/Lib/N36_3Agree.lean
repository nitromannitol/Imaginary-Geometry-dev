import IGBlueprint.Lib.N36_3Dom

/-!
# Node 36.3: probe agreement

If the branches of any two probes agree, up to a time change and with the same gap ends, while
the second probe stays in the component of the first (`PairAgree`), then the turns of two dense
seed lists give the same stems and arcs (`turn_transfer`), so completions transfer
(`probes_agree`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable (K : ℝ) (w : Word) (i : ℕ) (h : HField)

/-- The branch of the probe `u`, in the half plane. -/
def pos (u : ℂ) (s : ℝ≥0) : Sph := diskToHalf u (pt ((radialTarget K w u h).tip s))

/-- While `v` stays in the component of `u`, the branch of `v` is a time change of that of `u`,
with the same gap ends. -/
def PairAgree (u v : ℂ) : Prop :=
  ∀ t : ℝ≥0, pt v ∈ connectedComponentIn (half \ pos K w h u '' Icc 0 t) (pt u) →
    ∃ σ : ℝ≥0 → ℝ≥0, ContinuousOn σ (Icc 0 t) ∧ MonotoneOn σ (Icc 0 t) ∧ σ 0 = 0 ∧
      ∀ s ≤ t, pos K w h u s = pos K w h v (σ s) ∧
        (gapAt (radialTarget K w u h) i s = 0 ↔ gapAt (radialTarget K w v h) i (σ s) = 0) ∧
        (gapAt (radialTarget K w u h) i s = fullTurn ↔
          gapAt (radialTarget K w v h) i (σ s) = fullTurn) ∧
        (gapAt (radialTarget K w u h) i s ∈ Ioo 0 fullTurn ↔
          gapAt (radialTarget K w v h) i (σ s) ∈ Ioo 0 fullTurn)

theorem pairAgree_self (u : ℂ) : PairAgree K w i h u u := fun _ _ =>
  ⟨id, continuousOn_id, monotoneOn_id, rfl, fun _ _ => ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem ofFun_timeChange {f g : ℝ≥0 → Sph} (hg : Continuous g) {σ : ℝ≥0 → ℝ≥0} {t : ℝ≥0}
    (hσc : ContinuousOn σ (Icc 0 t)) (hσm : MonotoneOn σ (Icc 0 t))
    (he : ∀ s ≤ t, f s = g (σ s)) {a b : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) :
    Curve.ofFun (fun x => g (σ a + (σ b - σ a) * x.toNNReal)) =
      Curve.ofFun (fun x => f (a + (b - a) * x.toNNReal)) := by
  have hq : ∀ x ∈ I, a + (b - a) * x.toNNReal ∈ Icc a b := fun x hx => by
    refine ⟨le_self_add, ?_⟩
    calc a + (b - a) * x.toNNReal ≤ a + (b - a) * 1 := by
          gcongr
          exact Real.toNNReal_le_one.2 hx.2
      _ = b := by rw [mul_one, add_tsub_cancel_of_le hab]
  have hqt : ∀ x ∈ I, a + (b - a) * x.toNNReal ∈ Icc 0 t := fun x hx =>
    ⟨bot_le, (hq x hx).2.trans hbt⟩
  have ha : a ∈ Icc 0 t := ⟨bot_le, hab.trans hbt⟩
  have hb : b ∈ Icc 0 t := ⟨bot_le, hbt⟩
  have hsab : σ a ≤ σ b := hσm ha hb hab
  have hbound : ∀ x ∈ I, σ (a + (b - a) * x.toNNReal) ∈ Icc (σ a) (σ b) := fun x hx =>
    ⟨hσm ha (hqt x hx) (hq x hx).1, hσm (hqt x hx) hb (hq x hx).2⟩
  rcases hsab.lt_or_eq with hlt | heq
  swap
  · refine N1_2.ofFun_congr fun x hx => ?_
    have h1 : σ (a + (b - a) * x.toNNReal) = σ a :=
      le_antisymm ((hbound x hx).2.trans heq.ge) (hbound x hx).1
    rw [he _ (hqt x hx).2, h1, ← heq, tsub_self, zero_mul, add_zero]
  set F : ℝ → Sph := fun x => g (σ a + (σ b - σ a) * x.toNNReal) with hF
  have hFc : ContinuousOn F I :=
    (hg.comp (continuous_const.add
      (continuous_const.mul continuous_real_toNNReal))).continuousOn
  set φ : ℝ → ℝ := fun x =>
    (((σ (a + (b - a) * x.toNNReal) - σ a) / (σ b - σ a) : ℝ≥0) : ℝ) with hφ
  have hd : 0 < σ b - σ a := tsub_pos_of_lt hlt
  have hφm : ∀ x ∈ I, φ x ∈ I := fun x hx => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    exact_mod_cast (div_le_one hd).2 (tsub_le_tsub_right (hbound x hx).2 _)
  have hφc : ContinuousOn φ I := by
    refine NNReal.continuous_coe.comp_continuousOn (ContinuousOn.div_const ?_ _)
    exact (hσc.comp (continuous_const.add
      (continuous_const.mul continuous_real_toNNReal)).continuousOn hqt).sub continuousOn_const
  have hφmono : MonotoneOn φ I := fun x hx y hy hxy => by
    refine NNReal.coe_le_coe.2 (div_le_div_of_nonneg_right (tsub_le_tsub_right ?_ _) bot_le)
    refine hσm (hqt x hx) (hqt y hy) ?_
    gcongr
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1 : φ 1 = 1 := by
    have e : a + (b - a) * (1 : ℝ).toNNReal = b := by
      rw [Real.toNNReal_one, mul_one, add_tsub_cancel_of_le hab]
    show (((σ (a + (b - a) * (1 : ℝ).toNNReal) - σ a) / (σ b - σ a) : ℝ≥0) : ℝ) = 1
    rw [e, div_self hd.ne', NNReal.coe_one]
  rw [← N5_2.ofFun_comp hFc hφm hφc hφmono h0 h1]
  refine N1_2.ofFun_congr fun x hx => ?_
  show g (σ a + (σ b - σ a) * (φ x).toNNReal) = f (a + (b - a) * x.toNNReal)
  rw [he _ (hqt x hx).2]
  congr 1
  rw [hφ]
  simp only [Real.toNNReal_coe]
  rw [mul_div_cancel₀ _ hd.ne', add_tsub_cancel_of_le (hbound x hx).1]

/-- Every turn of one dense list is a turn of the other, with the same stem and arc. -/
theorem turn_transfer (y y' : SeedList) (hy : inHalf y) (hy' : inHalf y')
    (hr : ∀ u ∈ range y ∪ range y',
      (radialTarget K w u h).life = ⊤ ∧ (radialTarget K w u h).valid)
    (hQ : ∀ u ∈ range y ∪ range y', ∀ v ∈ range y ∪ range y', u ≠ v → PairAgree K w i h u v)
    (a : Excursion) (ha : occursAt K w i y h a) :
    ∃ b, occursAt K w i y' h b ∧ stemAt K w y' h b = stemAt K w y h a ∧
      arcAt K w y' h b = arcAt K w y h a := by
  set u := y a.index with hu'
  have huH : u ∈ H := hy.1.1 (mem_range_self _)
  have hur := hr u (Or.inl (mem_range_self _))
  set r := radialTarget K w u h with hr'
  have hg : diskGenerated r.W a.t := hur.2.2 _ (by rw [hur.1]; exact ENNReal.coe_lt_top)
  set F := half \ pos K w h u '' Icc 0 a.t with hF
  have hposc : ∀ z ∈ range y ∪ range y', z ∈ H → Continuous (pos K w h z) := fun z hz hzH =>
    continuous_branch hzH (hr z hz).1 (hr z hz).2
  have hFo : IsOpen F :=
    N1_1.isOpen_half.sdiff
      (isCompact_Icc.image (hposc u (Or.inl (mem_range_self _)) huH)).isClosed
  have huF : pt u ∈ F := by
    refine ⟨mem_image_of_mem _ huH, ?_⟩
    rintro ⟨s, hs, e⟩
    have e3 : diskToHalf u (pt 0) = pt u := by
      show (if (0 : ℂ) = 1 then pole else pt ((u - 0*star u)/(1-0))) = pt u
      simp
    have h0 := diskToHalf_pt_injective huH (e.trans e3.symm)
    have h1 := zero_mem_radialDomain hg
    rw [hg.2.2.2.2.2] at h1
    exact (connectedComponentIn_subset _ _ h1).2 ⟨s, hs, h0⟩
  have hC : IsOpen (pt ⁻¹' connectedComponentIn F (pt u)) :=
    hFo.connectedComponentIn.preimage OnePoint.continuous_coe
  obtain ⟨v, hvC, n, hn⟩ := mem_closure_iff.1 (hy'.1.2 huH) _ hC
    (mem_connectedComponentIn huF)
  have hvr : v ∈ range y ∪ range y' := Or.inr ⟨n, hn⟩
  have hPA : PairAgree K w i h u v := by
    rcases eq_or_ne u v with e | e
    · exact e ▸ pairAgree_self K w i h u
    · exact hQ u (Or.inl (mem_range_self _)) v hvr e
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := hPA a.t hvC
  obtain ⟨hst, hends, hint⟩ := ha
  change (gapAt r i a.s = 0 ∧ gapAt r i a.t = fullTurn ∨
    gapAt r i a.s = fullTurn ∧ gapAt r i a.t = 0) at hends
  change ∀ x ∈ Ioo a.s a.t, gapAt r i x ∈ Ioo 0 fullTurn at hint
  have hfull : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  have hsI : a.s ∈ Icc 0 a.t := ⟨bot_le, hst.le⟩
  have htI : a.t ∈ Icc 0 a.t := ⟨bot_le, le_rfl⟩
  have hs := hσ a.s hst.le
  have ht := hσ a.t le_rfl
  have hends' : gapAt (radialTarget K w v h) i (σ a.s) = 0 ∧
        gapAt (radialTarget K w v h) i (σ a.t) = fullTurn ∨
      gapAt (radialTarget K w v h) i (σ a.s) = fullTurn ∧
        gapAt (radialTarget K w v h) i (σ a.t) = 0 :=
    hends.imp (fun e => ⟨hs.2.1.1 e.1, ht.2.2.1.1 e.2⟩) fun e => ⟨hs.2.2.1.1 e.1, ht.2.1.1 e.2⟩
  have hσlt : σ a.s < σ a.t := by
    refine lt_of_le_of_ne (hσm hsI htI hst.le) fun e => ?_
    rw [← e] at hends'
    rcases hends' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hfull.ne (e1.symm.trans e2)
    · exact hfull.ne (e2.symm.trans e1)
  have e : y' n = v := hn
  refine ⟨⟨n, σ a.s, σ a.t⟩, ?_, ?_, ?_⟩
  · show turn (radialTarget K w (y' n) h) i (σ a.s) (σ a.t)
    rw [e]
    refine ⟨hσlt, hends', fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hst.le
      (hσc.mono (Icc_subset_Icc bot_le le_rfl)) (Ioo_subset_Icc_self hx)
    have hqI : q ∈ Ioo a.s a.t := by
      refine ⟨lt_of_le_of_ne hq.1 fun e1 => ?_, lt_of_le_of_ne hq.2 fun e1 => ?_⟩
      · exact hx.1.ne (by rw [e1])
      · exact hx.2.ne (by rw [e1])
    exact (hσ q hq.2).2.2.2.1 (hint q hqI)
  all_goals
    have hpv : Continuous (pos K w h v) := hposc v hvr (hy'.1.1 ⟨n, hn⟩)
    have key : ∀ p q : ℝ≥0, p ≤ q → q ≤ a.t →
        Curve.ofFun (fun x => pos K w h v (σ p + (σ q - σ p) * x.toNNReal)) =
          Curve.ofFun (fun x => pos K w h u (p + (q - p) * x.toNNReal)) := fun p q hpq hq =>
      ofFun_timeChange hpv hσc hσm (fun s hs => (hσ s hs).1) hpq hq
  · show Curve.ofFun (fun x => pos K w h (y' n) (0 + (σ a.s - 0) * x.toNNReal)) =
      Curve.ofFun (fun x => pos K w h u (0 + (a.s - 0) * x.toNNReal))
    rw [e]
    have h1 := key 0 a.s bot_le hst.le
    rwa [hσ0] at h1
  · show Curve.ofFun (fun x => pos K w h (y' n) (σ a.s + (σ a.t - σ a.s) * x.toNNReal)) =
      Curve.ofFun (fun x => pos K w h u (a.s + (a.t - a.s) * x.toNNReal))
    rw [e]
    exact key a.s a.t hst.le le_rfl

theorem probes_agree (y y' : SeedList) (hy : inHalf y) (hy' : inHalf y')
    (hr : ∀ u ∈ range y ∪ range y',
      (radialTarget K w u h).life = ⊤ ∧ (radialTarget K w u h).valid)
    (hQ : ∀ u ∈ range y ∪ range y', ∀ v ∈ range y ∪ range y', u ≠ v → PairAgree K w i h u v)
    (a : Excursion) (ha : occursAt K w i y h a) :
    ∃ b, occursAt K w i y' h b ∧
      ∀ l, completesAt K w i y' h b l → completesAt K w i y h a l := by
  obtain ⟨b, hb, hstem, harc⟩ := turn_transfer K w i h y y' hy hy' hr hQ a ha
  refine ⟨b, hb, fun l hl => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hl
  have hr' : ∀ u ∈ range y' ∪ range y,
      (radialTarget K w u h).life = ⊤ ∧ (radialTarget K w u h).valid :=
    fun u hu => hr u (by rwa [union_comm])
  have hQ' : ∀ u ∈ range y' ∪ range y, ∀ v ∈ range y' ∪ range y, u ≠ v →
      PairAgree K w i h u v :=
    fun u hu v hv => hQ u (by rwa [union_comm]) v (by rwa [union_comm])
  refine ⟨h1, h2, fun c hc hs => ?_, fun p hp => ?_⟩
  · obtain ⟨d, hd, e1, e2⟩ := turn_transfer K w i h y y' hy hy' hr hQ c hc
    rw [← e2]
    refine h3 d hd ?_
    unfold sameBirthAt at hs ⊢
    rw [e1, e2, hstem, harc]
    exact hs
  · obtain ⟨d, hd, hs, hpd⟩ := h4 p hp
    obtain ⟨c, hc, e1, e2⟩ := turn_transfer K w i h y' y hy' hy hr' hQ' d hd
    refine ⟨c, hc, ?_, e2 ▸ hpd⟩
    unfold sameBirthAt at hs ⊢
    rw [e1, e2, ← hstem, ← harc]
    exact hs

end IGBlueprint.Lib.N36_3
