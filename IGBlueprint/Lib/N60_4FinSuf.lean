import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N47_3FinLim
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N60_3FinJoi
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.S60ShoreData

/-!
# Node 60.4: tails of simple curves (`lap_core`)

`Φ` is a covering seen on the simple curve `A` from `rPlus`; it is injective on the points of `A` after the start. If each tail of the loop `P` followed by `T`
is the image of a tail of `A`, then `A` is a lift of `P` followed by a lift of `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen part_of)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {A P T W X Y : Curve} {Φ : SphereMap}

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c
theorem i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The clock of a part. -/
theorem sub_part (c : Curve) (u w : ℝ) : ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ κ 1 = 1 ∧ SurjOn κ (Icc 0 1) (Icc 0 1) ∧ MapsTo κ (Icc 0 1) (Icc 0 1) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (c.part u w).part (κ a) (κ b) = c.part (u + (w - u) * a) (u + (w - u) * b) := by
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => c.run (u + (w - u) * s)) ((run_cont c).comp (by fun_prop)).continuousOn
  refine ⟨κ, hκ.zero, hκ.one, hκ.surj, hκ.maps, fun a b ha hab hb => ?_⟩
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine (part_of (d := c.part u w) (G := fun s => c.run (u + (w - u) * s)) hab (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)).trans ?_
  refine N1_2.ofFun_congr fun s _ => ?_
  show c.run _ = c.run _
  congr 1; ring

theorem part_all (c : Curve) : c.part 0 1 = c := StrongMarkov.part_zero_one' c

theorem suffix_trans (h : X.suffixOf Y) (h' : Y.suffixOf W) : X.suffixOf W := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  obtain ⟨κ, -, k1, ks, -, hk⟩ := sub_part W q 1
  obtain ⟨a, ha, rfl⟩ := ks hp
  refine ⟨q + (1 - q) * a, ⟨by nlinarith [hq.1, hq.2, ha.1], by nlinarith [hq.2, ha.2]⟩, ?_⟩
  have := hk a 1 ha.1 ha.2 le_rfl
  rw [k1] at this
  rw [this]; congr 1; ring

/-- A later tail is a tail of an earlier tail. -/
theorem suffix_le {v w : ℝ} (hvw : v ≤ w) (hw : w ≤ 1) : (W.part w 1).suffixOf (W.part v 1) := by
  rcases (hvw.trans hw).eq_or_lt with h | h
  · obtain rfl : w = v := le_antisymm (hw.trans h.ge) hvw
    exact ⟨0, i0, part_all _⟩
  · obtain ⟨κ, -, k1, -, km, hk⟩ := sub_part W v 1
    have hd : 0 < 1 - v := by linarith
    have ha : (w - v) / (1 - v) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    refine ⟨_, km ha, ?_⟩
    have := hk _ 1 ha.1 ha.2 le_rfl
    rw [k1] at this
    rw [this, mul_div_cancel₀ _ hd.ne']
    congr 1 <;> ring

/-- A tail of the image is the image of a tail. -/
theorem suffix_seen {σ : ℝ → ℝ} (h : Seen W Y Φ σ) (hX : X.suffixOf Y) : ∃ v ∈ Icc (0 : ℝ) 1, (W.part v 1).map Φ = X := by
  obtain ⟨p, hp, rfl⟩ := hX
  obtain ⟨v, hv, rfl⟩ := h.surj hp
  refine ⟨v, hv, ?_⟩
  have := h.part hv i1 hv.2
  rw [h.one] at this
  exact this.symm

/-- The two parts of a join. -/
theorem join_split (h : X.finish = Y.start) : ∃ θ ∈ Icc (0 : ℝ) 1, (X.join Y).part 0 θ = X ∧ (X.join Y).part θ 1 = Y := by
  have hc : Continuous (N1_1J.joinF X Y) := N1_1J.continuous_joinF h
  obtain ⟨κ, hκ⟩ := exists_clocked hc.continuousOn
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (X.join Y).part (κ a) (κ b) = Curve.ofFun fun s => N1_1J.joinF X Y (a + (b - a) * s) := fun a b ha hab hb =>
    part_of (d := X.join Y) hab (hκ.cont.mono (Icc_subset_Icc ha hb)) (hκ.mono.mono (Icc_subset_Icc ha hb)) fun t ht =>
      hκ.run t (Icc_subset_Icc ha hb ht)
  refine ⟨κ (1 / 2), hκ.maps hh, ?_, ?_⟩
  · have := key 0 (1 / 2) le_rfl hh.1 hh.2
    rw [hκ.zero] at this
    rw [this]
    refine (N1_2.ofFun_congr (g := X.run) fun s hs => ?_).trans (N62_7Fin.ofFun_run X)
    have h1 : 0 + (1 / 2 - 0) * s ≤ 1 / 2 := by linarith [hs.2]
    refine (ite_eq_left h1).trans ?_
    congr 1; ring
  · have := key (1 / 2) 1 hh.1 hh.2 le_rfl
    rw [hκ.one] at this
    rw [this]
    refine (N1_2.ofFun_congr (g := Y.run) fun s hs => ?_).trans (N62_7Fin.ofFun_run Y)
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      refine (ite_eq_left (by norm_num)).trans ?_
      rw [show 2 * (1 / 2 + (1 - 1 / 2) * (0 : ℝ)) = 1 by norm_num]
      exact h
    · refine (ite_eq_right (by linarith)).trans ?_
      congr 1; ring

theorem part_start (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a := by
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => c.run (a + (b - a) * s)) ((run_cont c).comp (by fun_prop)).continuousOn
  exact hκ.start.trans (by simp)

theorem part_finish (c : Curve) (a b : ℝ) : (c.part a b).finish = c.run b := by
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => c.run (a + (b - a) * s)) ((run_cont c).comp (by fun_prop)).continuousOn
  exact hκ.finish.trans (by simp)

theorem part_tr (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (c.part a b).trace = c.run '' Icc a b :=
  N15_1.trace_part c ha hab hb

/-- Two adjacent parts. -/
theorem join_adj (c : Curve) {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e) : (c.part a b).join (c.part b e) = c.part a e := by
  have hF : ∀ x y : ℝ, ContinuousOn (fun s => c.run (x + (y - x) * s)) (Icc 0 1) := fun x y => ((run_cont c).comp (by fun_prop)).continuousOn
  show (Curve.ofFun fun s => c.run (a + (b - a) * s)).join (Curve.ofFun fun s => c.run (b + (e - b) * s)) = Curve.ofFun fun s => c.run (a + (e - a) * s)
  rw [N60_3Fin.join_fun (hF a b) (hF b e) (by simp)]
  rcases (hab.trans hbe).eq_or_lt with h | h
  · obtain rfl : a = b := le_antisymm hab (hbe.trans h.ge)
    subst h
    refine N1_2.ofFun_congr fun s _ => ?_
    unfold N60_3Fin.cat
    split_ifs <;> simp
  · have hd : 0 < e - a := by linarith
    set g : ℝ → ℝ := fun s => if s ≤ 1 / 2 then a + (b - a) * (2 * s) else b + (e - b) * (2 * s - 1) with hg
    have hgc : Continuous g := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs => ?_
      have : s = 1 / 2 := hs
      subst this; ring
    have hgm : Monotone g := fun s t hst => by
      simp only [hg]
      split_ifs with h1 h2 h2
      · nlinarith
      · nlinarith
      · linarith
      · nlinarith
    have g0 : g 0 = a := by simp [hg]
    have g1 : g 1 = e := by simp only [hg]; rw [ite_eq_right (by norm_num)]; ring
    refine N62_7Fin.ofFun_reparam (φ := fun s => (g s - a) / (e - a)) (hF a e) ⟨fun s _ t _ hst => ?_, fun s hs => ⟨?_, ?_⟩, ?_⟩ fun s hs => ?_
    · exact div_le_div_of_nonneg_right (by linarith [hgm hst]) hd.le
    · exact div_nonneg (by linarith [hgm hs.1]) hd.le
    · exact (div_le_one hd).2 (by linarith [hgm hs.2])
    · have := intermediate_value_Icc (zero_le_one (α := ℝ)) (f := fun s => (g s - a) / (e - a)) ((hgc.sub continuous_const).div_const _).continuousOn
      simp only [g0, g1, sub_self, zero_div, div_self hd.ne'] at this
      exact this
    · show c.run (a + (e - a) * ((g s - a) / (e - a))) = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      unfold N60_3Fin.cat
      simp only [hg]
      split_ifs <;> rfl

/-- A shorter tail before the same curve. -/
theorem join_suffix (h : P.finish = T.start) {t' t : ℝ} (ht : t' ≤ t) (ht1 : t ≤ 1) :
    ((P.part t 1).join T).suffixOf ((P.part t' 1).join T) := by
  obtain ⟨θ, hθ, j1, j2⟩ := join_split (X := P.part t' 1) (Y := T) (by rw [part_finish]; exact h)
  obtain ⟨τ, hτ, e⟩ := suffix_le (W := P) ht ht1
  set R := (P.part t' 1).join T
  obtain ⟨κ, -, κ1, κs, -, hκ⟩ := sub_part R 0 θ
  obtain ⟨a, ha, rfl⟩ := κs hτ
  have h1 := hκ a 1 ha.1 ha.2 le_rfl
  rw [κ1, j1, e] at h1
  have h2 : 0 + (θ - 0) * a ≤ θ := by nlinarith [hθ.1, ha.2]
  refine ⟨0 + (θ - 0) * a, ⟨by nlinarith [hθ.1, ha.1], h2.trans hθ.2⟩, ?_⟩
  rw [h1, show 0 + (θ - 0) * 1 = θ by ring]
  conv_rhs => rw [← j2]
  exact (join_adj R h2 hθ.2).symm

/-- **A tail of a late walk is a tail of the limit.** -/
theorem key_core {N C : Set Sph} {R : Curve} (hN : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v ∈ N) (hU : InjOn Φ N) (hC : IsClosed C) (hCN : C ⊆ N)
    (h0 : A.start ∉ C) (hR : R.trace ⊆ Φ '' C)
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ W : Curve, W.trace ⊆ N ∧ ContinuousOn Φ W.trace ∧ (A.part θ 1).suffixOf W ∧ R.suffixOf (W.map Φ)) :
    ∃ α ∈ Icc (0 : ℝ) 1, (A.part α 1).map Φ = R := by
  by_contra hn
  have hin : ∀ θ ∈ Ioo (0 : ℝ) 1, A.run θ ∈ C := fun θ hθ => by
    obtain ⟨W, w1, w2, ⟨w, hw, e1⟩, w4⟩ := h θ hθ
    obtain ⟨σ, hσ⟩ := exists_seen w2 (hU.mono w1)
    obtain ⟨v, hv, e2⟩ := suffix_seen hσ w4
    rcases le_total w v with hle | hle
    · obtain ⟨α, hα, e⟩ := suffix_trans (e1 ▸ suffix_le (W := W) hle hv.2) ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩
      exact absurd ⟨α, hα, by rw [e]; exact e2⟩ hn
    · have h3 : A.run θ = W.run w := by rw [← part_start A θ 1, ← e1, part_start]
      have h4 : (W.part v 1).trace ⊆ W.trace := by rw [part_tr W hv.1 hv.2 le_rfl]; exact image_mono (Icc_subset_Icc_left hv.1)
      have h5 : Φ (A.run θ) ∈ R.trace := by
        rw [← e2, (N7_4Fin.map_facts' (w2.mono h4)).2.2, part_tr W hv.1 hv.2 le_rfl, h3]
        exact ⟨_, ⟨w, ⟨hle, hw.2⟩, rfl⟩, rfl⟩
      obtain ⟨y, hy, e⟩ := hR h5
      rw [← hU (hCN hy) (hN θ ⟨hθ.1, hθ.2.le⟩) e]; exact hy
  refine h0 (hC.mem_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := A.run) (((run_cont A).tendsto 0).mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with θ hθ using hin θ hθ

/-- The image of a part. -/
theorem part_map {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : ContinuousOn Φ A.trace) :
    (A.part a b).map Φ = Curve.ofFun fun s => Φ (A.run (a + (b - a) * s)) := by
  refine N47_2Fin.map_ofFun (F := fun s => A.run (a + (b - a) * s)) ((run_cont A).comp (by fun_prop)).continuousOn (hc.mono ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, ⟨ha.trans (N47_2Fin.aff_mem hab hs).1, (N47_2Fin.aff_mem hab hs).2.trans hb⟩, rfl⟩

/-- **The lap.** `N` contains the points of `A` after the start, `Φ` is injective on `N`. -/
theorem lap_core {N : Set Sph} {q : Sph} (hA : A.Simple) (hΦ : ContinuousOn Φ A.trace) (hN : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v ∈ N)
    (hU : InjOn Φ N) (hq : Φ A.start = q) (hP0 : P.run 0 = q) (hP1 : P.run 1 = q) (hPi : InjOn P.run (Ico 0 1)) (hT : T.start = q)
    (key : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ α ∈ Icc (0 : ℝ) 1, (A.part α 1).map Φ = (P.part t 1).join T) :
    ∃ a ∈ Ioc (0 : ℝ) 1, Φ (A.run a) = q ∧ (A.part a 1).map Φ = T ∧ (A.part 0 a).map Φ = P := by
  have hPne : ∀ t ∈ Ioo (0 : ℝ) 1, P.run t ≠ q := fun t ht e =>
    ht.1.ne' (hPi ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (e.trans hP0.symm))
  have hJ : ∀ t, (P.part t 1).finish = T.start := fun t => by rw [part_finish, hP1, hT]
  have hinA : ∀ v w : ℝ, v ∈ Ioc (0 : ℝ) 1 → w ∈ Ioc (0 : ℝ) 1 → Φ (A.run v) = Φ (A.run w) → v = w := fun v w hv hw e =>
    hA ⟨hv.1.le, hv.2⟩ ⟨hw.1.le, hw.2⟩ (hU (hN v hv) (hN w hw) e)
  -- one tail
  have one : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a ∈ Ioc (0 : ℝ) 1, ∃ α ∈ Ioc (0 : ℝ) a, Φ (A.run a) = q ∧ (A.part a 1).map Φ = T ∧
      (A.part α a).map Φ = P.part t 1 := by
    intro t ht
    obtain ⟨α, hα, e⟩ := key t ht
    obtain ⟨θ, hθ, j1, j2⟩ := join_split (hJ t)
    have htr : (A.part α 1).trace = A.run '' Icc α 1 := part_tr A hα.1 hα.2 le_rfl
    have hsubA : (A.part α 1).trace ⊆ A.trace := by rw [htr]; exact image_mono (Icc_subset_Icc_left hα.1)
    have hα0 : 0 < α := hα.1.lt_of_ne fun h => by
      subst h
      have h1 : ((A.part 0 1).map Φ).start = Φ A.start := by rw [part_all]; exact (N7_4Fin.map_facts' hΦ).1
      rw [e, hq] at h1
      have h2 : ((P.part t 1).join T).start = P.run t := by
        have := part_start ((P.part t 1).join T) 0 θ
        rw [j1, part_start] at this; exact this.symm
      exact hPne t ht (h2.symm.trans h1)
    obtain ⟨σ, hσ⟩ := exists_seen (c := A.part α 1) (Φ := Φ) (hΦ.mono hsubA) (by
      rw [htr]; exact hU.mono (by rintro _ ⟨v, hv, rfl⟩; exact hN v ⟨hα0.trans_le hv.1, hv.2⟩))
    rw [e] at hσ
    obtain ⟨β, hβ, rfl⟩ := hσ.surj hθ
    have k1 := hσ.part i0 hβ hβ.1
    have k2 := hσ.part hβ i1 hβ.2
    rw [hσ.zero, j1] at k1
    rw [hσ.one, j2] at k2
    obtain ⟨κ, κ0, κ1, κs, -, hκ⟩ := sub_part A α 1
    obtain ⟨b, hb, rfl⟩ := κs hβ
    have m1 := hκ 0 b le_rfl hb.1 hb.2
    have m2 := hκ b 1 hb.1 hb.2 le_rfl
    rw [κ0, mul_zero, add_zero] at m1
    rw [κ1, mul_one, add_sub_cancel] at m2
    rw [m1] at k1
    rw [m2] at k2
    have ha : α + (1 - α) * b ∈ Icc α 1 := ⟨by nlinarith [hb.1, hα.2], by nlinarith [hb.2, hα.2]⟩
    refine ⟨_, ⟨hα0.trans_le ha.1, ha.2⟩, α, ⟨hα0, ha.1⟩, ?_, k2.symm, k1.symm⟩
    have h1 : ((A.part (α + (1 - α) * b) 1).map Φ).start = Φ (A.part (α + (1 - α) * b) 1).start :=
      (N7_4Fin.map_facts' (hΦ.mono (by rw [part_tr A (hα.1.trans ha.1) ha.2 le_rfl]; exact image_mono (Icc_subset_Icc_left (hα.1.trans ha.1))))).1
    rw [← k2, part_start, hT] at h1
    exact h1.symm
  obtain ⟨a, ha, -, -, haq, haT, -⟩ := one (1 / 2) (by norm_num)
  have all : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ α ∈ Ioc (0 : ℝ) a, (A.part α a).map Φ = P.part t 1 := fun t ht => by
    obtain ⟨a', ha', α, hα, h1, -, h3⟩ := one t ht
    obtain rfl := hinA _ _ ha' ha (h1.trans haq.symm)
    exact ⟨α, hα, h3⟩
  refine ⟨a, ha, haq, haT, ?_⟩
  -- the limit
  set tt : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with htt
  have ht : ∀ n, tt n ∈ Ioc (0 : ℝ) (1 / 2) := fun n => ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have ht0 : Tendsto tt atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    refine this.inv_tendsto_atTop.congr fun n => ?_
    simp [htt]
  choose α hα hαe using fun n => all (tt n) ⟨(ht n).1, (ht n).2.trans_lt (by norm_num)⟩
  obtain ⟨β, hβ, ψ, hψ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).tendsto_subseq fun n => ⟨(hα n).1.le, (hα n).2⟩
  have hsub : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) a → v ∈ Icc (0 : ℝ) 1 := fun hv => ⟨hv.1, hv.2.trans ha.2⟩
  have hΦA : ContinuousOn (fun v => Φ (A.run v)) (Icc 0 1) := hΦ.comp (run_cont A).continuousOn fun v hv => ⟨v, hv, rfl⟩
  have hval : ∀ {f : ℕ → ℝ} {x : ℝ}, (∀ n, f n ∈ Icc (0 : ℝ) 1) → x ∈ Icc (0 : ℝ) 1 → Tendsto f atTop (𝓝 x) →
      Tendsto (fun n => Φ (A.run (f n))) atTop (𝓝 (Φ (A.run x))) := fun hf hx h =>
    (hΦA _ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hf⟩)
  have hstart : ∀ n, Φ (A.run (α n)) = P.run (tt n) := fun n => by
    have h1 := (N7_4Fin.map_facts' (c := A.part (α n) a) (f := Φ) (hΦ.mono (by
      rw [part_tr A (hα n).1.le (hα n).2 ha.2]; exact image_mono (Icc_subset_Icc (hα n).1.le ha.2)))).1
    have h2 := part_start P (tt n) 1
    rw [← hαe n] at h2
    exact (h1.trans (congrArg Φ (part_start A _ _))).symm.trans h2
  have hβq : Φ (A.run β) = q := by
    refine tendsto_nhds_unique (hval (fun n => hsub ⟨(hα (ψ n)).1.le, (hα (ψ n)).2⟩) (hsub hβ) hlim) ?_
    simp only [hstart]
    have h1 := ((run_cont P).tendsto 0).comp (ht0.comp hψ.tendsto_atTop)
    rw [hP0] at h1; exact h1
  have hβ0 : β = 0 := by
    by_contra hne
    have h1 : β = a := hinA _ _ ⟨hβ.1.lt_of_ne (Ne.symm hne), (hsub hβ).2⟩ ha (hβq.trans haq.symm)
    subst h1
    -- the point `P (1/2)` is on each tail
    have h2 : ∀ n, ∃ v ∈ Icc (α n) β, Φ (A.run v) = P.run (1 / 2) := fun n => by
      have h3 : P.run (1 / 2) ∈ (P.part (tt n) 1).trace := by
        rw [part_tr P (ht n).1.le ((ht n).2.trans (by norm_num)) le_rfl]; exact ⟨_, ⟨(ht n).2, by norm_num⟩, rfl⟩
      rw [← hαe n, (N7_4Fin.map_facts' (hΦ.mono (by
        rw [part_tr A (hα n).1.le (hα n).2 ha.2]; exact image_mono (Icc_subset_Icc (hα n).1.le ha.2)))).2.2, part_tr A (hα n).1.le (hα n).2 ha.2] at h3
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h3
      exact ⟨v, hv, e⟩
    choose v hv hve using h2
    have h4 : Tendsto (fun n => v (ψ n)) atTop (𝓝 β) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun n => (hv (ψ n)).1) fun n => (hv (ψ n)).2
    have h5 := hval (fun n => ⟨(hα (ψ n)).1.le.trans (hv (ψ n)).1, (hv (ψ n)).2.trans ha.2⟩) (hsub hβ) h4
    simp only [hve] at h5
    exact hPne (1 / 2) (by norm_num) ((tendsto_nhds_unique tendsto_const_nhds h5).trans hβq)
  subst hβ0
  obtain ⟨φ, hφ⟩ := exists_clocked hΦA
  have hpart : ∀ x ∈ Icc (0 : ℝ) a, (Curve.ofFun fun v => Φ (A.run v)).part (φ x) (φ a) = (A.part x a).map Φ := fun x hx => by
    have hs : Icc x a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 ha.2
    rw [part_of (d := Curve.ofFun fun v => Φ (A.run v)) (G := fun v => Φ (A.run v)) hx.2 (hφ.cont.mono hs) (hφ.mono.mono hs) fun t ht => hφ.run t (hs ht),
      part_map hx.1 hx.2 ha.2 hΦ]
  have l1 : Tendsto (fun n => (A.part (α (ψ n)) a).map Φ) atTop (𝓝 ((A.part 0 a).map Φ)) := by
    rw [← hpart 0 ⟨le_rfl, ha.1.le⟩]
    simp only [← hpart _ ⟨(hα _).1.le, (hα _).2⟩]
    exact N47_3Fin.tendsto_parts _ ((hφ.cont 0 i0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
      hsub ⟨(hα (ψ n)).1.le, (hα (ψ n)).2⟩⟩)) tendsto_const_nhds
  have l2 : Tendsto (fun n => P.part (tt (ψ n)) 1) atTop (𝓝 (P.part 0 1)) :=
    N47_3Fin.tendsto_parts P (ht0.comp hψ.tendsto_atTop) tendsto_const_nhds
  simp only [hαe] at l1
  rw [part_all] at l2
  exact tendsto_nhds_unique l1 l2

end IGBlueprint.Lib.N60_4Fin
