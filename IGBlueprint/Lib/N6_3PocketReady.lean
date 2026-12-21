import IGBlueprint.Lib.N5_2PocketProfile
import IGBlueprint.Lib.N61_1B

/-!
# Node 6.3: the local pocket word at the second seed, without legality on the base

IG.tex 2394-2400: "Given such `A`, use the excursion disk chart from `y` to the closing. The left
cumulative against the excursion is `-2` by Lemma onepocketfield ... Lemma fixedcorridor gives
positive probability to meet the chosen subarc through that disk, confining earlier real contacts
near `y` off `I`."

In node 5.2 the profile of the local pocket word (`N5_2.right_pocket_profile`) assumes that the
second word is strictly above `-2` on the whole pocket base. In node 6.3 the word of `B` may be
illegal on the part of the base inside `I`, and only the corridor lemma 5.4 is used, which needs
readiness and the reading `-2` on the opposite bank. Both depend only on the second word near its
seed:

* `local_profile_of_heights`: heights near the launch point and on the opposite bank determine
  readiness at the launch and the reading `-2` beyond the bank vertex.
* **`right_pocket_ready`**: for a right pocket whose base contains the second seed, readiness of
  the second word at its seed gives readiness of the local pocket word and the reading `-2` along
  the whole opposite bank.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_3PocketReady
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N5_2
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- **Local profile from heights**: admissible heights on both sides near the launch point `x`
and the constant height `λ` on the opposite bank give readiness at the launch and the left
reading `-2` from the bank vertex on. -/
theorem local_profile_of_heights {q x δ : ℝ} (hq : 0 < q) (hx : 0 < x) (hδ : 0 < δ) {b : Steps}
    (hb : b.valid)
    (hright : ∀ y ∈ Ioo x (x + δ), y ∉ b.changes → -lam q < b.value y)
    (hleft : ∀ y ∈ Ioo (x - δ) x, y ∉ b.changes → b.value y < lam q)
    (hbank : ∀ y < 0, y ∉ b.changes → b.value y = lam q) :
    let w := b.word q x 0
    (∀ i : Fin w.left.length, -w.xL i ≤ x) ∧ (∀ r, x ≤ r → w.cum .left r = -2) ∧
      -2 < w.cum .left 0 ∧ -2 < w.cum .right 0 := by
  intro w
  have hlam := Sec4.sleLambda_pos hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_contra hn
    have hmark : w.xL i ∈ w.marks := Or.inr (Or.inl ⟨i, rfl⟩)
    have hy : w.xL i + x < 0 := by linarith
    have hJ := (marks_flowWord b q x 0 _).1 hmark
    rcases hJ with hzero | hJ
    · linarith
    · exact (Supp8.notMem_jumpSet_of_eq hb (a := w.xL i + x - 1) (a' := 0)
        (v := lam q) (fun y hy hyJ => hbank y hy.2 hyJ) ⟨by linarith, hy⟩).1 hJ
  · intro r hr
    have hlim : leftLim b.value (x - r) = lam q :=
      Sec4.leftLim_eq_of_forall_notMem b.changes (show x - r - 1 < x - r by linarith)
        (fun y hy hyJ => hbank y (by linarith [hy.2]) hyJ)
    rw [left_cum_height hq hb x 0 (hx.le.trans hr), hlim, zero_mul, add_zero]
    unfold Sec4.cumWeightLeft
    rw [neg_div, div_self hlam.ne']
    norm_num
  · obtain ⟨δ', hδ', hlim⟩ := Supp7.exists_pos_eq_lims hb (x - 0)
    have hε : 0 < min (δ' / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have hεδ : min (δ' / 2) (δ / 2) < δ' := (min_le_left _ _).trans_lt (by linarith)
    have hεz : min (δ' / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    obtain ⟨_, hJ, _, he⟩ := hlim _ hε hεδ
    have hh := hleft (x - 0 - min (δ' / 2) (δ / 2)) ⟨by linarith, by linarith⟩ hJ
    rw [he] at hh
    rw [left_cum_height hq hb x 0 le_rfl, zero_mul, add_zero]
    unfold Sec4.cumWeightLeft
    have hh' : -1 < -leftLim b.value (x - 0) / lam q := (lt_div_iff₀ hlam).2 (by linarith)
    linarith
  · obtain ⟨δ', hδ', hlim⟩ := Supp7.exists_pos_eq_lims hb (x + 0)
    have hε : 0 < min (δ' / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have hεδ : min (δ' / 2) (δ / 2) < δ' := (min_le_left _ _).trans_lt (by linarith)
    have hεz : min (δ' / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    obtain ⟨hJ, _, he, _⟩ := hlim _ hε hεδ
    have hh := hright (x + 0 + min (δ' / 2) (δ / 2)) ⟨by linarith, by linarith⟩ hJ
    rw [he] at hh
    rw [right_cum_height hq hb x 0 le_rfl, zero_mul, add_zero]
    unfold Sec4.cumWeightRight
    have hh' : -1 < rightLim b.value (x + 0) / lam q := (lt_div_iff₀ hlam).2 (by simpa using hh)
    linarith

/-- **The local pocket word of a right pocket at the second seed**: readiness of the second word
at its seed gives readiness of the local pocket word at the launch point and the left reading
`-2` along the whole opposite bank. No legality of the second word on the rest of the pocket base
is needed. -/
theorem right_pocket_ready {k u v θ : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right)
    {x : ℝ} (hx : 0 < x) (h0 : p.chart (realPt x) = realPt (v - u))
    (hB : ∀ s : Side, -2 < (b.word k v θ).cum s 0) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    w.ready ∧ (∀ r, x ≤ r → w.cum .left r = -2) ∧ (∀ i : Fin w.left.length, -w.xL i ≤ x) := by
  intro d w
  let a := b.word k u θ
  let B := b.word k v θ
  have ha := word_ordered b k u θ
  have hBo := word_ordered b k v θ
  have hlam := lam_pos hk
  have hmono := pocket_atReal_strictMono hp
  have hray (t : ℝ) : t ∈ p.side.ray ↔ 0 < t := by simp [hs, Side.ray, Side.sign]
  have hxray : x ∈ p.side.ray := (hray x).2 hx
  have hx0 : p.atReal x = v - u := by rw [Pocket.atReal, h0]; rfl
  obtain ⟨S, hS, hreads⟩ := pocket_height_read (v := v) (u := u) (θ := θ) hk hb hp
  -- The second word keeps its seed cumulatives on a small punctured neighborhood.
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), B.cum .left r = B.cum .left 0 ∧ B.cum .right r = B.cum .right 0 :=
    (eventually_cum B .left 0).and (eventually_cum B .right 0)
  obtain ⟨ρ, hρ, hρev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  -- The base chart is continuous at the launch point.
  have hcont : ContinuousOn p.atReal p.side.ray := N4_5ZE.continuousOn_hR hp
  have hnhds : p.side.ray ∈ 𝓝 x := by
    have he : p.side.ray = Ioi 0 := by
      ext t
      simp only [mem_Ioi]
      exact hray t
    rw [he]
    exact Ioi_mem_nhds hx
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt hnhds) ρ hρ
  set δ₁ := min δ x with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ hx
  have hclose (t : ℝ) (ht : |t - x| < δ₁) : |p.atReal t - (v - u)| < ρ := by
    have h := hδc (show dist t x < δ from by
      rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, hx0] at h
  have hleft (y : ℝ) (hy : y ∈ Ioo (x - δ₁) x) (hyJ : y ∉ d.changes) : d.value y < lam k := by
    apply height_pred_of_finite_exception (wordSteps_valid k _) hS isOpen_Ioo
      (P := fun a => a < lam k) ?_ hy hyJ
    intro t ht htS
    have htpos : 0 < t := by linarith [ht.1, min_le_right δ x]
    obtain ⟨he, -, hm, -⟩ := hreads t ((hray t).2 htpos) htS
    have hlt := hmono ((hray t).2 htpos) hxray ht.2
    rw [hx0] at hlt
    have hz : p.atReal t - (v - u) < 0 := by linarith
    have habs := hclose t (by rw [abs_sub_comm, abs_of_pos (by linarith [ht.2])]; linarith [ht.1])
    have hc := (hρev ⟨abs_pos.2 hz.ne, habs⟩).1
    change d.value t < lam k
    rw [he, heights_left hBo k hz (fun i hi => hm (Or.inr (Or.inl ⟨i, hi⟩))), hc]
    nlinarith [mul_pos hlam (show 0 < 2 + B.cum .left 0 by linarith [hB .left])]
  have hright (y : ℝ) (hy : y ∈ Ioo x (x + δ₁)) (hyJ : y ∉ d.changes) : -lam k < d.value y := by
    apply height_pred_of_finite_exception (wordSteps_valid k _) hS isOpen_Ioo
      (P := fun a => -lam k < a) ?_ hy hyJ
    intro t ht htS
    have htpos : 0 < t := hx.trans ht.1
    obtain ⟨he, -, -, -⟩ := hreads t ((hray t).2 htpos) htS
    have hlt := hmono hxray ((hray t).2 htpos) ht.1
    rw [hx0] at hlt
    have hz : 0 < p.atReal t - (v - u) := by linarith
    have habs := hclose t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
    have hc := (hρev ⟨abs_pos.2 hz.ne', habs⟩).2
    rw [abs_of_pos hz] at hc
    change -lam k < d.value t
    rw [he, heights_right hBo k hz.le, hc]
    nlinarith [mul_pos hlam (show 0 < 2 + B.cum .right 0 by linarith [hB .right])]
  have hbank (y : ℝ) (hy : y < 0) (_ : y ∉ d.changes) : d.value y = lam k := by
    have hnot : y ∉ p.changes a := by
      simp [Pocket.changes, hs, Side.ray, Side.sign, hy.ne, hy.not_gt]
    change (pocketWord p a (-2)).heights k y = lam k
    rw [pocketWord_heights_eqOn (k := k) ha hp hnot, Pocket.pocketHeights]
    simp [hs, Side.ray, Side.sign, hy.not_gt]
  obtain ⟨hmk, hcum, hl0, hr0⟩ :=
    local_profile_of_heights hk hx hδ₁0 (wordSteps_valid k _) hright hleft hbank
  refine ⟨N61_1.ready_of (word_ordered d k x 0) (fun s => ?_), hcum, hmk⟩
  cases s
  · exact hl0
  · exact hr0

end IGBlueprint.Lib.N6_3PocketReady
