import IGBlueprint.S27Order
import IGBlueprint.Lib.N27_2Sector

/-! Pure deterministic geometry and topology of `Passage` for Node 27.3:
- Continuity and injectivity on a `freshInterval` (`freshInterval_continuousOn`, `freshInterval_injOn`).
- Strict-monotone homeomorphic correspondence `φ` between two simple `Passage.piece`s
  (`exists_strictMono_of_piece_eq`, `piece_eq_of_strictMono_match`).
- Concatenation and restriction of `Passage.agreesOn` (`agreesOn_concat`, `agreesOn_subinterval`).
- Propagation of `freshInterval` along `agreesOn` (`freshInterval_of_agreesOn`).
- Supremum persistence theorem (`agreesOn_max_extension`): from a zero-difference first contact
  (`firstAt` + `matchedOut`) and fresh persistence (`freshAt → matchedIn → matchedOut`),
  agreement extends across the entire compact subarc `[s', v]` with a fresh helper interval
  and disjoint earlier history.
- Small-neighborhood confinement forcing first-contact time into `(r, u)` (`trial_in_small_nhds_forces_time`)
  and `rule_zero_gives_matchedOut`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

/-- Scoped macro expanding to the exact unfolded `Prop` of `S27Arrival.Passage.freshInterval`
without importing `S27Arrival` or introducing a duplicate definition. -/
scoped macro "FreshInterval " a:term:arg u:term:arg v:term:arg : term =>
  `($u < $v ∧ Icc $u $v ⊆ ($a).I ∧ ∀ s ∈ Icc $u $v, ($a).fresh s)

/-- Scoped macro expanding to the exact unfolded `Prop` of `S27Arrival.Passage.confinedHelper`
without importing `S27Arrival` or introducing a duplicate definition. -/
scoped macro "ConfinedHelper " a:term:arg b:term:arg k:term:arg r:term:arg u:term:arg v:term:arg O:term:arg : term =>
  `(∃ s ∈ Ioo $r $u, ∃ t ∈ ($b).I, ∃ w ∈ ($b).I, t < w ∧ ($b).earlier t ⊆ $O ∧
    ($a).agreesOn $b $k s $v t w ∧ (t < w ∧ Icc t w ⊆ ($b).I ∧ ∀ s' ∈ Icc t w, ($b).fresh s') ∧
    Disjoint (($b).pos '' (($b).I ∩ Iio t)) (($a).earlier $v))

/-- `FreshInterval` implies continuity of `a.pos` on `Icc r v`. -/
theorem freshInterval_continuousOn {a : Passage} {r v : ℝ} (h : FreshInterval a r v) :
    ContinuousOn a.pos (Icc r v) := by
  intro s hs
  obtain ⟨d, hd, _, hcont, _, _⟩ := (h.2.2 s hs).1
  exact (hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- `FreshInterval` implies injectivity of `a.pos` on `Icc r v`. -/
theorem freshInterval_injOn {a : Passage} {r v : ℝ} (h : FreshInterval a r v) :
    InjOn a.pos (Icc r v) := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exfalso
    have hfy := h.2.2 y hy
    obtain ⟨d, hd, _, _, hinj, _⟩ := hfy.1
    by_cases hnear : y - d ≤ x
    · exact hlt.ne (hinj ⟨hnear, by linarith⟩ ⟨by linarith, by linarith⟩ hxy)
    · push_neg at hnear
      have hN : Ioo (y - d) (y + d) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
      refine hfy.2.2 (Ioo (y - d) (y + d)) hN (subset_closure ⟨x, ⟨⟨h.2.1 hx, hlt.le⟩, fun hxN => by linarith [hxN.1]⟩, hxy⟩)
  · rfl
  · exfalso
    have hfx := h.2.2 x hx
    obtain ⟨d, hd, _, _, hinj, _⟩ := hfx.1
    by_cases hnear : x - d ≤ y
    · exact hgt.ne (hinj ⟨by linarith, by linarith⟩ ⟨hnear, by linarith⟩ hxy)
    · push_neg at hnear
      have hN : Ioo (x - d) (x + d) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
      refine hfx.2.2 (Ioo (x - d) (x + d)) hN (subset_closure ⟨y, ⟨⟨h.2.1 hy, hgt.le⟩, fun hyN => by linarith [hyN.1]⟩, hxy.symm⟩)

/-- A raw curve parameterizing `a.piece s u` when `a.pos` is continuous on `Icc s u`. -/
private def pieceRaw (a : Passage) (s u : ℝ) (hsu : s ≤ u)
    (hc : ContinuousOn a.pos (Icc s u)) : RawCurve :=
  ⟨fun t : unitInterval => pt (a.pos (s + (u - s) * (t : ℝ))), by
    have hmaps : MapsTo (fun t : unitInterval => s + (u - s) * (t : ℝ)) univ (Icc s u) := fun t _ => by
      have h1 : 0 ≤ (u - s) * (t : ℝ) := mul_nonneg (sub_nonneg.2 hsu) t.2.1
      have h2 : (u - s) * (t : ℝ) ≤ u - s := mul_le_of_le_one_right (sub_nonneg.2 hsu) t.2.2
      exact ⟨by linarith, by linarith⟩
    have haff : Continuous (fun t : unitInterval => s + (u - s) * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul continuous_subtype_val)
    exact OnePoint.continuous_coe.comp (hc.comp_continuous haff fun t => hmaps (mem_univ t))⟩

private theorem piece_eq_ofRaw (a : Passage) (s u : ℝ) (hsu : s ≤ u)
    (hc : ContinuousOn a.pos (Icc s u)) :
    a.piece s u = Curve.ofRaw (pieceRaw a s u hsu hc) :=
  N17_2Chart.ofFun_eq fun _ => rfl

/-- Equality of two simple `Passage.piece`s yields a strictly increasing continuous
bijection `φ` between `[s, u]` and `[t, v]` matching positions pointwise. -/
theorem exists_strictMono_of_piece_eq {a b : Passage} {s u t v : ℝ}
    (hsu : s < u) (htv : t < v)
    (hca : ContinuousOn a.pos (Icc s u)) (hia : InjOn a.pos (Icc s u))
    (hcb : ContinuousOn b.pos (Icc t v)) (hib : InjOn b.pos (Icc t v))
    (heq : a.piece s u = b.piece t v) :
    ∃ φ : ℝ → ℝ, φ s = t ∧ φ u = v ∧
      MapsTo φ (Icc s u) (Icc t v) ∧
      StrictMonoOn φ (Icc s u) ∧ ContinuousOn φ (Icc s u) ∧
      SurjOn φ (Icc s u) (Icc t v) ∧
      ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x := by
  let A := pieceRaw a s u hsu.le hca
  let B := pieceRaw b t v htv.le hcb
  have hAeq : a.piece s u = Curve.ofRaw A := piece_eq_ofRaw a s u hsu.le hca
  have hBeq : b.piece t v = Curve.ofRaw B := piece_eq_ofRaw b t v htv.le hcb
  have hm : CurveBorel.matchCost A B = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (hAeq.symm.trans (heq.trans hBeq)))
  have hsu_pos : 0 < u - s := sub_pos.2 hsu
  have htv_pos : 0 < v - t := sub_pos.2 htv
  let toI_a (x : ℝ) (hx : x ∈ Icc s u) : unitInterval :=
    ⟨(x - s) / (u - s), ⟨div_nonneg (sub_nonneg.2 hx.1) hsu_pos.le,
      (div_le_one hsu_pos).2 (by linarith [hx.2])⟩⟩
  have hA_val (x : ℝ) (hx : x ∈ Icc s u) : A (toI_a x hx) = pt (a.pos x) := by
    change pt (a.pos (s + (u - s) * ((x - s) / (u - s)))) = pt (a.pos x)
    rw [mul_div_cancel₀ _ hsu_pos.ne', add_sub_cancel]
  have hmatch_pt : ∀ x ∈ Icc s u, ∃ y ∈ Icc t v, b.pos y = a.pos x := fun x hx => by
    obtain ⟨w, hw, _⟩ := N61_1.exists_mono_match hm (toI_a x hx)
    rw [hA_val x hx] at hw
    refine ⟨t + (v - t) * (w : ℝ), ?_, OnePoint.coe_injective hw⟩
    have h1 : 0 ≤ (v - t) * (w : ℝ) := mul_nonneg htv_pos.le w.2.1
    have h2 : (v - t) * (w : ℝ) ≤ v - t := mul_le_of_le_one_right htv_pos.le w.2.2
    exact ⟨by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun x =>
    if hx : x ∈ Icc s u then Classical.choose (hmatch_pt x hx) else t
  have hφ_mem : ∀ x ∈ Icc s u, φ x ∈ Icc t v := fun x hx => by
    simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hmatch_pt x hx)).1
  have hφ_pos : ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x := fun x hx => by
    simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hmatch_pt x hx)).2
  have hφ_mono : StrictMonoOn φ (Icc s u) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    obtain ⟨w₂, hw₂, hprev⟩ := N61_1.exists_mono_match hm (toI_a x₂ hx₂)
    rw [hA_val x₂ hx₂] at hw₂
    have hy₂_eq : t + (v - t) * (w₂ : ℝ) = φ x₂ := by
      have hmem : t + (v - t) * (w₂ : ℝ) ∈ Icc t v := by
        have h1 : 0 ≤ (v - t) * (w₂ : ℝ) := mul_nonneg htv_pos.le w₂.2.1
        have h2 : (v - t) * (w₂ : ℝ) ≤ v - t := mul_le_of_le_one_right htv_pos.le w₂.2.2
        exact ⟨by linarith, by linarith⟩
      exact hib hmem (hφ_mem x₂ hx₂) ((OnePoint.coe_injective hw₂).trans (hφ_pos x₂ hx₂).symm)
    by_contra hge
    push_neg at hge
    rcases hge.eq_or_lt with heq_φ | hgt_φ
    · exact hlt.ne (hia hx₁ hx₂ ((hφ_pos x₁ hx₁).symm.trans (by rw [heq_φ, hφ_pos x₂ hx₂])))
    · -- `φ x₂ < φ x₁`, so `w₂ < w₁` where `B w₁ = pt (b.pos (φ x₁))`; by `hprev`,
      -- wait: use `exists_mono_match hm (toI_a x₁ hx₁)`!
      obtain ⟨w₁, hw₁, hprev₁⟩ := N61_1.exists_mono_match hm (toI_a x₁ hx₁)
      rw [hA_val x₁ hx₁] at hw₁
      have hy₁_eq : t + (v - t) * (w₁ : ℝ) = φ x₁ := by
        have hmem : t + (v - t) * (w₁ : ℝ) ∈ Icc t v := by
          have h1 : 0 ≤ (v - t) * (w₁ : ℝ) := mul_nonneg htv_pos.le w₁.2.1
          have h2 : (v - t) * (w₁ : ℝ) ≤ v - t := mul_le_of_le_one_right htv_pos.le w₁.2.2
          exact ⟨by linarith, by linarith⟩
        exact hib hmem (hφ_mem x₁ hx₁) ((OnePoint.coe_injective hw₁).trans (hφ_pos x₁ hx₁).symm)
      have hw_le : w₂ ≤ w₁ := Subtype.coe_le_coe.2 (by nlinarith [hy₁_eq, hy₂_eq, hgt_φ])
      obtain ⟨z', hz'le, hz'eq⟩ := hprev₁ w₂ hw_le
      have hx'mem : s + (u - s) * (z' : ℝ) ∈ Icc s u := by
        have h1 : 0 ≤ (u - s) * (z' : ℝ) := mul_nonneg hsu_pos.le z'.2.1
        have h2 : (u - s) * (z' : ℝ) ≤ u - s := mul_le_of_le_one_right hsu_pos.le z'.2.2
        exact ⟨by linarith, by linarith⟩
      have hx'eq : s + (u - s) * (z' : ℝ) = x₂ :=
        hia hx'mem hx₂ (OnePoint.coe_injective (hz'eq.trans hw₂))
      have hz'_le_x1 : s + (u - s) * (z' : ℝ) ≤ x₁ := by
        have h1 : (z' : ℝ) ≤ (x₁ - s) / (u - s) := hz'le
        have h2 := mul_le_mul_of_nonneg_left h1 hsu_pos.le
        rw [mul_div_cancel₀ _ hsu_pos.ne'] at h2
        linarith
      linarith
  have hφ_surj : SurjOn φ (Icc s u) (Icc t v) := by
    intro y hy
    have hmc : CurveBorel.matchCost B A = 0 := by rw [CurveBorel.matchCost_comm]; exact hm
    let wy : unitInterval := ⟨(y - t) / (v - t), ⟨div_nonneg (sub_nonneg.2 hy.1) htv_pos.le,
      (div_le_one htv_pos).2 (by linarith [hy.2])⟩⟩
    obtain ⟨wx, hwx, _⟩ := N61_1.exists_mono_match hmc wy
    have hBy : B wy = pt (b.pos y) := by
      change pt (b.pos (t + (v - t) * ((y - t) / (v - t)))) = pt (b.pos y)
      rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
    rw [hBy] at hwx
    let x := s + (u - s) * (wx : ℝ)
    have hx : x ∈ Icc s u := by
      have h1 : 0 ≤ (u - s) * (wx : ℝ) := mul_nonneg hsu_pos.le wx.2.1
      have h2 : (u - s) * (wx : ℝ) ≤ u - s := mul_le_of_le_one_right hsu_pos.le wx.2.2
      exact ⟨by linarith, by linarith⟩
    refine ⟨x, hx, hib (hφ_mem x hx) hy ((hφ_pos x hx).trans (OnePoint.coe_injective hwx))⟩
  have hφ_s : φ s = t := by
    obtain ⟨x, hx, hxt⟩ := hφ_surj ⟨le_rfl, htv.le⟩
    rcases hx.1.eq_or_lt with rfl | hlt
    · exact hxt
    · have h1 := hφ_mono ⟨le_rfl, hsu.le⟩ hx hlt
      linarith [(hφ_mem s ⟨le_rfl, hsu.le⟩).1]
  have hφ_u : φ u = v := by
    obtain ⟨x, hx, hxv⟩ := hφ_surj ⟨htv.le, le_rfl⟩
    rcases hx.2.eq_or_lt with rfl | hlt
    · exact hxv
    · have h1 := hφ_mono hx ⟨hsu.le, le_rfl⟩ hlt
      linarith [(hφ_mem u ⟨hsu.le, le_rfl⟩).2]
  have hφ_cont : ContinuousOn φ (Icc s u) := by
    -- A strictly increasing map `Icc s u → Icc t v` onto `Icc t v` is continuous!
    rw [continuousOn_iff_continuous_restrict]
    let e : Icc s u ≃o Icc t v :=
      StrictMono.orderIsoOfSurjective
        (fun x : Icc s u => (⟨φ x.1, hφ_mem x.1 x.2⟩ : Icc t v))
        (fun x y hxy => hφ_mono x.2 y.2 hxy)
        (fun y => by obtain ⟨x, hx, hxy⟩ := hφ_surj y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
    exact continuous_subtype_val.comp e.toHomeomorph.continuous
  exact ⟨φ, hφ_s, hφ_u, hφ_mem, hφ_mono, hφ_cont, hφ_surj, hφ_pos⟩

/-- Conversely, a continuous strictly increasing bijection matching positions gives `a.piece s u = b.piece t v`. -/
theorem piece_eq_of_strictMono_match {a b : Passage} {s u t v : ℝ}
    (hsu : s < u) (htv : t < v)
    (hca : ContinuousOn a.pos (Icc s u)) (hcb : ContinuousOn b.pos (Icc t v))
    {φ : ℝ → ℝ} (hφs : φ s = t) (hφu : φ u = v)
    (hφm : StrictMonoOn φ (Icc s u)) (hφc : ContinuousOn φ (Icc s u))
    (hφp : ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x) :
    a.piece s u = b.piece t v := by
  let A := pieceRaw a s u hsu.le hca
  let B := pieceRaw b t v htv.le hcb
  have hsu_pos : 0 < u - s := sub_pos.2 hsu
  have htv_pos : 0 < v - t := sub_pos.2 htv
  let f : ℝ → ℝ := fun r => (φ (s + (u - s) * r) - t) / (v - t)
  have hmaps : MapsTo (fun r : ℝ => s + (u - s) * r) unitInterval (Icc s u) := fun r hr => by
    have h1 : 0 ≤ (u - s) * r := mul_nonneg hsu_pos.le hr.1
    have h2 : (u - s) * r ≤ u - s := mul_le_of_le_one_right hsu_pos.le hr.2
    exact ⟨by linarith, by linarith⟩
  have hfc : ContinuousOn f unitInterval :=
    ((hφc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmaps).sub
      continuousOn_const).div_const _
  have hfm : StrictMonoOn f unitInterval := fun r₁ hr₁ r₂ hr₂ hlt =>
    div_lt_div_of_pos_right (sub_lt_sub_right (hφm (hmaps hr₁) (hmaps hr₂) (by nlinarith)) t) htv_pos
  have hf0 : f 0 = 0 := by simp [f, hφs]
  have hf1 : f 1 = 1 := by simp [f, hφu, div_self htv_pos.ne']
  have hf_mem : ∀ r : unitInterval, f r ∈ unitInterval := fun r =>
    ⟨by rw [← hf0]; exact hfm.monotoneOn unitInterval.zero_mem r.2 r.2.1,
     by rw [← hf1]; exact hfm.monotoneOn r.2 unitInterval.one_mem r.2.2⟩
  let g : unitInterval → unitInterval := fun r => ⟨f r, hf_mem r⟩
  have hgs : Function.Surjective g := fun y => by
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc zero_le_one hfc
      (show (y : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact y.2)
    exact ⟨⟨r, hr⟩, Subtype.ext hfr⟩
  let e : unitInterval ≃o unitInterval :=
    StrictMono.orderIsoOfSurjective g (fun r₁ r₂ hlt => hfm r₁.2 r₂.2 hlt) hgs
  have hcost : CurveBorel.matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun r => by
    change pt (a.pos (s + (u - s) * (r : ℝ))) = pt (b.pos (t + (v - t) * f r))
    have h1 : t + (v - t) * f r = φ (s + (u - s) * (r : ℝ)) := by
      dsimp only [f]; rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
    rw [h1, hφp _ (hmaps r.2)]
  rw [piece_eq_ofRaw a s u hsu.le hca, piece_eq_ofRaw b t v htv.le hcb]
  exact Quot.sound hcost

/-- Restricting `a.agreesOn b k s u t v` to any proper subinterval `[s, u']` (`s < u' ≤ u`)
yields `a.agreesOn b k s u' t (φ u')`. -/
theorem agreesOn_subinterval {a b : Passage} {k s u t v u' : ℝ}
    (hsu : s < u) (htv : t < v)
    (hca : ContinuousOn a.pos (Icc s u)) (hia : InjOn a.pos (Icc s u))
    (hcb : ContinuousOn b.pos (Icc t v)) (hib : InjOn b.pos (Icc t v))
    (hag : a.agreesOn b k s u t v) (hsu' : s < u') (hu'u : u' ≤ u) :
    ∃ v' ∈ Ioc t v, b.pos v' = a.pos u' ∧ a.agreesOn b k s u' t v' := by
  obtain ⟨φ, hφs, hφu, hφmem, hφm, hφc, _, hφp⟩ :=
    exists_strictMono_of_piece_eq hsu htv hca hia hcb hib hag.1
  have hu'mem : u' ∈ Icc s u := ⟨hsu'.le, hu'u⟩
  have htv' : t < φ u' := by rw [← hφs]; exact hφm ⟨le_rfl, hsu.le⟩ hu'mem hsu'
  have hv'v : φ u' ≤ v := (hφmem u' hu'mem).2
  have hsub_a : Icc s u' ⊆ Icc s u := Icc_subset_Icc_right hu'u
  have hsub_b : Icc t (φ u') ⊆ Icc t v := Icc_subset_Icc_right hv'v
  refine ⟨φ u', ⟨htv', hv'v⟩, hφp u' hu'mem, ?_, ?_⟩
  · exact piece_eq_of_strictMono_match hsu' htv' (hca.mono hsub_a) (hcb.mono hsub_b)
      hφs rfl (hφm.mono hsub_a) (hφc.mono hsub_a) fun x hx => hφp x (hsub_a hx)
  · intro x hx y hy hxy
    filter_upwards [hag.2 x (hsub_a hx) y (hsub_b hy) hxy] with z hz hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
    exact hz (hsub_a hp1) (hsub_b hp2) (hsub_a hq1) (hsub_b hq2) hlt1 hlt2 h1 h2

/-- Concatenating two `agreesOn` stretches `[s, u₁]` and `[u₁, u₂]` across a paired local arc `(u₁, v₁)`. -/
theorem agreesOn_concat {a b : Passage} {k s u₁ u₂ t v₁ v₂ : ℝ}
    (hk : flowing k) (hsu₁ : s < u₁) (hu₁₂ : u₁ < u₂) (htv₁ : t < v₁) (hv₁₂ : v₁ < v₂)
    (hca : ContinuousOn a.pos (Icc s u₂)) (hia : InjOn a.pos (Icc s u₂))
    (hcb : ContinuousOn b.pos (Icc t v₂)) (hib : InjOn b.pos (Icc t v₂))
    (hlocA : a.localArc u₁) (hlocB : b.localArc v₁)
    (hag1 : a.agreesOn b k s u₁ t v₁) (hag2 : a.agreesOn b k u₁ u₂ v₁ v₂) :
    a.agreesOn b k s u₂ t v₂ := by
  have hsubA1 : Icc s u₁ ⊆ Icc s u₂ := Icc_subset_Icc_right hu₁₂.le
  have hsubA2 : Icc u₁ u₂ ⊆ Icc s u₂ := Icc_subset_Icc_left hsu₁.le
  have hsubB1 : Icc t v₁ ⊆ Icc t v₂ := Icc_subset_Icc_right hv₁₂.le
  have hsubB2 : Icc v₁ v₂ ⊆ Icc t v₂ := Icc_subset_Icc_left htv₁.le
  obtain ⟨φ₁, hφ₁s, hφ₁u, hφ₁mem, hφ₁m, hφ₁c, _, hφ₁p⟩ :=
    exists_strictMono_of_piece_eq hsu₁ htv₁ (hca.mono hsubA1) (hia.mono hsubA1)
      (hcb.mono hsubB1) (hib.mono hsubB1) hag1.1
  obtain ⟨φ₂, hφ₂u, hφ₂v, hφ₂mem, hφ₂m, hφ₂c, _, hφ₂p⟩ :=
    exists_strictMono_of_piece_eq hu₁₂ hv₁₂ (hca.mono hsubA2) (hia.mono hsubA2)
      (hcb.mono hsubB2) (hib.mono hsubB2) hag2.1
  let φ : ℝ → ℝ := fun x => if x ≤ u₁ then φ₁ x else φ₂ x
  have hφ_eq1 : ∀ x ∈ Icc s u₁, φ x = φ₁ x := fun x hx => if_pos hx.2
  have hφ_eq2 : ∀ x ∈ Icc u₁ u₂, φ x = φ₂ x := fun x hx => by
    by_cases h : x ≤ u₁
    · have hx1 : x = u₁ := le_antisymm h hx.1
      subst hx1; simp [φ, hφ₁u, hφ₂u]
    · exact if_neg h
  have hφs : φ s = t := by rw [hφ_eq1 s ⟨le_rfl, hsu₁.le⟩, hφ₁s]
  have hφu : φ u₂ = v₂ := by rw [hφ_eq2 u₂ ⟨hu₁₂.le, le_rfl⟩, hφ₂v]
  have hφp : ∀ x ∈ Icc s u₂, b.pos (φ x) = a.pos x := fun x hx => by
    by_cases h : x ≤ u₁
    · rw [hφ_eq1 x ⟨hx.1, h⟩]; exact hφ₁p x ⟨hx.1, h⟩
    · rw [hφ_eq2 x ⟨le_of_not_ge h, hx.2⟩]; exact hφ₂p x ⟨le_of_not_ge h, hx.2⟩
  have hφm : StrictMonoOn φ (Icc s u₂) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    by_cases h1 : x₁ ≤ u₁
    · by_cases h2 : x₂ ≤ u₁
      · rw [hφ_eq1 x₁ ⟨hx₁.1, h1⟩, hφ_eq1 x₂ ⟨hx₂.1, h2⟩]
        exact hφ₁m ⟨hx₁.1, h1⟩ ⟨hx₂.1, h2⟩ hlt
      · have hu1x2 : u₁ < x₂ := lt_of_not_ge h2
        rw [hφ_eq1 x₁ ⟨hx₁.1, h1⟩, hφ_eq2 x₂ ⟨hu1x2.le, hx₂.2⟩]
        calc φ₁ x₁ ≤ φ₁ u₁ := hφ₁m.monotoneOn ⟨hx₁.1, h1⟩ ⟨hsu₁.le, le_rfl⟩ h1
          _ = φ₂ u₁ := hφ₁u.trans hφ₂u.symm
          _ < φ₂ x₂ := hφ₂m ⟨le_rfl, hu₁₂.le⟩ ⟨hu1x2.le, hx₂.2⟩ hu1x2
    · have hu1x1 : u₁ < x₁ := lt_of_not_ge h1
      rw [hφ_eq2 x₁ ⟨hu1x1.le, hx₁.2⟩, hφ_eq2 x₂ ⟨(hu1x1.trans hlt).le, hx₂.2⟩]
      exact hφ₂m ⟨hu1x1.le, hx₁.2⟩ ⟨(hu1x1.trans hlt).le, hx₂.2⟩ hlt
  have hφc : ContinuousOn φ (Icc s u₂) := by
    have hunion : Icc s u₂ = Icc s u₁ ∪ Icc u₁ u₂ := (Icc_union_Icc_eq_Icc hsu₁.le hu₁₂.le).symm
    rw [hunion]
    exact ContinuousOn.union_of_isClosed
      (hφ₁c.congr fun x hx => hφ_eq1 x hx)
      (hφ₂c.congr fun x hx => hφ_eq2 x hx)
      isClosed_Icc isClosed_Icc
  have hpiece : a.piece s u₂ = b.piece t v₂ :=
    piece_eq_of_strictMono_match (hsu₁.trans hu₁₂) (htv₁.trans hv₁₂) hca hcb hφs hφu hφm hφc hφp
  refine ⟨hpiece, fun x hx y hy hxy => ?_⟩
  have hy_eq : y = φ x := hib hy (by
    by_cases h : x ≤ u₁
    · rw [hφ_eq1 x ⟨hx.1, h⟩]; exact hsubB1 (hφ₁mem x ⟨hx.1, h⟩)
    · rw [hφ_eq2 x ⟨le_of_not_ge h, hx.2⟩]; exact hsubB2 (hφ₂mem x ⟨le_of_not_ge h, hx.2⟩))
    (hxy.trans (hφp x hx).symm)
  rcases lt_trichotomy x u₁ with hlt | rfl | hgt
  · -- Strictly inside `[s, u₁)`: stay in `Iio u₁ × Iio v₁`!
    have hyv1 : y < v₁ := by
      rw [hy_eq, ← hφ₁u, ← hφ_eq1 u₁ ⟨hsu₁.le, le_rfl⟩]
      exact hφm hx ⟨hsu₁.le, hu₁₂.le⟩ hlt
    have hnhd : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((x, y), (x, y)),
        z.1.1 < u₁ ∧ z.1.2 < v₁ ∧ z.2.1 < u₁ ∧ z.2.2 < v₁ := by
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), p.1 < u₁ ∧ p.2 < v₁ :=
        (continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)).and
          (continuous_snd.continuousAt.eventually (gt_mem_nhds hyv1))
      exact (continuous_fst.continuousAt.eventually h1).and (continuous_snd.continuousAt.eventually h1)
    filter_upwards [hag1.2 x ⟨hx.1, hlt.le⟩ y ⟨hy.1, hyv1.le⟩ hxy, hnhd] with z hz hn hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
    exact hz ⟨hp1.1, hn.1.1.le⟩ ⟨hp2.1, hn.1.2.le⟩ ⟨hq1.1, hn.2.1.le⟩ ⟨hq2.1, hn.2.2.le⟩ hlt1 hlt2 h1 h2
  · -- Junction point `x = u₁`, `y = v₁`: use local continuity of `a.arg` and `b.arg` on a connected triangle!
    have hyv1 : y = v₁ := by rw [hy_eq, hφ_eq1 u₁ ⟨hsu₁.le, le_rfl⟩, hφ₁u]
    subst hyv1
    obtain ⟨dA, hdA, _, _, _, hlA⟩ := hlocA
    obtain ⟨dB, hdB, _, _, _, hlB⟩ := hlocB
    -- Choose `δ > 0` small enough so `Icc (u₁ - δ) (u₁ + δ) ⊆ Icc s u₂ ∩ Icc (u₁ - dA) (u₁ + dA)`
    -- and `φ '' Icc (u₁ - δ) (u₁ + δ) ⊆ Icc (v₁ - dB) (v₁ + dB)`!
    have hφ_contAt : ContinuousAt φ u₁ := by
      have hmem : Icc s u₂ ∈ 𝓝 u₁ := Icc_mem_nhds hsu₁ hu₁₂
      exact hφc.continuousAt hmem
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.continuousAt_iff.1 hφ_contAt dB hdB
    let δ : ℝ := min (min (u₁ - s) (u₂ - u₁)) (min dA (δ₀ / 2))
    have hδ : 0 < δ := lt_min (lt_min (sub_pos.2 hsu₁) (sub_pos.2 hu₁₂)) (lt_min hdA (by linarith))
    have hIδ_sub : Icc (u₁ - δ) (u₁ + δ) ⊆ Icc s u₂ := fun r hr =>
      ⟨by linarith [hr.1, min_le_left (min (u₁ - s) (u₂ - u₁)) (min dA (δ₀ / 2)), min_le_left (u₁ - s) (u₂ - u₁)],
       by linarith [hr.2, min_le_left (min (u₁ - s) (u₂ - u₁)) (min dA (δ₀ / 2)), min_le_right (u₁ - s) (u₂ - u₁)]⟩
    have hIδ_A : Icc (u₁ - δ) (u₁ + δ) ⊆ Icc (u₁ - dA) (u₁ + dA) := fun r hr =>
      ⟨by linarith [hr.1, min_le_right (min (u₁ - s) (u₂ - u₁)) (min dA (δ₀ / 2)), min_le_left dA (δ₀ / 2)],
       by linarith [hr.2, min_le_right (min (u₁ - s) (u₂ - u₁)) (min dA (δ₀ / 2)), min_le_left dA (δ₀ / 2)]⟩
    have hIδ_B : ∀ r ∈ Icc (u₁ - δ) (u₁ + δ), φ r ∈ Icc (v₁ - dB) (v₁ + dB) := fun r hr => by
      have hdist : dist r u₁ < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hfb := hδ₀_ball hdist
      rw [hφ_eq1 u₁ ⟨hsu₁.le, le_rfl⟩, hφ₁u, Real.dist_eq, abs_lt] at hfb
      exact ⟨by linarith, by linarith⟩
    -- Define `Δ (p, q) = (a.offset + chi k * a.arg p q) - (b.offset + chi k * b.arg (φ p) (φ q))`
    -- on the convex (hence connected!) triangle `Tri = {(p, q) | p ∈ Icc (u₁ - δ) (u₁ + δ) ∧ q ∈ Icc (u₁ - δ) (u₁ + δ) ∧ p < q}`!
    let Tri : Set (ℝ × ℝ) := secantDomain (Icc (u₁ - δ) (u₁ + δ))
    have hTri_conv : Convex ℝ Tri := by
      rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁, hlt₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂, hlt₂⟩ α β hα hβ hab
      refine ⟨(convex_Icc _ _) hp₁ hp₂ hα hβ hab, (convex_Icc _ _) hq₁ hq₂ hα hβ hab, ?_⟩
      change α * p₁ + β * p₂ < α * q₁ + β * q₂
      rcases hα.eq_or_lt with rfl | hαp
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simpa using hlt₂
      · rcases hβ.eq_or_lt with rfl | hβp
        · have hα1 : α = 1 := by linarith
          subst hα1; simpa using hlt₁
        · exact add_lt_add (mul_lt_mul_of_pos_left hlt₁ hαp) (mul_lt_mul_of_pos_left hlt₂ hβp)
    let Δ : ℝ × ℝ → ℝ := fun pq =>
      (a.offset + chi k * a.arg pq.1 pq.2) - (b.offset + chi k * b.arg (φ pq.1) (φ pq.2))
    have hΔ_cont : ContinuousOn Δ Tri := by
      have hA_c : ContinuousOn (fun pq : ℝ × ℝ => a.arg pq.1 pq.2) Tri :=
        hlA.1.mono fun pq ⟨hp, hq, hlt⟩ => ⟨hIδ_A hp, hIδ_A hq, hlt⟩
      have hB_c : ContinuousOn (fun pq : ℝ × ℝ => b.arg (φ pq.1) (φ pq.2)) Tri := by
        have hmap : MapsTo (fun pq : ℝ × ℝ => (φ pq.1, φ pq.2)) Tri (secantDomain (Icc (v₁ - dB) (v₁ + dB))) :=
          fun pq ⟨hp, hq, hlt⟩ => ⟨hIδ_B pq.1 hp, hIδ_B pq.2 hq, hφm (hIδ_sub hp) (hIδ_sub hq) hlt⟩
        have hφ2_c : ContinuousOn (fun pq : ℝ × ℝ => (φ pq.1, φ pq.2)) Tri :=
          (hφc.comp continuousOn_fst fun pq h => hIδ_sub h.1).prodMk
            (hφc.comp continuousOn_snd fun pq h => hIδ_sub h.2.1)
        exact hlB.1.comp hφ2_c hmap
      exact (continuousOn_const.add (continuousOn_const.mul hA_c)).sub
        (continuousOn_const.add (continuousOn_const.mul hB_c))
    -- On `Tri`, `Δ pq` takes values in the discrete set `{(a.offset - b.offset) + chi k * (m * fullTurn) | m : ℤ}`!
    have hΔ_int : ∀ pq ∈ Tri, ∃ m : ℤ, Δ pq = (a.offset - b.offset) + chi k * ((m : ℝ) * fullTurn) := by
      rintro ⟨p, q⟩ ⟨hp, hq, hlt⟩
      have hargA := hlA.2 ⟨p, q⟩ ⟨hIδ_A hp, hIδ_A hq, hlt⟩
      have hargB := hlB.2 ⟨φ p, φ q⟩ ⟨hIδ_B p hp, hIδ_B q hq, hφm (hIδ_sub hp) (hIδ_sub hq) hlt⟩
      have hdiff_eq : b.pos (φ q) - b.pos (φ p) = a.pos q - a.pos p := by
        rw [hφp q (hIδ_sub hq), hφp p (hIδ_sub hp)]
      rw [hdiff_eq] at hargB
      have hne : a.pos q - a.pos p ≠ 0 := sub_ne_zero.2 fun h => hlt.ne' (hia (hIδ_sub hq) (hIδ_sub hp) h)
      -- Both `a.arg p q` and `b.arg (φ p) (φ q)` are `ArgOf _ (a.pos q - a.pos p)`, so they differ by `m * 2π`!
      have hexp : Complex.exp (((a.arg p q - b.arg (φ p) (φ q) : ℝ) : ℂ) * Complex.I) = 1 := by
        have h1 := hargA.2
        have h2 := hargB.2
        have hpos : 0 < ‖a.pos q - a.pos p‖ := norm_pos_iff.2 hne
        have hnormc : (‖a.pos q - a.pos p‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        have hcis : Complex.exp ((a.arg p q : ℂ) * Complex.I) = Complex.exp ((b.arg (φ p) (φ q) : ℂ) * Complex.I) := by
          have : (‖a.pos q - a.pos p‖ : ℂ) * Complex.exp ((a.arg p q : ℂ) * Complex.I) =
              (‖a.pos q - a.pos p‖ : ℂ) * Complex.exp ((b.arg (φ p) (φ q) : ℂ) * Complex.I) := by
            rw [← h1, ← h2]
          exact mul_left_cancel₀ hnormc this
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hcis, div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
      have hreal : a.arg p q - b.arg (φ p) (φ q) = (m : ℝ) * fullTurn := by
        have him := congrArg Complex.im hm
        simp [fullTurn] at him
        linarith
      refine ⟨m, ?_⟩
      dsimp only [Δ]; rw [← hreal]; ring
    -- Pick a base point `(p₀, q₀) ∈ Tri` with `p₀ < q₀ ≤ u₁` where `Δ (p₀, q₀) = 0` from `hag1`!
    have hex_zero : ∃ pq₀ ∈ Tri, Δ pq₀ = 0 := by
      have h1 := hag1.2 u₁ ⟨hsu₁.le, le_rfl⟩ v₁ ⟨htv₁.le, le_rfl⟩ (hφ₁u ▸ (hφ₁p u₁ ⟨hsu₁.le, le_rfl⟩).symm)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
      let η : ℝ := min (δ / 2) (ε / 4)
      have hη : 0 < η := lt_min (by positivity) (by positivity)
      have hφ_c := Metric.continuousAt_iff.1 hφ_contAt (ε / 4) (by positivity)
      obtain ⟨η', hη', hballφ⟩ := hφ_c
      let η₂ : ℝ := min η (η' / 2)
      have hη₂ : 0 < η₂ := lt_min hη (by positivity)
      let p₀ : ℝ := u₁ - η₂
      let q₀ : ℝ := u₁
      have hp₀ : p₀ ∈ Icc (u₁ - δ) (u₁ + δ) := ⟨by linarith [min_le_left η (η' / 2), min_le_left (δ / 2) (ε / 4)], by linarith⟩
      have hq₀ : q₀ ∈ Icc (u₁ - δ) (u₁ + δ) := ⟨by linarith, by linarith⟩
      refine ⟨(p₀, q₀), ⟨hp₀, hq₀, by linarith⟩, ?_⟩
      have hdist_p : dist (p₀, φ p₀) (u₁, v₁) < ε := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq]; simp only [p₀, sub_sub_cancel_left, abs_neg, abs_of_pos hη₂]
          linarith [min_le_left η (η' / 2), min_le_right (δ / 2) (ε / 4)]
        · have hdp : dist p₀ u₁ < η' := by
            rw [Real.dist_eq]; simp only [p₀, sub_sub_cancel_left, abs_neg, abs_of_pos hη₂]
            linarith [min_le_right η (η' / 2)]
          have := hballφ hdp
          rw [hφ_eq1 u₁ ⟨hsu₁.le, le_rfl⟩, hφ₁u] at this
          linarith
      have hdist_q : dist (q₀, φ q₀) (u₁, v₁) < ε := by
        have hqφ : φ q₀ = v₁ := by rw [show q₀ = u₁ from rfl, hφ_eq1 u₁ ⟨hsu₁.le, le_rfl⟩, hφ₁u]
        rw [hqφ, dist_self]; exact hε
      have hz := hball (by rw [Prod.dist_eq]; exact max_lt hdist_p hdist_q)
      have hmem_p1 : p₀ ∈ Icc s u₁ := ⟨(hIδ_sub hp₀).1, by linarith⟩
      have hmem_q1 : q₀ ∈ Icc s u₁ := ⟨hsu₁.le, le_rfl⟩
      have hmem_p2 : φ p₀ ∈ Icc t v₁ := by rw [hφ_eq1 p₀ hmem_p1]; exact hφ₁mem p₀ hmem_p1
      have hmem_q2 : φ q₀ ∈ Icc t v₁ := by rw [show q₀ = u₁ from rfl, hφ_eq1 u₁ ⟨hsu₁.le, le_rfl⟩, hφ₁u]; exact ⟨htv₁.le, le_rfl⟩
      have heq0 := hz hmem_p1 hmem_p2 hmem_q1 hmem_q2 (by linarith)
        (hφm (hIδ_sub hp₀) (hIδ_sub hq₀) (by linarith))
        (hφp p₀ (hIδ_sub hp₀)).symm (hφp q₀ (hIδ_sub hq₀)).symm
      dsimp only [Δ]; linarith
    -- Since `Tri` is connected and `Δ '' Tri` is connected and countable (`⊆ range (fun m : ℤ => ...)`), `Δ` is constant `= 0` on `Tri`!
    obtain ⟨pq₀, hpq₀, hΔ₀⟩ := hex_zero
    have hΔ_zero : ∀ pq ∈ Tri, Δ pq = 0 := fun pq hpq => by
      have hconn : IsConnected (Δ '' Tri) :=
        (hTri_conv.isConnected ⟨pq₀, hpq₀⟩).image Δ hΔ_cont
      have hcount : (Δ '' Tri).Countable := by
        refine (Set.countable_range (fun m : ℤ => (a.offset - b.offset) + chi k * ((m : ℝ) * fullTurn))).mono ?_
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨m, hm⟩ := hΔ_int z hz
        exact ⟨m, hm.symm⟩
      -- A connected countable subset of `ℝ` is a subsingleton!
      have hsub := hconn.isPreconnected.subsingleton_of_countable hcount
      exact (hsub ⟨pq, hpq, rfl⟩ ⟨pq₀, hpq₀, rfl⟩).trans hΔ₀
    -- Finally, `𝓝 ((u₁, v₁), (u₁, v₁))` contains `{z | z.1.1 ∈ Ioo (u₁ - δ) (u₁ + δ) ∧ z.2.1 ∈ Ioo (u₁ - δ) (u₁ + δ)}`!
    have hnhd : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((u₁, v₁), (u₁, v₁)),
        z.1.1 ∈ Ioo (u₁ - δ) (u₁ + δ) ∧ z.2.1 ∈ Ioo (u₁ - δ) (u₁ + δ) := by
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₁, v₁), p.1 ∈ Ioo (u₁ - δ) (u₁ + δ) :=
        continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      exact (continuous_fst.continuousAt.eventually h1).and (continuous_snd.continuousAt.eventually h1)
    filter_upwards [hnhd] with z ⟨hp_in, hq_in⟩ hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
    have hp2_eq : z.1.2 = φ z.1.1 := hib hp2 (by
      by_cases h : z.1.1 ≤ u₁
      · rw [hφ_eq1 _ ⟨hp1.1, h⟩]; exact hsubB1 (hφ₁mem _ ⟨hp1.1, h⟩)
      · rw [hφ_eq2 _ ⟨le_of_not_ge h, hp1.2⟩]; exact hsubB2 (hφ₂mem _ ⟨le_of_not_ge h, hp1.2⟩))
      (h1.symm.trans (hφp z.1.1 hp1).symm)
    have hq2_eq : z.2.2 = φ z.2.1 := hib hq2 (by
      by_cases h : z.2.1 ≤ u₁
      · rw [hφ_eq1 _ ⟨hq1.1, h⟩]; exact hsubB1 (hφ₁mem _ ⟨hq1.1, h⟩)
      · rw [hφ_eq2 _ ⟨le_of_not_ge h, hq1.2⟩]; exact hsubB2 (hφ₂mem _ ⟨le_of_not_ge h, hq1.2⟩))
      (h2.symm.trans (hφp z.2.1 hq1).symm)
    have h0 := hΔ_zero (z.1.1, z.2.1) ⟨Ioo_subset_Icc_self hp_in, Ioo_subset_Icc_self hq_in, hlt1⟩
    dsimp only [Δ] at h0
    rw [← hp2_eq, ← hq2_eq] at h0
    linarith
  · -- Strictly inside `(u₁, u₂]`: stay in `Ioi u₁ × Ioi v₁`!
    have hyv1 : v₁ < y := by
      rw [hy_eq, ← hφ₂u, ← hφ_eq2 u₁ ⟨le_rfl, hu₁₂.le⟩]
      exact hφm ⟨hsu₁.le, hu₁₂.le⟩ hx hgt
    have hnhd : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((x, y), (x, y)),
        u₁ < z.1.1 ∧ v₁ < z.1.2 ∧ u₁ < z.2.1 ∧ v₁ < z.2.2 := by
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), u₁ < p.1 ∧ v₁ < p.2 :=
        (continuous_fst.continuousAt.eventually (lt_mem_nhds hgt)).and
          (continuous_snd.continuousAt.eventually (lt_mem_nhds hyv1))
      exact (continuous_fst.continuousAt.eventually h1).and (continuous_snd.continuousAt.eventually h1)
    filter_upwards [hag2.2 x ⟨hgt.le, hx.2⟩ y ⟨hyv1.le, hy.2⟩ hxy, hnhd] with z hz hn hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
    exact hz ⟨hn.1.1.le, hp1.2⟩ ⟨hn.1.2.le, hp2.2⟩ ⟨hn.2.1.le, hq1.2⟩ ⟨hn.2.2.le, hq2.2⟩ hlt1 hlt2 h1 h2

/-- A zero-difference first contact with `a.rule b k s t` immediately yields `a.matchedOut b k s t`. -/
theorem rule_zero_gives_matchedOut {a b : Passage} {k s t : ℝ} {e : Side}
    (hrule : a.rule b k s t) (hsig : a.signed b k s t e 0) :
    a.matchedOut b k s t := by
  have h := hrule.2.1 e 0 hsig
  have hΔ : e.sign * 0 = 0 := mul_zero _
  exact h.2.2.2.1.1 hΔ

/-- Choosing a small neighborhood `O₀ ∈ 𝓝 (a.pos s₀)` forces any trial `(a.trial b k e T O₀)`
to make its first contact at some `s' ∈ Ioo r u`. -/
theorem trial_in_small_nhds_forces_time {a : Passage} {r u v T s₀ : ℝ}
    (hfr : FreshInterval a r v) (hru : r < u) (huv : u < v) (hvT : v < T)
    (hs₀ : s₀ ∈ Ioo r u) (hiso : a.isolatedIn (a.I ∩ Iic T) s₀) :
    ∃ O₀ ∈ 𝓝 (a.pos s₀), ∀ b k e, a.trial b k e T O₀ →
      ∃ s' ∈ Ioo r u, ∃ t', a.firstAt b T s' t' ∧ b.earlier t' ⊆ O₀ ∧
        a.signed b k s' t' e 0 := by
  have hN : Ioo r u ∈ 𝓝 s₀ := Ioo_mem_nhds hs₀.1 hs₀.2
  have hnot : a.pos s₀ ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo r u)) :=
    hiso.2.2 (Ioo r u) hN
  refine ⟨(closure (a.pos '' ((a.I ∩ Iic T) \ Ioo r u)))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hnot, ?_⟩
  rintro b k e ⟨s', t', hfa, hearl, hsig, _⟩
  refine ⟨s', ?_, t', hfa, hearl, hsig⟩
  by_contra hnot_in
  have hs'mem : s' ∈ (a.I ∩ Iic T) \ Ioo r u := ⟨⟨hfa.2.2.1.2.1.1, hfa.2.1.le⟩, hnot_in⟩
  have hpos_in : a.pos s' ∈ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo r u)) :=
    subset_closure ⟨s', hs'mem, rfl⟩
  have hpos_out : a.pos s' ∈ (closure (a.pos '' ((a.I ∩ Iic T) \ Ioo r u)))ᶜ := by
    rw [hfa.2.2.2.2.1]
    exact hearl (subset_closure ⟨t', ⟨hfa.2.2.2.1.2.1.1, le_rfl⟩, rfl⟩)
  exact hpos_out hpos_in

/-- For a passage `b` with `b.I` downward-closed (`Iic t' ⊆ b.I`), continuous `b.pos` on `Iic t'`,
and `Tendsto b.pos atBot (𝓝 z₀)`, `closure (b.pos '' (b.I ∩ Iio t')) ⊆ insert z₀ (b.pos '' (b.I ∩ Iic t'))`. -/
theorem closure_earlier_Iio_subset {b : Passage} {t' : ℝ} {z₀ : ℂ}
    (hdown : Iic t' ⊆ b.I) (hcont : ContinuousOn b.pos (Iic t'))
    (hlim : Tendsto b.pos atBot (𝓝 z₀)) :
    closure (b.pos '' (b.I ∩ Iio t')) ⊆ insert z₀ (b.pos '' (b.I ∩ Iic t')) := by
  have hcomp : IsCompact (insert z₀ (b.pos '' Iic t')) := by
    -- Image of `Icc 0 1` under `u ↦ if u = 0 then z₀ else b.pos (t' + Real.log u)`!
    let f : ℝ → ℂ := fun u => if u ≤ 0 then z₀ else b.pos (t' + Real.log u)
    have hf_cont : ContinuousOn f unitInterval := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0
        rw [ContinuousWithinAt, show f 0 = z₀ by simp [f]]
        have hlog : Tendsto (fun r : ℝ => t' + Real.log r) (𝓝[>] 0) atBot :=
          Filter.tendsto_atBot_add_const_left _ t' Real.tendsto_log_nhdsGT_zero
        have hlim' := Metric.tendsto_nhdsWithin_iff.1 (hlim.comp hlog)
        refine Metric.tendsto_nhdsWithin_iff.2 fun ε hε => ?_
        obtain ⟨δ, hδ, hball⟩ := hlim' ε hε
        refine ⟨δ, hδ, fun r hr hd => ?_⟩
        by_cases hr0 : r ≤ 0
        · simp [f, hr0, hε]
        · exact by simpa [f, hr0] using hball (lt_of_not_ge hr0) hd
      · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hloc : f =ᶠ[𝓝 u] fun r => b.pos (t' + Real.log r) := by
          filter_upwards [isOpen_Ioi.mem_nhds hupos] with r hr
          simp [f, not_le.2 (mem_Ioi.1 hr)]
        refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hloc.filter_mono nhdsWithin_le_nhds)
          (by simp [f, not_le.2 hupos])
        have hmaps : MapsTo (fun r : ℝ => t' + Real.log r) (Ioc 0 1) (Iic t') := fun r hr => by
          have : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
          linarith
        have h1 : ContinuousWithinAt (fun r : ℝ => t' + Real.log r) unitInterval u :=
          (continuousAt_const.add (Real.continuousAt_log hupos.ne')).continuousWithinAt
        have hmaps' : ∀ᶠ r in 𝓝[unitInterval] u, t' + Real.log r ∈ Iic t' := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hupos)] with r hr1 hr2
          exact hmaps ⟨mem_Ioi.1 hr2, hr1.2⟩
        exact (hcont (t' + Real.log u) (hmaps ⟨hupos, hu.2⟩)).comp h1 hmaps'
    have himg : f '' unitInterval = insert z₀ (b.pos '' Iic t') := by
      ext w; simp only [mem_image, mem_insert_iff, mem_Iic]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hu0 : u ≤ 0
        · left; simp [f, hu0]
        · right
          have hpos : 0 < u := lt_of_not_ge hu0
          have hlog : Real.log u ≤ 0 := Real.log_nonpos hpos.le hu.2
          exact ⟨t' + Real.log u, by linarith, by simp [f, hu0]⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨0, unitInterval.zero_mem, by simp [f]⟩
        · let u := Real.exp (s - t')
          have hpos : 0 < u := Real.exp_pos _
          have hle : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          exact ⟨u, ⟨hpos.le, hle⟩, by simp [f, not_le.2 hpos, u, Real.log_exp]⟩
    rw [← himg]
    exact isCompact_Icc.image_of_continuousOn hf_cont
  have hsub : b.pos '' (b.I ∩ Iio t') ⊆ insert z₀ (b.pos '' Iic t') := by
    rintro _ ⟨s, ⟨_, hs⟩, rfl⟩; exact mem_insert_of_mem _ ⟨s, hs.le, rfl⟩
  refine (closure_minimal hsub hcomp.isClosed).trans ?_
  rintro w (rfl | ⟨s, hs, rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨s, ⟨hdown hs, hs⟩, rfl⟩

/-- Propagation of `FreshInterval b t' w` along a simple shared stretch `[s', v']`
when `closure (b.pos '' (b.I ∩ Iio t'))` is disjoint from `a.pos '' Ioc s' v'`. -/
theorem fresh_on_shared_stretch {a b : Passage} {k r v' s' t' w : ℝ}
    (hfr : FreshInterval a r v') (hrs' : r < s') (hs'v' : s' < v')
    (ht'w : t' < w) (hIb : Icc t' w ⊆ b.I)
    (hcb : ContinuousOn b.pos (Icc t' w)) (hib : InjOn b.pos (Icc t' w))
    (hloc_b : ∀ y ∈ Icc t' w, b.localArc y)
    (hag : a.agreesOn b k s' v' t' w)
    (hdisj_cl : Disjoint (closure (b.pos '' (b.I ∩ Iio t'))) (a.pos '' Ioc s' v'))
    (hft' : b.fresh t') :
    FreshInterval b t' w := by
  have hsubA : Icc s' v' ⊆ Icc r v' := Icc_subset_Icc_left hrs'.le
  have hca := (freshInterval_continuousOn hfr).mono hsubA
  have hia := (freshInterval_injOn hfr).mono hsubA
  obtain ⟨φ, hφs, hφv, hφmem, hφm, hφc, hφsurj, hφp⟩ :=
    exists_strictMono_of_piece_eq hs'v' ht'w hca hia hcb hib hag.1
  refine ⟨ht'w, hIb, fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with rfl | hty
  · exact hft'
  · refine ⟨hloc_b y hy, ⟨hIb hy, le_rfl⟩, fun N hN => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hφsurj hy
    have hxs' : s' < x := by
      rcases hx.1.eq_or_lt with rfl | hlt
      · exact absurd (hφs ▸ hty) (lt_irrefl _)
      · exact hlt
    have hsplit : (b.I ∩ Iic (φ x)) \ N ⊆ (b.I ∩ Iio t') ∪ (Icc t' (φ x) \ N) := by
      intro z ⟨⟨hzI, hzle⟩, hzN⟩
      by_cases hzt : z < t'
      · exact Or.inl ⟨hzI, hzt⟩
      · exact Or.inr ⟨⟨le_of_not_gt hzt, hzle⟩, hzN⟩
    intro hmem
    have hcl_sub := closure_mono (image_subset b.pos hsplit) hmem
    rw [image_union, closure_union] at hcl_sub
    rcases hcl_sub with h1 | h2
    · exact Set.disjoint_left.1 hdisj_cl h1 ⟨x, ⟨hxs', hx.2⟩, (hφp x hx).symm⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
      have hsub_c : Icc t' (φ x) \ N ⊆ Icc t' (φ x - ε) := by
        intro z ⟨⟨hzt, hzx⟩, hzN⟩
        refine ⟨hzt, ?_⟩
        by_contra hgt; push_neg at hgt
        exact hzN (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hzx)]; linarith))
      have hcomp : IsCompact (b.pos '' Icc t' (φ x - ε)) :=
        isCompact_Icc.image_of_continuousOn (hcb.mono (Icc_subset_Icc_right (by linarith [(hφmem x hx).2])))
      have hmem' : b.pos (φ x) ∈ b.pos '' Icc t' (φ x - ε) :=
        hcomp.isClosed.closure_eq ▸ closure_mono (image_subset b.pos hsub_c) h2
      obtain ⟨z, ⟨hzt, hzx⟩, hzeq⟩ := hmem'
      have hz_eq := hib ⟨hzt, by linarith [(hφmem x hx).2]⟩ (hφmem x hx) hzeq
      linarith

/-- From `a.agreesOn b k s u₁ t v₁` where `a.localArc s` and `b.localArc t`, extract a small
initial subarc `[s, u₀]` (`s < u₀ ≤ u_lim`) matching `[t, w₀]` on which both `a.pos` and `b.pos`
are injective. -/
theorem initial_simple_agreesOn {a b : Passage} {k s u₁ t v₁ u_lim : ℝ}
    (hsu₁ : s < u₁) (htv₁ : t < v₁) (hs_lim : s < u_lim)
    (hca : ContinuousOn a.pos (Icc s u₁)) (hcb : ContinuousOn b.pos (Icc t v₁))
    (hlocA : a.localArc s) (hlocB : b.localArc t)
    (hag : a.agreesOn b k s u₁ t v₁) :
    ∃ u₀ ∈ Ioc s (min u₁ u_lim), ∃ w₀ ∈ Ioc t v₁,
      InjOn a.pos (Icc s u₀) ∧ InjOn b.pos (Icc t w₀) ∧
      a.agreesOn b k s u₀ t w₀ := by
  obtain ⟨dA, hdA, _, _, hinjA, _⟩ := hlocA
  obtain ⟨dB, hdB, _, _, hinjB, _⟩ := hlocB
  let A := pieceRaw a s u₁ hsu₁.le hca
  let B := pieceRaw b t v₁ htv₁.le hcb
  have hm : CurveBorel.matchCost A B = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
      ((piece_eq_ofRaw a s u₁ hsu₁.le hca).symm.trans (hag.1.trans (piece_eq_ofRaw b t v₁ htv₁.le hcb))))
  have hsu_pos : 0 < u₁ - s := sub_pos.2 hsu₁
  have htv_pos : 0 < v₁ - t := sub_pos.2 htv₁
  -- Pick `w_cap := min (t + dB) v₁`, strictly greater than `t`, so `b.pos` is injective on `Icc t w_cap`!
  let w_cap : ℝ := min (t + dB) v₁
  have htw_cap : t < w_cap := lt_min (by linarith) htv₁
  have hw_cap_le : w_cap ≤ v₁ := min_le_right _ _
  have hib_cap : InjOn b.pos (Icc t w_cap) :=
    hinjB.mono fun y hy => ⟨by linarith [hy.1], hy.2.trans (min_le_left _ _)⟩
  have h0_eq : a.pos s = b.pos t := by
    have h0 := N61_1.apply_zero_eq hm
    simpa [A, B, pieceRaw] using OnePoint.coe_injective h0
  have hne_cap : a.pos s ≠ b.pos w_cap := by
    rw [h0_eq]
    intro heq
    exact htw_cap.ne (hib_cap ⟨le_rfl, htw_cap.le⟩ ⟨htw_cap.le, le_rfl⟩ heq)
  -- Since `a.pos` is continuous at `s` and `a.pos s ≠ b.pos w_cap`, there exists `δ > 0`
  -- such that `a.pos x ≠ b.pos w_cap` for all `x ∈ Icc s (s + δ)`!
  have hcontAt : ContinuousWithinAt a.pos (Icc s u₁) s := hca s ⟨le_rfl, hsu₁.le⟩
  have hne_ev : ∀ᶠ x in 𝓝[Icc s u₁] s, a.pos x ≠ b.pos w_cap :=
    hcontAt.eventually (isOpen_compl_singleton.mem_nhds hne_cap)
  rw [Metric.eventually_nhdsWithin_iff] at hne_ev
  obtain ⟨ε, hε, hε_ne⟩ := hne_ev
  let u₀ : ℝ := s + min (min dA (ε / 2)) (min (u₁ - s) (u_lim - s))
  have hsu₀ : s < u₀ := by
    dsimp only [u₀]
    have : 0 < min (min dA (ε / 2)) (min (u₁ - s) (u_lim - s)) :=
      lt_min (lt_min hdA (by positivity)) (lt_min hsu_pos (sub_pos.2 hs_lim))
    linarith
  have hu₀_le1 : u₀ ≤ u₁ := by
    have : min (min dA (ε / 2)) (min (u₁ - s) (u_lim - s)) ≤ u₁ - s :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hu₀_lim : u₀ ≤ u_lim := by
    have : min (min dA (ε / 2)) (min (u₁ - s) (u_lim - s)) ≤ u_lim - s :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hia₀ : InjOn a.pos (Icc s u₀) := hinjA.mono fun x hx =>
    ⟨by linarith [hx.1], hx.2.trans (by
      have : min (min dA (ε / 2)) (min (u₁ - s) (u_lim - s)) ≤ dA :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith)⟩
  have hne_on : ∀ x ∈ Icc s u₀, a.pos x ≠ b.pos w_cap := fun x hx => by
    refine hε_ne ?_ ⟨hx.1, hx.2.trans hu₀_le1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
    have : min (min dA (ε / 2)) (min (u₁ - s) (u_lim - s)) ≤ ε / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith [hx.2]
  -- For every `x ∈ Icc s u₀`, `exists_mono_match` lands strictly inside `[t, w_cap)`!
  let toI_a (x : ℝ) (hx : x ∈ Icc s u₀) : unitInterval :=
    ⟨(x - s) / (u₁ - s), ⟨div_nonneg (sub_nonneg.2 hx.1) hsu_pos.le,
      (div_le_one hsu_pos).2 (by linarith [hx.2, hu₀_le1])⟩⟩
  let w_cap_I : unitInterval :=
    ⟨(w_cap - t) / (v₁ - t), ⟨div_nonneg htw_cap.le htv_pos.le,
      (div_le_one htv_pos).2 (by linarith)⟩⟩
  have hmatch_in : ∀ x ∈ Icc s u₀, ∃ y ∈ Ico t w_cap, b.pos y = a.pos x := fun x hx => by
    obtain ⟨w, hw, hprev⟩ := N61_1.exists_mono_match hm (toI_a x hx)
    have hAx : A (toI_a x hx) = pt (a.pos x) := by
      change pt (a.pos (s + (u₁ - s) * ((x - s) / (u₁ - s)))) = pt (a.pos x)
      rw [mul_div_cancel₀ _ hsu_pos.ne', add_sub_cancel]
    rw [hAx] at hw
    have hw_lt : (w : ℝ) < (w_cap_I : ℝ) := by
      by_contra hge
      obtain ⟨z', hz'le, hz'eq⟩ := hprev w_cap_I (Subtype.coe_le_coe.1 (le_of_not_gt hge))
      have hx' : s + (u₁ - s) * (z' : ℝ) ∈ Icc s u₀ := by
        have h1 : 0 ≤ (u₁ - s) * (z' : ℝ) := mul_nonneg hsu_pos.le z'.2.1
        have h2 : (u₁ - s) * (z' : ℝ) ≤ x - s := by
          have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hz'le) hsu_pos.le
          rwa [mul_div_cancel₀ _ hsu_pos.ne'] at this
        exact ⟨by linarith, by linarith [hx.2]⟩
      have hBcap : B w_cap_I = pt (b.pos w_cap) := by
        change pt (b.pos (t + (v₁ - t) * ((w_cap - t) / (v₁ - t)))) = pt (b.pos w_cap)
        rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
      rw [hBcap] at hz'eq
      exact hne_on _ hx' (OnePoint.coe_injective hz'eq)
    let y := t + (v₁ - t) * (w : ℝ)
    have hy_lt : y < w_cap := by
      have := mul_lt_mul_of_pos_left hw_lt htv_pos
      dsimp only [w_cap_I] at this
      rw [mul_div_cancel₀ _ htv_pos.ne'] at this
      linarith
    exact ⟨y, ⟨by nlinarith [w.2.1], hy_lt⟩, OnePoint.coe_injective hw⟩
  -- Build the strictly increasing continuous map `φ : Icc s u₀ → Icc t w₀`!
  let φ : ℝ → ℝ := fun x => if hx : x ∈ Icc s u₀ then Classical.choose (hmatch_in x hx) else t
  have hφ_mem : ∀ x ∈ Icc s u₀, φ x ∈ Ico t w_cap := fun x hx => by
    simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hmatch_in x hx)).1
  have hφ_pos : ∀ x ∈ Icc s u₀, b.pos (φ x) = a.pos x := fun x hx => by
    simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hmatch_in x hx)).2
  have hφ_s : φ s = t := hib_cap (Ico_subset_Icc_self (hφ_mem s ⟨le_rfl, hsu₀.le⟩))
    ⟨le_rfl, htw_cap.le⟩ ((hφ_pos s ⟨le_rfl, hsu₀.le⟩).trans h0_eq)
  have hφ_mono : StrictMonoOn φ (Icc s u₀) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    by_contra hge; push_neg at hge
    rcases hge.eq_or_lt with heq | hgt
    · exact hlt.ne (hia₀ hx₁ hx₂ ((hφ_pos x₁ hx₁).symm.trans (by rw [heq, hφ_pos x₂ hx₂])))
    · obtain ⟨w₁, hw₁, hprev₁⟩ := N61_1.exists_mono_match hm (toI_a x₁ hx₁)
      have hAx₁ : A (toI_a x₁ hx₁) = pt (a.pos x₁) := by
        change pt (a.pos (s + (u₁ - s) * ((x₁ - s) / (u₁ - s)))) = pt (a.pos x₁)
        rw [mul_div_cancel₀ _ hsu_pos.ne', add_sub_cancel]
      rw [hAx₁] at hw₁
      have hw₁_lt : (w₁ : ℝ) < (w_cap_I : ℝ) := by
        by_contra hge'
        obtain ⟨z', hz'le, hz'eq⟩ := hprev₁ w_cap_I (Subtype.coe_le_coe.1 (le_of_not_gt hge'))
        have hx' : s + (u₁ - s) * (z' : ℝ) ∈ Icc s u₀ := by
          have h1 : 0 ≤ (u₁ - s) * (z' : ℝ) := mul_nonneg hsu_pos.le z'.2.1
          have h2 : (u₁ - s) * (z' : ℝ) ≤ x₁ - s := by
            have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hz'le) hsu_pos.le
            rwa [mul_div_cancel₀ _ hsu_pos.ne'] at this
          exact ⟨by linarith, by linarith [hx₁.2]⟩
        have hBcap : B w_cap_I = pt (b.pos w_cap) := by
          change pt (b.pos (t + (v₁ - t) * ((w_cap - t) / (v₁ - t)))) = pt (b.pos w_cap)
          rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
        rw [hBcap] at hz'eq
        exact hne_on _ hx' (OnePoint.coe_injective hz'eq)
      have hy₁_eq : t + (v₁ - t) * (w₁ : ℝ) = φ x₁ := by
        have hy₁_mem : t + (v₁ - t) * (w₁ : ℝ) ∈ Icc t w_cap := by
          have h1 : 0 ≤ (v₁ - t) * (w₁ : ℝ) := mul_nonneg htv_pos.le w₁.2.1
          have h2 := mul_lt_mul_of_pos_left hw₁_lt htv_pos
          dsimp only [w_cap_I] at h2; rw [mul_div_cancel₀ _ htv_pos.ne'] at h2
          exact ⟨by linarith, by linarith⟩
        exact hib_cap hy₁_mem (Ico_subset_Icc_self (hφ_mem x₁ hx₁))
          ((OnePoint.coe_injective hw₁).trans (hφ_pos x₁ hx₁).symm)
      let w₂ : unitInterval := ⟨(φ x₂ - t) / (v₁ - t),
        ⟨div_nonneg (sub_nonneg.2 (hφ_mem x₂ hx₂).1) htv_pos.le,
         (div_le_one htv_pos).2 (by linarith [(hφ_mem x₂ hx₂).2, hw_cap_le])⟩⟩
      have hw₂_le : w₂ ≤ w₁ := Subtype.coe_le_coe.2 (by
        dsimp only [w₂]
        rw [div_le_iff₀ htv_pos]
        linarith [hy₁_eq, hgt])
      obtain ⟨z', hz'le, hz'eq⟩ := hprev₁ w₂ hw₂_le
      have hx' : s + (u₁ - s) * (z' : ℝ) ∈ Icc s u₀ := by
        have h1 : 0 ≤ (u₁ - s) * (z' : ℝ) := mul_nonneg hsu_pos.le z'.2.1
        have h2 : (u₁ - s) * (z' : ℝ) ≤ x₁ - s := by
          have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hz'le) hsu_pos.le
          rwa [mul_div_cancel₀ _ hsu_pos.ne'] at this
        exact ⟨by linarith, by linarith [hx₁.2]⟩
      have hBw₂ : B w₂ = pt (a.pos x₂) := by
        change pt (b.pos (t + (v₁ - t) * ((φ x₂ - t) / (v₁ - t)))) = pt (a.pos x₂)
        rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel, hφ_pos x₂ hx₂]
      rw [hBw₂] at hz'eq
      have hx'eq : s + (u₁ - s) * (z' : ℝ) = x₂ := hia₀ hx' hx₂ (OnePoint.coe_injective hz'eq)
      have hle' : s + (u₁ - s) * (z' : ℝ) ≤ x₁ := by
        have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hz'le) hsu_pos.le
        rw [mul_div_cancel₀ _ hsu_pos.ne'] at this; linarith
      linarith
  set w₀ := φ u₀
  have htw₀ : t < w₀ := by rw [← hφ_s]; exact hφ_mono ⟨le_rfl, hsu₀.le⟩ ⟨hsu₀.le, le_rfl⟩ hsu₀
  have hw₀_le : w₀ ≤ v₁ := (hφ_mem u₀ ⟨hsu₀.le, le_rfl⟩).2.le.trans hw_cap_le
  have hib₀ : InjOn b.pos (Icc t w₀) :=
    hib_cap.mono (Icc_subset_Icc_right (hφ_mem u₀ ⟨hsu₀.le, le_rfl⟩).2.le)
  have hφ_surj : SurjOn φ (Icc s u₀) (Icc t w₀) := by
    intro y hy
    obtain ⟨w, hw, hprev⟩ := N61_1.exists_mono_match hm (toI_a u₀ ⟨hsu₀.le, le_rfl⟩)
    have hAu₀ : A (toI_a u₀ ⟨hsu₀.le, le_rfl⟩) = pt (a.pos u₀) := by
      change pt (a.pos (s + (u₁ - s) * ((u₀ - s) / (u₁ - s)))) = pt (a.pos u₀)
      rw [mul_div_cancel₀ _ hsu_pos.ne', add_sub_cancel]
    rw [hAu₀] at hw
    have hw_eq : t + (v₁ - t) * (w : ℝ) = w₀ := by
      have hw_lt : (w : ℝ) < (w_cap_I : ℝ) := by
        by_contra hge'
        obtain ⟨z', hz'le, hz'eq⟩ := hprev w_cap_I (Subtype.coe_le_coe.1 (le_of_not_gt hge'))
        have hx' : s + (u₁ - s) * (z' : ℝ) ∈ Icc s u₀ := by
          have h1 : 0 ≤ (u₁ - s) * (z' : ℝ) := mul_nonneg hsu_pos.le z'.2.1
          have h2 : (u₁ - s) * (z' : ℝ) ≤ u₀ - s := by
            have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hz'le) hsu_pos.le
            rwa [mul_div_cancel₀ _ hsu_pos.ne'] at this
          exact ⟨by linarith, by linarith⟩
        have hBcap : B w_cap_I = pt (b.pos w_cap) := by
          change pt (b.pos (t + (v₁ - t) * ((w_cap - t) / (v₁ - t)))) = pt (b.pos w_cap)
          rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
        rw [hBcap] at hz'eq
        exact hne_on _ hx' (OnePoint.coe_injective hz'eq)
      have hym : t + (v₁ - t) * (w : ℝ) ∈ Icc t w_cap := by
        have h1 : 0 ≤ (v₁ - t) * (w : ℝ) := mul_nonneg htv_pos.le w.2.1
        have h2 := mul_lt_mul_of_pos_left hw_lt htv_pos
        dsimp only [w_cap_I] at h2; rw [mul_div_cancel₀ _ htv_pos.ne'] at h2
        exact ⟨by linarith, by linarith⟩
      exact hib_cap hym (Ico_subset_Icc_self (hφ_mem u₀ ⟨hsu₀.le, le_rfl⟩))
        ((OnePoint.coe_injective hw).trans (hφ_pos u₀ ⟨hsu₀.le, le_rfl⟩).symm)
    let wy : unitInterval := ⟨(y - t) / (v₁ - t),
      ⟨div_nonneg (sub_nonneg.2 hy.1) htv_pos.le,
       (div_le_one htv_pos).2 (by linarith [hy.2, hw₀_le])⟩⟩
    have hwy_le : wy ≤ w := Subtype.coe_le_coe.2 (by
      dsimp only [wy]; rw [div_le_iff₀ htv_pos]; linarith [hy.2, hw_eq])
    obtain ⟨z', hz'le, hz'eq⟩ := hprev wy hwy_le
    let x := s + (u₁ - s) * (z' : ℝ)
    have hx : x ∈ Icc s u₀ := by
      have h1 : 0 ≤ (u₁ - s) * (z' : ℝ) := mul_nonneg hsu_pos.le z'.2.1
      have h2 : (u₁ - s) * (z' : ℝ) ≤ u₀ - s := by
        have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hz'le) hsu_pos.le
        rwa [mul_div_cancel₀ _ hsu_pos.ne'] at this
      exact ⟨by linarith, by linarith⟩
    have hBy : B wy = pt (b.pos y) := by
      change pt (b.pos (t + (v₁ - t) * ((y - t) / (v₁ - t)))) = pt (b.pos y)
      rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
    rw [hBy] at hz'eq
    refine ⟨x, hx, hib_cap (Ico_subset_Icc_self (hφ_mem x hx)) ⟨hy.1, hy.2.trans (hφ_mem u₀ ⟨hsu₀.le, le_rfl⟩).2.le⟩
      ((hφ_pos x hx).trans (OnePoint.coe_injective hz'eq))⟩
  have hφ_cont : ContinuousOn φ (Icc s u₀) := by
    rw [continuousOn_iff_continuous_restrict]
    let e : Icc s u₀ ≃o Icc t w₀ :=
      StrictMono.orderIsoOfSurjective
        (fun x : Icc s u₀ => (⟨φ x.1, ⟨(hφ_mem x.1 x.2).1, hφ_mono.monotoneOn x.2 ⟨hsu₀.le, le_rfl⟩ x.2.2⟩⟩ : Icc t w₀))
        (fun x y hxy => hφ_mono x.2 y.2 hxy)
        (fun y => by obtain ⟨x, hx, hxy⟩ := hφ_surj y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
    exact continuous_subtype_val.comp e.toHomeomorph.continuous
  refine ⟨u₀, ⟨hsu₀, le_min hu₀_le1 hu₀_lim⟩, w₀, ⟨htw₀, hw₀_le⟩, hia₀, hib₀, ?_, ?_⟩
  · exact piece_eq_of_strictMono_match hsu₀ htw₀ (hca.mono (Icc_subset_Icc_right hu₀_le1))
      (hcb.mono (Icc_subset_Icc_right hw₀_le)) hφ_s rfl hφ_mono hφ_cont hφ_pos
  · intro x hx y hy hxy
    have hsubA : Icc s u₀ ⊆ Icc s u₁ := Icc_subset_Icc_right hu₀_le1
    have hsubB : Icc t w₀ ⊆ Icc t v₁ := Icc_subset_Icc_right hw₀_le
    filter_upwards [hag.2 x (hsubA hx) y (hsubB hy) hxy] with z hz hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
    exact hz (hsubA hp1) (hsubB hp2) (hsubA hq1) (hsubB hq2) hlt1 hlt2 h1 h2

/-- **Supremum persistence extension**: starting from a matched first contact `(s', t')`
on a fresh interval `[r, v]` with `s' ∈ Ioo r v`, fresh persistence (`freshAt → matchedIn → matchedOut`)
and ray regularity of `b` propagate `a.agreesOn b` all the way to `v` with a fresh helper interval
`[t', w]`. -/
theorem agreesOn_max_extension {a b : Passage} {k r v T s' t' : ℝ} {z₀ : ℂ}
    (hk : flowing k) (hfr : FreshInterval a r v) (hrs' : r < s') (hs'v : s' < v) (hvT : v < T)
    (hfa : a.firstAt b T s' t') (hmo : a.matchedOut b k s' t')
    (hpersist : ∀ s t, a.freshAt b s t → a.matchedIn b k s t → a.matchedOut b k s t)
    (hdisj_v : Disjoint (b.pos '' (b.I ∩ Iio t')) (a.earlier v))
    (ha_down : ∀ x ∈ a.I, Iic x ⊆ a.I) (ha_cont : ContinuousOn a.pos a.I)
    (hb_down : ∀ y ∈ b.I, Iic y ⊆ b.I)
    (hb_cont : ContinuousOn b.pos b.I) (hb_lim : Tendsto b.pos atBot (𝓝 z₀))
    (hz₀_not : z₀ ∉ a.earlier v)
    (hb_loc : ∀ y ∈ b.I, b.localArc y)
    (hb_cap : ∃ M ∈ b.I, ∀ y ∈ b.I,
      (∀ τ ∈ b.I, τ ≤ y → b.pos τ ∈ b.earlier t' ∪ a.pos '' Icc s' v) → y ≤ M) :
    ∃ w ∈ b.I, t' < w ∧ a.agreesOn b k s' v t' w ∧ FreshInterval b t' w ∧
      Disjoint (b.pos '' (b.I ∩ Iio t')) (a.earlier v) := by
  have hca := freshInterval_continuousOn hfr
  have hia := freshInterval_injOn hfr
  have hsub_sv : Icc s' v ⊆ Icc r v := Icc_subset_Icc_left hrs'.le
  have hft' : b.fresh t' := hfa.2.2.2.1
  have ht'I : t' ∈ b.I := hft'.2.1.1
  have hdisj_cl : Disjoint (closure (b.pos '' (b.I ∩ Iio t'))) (a.pos '' Ioc s' v) := by
    refine Set.disjoint_left.2 fun w hw1 hw2 => ?_
    have hcl := closure_earlier_Iio_subset (hb_down t' ht'I) (hb_cont.mono (hb_down t' ht'I)) hb_lim hw1
    obtain ⟨x, hx, rfl⟩ := hw2
    rcases hcl with heq | ⟨y, ⟨hyI, hyle⟩, hyeq⟩
    · exact hz₀_not (heq ▸ subset_closure ⟨x, ⟨hfr.2.1 (hsub_sv ⟨hx.1.le, hx.2⟩), hx.2⟩, rfl⟩)
    · rcases hyle.eq_or_lt with rfl | hylt
      · exact hx.1.ne' (hia (hsub_sv ⟨hx.1.le, hx.2⟩) (hsub_sv ⟨le_rfl, hs'v.le⟩)
          (hyeq.symm.trans hfa.2.2.2.2.1.symm))
      · exact Set.disjoint_left.1 hdisj_v ⟨y, ⟨hyI, hylt⟩, hyeq⟩
          (subset_closure ⟨x, ⟨hfr.2.1 (hsub_sv ⟨hx.1.le, hx.2⟩), hx.2⟩, rfl⟩)
  -- Define the set `E` of times `u ∈ Ioc s' v` reached by a simple `agreesOn` stretch!
  let E : Set ℝ := {u ∈ Ioc s' v | ∃ w ∈ b.I, t' < w ∧ InjOn b.pos (Icc t' w) ∧ a.agreesOn b k s' u t' w}
  have hE_ne : E.Nonempty := by
    obtain ⟨u₁, hu₁I, v₁, hv₁I, hsu₁, htv₁, hag₁⟩ := hmo
    have hca₁ : ContinuousOn a.pos (Icc s' u₁) := ha_cont.mono (fun x hx => ha_down u₁ hu₁I hx.2)
    have hcb₁ : ContinuousOn b.pos (Icc t' v₁) := hb_cont.mono (fun y hy => hb_down v₁ hv₁I hy.2)
    obtain ⟨u₀, hu₀, w₀, hw₀, _, hib₀, hag₀⟩ :=
      initial_simple_agreesOn hsu₁ htv₁ hs'v hca₁ hcb₁ (hfr.2.2 s' ⟨hrs'.le, hs'v.le⟩).1 hft'.1 hag₁
    exact ⟨u₀, ⟨hu₀.1, hu₀.2.trans (min_le_right _ _)⟩, w₀, hb_down v₁ hv₁I hw₀.2, hw₀.1, hib₀, hag₀⟩
  have hE_bdd : BddAbove E := ⟨v, fun _ hu => hu.1.2⟩
  set u_max := sSup E
  have hs'_lt_umax : s' < u_max := by
    obtain ⟨u₀, hu₀⟩ := hE_ne
    exact hu₀.1.1.trans_le (le_csSup hE_bdd hu₀)
  have humax_le_v : u_max ≤ v := csSup_le hE_ne fun _ hu => hu.1.2
  have humax_mem : u_max ∈ Icc r v := ⟨hrs'.le.trans hs'_lt_umax.le, humax_le_v⟩
  -- For any two elements `u₁ ≤ u₂` of `E`, their witnesses `w₁, w₂` satisfy `w₁ ≤ w₂` and their bijections agree on `Icc s' u₁`!
  have hw_mono : ∀ {u₁ u₂ w₁ w₂}, u₁ ∈ Ioc s' v → u₂ ∈ Ioc s' v → u₁ ≤ u₂ →
      w₁ ∈ b.I → t' < w₁ → InjOn b.pos (Icc t' w₁) → a.agreesOn b k s' u₁ t' w₁ →
      w₂ ∈ b.I → t' < w₂ → InjOn b.pos (Icc t' w₂) → a.agreesOn b k s' u₂ t' w₂ →
      w₁ ≤ w₂ ∧ ∀ x ∈ Icc s' u₁,
        ∀ y₁ ∈ Icc t' w₁, ∀ y₂ ∈ Icc t' w₂, b.pos y₁ = a.pos x → b.pos y₂ = a.pos x → y₁ = y₂ := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ h12 hw₁I htw₁ hib₁ hag₁ hw₂I htw₂ hib₂ hag₂
    have hsub1 : Icc s' u₁ ⊆ Icc r v := Icc_subset_Icc hrs'.le hu₁.2
    have hsub2 : Icc s' u₂ ⊆ Icc r v := Icc_subset_Icc hrs'.le hu₂.2
    obtain ⟨φ₁, hφ₁s, hφ₁u, hφ₁mem, hφ₁m, hφ₁c, hφ₁surj, hφ₁p⟩ :=
      exists_strictMono_of_piece_eq hu₁.1 htw₁ (hca.mono hsub1) (hia.mono hsub1)
        (hb_cont.mono fun y hy => hb_down w₁ hw₁I hy.2) hib₁ hag₁.1
    obtain ⟨φ₂, hφ₂s, hφ₂u, hφ₂mem, hφ₂m, hφ₂c, hφ₂surj, hφ₂p⟩ :=
      exists_strictMono_of_piece_eq hu₂.1 htw₂ (hca.mono hsub2) (hia.mono hsub2)
        (hb_cont.mono fun y hy => hb_down w₂ hw₂I hy.2) hib₂ hag₂.1
    have hle : w₁ ≤ w₂ := by
      by_contra hlt; push_neg at hlt
      -- Since `w₂ ∈ Icc t' w₁`, `∃ x₁ ∈ Icc s' u₁` with `φ₁ x₁ = w₂`, so `a.pos x₁ = b.pos w₂ = a.pos u₂`,
      -- forcing `x₁ = u₂` (so `u₁ = u₂`), then `w₂ = φ₁ u₂ = φ₁ u₁ = w₁`, contradiction!
      obtain ⟨x₁, hx₁, hφ₁x⟩ := hφ₁surj ⟨htw₂.le, hlt.le⟩
      have hpos_eq : a.pos x₁ = a.pos u₂ := by
        rw [← hφ₁p x₁ hx₁, hφ₁x, ← hφ₂u, hφ₂p u₂ ⟨hu₂.1.le, le_rfl⟩]
      have hx₁_eq : x₁ = u₂ := hia (hsub1 hx₁) (hsub2 ⟨hu₂.1.le, le_rfl⟩) hpos_eq
      have hu_eq : u₁ = u₂ := le_antisymm h12 (hx₁_eq ▸ hx₁.2)
      subst hu_eq; subst hx₁_eq
      exact hlt.ne (hφ₁x.symm.trans hφ₁u)
    refine ⟨hle, fun x hx y₁ hy₁ y₂ hy₂ h1 h2 => ?_⟩
    exact hib₂ ⟨hy₁.1, hy₁.2.trans hle⟩ hy₂ (h1.trans h2.symm)
  -- For each `u ∈ E`, pick its unique `w_of u` and show `W := {w_of u | u ∈ E}` has `w_max := sSup W ∈ b.I`!
  let w_of (u : ℝ) : ℝ :=
    if hu : u ∈ E then Classical.choose hu.2 else t'
  have hw_spec : ∀ u (hu : u ∈ E), w_of u ∈ b.I ∧ t' < w_of u ∧ InjOn b.pos (Icc t' (w_of u)) ∧
      a.agreesOn b k s' u t' (w_of u) := fun u hu => by
    simp only [w_of, dif_pos hu]; exact Classical.choose_spec hu.2
  have hw_pos_eq : ∀ u (hu : u ∈ E), b.pos (w_of u) = a.pos u := fun u hu => by
    have hsp := hw_spec u hu
    have hsub := Icc_subset_Icc hrs'.le hu.1.2
    obtain ⟨φ, _, hφu, _, _, _, _, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
      (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
    rw [← hφu]; exact hφp u ⟨hu.1.1.le, le_rfl⟩
  let W : Set ℝ := w_of '' E
  have hW_ne : W.Nonempty := hE_ne.image w_of
  have hW_sub_b : W ⊆ b.I := by rintro _ ⟨u, hu, rfl⟩; exact (hw_spec u hu).1
  have hW_prefix : ∀ y ∈ W, ∀ τ ∈ b.I, τ ≤ y → b.pos τ ∈ b.earlier t' ∪ a.pos '' Icc s' v := by
    rintro _ ⟨u, hu, rfl⟩ τ hτI hτle
    by_cases hle : τ ≤ t'
    · exact Or.inl (subset_closure ⟨τ, ⟨hτI, hle⟩, rfl⟩)
    · push_neg at hle
      right
      have hsp := hw_spec u hu
      have hsub := Icc_subset_Icc hrs'.le hu.1.2
      obtain ⟨φ, _, _, _, _, _, hsurj, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
        (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
      obtain ⟨x, hx, rfl⟩ := hsurj ⟨hle.le, hτle⟩
      exact ⟨x, ⟨hx.1, hx.2.trans hu.1.2⟩, (hφp x hx).symm⟩
  obtain ⟨M_cap, hM_capI, hM_cap⟩ := hb_cap
  have hW_bdd : BddAbove W := ⟨M_cap, fun y hy => hM_cap y (hW_sub_b hy) (hW_prefix y hy)⟩
  set w_max := sSup W
  have hwmax_I : w_max ∈ b.I := hb_down M_cap hM_capI (csSup_le hW_ne fun y hy => hM_cap y (hW_sub_b hy) (hW_prefix y hy))
  have ht'_lt_wmax : t' < w_max := by
    obtain ⟨u₀, hu₀⟩ := hE_ne
    exact (hw_spec u₀ hu₀).2.1.trans_le (le_csSup hW_bdd ⟨u₀, hu₀, rfl⟩)
  -- Show `u_max ∈ E` with witness `w_max`!
  have humax_in_E : InjOn b.pos (Icc t' w_max) ∧ a.agreesOn b k s' u_max t' w_max := by
    by_cases hmem_E : u_max ∈ E
    · -- `u_max ∈ E`, so `w_max = w_of u_max`!
      have hw_eq : w_max = w_of u_max := by
        refine le_antisymm (csSup_le hW_ne ?_) (le_csSup hW_bdd ⟨u_max, hmem_E, rfl⟩)
        rintro _ ⟨u, hu, rfl⟩
        have h1 := hw_spec u hu
        have h2 := hw_spec u_max hmem_E
        exact (hw_mono hu.1 hmem_E.1 (le_csSup hE_bdd hu) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
          h2.1 h2.2.1 h2.2.2.1 h2.2.2.2).1
      rw [hw_eq]
      exact ⟨(hw_spec u_max hmem_E).2.2.1, (hw_spec u_max hmem_E).2.2.2⟩
    · -- `u_max ∉ E`: construct the global matching map `φ_max : Icc s' u_max → Icc t' w_max` as the union of `φ_u` for `u ∈ E`!
      have hpos_lim : b.pos w_max = a.pos u_max := by
        -- Pick a sequence `u_n ∈ E` with `u_n ↑ u_max`; then `w_of (u_n) ↑ w_max`!
        have hex_seq : ∀ n : ℕ, ∃ u ∈ E, u_max - 1 / ((n : ℝ) + 1) < u ∧
            w_max - 1 / ((n : ℝ) + 1) < w_of u := fun n => by
          obtain ⟨u₁, hu₁, hgt1⟩ := exists_lt_of_lt_csSup hE_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          obtain ⟨w₂, ⟨u₂, hu₂, rfl⟩, hgt2⟩ := exists_lt_of_lt_csSup hW_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          rcases le_total u₁ u₂ with hle | hle
          · exact ⟨u₂, hu₂, hgt1.trans_le hle, hgt2⟩
          · have h1 := hw_spec u₂ hu₂; have h2 := hw_spec u₁ hu₁
            have hwle := (hw_mono hu₂.1 hu₁.1 hle h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2).1
            exact ⟨u₁, hu₁, hgt1, hgt2.trans_le hwle⟩
        choose un hun hgtu hgtw using hex_seq
        have hlim_u : Tendsto un atTop (𝓝 u_max) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => u_max - 1 / ((n : ℝ) + 1))
            (h := fun _ => u_max) ?_ tendsto_const_nhds (fun n => (hgtu n).le) (fun n => le_csSup hE_bdd (hun n))
          simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        have hlim_w : Tendsto (fun n => w_of (un n)) atTop (𝓝 w_max) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => w_max - 1 / ((n : ℝ) + 1))
            (h := fun _ => w_max) ?_ tendsto_const_nhds (fun n => (hgtw n).le) (fun n => le_csSup hW_bdd ⟨un n, hun n, rfl⟩)
          simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        have hb_at : ContinuousAt b.pos w_max := by
          obtain ⟨d, hd, hsub, hc, _, _⟩ := hb_loc w_max hwmax_I
          exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
        have ha_at : ContinuousAt a.pos u_max := by
          obtain ⟨d, hd, hsub, hc, _, _⟩ := (hfr.2.2 u_max humax_mem).1
          exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
        have h1 : Tendsto (fun n => b.pos (w_of (un n))) atTop (𝓝 (b.pos w_max)) :=
          (hb_at.tendsto).comp hlim_w
        have h2 : Tendsto (fun n => a.pos (un n)) atTop (𝓝 (a.pos u_max)) :=
          (ha_at.tendsto).comp hlim_u
        exact tendsto_nhds_unique (h1.congr fun n => hw_pos_eq (un n) (hun n)) h2
      have hcb_max : ContinuousOn b.pos (Icc t' w_max) :=
        hb_cont.mono fun y hy => hb_down w_max hwmax_I hy.2
      have hca_max : ContinuousOn a.pos (Icc s' u_max) :=
        hca.mono (Icc_subset_Icc hrs'.le humax_le_v)
      have hia_max : InjOn a.pos (Icc s' u_max) :=
        hia.mono (Icc_subset_Icc hrs'.le humax_le_v)
      -- For every `y ∈ Ico t' w_max`, `y < w_of u` for some `u ∈ E`!
      have hy_below : ∀ y ∈ Ico t' w_max, ∃ u ∈ E, y ∈ Icc t' (w_of u) := fun y hy => by
        obtain ⟨w, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hW_ne hy.2
        exact ⟨u, hu, ⟨hy.1, hlt.le⟩⟩
      -- Show `InjOn b.pos (Icc t' w_max)`!
      have hib_max : InjOn b.pos (Icc t' w_max) := by
        intro y₁ hy₁ y₂ hy₂ heq
        by_cases h1 : y₁ = w_max
        · subst h1
          by_cases h2 : y₂ = w_max
          · exact h2.symm
          · exfalso
            obtain ⟨u, hu, hy₂u⟩ := hy_below y₂ ⟨hy₂.1, lt_of_le_of_ne hy₂.2 h2⟩
            have hsp := hw_spec u hu
            have hsub := Icc_subset_Icc hrs'.le hu.1.2
            obtain ⟨φ, _, _, _, _, _, hsurj, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
              (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
            obtain ⟨x, hx, hφx⟩ := hsurj hy₂u
            have hxeq : x = u_max := hia_max ⟨hx.1, hx.2.trans (le_csSup hE_bdd hu)⟩ ⟨hs'_lt_umax.le, le_rfl⟩
              ((hφp x hx).symm.trans (by rw [hφx, ← heq, hpos_lim]))
            have hle : u_max ≤ u := hxeq ▸ hx.2
            have heq_u : u = u_max := le_antisymm (le_csSup hE_bdd hu) hle
            exact hmem_E (heq_u ▸ hu)
        · by_cases h2 : y₂ = w_max
          · subst h2
            exfalso
            obtain ⟨u, hu, hy₁u⟩ := hy_below y₁ ⟨hy₁.1, lt_of_le_of_ne hy₁.2 h1⟩
            have hsp := hw_spec u hu
            have hsub := Icc_subset_Icc hrs'.le hu.1.2
            obtain ⟨φ, _, _, _, _, _, hsurj, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
              (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
            obtain ⟨x, hx, hφx⟩ := hsurj hy₁u
            have hxeq : x = u_max := hia_max ⟨hx.1, hx.2.trans (le_csSup hE_bdd hu)⟩ ⟨hs'_lt_umax.le, le_rfl⟩
              ((hφp x hx).symm.trans (by rw [hφx, heq, hpos_lim]))
            have heq_u : u = u_max := le_antisymm (le_csSup hE_bdd hu) (hxeq ▸ hx.2)
            exact hmem_E (heq_u ▸ hu)
          · obtain ⟨u₁, hu₁, hy₁u⟩ := hy_below y₁ ⟨hy₁.1, lt_of_le_of_ne hy₁.2 h1⟩
            obtain ⟨u₂, hu₂, hy₂u⟩ := hy_below y₂ ⟨hy₂.1, lt_of_le_of_ne hy₂.2 h2⟩
            rcases le_total u₁ u₂ with hle | hle
            · have hsp1 := hw_spec u₁ hu₁; have hsp2 := hw_spec u₂ hu₂
              have hwle := (hw_mono hu₁.1 hu₂.1 hle hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp1.2.2.2
                hsp2.1 hsp2.2.1 hsp2.2.2.1 hsp2.2.2.2).1
              exact hsp2.2.2.1 ⟨hy₁u.1, hy₁u.2.trans hwle⟩ hy₂u heq
            · have hsp1 := hw_spec u₂ hu₂; have hsp2 := hw_spec u₁ hu₁
              have hwle := (hw_mono hu₂.1 hu₁.1 hle hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp1.2.2.2
                hsp2.1 hsp2.2.1 hsp2.2.2.1 hsp2.2.2.2).1
              exact hsp2.2.2.1 hy₁u ⟨hy₂u.1, hy₂u.2.trans hwle⟩ heq
      -- Build the bijection `φ_max : Icc s' u_max → Icc t' w_max`!
      have hmatch_max : ∀ x ∈ Icc s' u_max, ∃ y ∈ Icc t' w_max, b.pos y = a.pos x := fun x hx => by
        rcases hx.2.eq_or_lt with rfl | hlt
        · exact ⟨w_max, ⟨ht'_lt_wmax.le, le_rfl⟩, hpos_lim⟩
        · obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hE_ne hlt
          have hsp := hw_spec u hu
          have hsub := Icc_subset_Icc hrs'.le hu.1.2
          obtain ⟨φ, _, _, hφmem, _, _, _, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
            (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
          have hw_le : w_of u ≤ w_max := le_csSup hW_bdd ⟨u, hu, rfl⟩
          exact ⟨φ x, ⟨(hφmem x ⟨hx.1, hxu.le⟩).1, (hφmem x ⟨hx.1, hxu.le⟩).2.trans hw_le⟩, hφp x ⟨hx.1, hxu.le⟩⟩
      let φ_max : ℝ → ℝ := fun x => if hx : x ∈ Icc s' u_max then Classical.choose (hmatch_max x hx) else t'
      have hφm_mem : ∀ x ∈ Icc s' u_max, φ_max x ∈ Icc t' w_max := fun x hx => by
        simp only [φ_max, dif_pos hx]; exact (Classical.choose_spec (hmatch_max x hx)).1
      have hφm_pos : ∀ x ∈ Icc s' u_max, b.pos (φ_max x) = a.pos x := fun x hx => by
        simp only [φ_max, dif_pos hx]; exact (Classical.choose_spec (hmatch_max x hx)).2
      have hφm_s : φ_max s' = t' := hib_max (hφm_mem s' ⟨le_rfl, hs'_lt_umax.le⟩) ⟨le_rfl, ht'_lt_wmax.le⟩
        ((hφm_pos s' ⟨le_rfl, hs'_lt_umax.le⟩).trans hfa.2.2.2.2.1)
      have hφm_u : φ_max u_max = w_max := hib_max (hφm_mem u_max ⟨hs'_lt_umax.le, le_rfl⟩) ⟨ht'_lt_wmax.le, le_rfl⟩
        ((hφm_pos u_max ⟨hs'_lt_umax.le, le_rfl⟩).trans hpos_lim.symm)
      have hφm_mono : StrictMonoOn φ_max (Icc s' u_max) := by
        intro x₁ hx₁ x₂ hx₂ hlt
        rcases hx₂.2.eq_or_lt with rfl | hlt2
        · rw [hφm_u]
          refine lt_of_le_of_ne (hφm_mem x₁ hx₁).2 fun heq => hlt.ne ?_
          exact hia_max hx₁ hx₂ ((hφm_pos x₁ hx₁).symm.trans (by rw [heq, hpos_lim]))
        · obtain ⟨u, hu, hx₂u⟩ := exists_lt_of_lt_csSup hE_ne hlt2
          have hsp := hw_spec u hu
          have hsub := Icc_subset_Icc hrs'.le hu.1.2
          obtain ⟨φ, _, _, hφmem, hφm, _, _, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
            (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
          have hw_le : w_of u ≤ w_max := le_csSup hW_bdd ⟨u, hu, rfl⟩
          have he1 : φ_max x₁ = φ x₁ := hib_max (hφm_mem x₁ hx₁)
            ⟨(hφmem x₁ ⟨hx₁.1, (hlt.trans hx₂u).le⟩).1, (hφmem x₁ ⟨hx₁.1, (hlt.trans hx₂u).le⟩).2.trans hw_le⟩
            ((hφm_pos x₁ hx₁).trans (hφp x₁ ⟨hx₁.1, (hlt.trans hx₂u).le⟩).symm)
          have he2 : φ_max x₂ = φ x₂ := hib_max (hφm_mem x₂ hx₂)
            ⟨(hφmem x₂ ⟨hx₂.1, hx₂u.le⟩).1, (hφmem x₂ ⟨hx₂.1, hx₂u.le⟩).2.trans hw_le⟩
            ((hφm_pos x₂ hx₂).trans (hφp x₂ ⟨hx₂.1, hx₂u.le⟩).symm)
          rw [he1, he2]; exact hφm ⟨hx₁.1, (hlt.trans hx₂u).le⟩ ⟨hx₂.1, hx₂u.le⟩ hlt
      have hφm_surj : SurjOn φ_max (Icc s' u_max) (Icc t' w_max) := by
        intro y hy
        rcases hy.2.eq_or_lt with rfl | hlt
        · exact ⟨u_max, ⟨hs'_lt_umax.le, le_rfl⟩, hφm_u⟩
        · obtain ⟨u, hu, hyu⟩ := hy_below y ⟨hy.1, hlt⟩
          have hsp := hw_spec u hu
          have hsub := Icc_subset_Icc hrs'.le hu.1.2
          obtain ⟨φ, _, _, _, _, _, hsurj, hφp⟩ := exists_strictMono_of_piece_eq hu.1.1 hsp.2.1
            (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down _ hsp.1 hy.2) hsp.2.2.1 hsp.2.2.2.1
          obtain ⟨x, hx, hφx⟩ := hsurj hyu
          have hx' : x ∈ Icc s' u_max := ⟨hx.1, hx.2.trans (le_csSup hE_bdd hu)⟩
          exact ⟨x, hx', hib_max (hφm_mem x hx') hy ((hφm_pos x hx').trans (by rw [← hφp x hx, hφx]))⟩
      have hφm_cont : ContinuousOn φ_max (Icc s' u_max) := by
        rw [continuousOn_iff_continuous_restrict]
        let e : Icc s' u_max ≃o Icc t' w_max :=
          StrictMono.orderIsoOfSurjective
            (fun x : Icc s' u_max => (⟨φ_max x.1, hφm_mem x.1 x.2⟩ : Icc t' w_max))
            (fun x y hxy => hφm_mono x.2 y.2 hxy)
            (fun y => by obtain ⟨x, hx, hxy⟩ := hφm_surj y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
        exact continuous_subtype_val.comp e.toHomeomorph.continuous
      refine ⟨hib_max, piece_eq_of_strictMono_match hs'_lt_umax ht'_lt_wmax hca_max hcb_max
        hφm_s hφm_u hφm_mono hφm_cont hφm_pos, ?_⟩
      -- Secant condition on `Icc s' u_max`: for `x < u_max` pull from some `u ∈ E` with `x < u`;
      -- for `x = u_max` use local continuity of `a.arg`, `b.arg` on `Icc (u_max - δ) u_max`!
      intro x hx y hy hxy
      have hy_eq : y = φ_max x := hib_max hy (hφm_mem x hx) (hxy.trans (hφm_pos x hx).symm)
      rcases hx.2.eq_or_lt with rfl | hlt
      · -- Endpoint `x = u_max`, `y = w_max`!
        have hyw : y = w_max := hy_eq.trans hφm_u
        subst hyw
        obtain ⟨dA, hdA, _, _, _, hlA⟩ := (hfr.2.2 u_max humax_mem).1
        obtain ⟨dB, hdB, _, _, _, hlB⟩ := hb_loc w_max hwmax_I
        have hφ_at : ContinuousWithinAt φ_max (Icc s' u_max) u_max := hφm_cont u_max ⟨hs'_lt_umax.le, le_rfl⟩
        obtain ⟨δ₀, hδ₀, hballφ⟩ := Metric.continuousWithinAt_iff.1 hφ_at dB hdB
        let δ : ℝ := min (min (u_max - s') dA) (δ₀ / 2)
        have hδ : 0 < δ := lt_min (lt_min (sub_pos.2 hs'_lt_umax) hdA) (by positivity)
        have hI_sub : Icc (u_max - δ) u_max ⊆ Icc s' u_max := fun r hr =>
          ⟨by linarith [hr.1, min_le_left (min (u_max - s') dA) (δ₀ / 2), min_le_left (u_max - s') dA], hr.2⟩
        have hI_A : Icc (u_max - δ) u_max ⊆ Icc (u_max - dA) (u_max + dA) := fun r hr =>
          ⟨by linarith [hr.1, min_le_left (min (u_max - s') dA) (δ₀ / 2), min_le_right (u_max - s') dA],
           by linarith [hr.2]⟩
        have hI_B : ∀ r ∈ Icc (u_max - δ) u_max, φ_max r ∈ Icc (w_max - dB) (w_max + dB) := fun r hr => by
          have hd : dist r u_max < δ₀ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.2)]
            linarith [hr.1, min_le_right (min (u_max - s') dA) (δ₀ / 2)]
          have hfb := hballφ (hI_sub hr) hd
          rw [hφm_u, Real.dist_eq, abs_lt] at hfb
          exact ⟨by linarith, by linarith⟩
        let Tri : Set (ℝ × ℝ) := secantDomain (Icc (u_max - δ) u_max)
        have hTri_conv : Convex ℝ Tri := by
          rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁, hlt₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂, hlt₂⟩ α β hα hβ hab
          refine ⟨(convex_Icc _ _) hp₁ hp₂ hα hβ hab, (convex_Icc _ _) hq₁ hq₂ hα hβ hab, ?_⟩
          change α * p₁ + β * p₂ < α * q₁ + β * q₂
          rcases hα.eq_or_lt with rfl | hαp
          · have hβ1 : β = 1 := by linarith; subst hβ1; simpa using hlt₂
          · rcases hβ.eq_or_lt with rfl | hβp
            · have hα1 : α = 1 := by linarith; subst hα1; simpa using hlt₁
            · exact add_lt_add (mul_lt_mul_of_pos_left hlt₁ hαp) (mul_lt_mul_of_pos_left hlt₂ hβp)
        let Δ : ℝ × ℝ → ℝ := fun pq =>
          (a.offset + chi k * a.arg pq.1 pq.2) - (b.offset + chi k * b.arg (φ_max pq.1) (φ_max pq.2))
        have hΔ_cont : ContinuousOn Δ Tri := by
          have hA_c : ContinuousOn (fun pq : ℝ × ℝ => a.arg pq.1 pq.2) Tri :=
            hlA.1.mono fun pq ⟨hp, hq, hlt'⟩ => ⟨hI_A hp, hI_A hq, hlt'⟩
          have hB_c : ContinuousOn (fun pq : ℝ × ℝ => b.arg (φ_max pq.1) (φ_max pq.2)) Tri := by
            have hmap : MapsTo (fun pq : ℝ × ℝ => (φ_max pq.1, φ_max pq.2)) Tri (secantDomain (Icc (w_max - dB) (w_max + dB))) :=
              fun pq ⟨hp, hq, hlt'⟩ => ⟨hI_B pq.1 hp, hI_B pq.2 hq, hφm_mono (hI_sub hp) (hI_sub hq) hlt'⟩
            have hφ2_c : ContinuousOn (fun pq : ℝ × ℝ => (φ_max pq.1, φ_max pq.2)) Tri :=
              (hφm_cont.comp continuousOn_fst fun pq h => hI_sub h.1).prodMk
                (hφm_cont.comp continuousOn_snd fun pq h => hI_sub h.2.1)
            exact hlB.1.comp hφ2_c hmap
          exact (continuousOn_const.add (continuousOn_const.mul hA_c)).sub
            (continuousOn_const.add (continuousOn_const.mul hB_c))
        have hΔ_int : ∀ pq ∈ Tri, ∃ m : ℤ, Δ pq = (a.offset - b.offset) + chi k * ((m : ℝ) * fullTurn) := by
          rintro ⟨p, q⟩ ⟨hp, hq, hlt'⟩
          have hargA := hlA.2 ⟨p, q⟩ ⟨hI_A hp, hI_A hq, hlt'⟩
          have hargB := hlB.2 ⟨φ_max p, φ_max q⟩ ⟨hI_B p hp, hI_B q hq, hφm_mono (hI_sub hp) (hI_sub hq) hlt'⟩
          have hdiff_eq : b.pos (φ_max q) - b.pos (φ_max p) = a.pos q - a.pos p := by
            rw [hφm_pos q (hI_sub hq), hφm_pos p (hI_sub hp)]
          rw [hdiff_eq] at hargB
          have hne : a.pos q - a.pos p ≠ 0 := sub_ne_zero.2 fun h => hlt'.ne' (hia_max (hI_sub hq) (hI_sub hp) h)
          have hexp : Complex.exp (((a.arg p q - b.arg (φ_max p) (φ_max q) : ℝ) : ℂ) * Complex.I) = 1 := by
            have hnormc : (‖a.pos q - a.pos p‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne).ne'
            have hcis : Complex.exp ((a.arg p q : ℂ) * Complex.I) = Complex.exp ((b.arg (φ_max p) (φ_max q) : ℂ) * Complex.I) :=
              mul_left_cancel₀ hnormc (hargA.2.symm.trans hargB.2)
            rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hcis, div_self (Complex.exp_ne_zero _)]
          obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
          have hreal : a.arg p q - b.arg (φ_max p) (φ_max q) = (m : ℝ) * fullTurn := by
            have him := congrArg Complex.im hm; simp [fullTurn] at him; linarith
          refine ⟨m, ?_⟩; dsimp only [Δ]; rw [← hreal]; ring
        -- Pick `u ∈ E` with `u_max - δ / 2 < u < u_max`; `agreesOn` on `[s', u]` gives a point in `Tri` where `Δ = 0`!
        obtain ⟨u, hu, hgu⟩ := exists_lt_of_lt_csSup hE_ne (by linarith : u_max - δ / 2 < u_max)
        have hult : u < u_max := lt_of_le_of_ne (le_csSup hE_bdd hu) fun h => hmem_E (h ▸ hu)
        have hsp := hw_spec u hu
        have hφu_eq : φ_max u = w_of u := hib_max (hφm_mem u ⟨hu.1.1.le, hult.le⟩)
          ⟨hsp.2.1.le, le_csSup hW_bdd ⟨u, hu, rfl⟩⟩ ((hφm_pos u ⟨hu.1.1.le, hult.le⟩).trans (hw_pos_eq u hu).symm)
        have hex_zero : ∃ pq₀ ∈ Tri, Δ pq₀ = 0 := by
          have h1 := hsp.2.2.2.2 u ⟨hu.1.1.le, le_rfl⟩ (w_of u) ⟨hsp.2.1.le, le_rfl⟩ (hw_pos_eq u hu).symm
          obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
          have hφ_at_u : ContinuousAt φ_max u := hφm_cont.continuousAt (Icc_mem_nhds hu.1.1 hult)
          obtain ⟨η', hη', hball_u⟩ := Metric.continuousAt_iff.1 hφ_at_u (ε / 4) (by positivity)
          let η : ℝ := min (min (δ / 4) (ε / 4)) (η' / 2)
          have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
          let p₀ := u - η
          have hp₀ : p₀ ∈ Icc (u_max - δ) u_max := ⟨by linarith [min_le_left (min (δ / 4) (ε / 4)) (η' / 2), min_le_left (δ / 4) (ε / 4)], by linarith⟩
          have hu_tri : u ∈ Icc (u_max - δ) u_max := ⟨by linarith, hult.le⟩
          refine ⟨(p₀, u), ⟨hp₀, hu_tri, by linarith⟩, ?_⟩
          have hdp : dist (p₀, φ_max p₀) (u, w_of u) < ε := by
            rw [Prod.dist_eq]
            refine max_lt ?_ ?_
            · rw [Real.dist_eq]; simp only [p₀, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
              linarith [min_le_left (min (δ / 4) (ε / 4)) (η' / 2), min_le_right (δ / 4) (ε / 4)]
            · have hdu : dist p₀ u < η' := by
                rw [Real.dist_eq]; simp only [p₀, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
                linarith [min_le_right (min (δ / 4) (ε / 4)) (η' / 2)]
              have := hball_u hdu; rw [hφu_eq] at this; linarith
          have hdq : dist (u, φ_max u) (u, w_of u) < ε := by rw [hφu_eq, dist_self]; exact hε
          have hz := hball (by rw [Prod.dist_eq]; exact max_lt hdp hdq)
          have hp₀_lt_u : p₀ < u := by linarith
          have hφp₀_mem : φ_max p₀ ∈ Icc t' (w_of u) :=
            ⟨(hφm_mem p₀ (hI_sub hp₀)).1, hφu_eq ▸ (hφm_mono (hI_sub hp₀) (hI_sub hu_tri) hp₀_lt_u).le⟩
          have heq0 := hz ⟨(hI_sub hp₀).1, hp₀_lt_u.le⟩ hφp₀_mem ⟨hu.1.1.le, le_rfl⟩ (hφu_eq ▸ ⟨hsp.2.1.le, le_rfl⟩)
            hp₀_lt_u (hφm_mono (hI_sub hp₀) (hI_sub hu_tri) hp₀_lt_u)
            (hφm_pos p₀ (hI_sub hp₀)).symm (hφm_pos u (hI_sub hu_tri)).symm
          dsimp only [Δ]; linarith
        obtain ⟨pq₀, hpq₀, hΔ₀⟩ := hex_zero
        have hΔ_zero : ∀ pq ∈ Tri, Δ pq = 0 := fun pq hpq => by
          have hconn : IsConnected (Δ '' Tri) := (hTri_conv.isConnected ⟨pq₀, hpq₀⟩).image Δ hΔ_cont
          have hcount : (Δ '' Tri).Countable :=
            (Set.countable_range (fun m : ℤ => (a.offset - b.offset) + chi k * ((m : ℝ) * fullTurn))).mono
              (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨m, hm⟩ := hΔ_int z hz; exact ⟨m, hm.symm⟩)
          exact (hconn.isPreconnected.subsingleton_of_countable hcount ⟨pq, hpq, rfl⟩ ⟨pq₀, hpq₀, rfl⟩).trans hΔ₀
        have hnhd : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((u_max, w_max), (u_max, w_max)),
            u_max - δ < z.1.1 ∧ u_max - δ < z.2.1 := by
          have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u_max, w_max), u_max - δ < p.1 :=
            continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
          exact (continuous_fst.continuousAt.eventually h1).and (continuous_snd.continuousAt.eventually h1)
        filter_upwards [hnhd] with z ⟨hp_gt, hq_gt⟩ hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
        have hp2_eq : z.1.2 = φ_max z.1.1 := hib_max hp2 (hφm_mem z.1.1 hp1) (h1.symm.trans (hφm_pos z.1.1 hp1).symm)
        have hq2_eq : z.2.2 = φ_max z.2.1 := hib_max hq2 (hφm_mem z.2.1 hq1) (h2.symm.trans (hφm_pos z.2.1 hq1).symm)
        have h0 := hΔ_zero (z.1.1, z.2.1) ⟨⟨hp_gt.le, hp1.2⟩, ⟨hq_gt.le, hq1.2⟩, hlt1⟩
        dsimp only [Δ] at h0; rw [← hp2_eq, ← hq2_eq] at h0; linarith
      · -- Interior point `x < u_max`: pick `u ∈ E` with `x < u < u_max`!
        obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hE_ne hlt
        have hsp := hw_spec u hu
        have hult : u < u_max := lt_of_le_of_ne (le_csSup hE_bdd hu) fun h => hmem_E (h ▸ hu)
        have hφu_eq : φ_max u = w_of u := hib_max (hφm_mem u ⟨hu.1.1.le, hult.le⟩)
          ⟨hsp.2.1.le, le_csSup hW_bdd ⟨u, hu, rfl⟩⟩ ((hφm_pos u ⟨hu.1.1.le, hult.le⟩).trans (hw_pos_eq u hu).symm)
        have hy_lt : y < w_of u := by
          rw [hy_eq, ← hφu_eq]; exact hφm_mono hx ⟨hu.1.1.le, hult.le⟩ hxu
        have hnhd : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((x, y), (x, y)),
            z.1.1 < u ∧ z.1.2 < w_of u ∧ z.2.1 < u ∧ z.2.2 < w_of u := by
          have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), p.1 < u ∧ p.2 < w_of u :=
            (continuous_fst.continuousAt.eventually (gt_mem_nhds hxu)).and
              (continuous_snd.continuousAt.eventually (gt_mem_nhds hy_lt))
          exact (continuous_fst.continuousAt.eventually h1).and (continuous_snd.continuousAt.eventually h1)
        filter_upwards [hsp.2.2.2.2 x ⟨hx.1, hxu.le⟩ y ⟨hy.1, hy_lt.le⟩ hxy, hnhd] with z hz hn hp1 hp2 hq1 hq2 hlt1 hlt2 h1 h2
        exact hz ⟨hp1.1, hn.1.1.le⟩ ⟨hp2.1, hn.1.2.le⟩ ⟨hq1.1, hn.2.1.le⟩ ⟨hq2.1, hn.2.2.le⟩ hlt1 hlt2 h1 h2
  -- Now prove `u_max = v`! If `u_max < v`, persistence at `(u_max, w_max)` extends past `u_max`!
  have humax_eq_v : u_max = v := by
    by_contra hne
    have hlt_v : u_max < v := lt_of_le_of_ne humax_le_v hne
    have hfr_u : FreshInterval a r u_max :=
      ⟨hrs'.trans hs'_lt_umax, fun x hx => hfr.2.1 ⟨hx.1, hx.2.trans humax_le_v⟩,
        fun x hx => hfr.2.2 x ⟨hx.1, hx.2.trans humax_le_v⟩⟩
    have hdisj_u : Disjoint (closure (b.pos '' (b.I ∩ Iio t'))) (a.pos '' Ioc s' u_max) :=
      hdisj_cl.mono_right (image_mono (Ioc_subset_Ioc_right humax_le_v))
    have hfr_b : FreshInterval b t' w_max :=
      fresh_on_shared_stretch hfr_u hrs' hs'_lt_umax ht'_lt_wmax
        (fun y hy => hb_down w_max hwmax_I hy.2) (hb_cont.mono fun y hy => hb_down w_max hwmax_I hy.2)
        humax_in_E.1 (fun y hy => hb_loc y (hb_down w_max hwmax_I hy.2))
        humax_in_E.2 hdisj_u hft'
    have hpos_uw : a.pos u_max = b.pos w_max := by
      have hsub := Icc_subset_Icc hrs'.le humax_le_v
      obtain ⟨φ, _, hφu, _, _, _, _, hφp⟩ := exists_strictMono_of_piece_eq hs'_lt_umax ht'_lt_wmax
        (hca.mono hsub) (hia.mono hsub) (hb_cont.mono fun y hy => hb_down w_max hwmax_I hy.2) humax_in_E.1 humax_in_E.2.1
      rw [← hφu]; exact (hφp u_max ⟨hs'_lt_umax.le, le_rfl⟩).symm
    have hfreshAt : a.freshAt b u_max w_max :=
      ⟨hfr.2.2 u_max humax_mem, hfr_b.2.2 w_max ⟨ht'_lt_wmax.le, le_rfl⟩, hpos_uw⟩
    have hmatchedIn : a.matchedIn b k u_max w_max :=
      ⟨s', hfr.2.1 ⟨hrs'.le, hs'v.le⟩, t', ht'I, hs'_lt_umax, ht'_lt_wmax, humax_in_E.2⟩
    obtain ⟨u₂, hu₂I, v₂, hv₂I, hu_lt_2, hw_lt_2, hag₂⟩ := hpersist u_max w_max hfreshAt hmatchedIn
    have hca₂ : ContinuousOn a.pos (Icc u_max u₂) := ha_cont.mono fun x hx => ha_down u₂ hu₂I hx.2
    have hcb₂ : ContinuousOn b.pos (Icc w_max v₂) := hb_cont.mono fun y hy => hb_down v₂ hv₂I hy.2
    obtain ⟨u_next, hu_next, w_next, hw_next, _, hib_next, hag_next⟩ :=
      initial_simple_agreesOn hu_lt_2 hw_lt_2 hlt_v hca₂ hcb₂
        (hfr.2.2 u_max humax_mem).1 (hb_loc w_max hwmax_I) hag₂
    have hu_next_le_v : u_next ≤ v := hu_next.2.trans (min_le_right _ _)
    have hw_next_I : w_next ∈ b.I := hb_down v₂ hv₂I hw_next.2
    -- Show `InjOn b.pos (Icc t' w_next)`: on `[t', w_max]` and `[w_max, w_next]` separately, and across `w_max`
    -- via `InjOn a.pos (Icc r v)`!
    have hib_comb : InjOn b.pos (Icc t' w_next) := by
      have hsub1 := Icc_subset_Icc hrs'.le humax_le_v
      have hsub2 := Icc_subset_Icc (hrs'.le.trans hs'_lt_umax.le) hu_next_le_v
      obtain ⟨φ₁, _, _, _, _, _, hsurj₁, hφ₁p⟩ := exists_strictMono_of_piece_eq hs'_lt_umax ht'_lt_wmax
        (hca.mono hsub1) (hia.mono hsub1) (hb_cont.mono fun y hy => hb_down w_max hwmax_I hy.2) humax_in_E.1 humax_in_E.2.1
      obtain ⟨φ₂, _, _, _, _, _, hsurj₂, hφ₂p⟩ := exists_strictMono_of_piece_eq hu_next.1 hw_next.1
        (hca.mono hsub2) (hia.mono hsub2) (hb_cont.mono fun y hy => hb_down w_next hw_next_I hy.2) hib_next hag_next.1
      intro y₁ hy₁ y₂ hy₂ heq
      by_cases h1 : y₁ ≤ w_max
      · by_cases h2 : y₂ ≤ w_max
        · exact humax_in_E.1 ⟨hy₁.1, h1⟩ ⟨hy₂.1, h2⟩ heq
        · have h2' : w_max ≤ y₂ := le_of_not_ge h2
          obtain ⟨x₁, hx₁, rfl⟩ := hsurj₁ ⟨hy₁.1, h1⟩
          obtain ⟨x₂, hx₂, rfl⟩ := hsurj₂ ⟨h2', hy₂.2⟩
          have hx_eq : x₁ = x₂ := hia (hsub1 hx₁) (hsub2 hx₂) ((hφ₁p x₁ hx₁).symm.trans (heq.trans (hφ₂p x₂ hx₂)))
          have hxu : x₁ = u_max := le_antisymm hx₁.2 (hx_eq ▸ hx₂.1)
          have h1eq : φ₁ x₁ = w_max := humax_in_E.1 ⟨hy₁.1, h1⟩ ⟨ht'_lt_wmax.le, le_rfl⟩
            ((hφ₁p x₁ hx₁).trans (by rw [hxu, hpos_uw]))
          have h2eq : φ₂ x₂ = w_max := hib_next ⟨h2', hy₂.2⟩ ⟨le_rfl, hw_next.1.le⟩
            ((hφ₂p x₂ hx₂).trans (by rw [← hx_eq, hxu, hpos_uw]))
          exact h1eq.trans h2eq.symm
      · have h1' : w_max ≤ y₁ := le_of_not_ge h1
        by_cases h2 : y₂ ≤ w_max
        · obtain ⟨x₁, hx₁, rfl⟩ := hsurj₂ ⟨h1', hy₁.2⟩
          obtain ⟨x₂, hx₂, rfl⟩ := hsurj₁ ⟨hy₂.1, h2⟩
          have hx_eq : x₁ = x₂ := hia (hsub2 hx₁) (hsub1 hx₂) ((hφ₂p x₁ hx₁).symm.trans (heq.trans (hφ₁p x₂ hx₂)))
          have hxu : x₂ = u_max := le_antisymm hx₂.2 (hx_eq ▸ hx₁.1)
          have h1eq : φ₂ x₁ = w_max := hib_next ⟨h1', hy₁.2⟩ ⟨le_rfl, hw_next.1.le⟩
            ((hφ₂p x₁ hx₁).trans (by rw [hx_eq, hxu, hpos_uw]))
          have h2eq : φ₁ x₂ = w_max := humax_in_E.1 ⟨hy₂.1, h2⟩ ⟨ht'_lt_wmax.le, le_rfl⟩
            ((hφ₁p x₂ hx₂).trans (by rw [hxu, hpos_uw]))
          exact h1eq.trans h2eq.symm
        · exact hib_next ⟨h1', hy₁.2⟩ ⟨le_of_not_ge h2, hy₂.2⟩ heq
    have hag_comb : a.agreesOn b k s' u_next t' w_next :=
      agreesOn_concat hk hs'_lt_umax hu_next.1 ht'_lt_wmax hw_next.1
        (hca.mono (Icc_subset_Icc hrs'.le hu_next_le_v))
        (hia.mono (Icc_subset_Icc hrs'.le hu_next_le_v))
        (hb_cont.mono fun y hy => hb_down w_next hw_next_I hy.2) hib_comb
        (hfr.2.2 u_max humax_mem).1 (hb_loc w_max hwmax_I) humax_in_E.2 hag_next
    have hu_next_in_E : u_next ∈ E :=
      ⟨⟨hs'_lt_umax.trans hu_next.1, hu_next_le_v⟩, w_next, hw_next_I, ht'_lt_wmax.trans hw_next.1, hib_comb, hag_comb⟩
    exact not_lt.2 (le_csSup hE_bdd hu_next_in_E) hu_next.1
  subst humax_eq_v
  have hfr_b : FreshInterval b t' w_max :=
    fresh_on_shared_stretch hfr hrs' hs'v ht'_lt_wmax
      (fun y hy => hb_down w_max hwmax_I hy.2) (hb_cont.mono fun y hy => hb_down w_max hwmax_I hy.2)
      humax_in_E.1 (fun y hy => hb_loc y (hb_down w_max hwmax_I hy.2))
      humax_in_E.2 hdisj_cl hft'
  exact ⟨w_max, hwmax_I, ht'_lt_wmax, humax_in_E.2, hfr_b, hdisj_v⟩

end IGBlueprint.Lib.N27_3
