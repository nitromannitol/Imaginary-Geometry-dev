import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.CurveMeasCore

/-!
77.4, curve facts about a path held between two of its stubs.

A path whose logarithm is a proper simple line has no small loops. `split` cuts it at the ends of its two stubs, and
`near_mid` says that a path of this kind which is close to stub, arc, stub in the curve metric has its middle part in
every open set which holds the arc and its sectors at both ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Stubs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

local notation "I01" => Icc (0 : ℝ) 1

attribute [local instance] sphMetric sph_secondCountable

/-! ## Three curve identities (copied: their modules import the ordered data, which the 77 roots restate) -/

theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I01) {Φ : SphereMap} (hΦ : ContinuousOn Φ (F '' I01)) :
    (Curve.ofFun F).map Φ = Curve.ofFun (Φ ∘ F) := by
  let p : RawCurve := ⟨fun u => F u, hF.domRestrict⟩
  have hK : IsCompact (F '' I01) := isCompact_Icc.image_of_continuousOn hF
  rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl, N17_2Chart.map_ofRaw hK (fun u => mem_image_of_mem F u.2) hΦ]
  exact (N1_2.ofFun_eq_ofRaw fun _ => rfl).symm

section

open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked ofFun_reparam)

def cat {α : Type} (F G : ℝ → α) (t : ℝ) : α := if t ≤ 1/2 then F (2*t) else G (2*t-1)

theorem cat_l {α : Type} (F G : ℝ → α) {t : ℝ} (h : t ≤ 1/2) : cat F G t = F (2*t) := ite_eq_left h
theorem cat_r {α : Type} (F G : ℝ → α) {t : ℝ} (h : 1/2 < t) : cat F G t = G (2*t-1) := ite_eq_right (not_le.2 h)

/-- Two monotone surjections, one after the other. -/
theorem cat_clk {φ ψ : ℝ → ℝ} {p w q : ℝ} (hpw : p ≤ w) (hwq : w ≤ q) (h1 : MonotoneOn φ (Icc 0 1)) (h2 : MapsTo φ (Icc 0 1) (Icc p w))
    (h3 : SurjOn φ (Icc 0 1) (Icc p w)) (h1' : MonotoneOn ψ (Icc 0 1)) (h2' : MapsTo ψ (Icc 0 1) (Icc w q))
    (h3' : SurjOn ψ (Icc 0 1) (Icc w q)) :
    MonotoneOn (cat φ ψ) (Icc 0 1) ∧ MapsTo (cat φ ψ) (Icc 0 1) (Icc p q) ∧ SurjOn (cat φ ψ) (Icc 0 1) (Icc p q) := by
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1/2 → 2*t ∈ Icc (0 : ℝ) 1 := fun t ht h => ⟨by linarith [ht.1], by linarith⟩
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, 1/2 < t → 2*t-1 ∈ Icc (0 : ℝ) 1 := fun t ht h => ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_, fun v hv => ?_⟩
  · rcases le_or_gt t (1/2) with h | h
    · rw [cat_l _ _ h, cat_l _ _ (hst.trans h)]; exact h1 (hl s hs (hst.trans h)) (hl t ht h) (by linarith)
    · rw [cat_r _ _ h]
      rcases le_or_gt s (1/2) with h' | h'
      · rw [cat_l _ _ h']; exact (h2 (hl s hs h')).2.trans (h2' (hr t ht h)).1
      · rw [cat_r _ _ h']; exact h1' (hr s hs h') (hr t ht h) (by linarith)
  · rcases le_or_gt t (1/2) with h | h
    · rw [cat_l _ _ h]; exact ⟨(h2 (hl t ht h)).1, (h2 (hl t ht h)).2.trans hwq⟩
    · rw [cat_r _ _ h]; exact ⟨hpw.trans (h2' (hr t ht h)).1, (h2' (hr t ht h)).2⟩
  · rcases le_or_gt v w with h | h
    · obtain ⟨r, hr', e⟩ := h3 ⟨hv.1, h⟩
      refine ⟨r/2, ⟨by linarith [hr'.1], by linarith [hr'.2]⟩, ?_⟩
      rw [cat_l _ _ (by linarith [hr'.2]), show 2*(r/2) = r by ring, e]
    · obtain ⟨r, hr', e⟩ := h3' ⟨h.le, hv.2⟩
      rcases hr'.1.eq_or_lt with h0 | h0
      · have h5 := (h2' (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)).1
        -- `ψ 0 = v > w`: impossible, because `w` is a value of the monotone `ψ`
        obtain ⟨r', hr'', e'⟩ := h3' (show w ∈ Icc w q from ⟨le_rfl, hwq⟩)
        have := h1' ⟨le_rfl, zero_le_one⟩ hr'' hr''.1
        rw [e', h0, e] at this; linarith
      · refine ⟨(r+1)/2, ⟨by linarith, by linarith [hr'.2]⟩, ?_⟩
        rw [cat_r _ _ (by linarith), show 2*((r+1)/2)-1 = r by ring, e]

theorem join_fun {F G : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) (h : F 1 = G 0) :
    (Curve.ofFun F).join (Curve.ofFun G) = Curve.ofFun (cat F G) := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  obtain ⟨ψ, hψ⟩ := exists_clocked hG
  have hab : (Curve.ofFun F).finish = (Curve.ofFun G).start := by rw [hφ.finish, hψ.start, h]
  obtain ⟨h1, h2, h3⟩ := cat_clk (φ := fun t => φ t / 2) (ψ := fun t => (1 + ψ t)/2) (p := 0) (w := 1/2) (q := 1) (by norm_num) (by norm_num)
    (fun s hs t ht hst => by have := hφ.mono hs ht hst; simp only; linarith)
    (fun t ht => ⟨by linarith [(hφ.maps ht).1], by linarith [(hφ.maps ht).2]⟩)
    (fun v hv => by
      obtain ⟨r, hr, e⟩ := hφ.surj (show 2*v ∈ Icc (0:ℝ) 1 from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      exact ⟨r, hr, by simp only [e]; ring⟩)
    (fun s hs t ht hst => by have := hψ.mono hs ht hst; simp only; linarith)
    (fun t ht => ⟨by linarith [(hψ.maps ht).1], by linarith [(hψ.maps ht).2]⟩)
    (fun v hv => by
      obtain ⟨r, hr, e⟩ := hψ.surj (show 2*v-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      exact ⟨r, hr, by simp only [e]; ring⟩)
  refine (ofFun_reparam (g := cat (Curve.ofFun F).run (Curve.ofFun G).run) (N1_1J.continuous_joinF hab).continuousOn
    ⟨h1, h2, h3⟩ fun t ht => ?_).symm
  rcases le_or_gt t (1/2) with h' | h'
  · have ht' : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    rw [cat_l F G h', cat_l (fun t => φ t / 2) _ h', cat_l _ _ (by linarith [(hφ.maps ht').2]), mul_div_cancel₀ _ two_ne_zero, hφ.run _ ht']
  · have ht' : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rw [cat_r F G h', cat_r (fun t => φ t / 2) _ h', ← hψ.run _ ht']
    rcases (hψ.maps ht').1.eq_or_lt with h0 | h0
    · rw [← h0, cat_l _ _ (by norm_num)]
      norm_num; exact hab
    · rw [cat_r _ _ (by linarith)]; congr 1; ring

theorem join_adj (c : Curve) {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e) : (c.part a b).join (c.part b e) = c.part a e := by
  have hF : ∀ x y : ℝ, ContinuousOn (fun s => c.run (x + (y - x) * s)) (Icc 0 1) := fun x y => ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  show (Curve.ofFun fun s => c.run (a + (b - a) * s)).join (Curve.ofFun fun s => c.run (b + (e - b) * s)) = Curve.ofFun fun s => c.run (a + (e - a) * s)
  rw [join_fun (hF a b) (hF b e) (by simp)]
  rcases (hab.trans hbe).eq_or_lt with h | h
  · obtain rfl : a = b := le_antisymm hab (hbe.trans h.ge)
    subst h
    refine N1_2.ofFun_congr fun s _ => ?_
    unfold cat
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
      unfold cat
      simp only [hg]
      split_ifs <;> rfl

end

/-! ## Logarithmic lifts -/

/-- Two continuous logarithms of one function on an interval which agree at the left end agree at the right end. -/
theorem exp_lift_eq {L M : ℝ → ℂ} {v w : ℝ} (hvw : v ≤ w) (hL : ContinuousOn L (Icc v w))
    (hM : ContinuousOn M (Icc v w)) (he : ∀ z ∈ Icc v w, Complex.exp (L z) = Complex.exp (M z))
    (h0 : L v = M v) : L w = M w := by
  set k : ℝ → ℝ := fun z => (L z - M z).im / (2 * π) with hk
  have hkc : ContinuousOn k (Icc v w) := (Complex.continuous_im.comp_continuousOn (hL.sub hM)).div_const _
  have hint : ∀ z ∈ Icc v w, ∃ n : ℤ, L z - M z = n * (2 * π * Complex.I) := by
    intro z hz
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, he z hz, div_self (Complex.exp_ne_zero _)]
  have hkn : ∀ z ∈ Icc v w, ∀ n : ℤ, L z - M z = n * (2 * π * Complex.I) → k z = n := by
    intro z _ n hn
    have h2 : (2 * π : ℝ) ≠ 0 := by positivity
    simp only [hk, hn]
    rw [show ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) by simp]
    field_simp
  obtain ⟨n, hn⟩ := hint w (right_mem_Icc.2 hvw)
  have hv0 : k v = 0 := by simp [hk, h0]
  have hwn := hkn w (right_mem_Icc.2 hvw) n hn
  rcases eq_or_ne n 0 with h | h
  · rw [h] at hn
    simpa [sub_eq_zero] using hn
  exfalso
  have key : ∀ c : ℝ, 0 < |c| → |c| < 1 → c ∈ uIcc (k v) (k w) → False := by
    intro c hc0 hc1 hc
    have hc' : c ∈ k '' Icc v w := by
      have := intermediate_value_uIcc (f := k) (a := v) (b := w) (by rwa [uIcc_of_le hvw])
      rw [uIcc_of_le hvw] at this
      exact this hc
    obtain ⟨z, hz, hzc⟩ := hc'
    obtain ⟨m, hm⟩ := hint z hz
    rw [hkn z hz m hm] at hzc
    subst hzc
    have h1 : (0 : ℤ) < |m| := by exact_mod_cast hc0
    have h2 : |m| < 1 := by exact_mod_cast hc1
    omega
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    refine key (-(1 / 2)) (by rw [abs_neg, h12]; norm_num) (by rw [abs_neg, h12]; norm_num) ?_
    rw [hv0, hwn, uIcc_of_ge (by linarith)]
    exact ⟨by linarith, by norm_num⟩
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    refine key (1 / 2) (by rw [h12]; norm_num) (by rw [h12]; norm_num) ?_
    rw [hv0, hwn, uIcc_of_le (by linarith)]
    exact ⟨by norm_num, by linarith⟩

/-- The path is the exponential of a continuous injective logarithm, from 0 to the pole. -/
def HasLog (X : Curve) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Ioo 0 1) ∧ InjOn L (Ioo 0 1) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, X.run u = pt (Complex.exp (L u))) ∧ X.run 0 = pt 0 ∧ X.run 1 = pole

theorem tendsto_logit_zero : Tendsto N29_5.logit (𝓝[>] 0) atBot := by
  have h : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun u : ℝ => u / (1 - u)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
      exact div_pos hu.1 (by linarith [hu.2])
  exact Real.tendsto_log_nhdsGT_zero.comp h

theorem tendsto_logit_one : Tendsto N29_5.logit (𝓝[<] 1) atTop := by
  have h : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[<] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.2 (mem_Iio.1 hu)
    have h2 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact (h2.pos_mul_atTop zero_lt_one h1).congr fun u => (div_eq_mul_inv _ _).symm
  exact Real.tendsto_log_atTop.comp h

theorem continuousOn_logit : ContinuousOn N29_5.logit (Ioo 0 1) := by
  refine ContinuousOn.log ?_ fun u hu => (div_pos hu.1 (by linarith [hu.2])).ne'
  exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun u hu => by
    exact sub_ne_zero.2 (ne_of_gt hu.2)

theorem injOn_logit : InjOn N29_5.logit (Ioo 0 1) := by
  intro a ha b hb h
  have h1 : (0 : ℝ) < 1 - a := by linarith [ha.2]
  have h2 : (0 : ℝ) < 1 - b := by linarith [hb.2]
  have := Real.log_injOn_pos (div_pos ha.1 h1) (div_pos hb.1 h2) h
  rw [div_eq_div_iff h1.ne' h2.ne'] at this
  linarith

theorem hasLog_of_lifts (a : Passage) (X : Curve) (hl : a.line) (hX : a.packedLine.map expPacked = X) :
    HasLog X := by
  have hf := N29_5.properLine_of_line hl
  set G : ℝ → Sph := fun u => expPacked (N29_5.packedPath a.pos u) with hG
  have hmid : ∀ u ∈ Ioo (0 : ℝ) 1, G u = pt (Complex.exp (a.pos (N29_5.logit u))) := by
    intro u hu
    have h1 : N29_5.packedPath a.pos u = packed (a.pos (N29_5.logit u)) := by
      unfold N29_5.packedPath N29_5.phi
      rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
      exact (N29_5.packed_eq _).symm
    simp only [hG, h1, N34_3.expPacked_packed_gap]
  have h0 : G 0 = pt 0 := by
    have : N29_5.packedPath a.pos 0 = pt (-1) := by simp [N29_5.packedPath, N29_5.phi]
    simp only [hG, this, N34_3.expPacked_neg_one]
  have h1 : G 1 = pole := by
    have : N29_5.packedPath a.pos 1 = pt 1 := by
      unfold N29_5.packedPath N29_5.phi
      rw [if_neg (by norm_num), if_pos le_rfl]
    simp only [hG, this, N34_3.expPacked_one]
  have hposc : ContinuousOn (fun u => a.pos (N29_5.logit u)) (Ioo 0 1) :=
    hl.2.1.comp_continuousOn continuousOn_logit
  have hGc : ContinuousOn G I01 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h
      have : Tendsto G (𝓝[>] 0) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[>] 0) (𝓝 0) :=
          Complex.tendsto_exp_comap_re_atBot.comp
            (tendsto_comap_iff.2 (hl.2.2.2.1.comp tendsto_logit_zero))
        refine ((OnePoint.continuous_coe.tendsto 0).comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
      have h3 : ContinuousWithinAt G (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        show Tendsto G (𝓝[>] 0) (𝓝 (G 0))
        rwa [h0]
      exact h3.mono Icc_subset_Ici_self
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · subst h'
      have : Tendsto G (𝓝[<] 1) (𝓝 pole) := by
        have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[<] 1) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
          exact Complex.tendsto_exp_comap_re_atTop.comp
            (tendsto_comap_iff.2 (hl.2.2.2.2.comp tendsto_logit_one))
        refine (OnePoint.tendsto_coe_infty.comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
      have h3 : ContinuousWithinAt G (Iic 1) 1 := by
        rw [← continuousWithinAt_Iio_iff_Iic]
        show Tendsto G (𝓝[<] 1) (𝓝 (G 1))
        rwa [h1]
      exact h3.mono Icc_subset_Iic_self
    have hm : u ∈ Ioo (0 : ℝ) 1 := ⟨h, h'⟩
    have h2 : ContinuousOn G (Ioo 0 1) :=
      (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn hposc)).congr
        fun v hv => hmid v hv
    exact (h2.continuousAt (isOpen_Ioo.mem_nhds hm)).continuousWithinAt
  have hXG : X = Curve.ofFun G := by
    rw [← hX, N29_5.packedLine_eq]
    have hF := (N29_5.line_facts hf).1
    exact map_ofFun hF (N62_7Fin.contOn_image hF hGc)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hGc
  have hφr := hφ.run
  rw [← hXG] at hφr
  have hne : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ c ∈ Icc x y, G c ≠ G x := by
    intro x y hx hxy hy
    by_contra hcon
    push Not at hcon
    set v := x + (y - x) / 3 with hv
    set w := x + (y - x) * (2 / 3) with hw
    have hvw : v ≤ w := by rw [hv, hw]; linarith
    have hsub : Icc v w ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨lt_of_lt_of_le (by rw [hv]; linarith) hz.1, lt_of_le_of_lt hz.2 (by rw [hw]; linarith)⟩
    have hsub' : Icc v w ⊆ Icc x y := fun z hz =>
      ⟨(show x ≤ v by rw [hv]; linarith).trans hz.1, hz.2.trans (by rw [hw]; linarith)⟩
    have hexp : ∀ z ∈ Icc v w, Complex.exp (a.pos (N29_5.logit v)) = Complex.exp (a.pos (N29_5.logit z)) := by
      intro z hz
      have h2 : G z = G v := by rw [hcon z (hsub' hz), hcon v (hsub' (left_mem_Icc.2 hvw))]
      rw [hmid z (hsub hz), hmid v (hsub (left_mem_Icc.2 hvw))] at h2
      exact (OnePoint.coe_injective h2).symm
    have h3 := exp_lift_eq (L := fun _ => a.pos (N29_5.logit v)) (M := fun z => a.pos (N29_5.logit z)) hvw
      continuousOn_const (hposc.mono hsub) hexp rfl
    have h4 := injOn_logit (hsub (left_mem_Icc.2 hvw)) (hsub (right_mem_Icc.2 hvw)) (hl.2.2.1 h3)
    rw [hv, hw] at h4
    linarith
  have hs := hφ.toClk
  have hsm : StrictMonoOn φ I01 := by
    intro x hx y hy hxy
    refine lt_of_le_of_ne (hs.mono hx hy hxy.le) fun he => ?_
    obtain ⟨c, hc, h2⟩ := hne x y hx.1 hxy hy.2
    have hc' : c ∈ I01 := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    refine h2 ?_
    have e1 := hφr c hc'
    have e2 := hφr x hx
    rw [← e1, ← e2]
    congr 1
    exact le_antisymm (he ▸ hs.mono hc' hy hc.2) (hs.mono hx hc' hc.1)
  let ψ : unitInterval → unitInterval := fun u => ⟨φ u, hs.maps u.2⟩
  have hψm : StrictMono ψ := fun x y hxy => hsm x.2 y.2 hxy
  have hψs : Function.Surjective ψ := fun y => by
    obtain ⟨x, hx, e⟩ := hs.surj y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let e := StrictMono.orderIsoOfSurjective ψ hψm hψs
  set χ : ℝ → ℝ := fun t => (e.symm (projIcc 0 1 zero_le_one t) : ℝ) with hχ
  have hχc : Continuous χ := continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hχφ : ∀ t ∈ I01, φ (χ t) = t := by
    intro t ht
    have h2 : ψ (e.symm (projIcc 0 1 zero_le_one t)) = projIcc 0 1 zero_le_one t :=
      e.apply_symm_apply _
    rw [projIcc_of_mem zero_le_one ht] at h2
    have h3 := congrArg Subtype.val h2
    simp only [hχ, projIcc_of_mem zero_le_one ht]
    exact h3
  have hχI : ∀ t, χ t ∈ I01 := fun t => (e.symm _).2
  have hχo : ∀ t ∈ Ioo (0 : ℝ) 1, χ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have h2 := hχφ t (Ioo_subset_Icc_self ht)
    refine ⟨lt_of_le_of_ne (hχI t).1 fun h => ?_, lt_of_le_of_ne (hχI t).2 fun h => ?_⟩
    · rw [← h, hs.zero] at h2; linarith [ht.1]
    · rw [h, hs.one] at h2; linarith [ht.2]
  have hrun : ∀ t ∈ I01, X.run t = G (χ t) := by
    intro t ht
    have h2 := hφr (χ t) (hχI t)
    rwa [hχφ t ht] at h2
  refine ⟨fun t => a.pos (N29_5.logit (χ t)), hposc.comp hχc.continuousOn hχo, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have h2 := injOn_logit (hχo x hx) (hχo y hy) (hl.2.2.1 h)
    have h3 := congrArg φ h2
    rwa [hχφ x (Ioo_subset_Icc_self hx), hχφ y (Ioo_subset_Icc_self hy)] at h3
  · intro u hu
    rw [hrun u (Ioo_subset_Icc_self hu), hmid _ (hχo u hu)]
  · have h2 := hχφ 0 (left_mem_Icc.2 zero_le_one)
    have h3 : χ 0 = 0 := hsm.injOn (hχI 0) (left_mem_Icc.2 zero_le_one) (h2.trans hs.zero.symm)
    rw [hrun 0 (left_mem_Icc.2 zero_le_one), h3, h0]
  · have h2 := hχφ 1 (right_mem_Icc.2 zero_le_one)
    have h3 : χ 1 = 1 := hsm.injOn (hχI 1) (right_mem_Icc.2 zero_le_one) (h2.trans hs.one.symm)
    rw [hrun 1 (right_mem_Icc.2 zero_le_one), h3, h1]

/-- A path with a simple logarithm has no small loop around a finite point other than 0. -/
theorem no_small_loop {X : Curve} (hX : HasLog X) {c : ℂ} (hc : c ≠ 0) {v w : ℝ} (hv : v ∈ I01) (hw : w ∈ I01)
    (hvw : v < w) (hz : ∀ z ∈ Icc v w, X.run z ∈ pt '' ball c (‖c‖ / 2)) : X.run v ≠ X.run w := by
  obtain ⟨L, hLc, hLi, hLr, h0, h1⟩ := hX
  intro he
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hsub : Icc v w ⊆ Ioo (0 : ℝ) 1 := by
    intro z hz'
    refine ⟨lt_of_le_of_ne (hv.1.trans hz'.1) ?_, lt_of_le_of_ne (hz'.2.trans hw.2) ?_⟩
    · rintro rfl
      obtain ⟨y, hy, e⟩ := hz _ hz'
      rw [h0] at e
      have h2 : y = 0 := OnePoint.coe_injective e
      rw [mem_ball, h2, dist_zero_left] at hy
      linarith
    · rintro rfl
      obtain ⟨y, _, e⟩ := hz _ hz'
      rw [h1] at e
      exact OnePoint.coe_ne_infty y e
  have hball : ∀ z ∈ Icc v w, Complex.exp (L z) ∈ ball c (‖c‖ / 2) := by
    intro z hz'
    obtain ⟨y, hy, e⟩ := hz z hz'
    rw [hLr z (hsub hz')] at e
    rwa [← OnePoint.coe_injective e]
  have hslit : ∀ z ∈ Icc v w, Complex.exp (L z) / c ∈ Complex.slitPlane := by
    intro z hz'
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h2 : ‖Complex.exp (L z) / c - 1‖ < 1 / 2 := by
      rw [div_sub_one hc, norm_div, div_lt_iff₀ hc0]
      have := hball z hz'
      rw [mem_ball, dist_eq_norm] at this
      linarith
    have h3 := (Complex.abs_re_le_norm (Complex.exp (L z) / c - 1)).trans_lt h2
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith [(abs_lt.1 h3).1]
  set M : ℝ → ℂ := fun z => Complex.log (Complex.exp (L z) / c) + Complex.log c + (L v -
    (Complex.log (Complex.exp (L v) / c) + Complex.log c)) with hM
  have hMc : ContinuousOn M (Icc v w) := by
    refine ((ContinuousOn.clog ?_ hslit).add continuousOn_const).add continuousOn_const
    exact (Complex.continuous_exp.comp_continuousOn (hLc.mono hsub)).div_const _
  have hexpM : ∀ z, Complex.exp (L z) / c ≠ 0 →
      Complex.exp (Complex.log (Complex.exp (L z) / c) + Complex.log c) = Complex.exp (L z) := by
    intro z hz'
    rw [Complex.exp_add, Complex.exp_log hz', Complex.exp_log hc, div_mul_cancel₀ _ hc]
  have hne : ∀ z, Complex.exp (L z) / c ≠ 0 := fun z => div_ne_zero (Complex.exp_ne_zero _) hc
  have he' : ∀ z ∈ Icc v w, Complex.exp (L z) = Complex.exp (M z) := by
    intro z _
    simp only [hM]
    rw [Complex.exp_add (Complex.log _ + _), hexpM z (hne z), Complex.exp_sub (L v), hexpM v (hne v),
      div_self (Complex.exp_ne_zero _), mul_one]
  have h2 := exp_lift_eq (L := L) (M := M) hvw.le (hLc.mono hsub) hMc he' (by simp only [hM]; ring)
  have h3 : Complex.exp (L v) = Complex.exp (L w) := by
    have h4 := he
    rw [hLr v (hsub (left_mem_Icc.2 hvw.le)), hLr w (hsub (right_mem_Icc.2 hvw.le))] at h4
    exact OnePoint.coe_injective h4
  have h5 : L w = L v := by
    rw [h2]; simp only [hM]; rw [← h3]; ring
  exact hvw.ne (hLi (hsub (left_mem_Icc.2 hvw.le)) (hsub (right_mem_Icc.2 hvw.le)) h5.symm)

/-! ## The two stubs -/

/-- The reverse of a path given by a continuous function. -/
theorem rev_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I01) :
    (Curve.ofFun F).rev = Curve.ofFun (fun u => F (1 - u)) := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hs := hφ.toClk
  have hr : ∀ u : ℝ, u ∈ I01 → 1 - u ∈ I01 := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  set g : ℝ → Sph := fun u => (Curve.ofFun F).run (1 - u) with hg
  have hgc : ContinuousOn g I01 :=
    (N5_2Fin.continuousOn_run _).comp (by fun_prop : Continuous fun u : ℝ => 1 - u).continuousOn hr
  have h1 : (Curve.ofFun F).rev = Curve.ofFun g := by
    unfold Curve.rev Curve.part
    congr 1
    funext u
    simp only [hg]
    congr 1
    ring
  rw [h1]
  symm
  refine N62_7Fin.ofFun_reparam (φ := fun u => 1 - φ (1 - u)) hgc ⟨?_, ?_, ?_⟩ ?_
  · intro a ha b hb hab
    have := hs.mono (hr b hb) (hr a ha) (by linarith)
    simp only
    linarith
  · intro u hu
    exact hr _ (hs.maps (hr u hu))
  · intro y hy
    obtain ⟨x, hx, e⟩ := hs.surj (hr y hy)
    refine ⟨1 - x, hr x hx, ?_⟩
    simp only [sub_sub_cancel, e]
  · intro u hu
    simp only [hg, sub_sub_cancel]
    exact hφ.run _ (hr u hu)

/-- A first part of the reverse of a path is the reverse of a last part. -/
theorem rev_part_rev (c : Curve) {s : ℝ} (hs0 : s ∈ I01) :
    ∃ σ ∈ I01, (c.rev.part 0 s).rev = c.part (1 - σ) 1 ∧ c.rev.run s = c.run (1 - σ) := by
  set F : ℝ → Sph := fun u => c.run (1 - u) with hF
  have hr : ∀ u : ℝ, u ∈ I01 → 1 - u ∈ I01 := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hFc : ContinuousOn F I01 :=
    (N5_2Fin.continuousOn_run _).comp (by fun_prop : Continuous fun u : ℝ => 1 - u).continuousOn hr
  have hrev : c.rev = Curve.ofFun F := by
    unfold Curve.rev Curve.part
    congr 1
    funext u
    simp only [hF]
    congr 1
    ring
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hFc
  have hs := hφ.toClk
  have hφr := hφ.run
  rw [← hrev] at hφr
  obtain ⟨σ, hσ, hσs⟩ := hs.surj hs0
  have hmul : ∀ u : ℝ, u ∈ I01 → σ * u ∈ I01 := fun u hu =>
    ⟨mul_nonneg hσ.1 hu.1, (mul_le_of_le_one_right hσ.1 hu.2).trans hσ.2⟩
  set g : ℝ → Sph := fun u => F (σ * u) with hg
  have hgc : ContinuousOn g I01 := hFc.comp (by fun_prop : Continuous fun u : ℝ => σ * u).continuousOn hmul
  have h1 : c.rev.part 0 s = Curve.ofFun g := by
    have h2 : c.rev.part 0 s = Curve.ofFun (fun u => c.rev.run (s * u)) := by
      unfold Curve.part
      congr 1
      funext u
      congr 1
      ring
    have hsm : ∀ u : ℝ, u ∈ I01 → s * u ∈ I01 := fun u hu =>
      ⟨mul_nonneg hs0.1 hu.1, (mul_le_of_le_one_right hs0.1 hu.2).trans hs0.2⟩
    have hrc : ContinuousOn (fun u => c.rev.run (s * u)) I01 :=
      (N5_2Fin.continuousOn_run _).comp (by fun_prop : Continuous fun u : ℝ => s * u).continuousOn hsm
    rw [h2]
    rcases eq_or_lt_of_le hs0.1 with h0 | h0
    · refine (N62_7Fin.ofFun_congr hrc fun u hu => ?_).symm
      have h3 : φ (σ * u) = 0 := by
        refine le_antisymm ?_ (hs.maps (hmul u hu)).1
        have := hs.mono (hmul u hu) hσ (mul_le_of_le_one_right hσ.1 hu.2)
        rwa [hσs, ← h0] at this
      have h4 := hφr (σ * u) (hmul u hu)
      rw [h3] at h4
      simp only [hg, ← h0, zero_mul]
      exact h4
    · have hle : ∀ u ∈ I01, φ (σ * u) ≤ s := fun u hu => by
        rw [← hσs]
        exact hs.mono (hmul u hu) hσ (mul_le_of_le_one_right hσ.1 hu.2)
      refine (N62_7Fin.ofFun_reparam (φ := fun u => φ (σ * u) / s) hrc ⟨?_, ?_, ?_⟩ ?_).symm
      · intro a ha b hb hab
        have := hs.mono (hmul a ha) (hmul b hb) (mul_le_mul_of_nonneg_left hab hσ.1)
        exact div_le_div_of_nonneg_right this hs0.1
      · intro u hu
        exact ⟨div_nonneg (hs.maps (hmul u hu)).1 hs0.1, (div_le_one h0).2 (hle u hu)⟩
      · intro y hy
        have hsy : s * y ∈ I01 := hsm y hy
        obtain ⟨x, hx, ex⟩ := hs.surj hsy
        have hxσ : ∃ x' ∈ Icc (0 : ℝ) σ, φ x' = s * y := by
          have h5 := intermediate_value_Icc hσ.1 (hs.cont.mono (Icc_subset_Icc_right hσ.2))
          rw [hs.zero, hσs] at h5
          exact h5 ⟨hsy.1, mul_le_of_le_one_right hs0.1 hy.2⟩
        obtain ⟨x', hx', ex'⟩ := hxσ
        rcases eq_or_lt_of_le hσ.1 with hz | hz
        · exfalso
          rw [← hz, hs.zero] at hσs
          exact h0.ne hσs
        refine ⟨x' / σ, ⟨div_nonneg hx'.1 hz.le, (div_le_one hz).2 hx'.2⟩, ?_⟩
        simp only [mul_div_cancel₀ _ hz.ne', ex']
        field_simp
      · intro u hu
        simp only [hg]
        rw [mul_div_cancel₀ _ h0.ne']
        exact hφr _ (hmul u hu)
  refine ⟨σ, hσ, ?_, ?_⟩
  · rw [h1, rev_ofFun hgc]
    unfold Curve.part
    congr 1
    funext u
    simp only [hg, hF]
    congr 1
    ring
  · have h2 := hφr σ hσ
    rwa [hσs] at h2

/-- The two stubs of a path, with the ends of the stubs on it. -/
theorem stubs_cut {A D X : Curve} (hA : A.Prefix X) (hD : D.rev.Prefix X.rev) (hrr : D.rev.rev = D) :
    ∃ t ∈ I01, ∃ t' ∈ I01, A = X.part 0 t ∧ D = X.part t' 1 := by
  obtain ⟨t, ht, e⟩ := hA
  obtain ⟨s, hs, e'⟩ := hD
  obtain ⟨σ, hσ, h1, -⟩ := rev_part_rev X hs
  refine ⟨t, ht, 1 - σ, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, e.symm, ?_⟩
  rw [e', hrr] at h1
  exact h1

theorem lt_of_disjoint {X : Curve} {t t' : ℝ} (ht : t ∈ I01) (ht' : t' ∈ I01)
    (hd : Disjoint (X.part 0 t).trace (X.part t' 1).trace) : t < t' := by
  by_contra h
  push Not at h
  refine disjoint_left.1 hd (?_ : X.run t' ∈ (X.part 0 t).trace) ?_
  · rw [N15_1.trace_part X le_rfl ht.1 ht.2]
    exact ⟨t', ⟨ht'.1, h⟩, rfl⟩
  · rw [N15_1.trace_part X ht'.1 ht'.2 le_rfl]
    exact ⟨t', ⟨le_rfl, ht'.2⟩, rfl⟩

theorem firstTime_of_visits {X : Curve} {t : ℝ} (ht : t ∈ I01) (h : X.visits (X.run t) = 1) :
    X.firstTime {X.run t} = t ∧ ∀ u ∈ I01, X.run u = X.run t → u = t := by
  have huniq : ∀ u ∈ I01, X.run u = X.run t → u = t := by
    intro u hu e
    obtain ⟨a, ha⟩ := encard_eq_one.1 h
    have h1 : u ∈ X.times (X.run t) := ⟨hu, e⟩
    have h2 : t ∈ X.times (X.run t) := ⟨ht, rfl⟩
    rw [ha] at h1 h2
    exact h1.trans h2.symm
  refine ⟨?_, huniq⟩
  have : {u ∈ unitInterval | X.run u ∈ ({X.run t} : Set Sph)} = {t} := by
    ext u
    constructor
    · exact fun hu => huniq u hu.1 hu.2
    · rintro rfl
      exact ⟨ht, rfl⟩
  unfold Curve.firstTime
  rw [this]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ (by simp)) (le_csInf ⟨t, by simp⟩ ?_)
  · rintro x (rfl | rfl)
    · exact zero_le_one
    · exact ht.1
  · rintro x (rfl | rfl)
    · exact ht.2
    · exact le_rfl

/-- The ends of the stubs on a path which visits each of them once. -/
theorem stubs_times {A D X : Curve} (hA : A.Prefix X) (hD : D.rev.Prefix X.rev) (hrr : D.rev.rev = D)
    (hvA : X.visits A.finish = 1) (hvD : X.visits D.start = 1) (hd : Disjoint A.trace D.trace) :
    ∃ t ∈ I01, ∃ t' ∈ I01, t < t' ∧ A = X.part 0 t ∧ D = X.part t' 1 ∧ A.finish = X.run t ∧
      D.start = X.run t' ∧ X.firstTime {A.finish} = t ∧ X.firstTime {D.start} = t' ∧
      (∀ u ∈ I01, X.run u = A.finish → u = t) ∧ (∀ u ∈ I01, X.run u = D.start → u = t') := by
  obtain ⟨t, ht, t', ht', eA, eD⟩ := stubs_cut hA hD hrr
  have hfA : A.finish = X.run t := by rw [eA, N1_1J.part_finish]
  have hfD : D.start = X.run t' := by rw [eD, N1_1J.part_start]
  have hlt : t < t' := lt_of_disjoint ht ht' (by rwa [eA, eD] at hd)
  rw [hfA] at hvA
  rw [hfD] at hvD
  obtain ⟨a1, a2⟩ := firstTime_of_visits ht hvA
  obtain ⟨d1, d2⟩ := firstTime_of_visits ht' hvD
  exact ⟨t, ht, t', ht', hlt, eA, eD, hfA, hfD, by rw [hfA]; exact a1, by rw [hfD]; exact d1,
    by rw [hfA]; exact a2, by rw [hfD]; exact d2⟩

/-- The path is its two stubs and its middle. -/
theorem split {A D X : Curve} (hA : A.Prefix X) (hD : D.rev.Prefix X.rev) (hrr : D.rev.rev = D)
    (hvA : X.visits A.finish = 1) (hvD : X.visits D.start = 1) (hd : Disjoint A.trace D.trace) :
    (A.join (X.between A.finish D.start)).join D = X := by
  obtain ⟨t, ht, t', ht', hlt, eA, eD, -, -, f1, f2, -, -⟩ := stubs_times hA hD hrr hvA hvD hd
  unfold Curve.between
  rw [f1, f2]
  conv_lhs => rw [eA, eD]
  rw [join_adj X ht.1 hlt.le, join_adj X (ht.1.trans hlt.le) ht'.2]
  exact N1_1.part_zero_one X

/-! ## Sectors at one end -/

/-- On a compact parameter set, if the fibre of `g s1` is convex towards `s1`, then a parameter whose value is near
`g s1` has all parameters between it and `s1` near `g s1`. -/
theorem fibre_uniform {g : ℝ → Sph} (hg : ContinuousOn g I01) {s1 : ℝ} (hs1 : s1 ∈ I01)
    (hx : ∀ s ∈ I01, g s = g s1 → ∀ s' ∈ uIcc s s1, g s' = g s1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ κ > 0, ∀ s ∈ I01, dist (g s) (g s1) < κ → ∀ s' ∈ uIcc s s1, dist (g s') (g s1) < ρ := by
  by_contra h
  push Not at h
  have h' : ∀ n : ℕ, ∃ p : ℝ × ℝ, p.1 ∈ I01 ∧ dist (g p.1) (g s1) < 1 / (n + 1) ∧ p.2 ∈ uIcc p.1 s1 ∧
      ρ ≤ dist (g p.2) (g s1) := fun n => by
    obtain ⟨s, hs, h1, s', hs', h2⟩ := h (1 / (n + 1)) (by positivity)
    exact ⟨(s, s'), hs, h1, hs', h2⟩
  choose p hp1 hp2 hp3 hp4 using h'
  have hpI : ∀ n, p n ∈ I01 ×ˢ I01 := fun n => ⟨hp1 n, uIcc_subset_Icc (hp1 n) hs1 (hp3 n)⟩
  obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpI
  have l1 : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have l2 : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have gl : ∀ {a : ℕ → ℝ} {b : ℝ}, (∀ n, a n ∈ I01) → b ∈ I01 → Tendsto a atTop (𝓝 b) →
      Tendsto (fun n => g (a n)) atTop (𝓝 (g b)) := fun {a b} ha hb l =>
    (hg b hb).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l, Eventually.of_forall ha⟩)
  have h1 : g q.1 = g s1 := by
    have a1 := (gl (fun n => (hpI (φ n)).1) hq.1 l1).dist (tendsto_const_nhds (x := g s1))
    have a2 : Tendsto (fun n => dist (g (p (φ n)).1) (g s1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hp2 (φ n)).le.trans ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hφ.id_le n))
    exact dist_eq_zero.1 (tendsto_nhds_unique a1 a2)
  have h2 : q.2 ∈ uIcc q.1 s1 := by
    refine ⟨le_of_tendsto_of_tendsto' (l1.min tendsto_const_nhds) l2 fun n => (hp3 (φ n)).1,
      le_of_tendsto_of_tendsto' l2 (l1.max tendsto_const_nhds) fun n => (hp3 (φ n)).2⟩
  have h3 := hx q.1 hq.1 h1 q.2 h2
  have h4 := (gl (fun n => (hpI (φ n)).2) hq.2 l2).dist (tendsto_const_nhds (x := g s1))
  rw [h3, dist_self] at h4
  exact absurd (ge_of_tendsto' h4 fun n => hp4 (φ n)) (not_le.2 hρ)

/-- Paths which approach `g` after monotone changes of clock stay, after the clock time `t n` of the end `g s1`, in
the set `U` which holds the sector of `g` at that end. -/
theorem end_confined {g : ℝ → Sph} (hg : ContinuousOn g I01) {R U : Set Sph} (hR : IsClosed R) {s1 se ε : ℝ}
    (h1 : 0 ≤ s1) (h12 : s1 < se) (h2 : se ≤ 1)
    (hx : ∀ s ∈ I01, g s = g s1 → ∀ s' ∈ uIcc s s1, g s' = g s1)
    (hmid : ∀ s ∈ Ioo s1 se, g s ∉ R ∧ ∀ s' ∈ I01, g s' = g s → s' = s) (hε : 0 < ε)
    (hsec : ∀ᶠ s in 𝓝[>] s1, connectedComponentIn (sBall (g s1) ε \ R) (g s) ⊆ U)
    (f : ℕ → ℝ → Sph) (σ : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (hf : ∀ n, ContinuousOn (f n) I01)
    (hσm : ∀ n, MonotoneOn (σ n) I01) (hσ : ∀ n, MapsTo (σ n) I01 I01)
    (hclose : ∀ n : ℕ, ∀ u ∈ I01, dist (f n u) (g (σ n u)) < 1 / (n + 1))
    (hsur : ∀ n, ∀ s ∈ I01, ∃ w ∈ I01, g (σ n w) = g s) (ht : ∀ n, t n ∈ I01) (htx : ∀ n, f n (t n) = g s1)
    {W : Set Sph} (hW : W ∈ 𝓝 (g s1)) (hRW : ∀ n, ∀ p ∈ R ∩ W, p ∈ f n '' Icc 0 (t n))
    (hloop : ∀ n, ∀ v w, v ∈ Icc 0 (t n) → w ∈ Ioc (t n) 1 → (∀ z ∈ Icc v w, f n z ∈ W) → f n v ≠ f n w) :
    ∃ s ∈ Ioo s1 se, ∀ᶠ n in atTop, ∀ u ∈ Ioc (t n) 1, σ n u ≤ s → f n u ∈ U := by
  have hs1 : s1 ∈ I01 := ⟨h1, h12.le.trans h2⟩
  set x := g s1 with hxdef
  have hball : ball x (2 * ε / π) ⊆ sBall x ε := by
    intro y hy
    rw [mem_ball, dist_comm] at hy
    have h3 := sdist_le_dist x y
    have h4 := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < π / 2 by positivity)
    have h5 : π / 2 * (2 * ε / π) = ε := by field_simp
    exact (h3.trans_lt h4).trans_eq h5
  obtain ⟨δ0, hδ0, hδ0W⟩ := Metric.mem_nhds_iff.1 hW
  set δ := min δ0 (2 * ε / π) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by positivity)
  have hδW : ball x δ ⊆ W := (ball_subset_ball (min_le_left _ _)).trans hδ0W
  have hδS : ball x δ ⊆ sBall x ε := (ball_subset_ball (min_le_right _ _)).trans hball
  obtain ⟨κ0', hκ0', H0'⟩ := fibre_uniform hg hs1 hx (half_pos hδ)
  set κ0 := min κ0' (δ / 2) with hκ0def
  have hκ0 : 0 < κ0 := lt_min hκ0' (half_pos hδ)
  have H0 : ∀ s ∈ I01, dist (g s) x < κ0 → ∀ s' ∈ uIcc s s1, dist (g s') x < δ / 2 := fun s hs h =>
    H0' s hs (h.trans_le (min_le_left _ _))
  obtain ⟨κ1', hκ1', H1'⟩ := fibre_uniform hg hs1 hx (show 0 < κ0 / 3 by positivity)
  set κ1 := min κ1' (κ0 / 3) with hκ1def
  have hκ1 : 0 < κ1 := lt_min hκ1' (by positivity)
  have H1 : ∀ s ∈ I01, dist (g s) x < κ1 → ∀ s' ∈ uIcc s s1, dist (g s') x < κ0 / 3 := fun s hs h =>
    H1' s hs (h.trans_le (min_le_left _ _))
  obtain ⟨η, hη, Hη⟩ := Metric.continuousWithinAt_iff.1 (hg s1 hs1) κ1 hκ1
  have hpick : ∀ᶠ s in 𝓝[>] s1, connectedComponentIn (sBall x ε \ R) (g s) ⊆ U ∧ s ∈ Ioo s1 (min se (s1 + η)) :=
    hsec.and (Ioo_mem_nhdsGT (lt_min h12 (by linarith)))
  obtain ⟨sb, hsbU, hsb⟩ := hpick.exists
  have hsbse : sb < se := hsb.2.trans_le (min_le_left _ _)
  have hsbI : sb ∈ I01 := ⟨h1.trans hsb.1.le, hsbse.le.trans h2⟩
  have hnear : ∀ s ∈ Ioc s1 sb, dist (g s) x < κ1 := fun s hs => by
    have h3 : s < s1 + η := hs.2.trans_lt (hsb.2.trans_le (min_le_right _ _))
    refine Hη ⟨h1.trans hs.1.le, hs.2.trans hsbI.2⟩ ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
    linarith
  obtain ⟨hbR, hbu⟩ := hmid sb ⟨hsb.1, hsbse⟩
  have hbx : g sb ≠ x := fun h => hsb.1.ne (hbu s1 hs1 h.symm)
  have hd1 : 0 < dist (g sb) x := dist_pos.2 hbx
  obtain ⟨κ2, hκ2, H2⟩ := fibre_uniform hg hs1 hx hd1
  have hbδ : g sb ∈ ball x δ := by
    rw [mem_ball]
    have h3 := hnear sb ⟨hsb.1, le_rfl⟩
    have h4 : κ1 ≤ δ / 2 := (min_le_right _ _).trans (by
      have := min_le_right κ0' (δ / 2)
      rw [← hκ0def] at this
      linarith)
    linarith
  have hopen : IsOpen (ball x δ \ R) := isOpen_ball.sdiff hR
  set O := connectedComponentIn (ball x δ \ R) (g sb) with hO
  have hOopen : IsOpen O := hopen.connectedComponentIn
  have hbO : g sb ∈ O := mem_connectedComponentIn ⟨hbδ, hbR⟩
  have hOU : O ⊆ U :=
    (connectedComponentIn_mono _ (sdiff_subset_sdiff_left hδS)).trans hsbU
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOopen (g sb) hbO
  refine ⟨sb, ⟨hsb.1, hsbse⟩, ?_⟩
  have hlarge : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c := fun c hc =>
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hc)
  filter_upwards [hlarge κ1 hκ1, hlarge κ2 hκ2, hlarge (κ0 / 3) (by positivity), hlarge (δ / 2) (half_pos hδ),
    hlarge r hr] with n n1 n2 n3 n4 n5 u hu hσu
  have hcl : ∀ z ∈ I01, dist (g (σ n z)) (f n z) < 1 / (n + 1) := fun z hz => by
    rw [dist_comm]; exact hclose n z hz
  have htσ : dist (g (σ n (t n))) x < 1 / (n + 1) := by
    have := hcl (t n) (ht n)
    rwa [htx n] at this
  have htlt : σ n (t n) < sb := by
    by_contra h
    push Not at h
    have h3 := H2 _ (hσ n (ht n)) (htσ.trans n2) sb (by
      rw [uIcc_of_ge (hsb.1.le.trans h)]
      exact ⟨hsb.1.le, h⟩)
    exact lt_irrefl _ h3
  have huI : u ∈ I01 := ⟨(ht n).1.trans hu.1.le, hu.2⟩
  obtain ⟨wn, hwn, hgw⟩ := hsur n sb hsbI
  have hσw : σ n wn = sb := hbu _ (hσ n hwn) hgw
  have htw : t n < wn := by
    by_contra h
    push Not at h
    have := hσm n hwn (ht n) h
    rw [hσw] at this
    exact absurd htlt (not_lt.2 this)
  have hfw : ∀ z ∈ I01, σ n z = sb → f n z ∈ O := by
    intro z hz e
    refine hrO ?_
    rw [mem_ball]
    have := hclose n z hz
    rw [e] at this
    exact this.trans n5
  have hkey : ∀ z ∈ Ioc (t n) 1, σ n z ≤ sb → f n z ∈ ball x δ \ R := by
    intro z hz hσz
    have hzI : z ∈ I01 := ⟨(ht n).1.trans hz.1.le, hz.2⟩
    have hmono : σ n (t n) ≤ σ n z := hσm n (ht n) hzI hz.1.le
    have hgz : dist (g (σ n z)) x < κ0 / 3 := by
      rcases le_or_gt (σ n z) s1 with h | h
      · refine H1 _ (hσ n (ht n)) (htσ.trans n1) _ ?_
        rw [uIcc_of_le (hmono.trans h)]
        exact ⟨hmono, h⟩
      · exact (hnear _ ⟨h, hσz⟩).trans_le (min_le_right _ _)
    have hfz : dist (f n z) x < κ0 / 3 + 1 / (n + 1) := by
      have := dist_triangle (f n z) (g (σ n z)) x
      linarith [hclose n z hzI]
    have hκδ : κ0 ≤ δ / 2 := min_le_right _ _
    have hfδ : f n z ∈ ball x δ := by
      rw [mem_ball]
      linarith
    refine ⟨hfδ, fun hzR => ?_⟩
    obtain ⟨v, hv, e⟩ := hRW n _ ⟨hzR, hδW hfδ⟩
    have hvI : v ∈ I01 := ⟨hv.1, hv.2.trans (ht n).2⟩
    have hgv : dist (g (σ n v)) x < κ0 := by
      have h3 := dist_triangle (g (σ n v)) (f n v) x
      rw [e] at h3
      have h4 := hcl v hvI
      rw [e] at h4
      linarith
    refine hloop n v z hv hz (fun q hq => hδW ?_) e
    have hqI : q ∈ I01 := ⟨hv.1.trans hq.1, hq.2.trans hz.2⟩
    have hq1 : σ n v ≤ σ n q := hσm n hvI hqI hq.1
    have hq2 : σ n q ≤ σ n z := hσm n hqI hzI hq.2
    have hgq : dist (g (σ n q)) x < δ / 2 := by
      have hz0 : dist (g (σ n z)) x < κ0 := hgz.trans_le (by linarith)
      have : σ n q ∈ uIcc (σ n v) s1 ∪ uIcc (σ n z) s1 := by
        rcases le_total (σ n q) s1 with h | h
        · exact Or.inl ⟨(min_le_left _ _).trans hq1, h.trans (le_max_right _ _)⟩
        · exact Or.inr ⟨(min_le_right _ _).trans h, hq2.trans (le_max_left _ _)⟩
      rcases this with h | h
      · exact H0 _ (hσ n hvI) hgv _ h
      · exact H0 _ (hσ n hzI) hz0 _ h
    rw [mem_ball]
    have h3 := dist_triangle (f n q) (g (σ n q)) x
    linarith [hclose n q hqI]
  refine hOU ?_
  rcases le_or_gt u wn with huw | huw
  · have hS : IsPreconnected (f n '' Ioc (t n) wn) :=
      isPreconnected_Ioc.image _ ((hf n).mono fun z hz => ⟨(ht n).1.trans hz.1.le, hz.2.trans hwn.2⟩)
    have hSsub : f n '' Ioc (t n) wn ⊆ ball x δ \ R := by
      rintro _ ⟨z, hz, rfl⟩
      have hzI : z ∈ I01 := ⟨(ht n).1.trans hz.1.le, hz.2.trans hwn.2⟩
      exact hkey z ⟨hz.1, hzI.2⟩ (hσw ▸ hσm n hzI hwn hz.2)
    have h3 := hS.subset_connectedComponentIn (mem_image_of_mem _ (right_mem_Ioc.2 htw)) hSsub
    have h4 : connectedComponentIn (ball x δ \ R) (f n wn) = O :=
      (connectedComponentIn_eq (hfw wn hwn hσw)).symm
    rw [h4] at h3
    exact h3 (mem_image_of_mem _ ⟨hu.1, huw⟩)
  · have h3 := hσm n hwn huI huw.le
    rw [hσw] at h3
    exact hfw u huI (le_antisymm hσu h3)

/-! ## A path near stub, arc, stub -/

/-- Reparametrization behind the curve metric. -/
theorem close_reps (X M : Curve) {r : ℝ} (h : M.fd X < r) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u, dist (X.rep u) (M.rep (e u)) < r := by
  have h0 : matchCost X.rep M.rep < r := by
    rw [← dist_ofRaw, CurveMeas.ofRaw_rep, CurveMeas.ofRaw_rep, dist_comm, dist_eq_fd]
    exact h
  obtain ⟨e, he⟩ := exists_mc_lt h0
  exact ⟨e, fun u => (dist_le_sdist _ _).trans_lt ((le_mc _ _ e u).trans_lt he)⟩

/-- The function which runs `A`, then `β`, then `D`. -/
def three (A β D : Curve) (s : ℝ) : Sph :=
  if s ≤ 1 / 3 then A.run (3 * s) else if s ≤ 2 / 3 then β.run (3 * s - 1) else D.run (3 * s - 2)

theorem continuousOn_three {A β D : Curve} (h1 : A.finish = β.start) (h2 : β.finish = D.start) :
    ContinuousOn (three A β D) I01 := by
  have part : ∀ (c : Curve) (k m : ℝ) (S : Set ℝ), MapsTo (fun s : ℝ => k * s + m) S I01 →
      ContinuousOn (fun s => c.run (k * s + m)) S := fun c k m S h =>
    (N5_2Fin.continuousOn_run c).comp (by fun_prop : Continuous fun s : ℝ => k * s + m).continuousOn h
  have a : ContinuousOn (three A β D) (Icc 0 (1 / 3)) := by
    refine (part A 3 0 _ fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => ?_
    simp only [three, if_pos hs.2, add_zero]
  have b : ContinuousOn (three A β D) (Icc (1 / 3) (2 / 3)) := by
    refine (part β 3 (-1) _ fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      beta_reduce
      rw [three, if_pos le_rfl, show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        show (1 : ℝ) + -1 = 0 by norm_num]
      exact h1
    · beta_reduce
      rw [three, if_neg (not_le.2 h), if_pos hs.2, sub_eq_add_neg]
  have c : ContinuousOn (three A β D) (Icc (2 / 3) 1) := by
    refine (part D 3 (-2) _ fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => ?_
    have h13 : ¬ s ≤ 1 / 3 := not_le.2 (lt_of_lt_of_le (by norm_num) hs.1)
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      beta_reduce
      rw [three, if_neg h13, if_pos le_rfl, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num,
        show (3 : ℝ) * (2 / 3) + -2 = 0 by norm_num]
      exact h2
    · beta_reduce
      rw [three, if_neg h13, if_neg (not_le.2 h), sub_eq_add_neg]
  have h := (a.union_of_isClosed b isClosed_Icc isClosed_Icc).union_of_isClosed c
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  exact h

theorem join_join {A β D : Curve} (h1 : A.finish = β.start) (h2 : β.finish = D.start) :
    (A.join β).join D = Curve.ofFun (three A β D) := by
  have hF : ContinuousOn (N1_1J.joinF A β) I01 := (N1_1J.continuous_joinF h1).continuousOn
  obtain ⟨χ, hχ⟩ := N62_7Fin.exists_clocked hF
  have hχr := hχ.run
  rw [← N1_1J.join_eq] at hχr
  have hs := hχ.toClk
  have h12 : (A.join β).finish = D.start := by
    have h3 := hχr 1 (right_mem_Icc.2 zero_le_one)
    rw [hs.one] at h3
    rw [show (A.join β).finish = (A.join β).run 1 from rfl, h3, N1_1J.joinF, if_neg (by norm_num),
      show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact h2
  have hGc : ContinuousOn (N1_1J.joinF (A.join β) D) I01 := (N1_1J.continuous_joinF h12).continuousOn
  set ψ : ℝ → ℝ := fun s => if s ≤ 2 / 3 then χ (3 * s / 2) / 2 else (3 * s - 1) / 2 with hψ
  have hdom : ∀ s ∈ Icc (0 : ℝ) (2 / 3), 3 * s / 2 ∈ I01 := fun s hs' =>
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hψc : ContinuousOn ψ I01 := by
    have a : ContinuousOn ψ (Icc 0 (2 / 3)) := by
      refine ((hs.cont.comp (by fun_prop : Continuous fun s : ℝ => 3 * s / 2).continuousOn hdom).div_const 2).congr
        fun s hs' => ?_
      simp only [hψ, if_pos hs'.2, Function.comp_apply]
    have b : ContinuousOn ψ (Icc (2 / 3) 1) := by
      refine (by fun_prop : Continuous fun s : ℝ => (3 * s - 1) / 2).continuousOn.congr fun s hs' => ?_
      rcases eq_or_lt_of_le hs'.1 with h | h
      · subst h
        simp only [hψ, if_pos le_rfl]
        rw [show (3 : ℝ) * (2 / 3) / 2 = 1 by norm_num, hs.one]
        norm_num
      · simp only [hψ, if_neg (not_le.2 h)]
    have h := a.union_of_isClosed b isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ, if_pos (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
    rw [show (3 : ℝ) * 0 / 2 = 0 by norm_num, hs.zero, zero_div]
  have hψ1 : ψ 1 = 1 := by
    simp only [hψ, if_neg (show ¬ (1 : ℝ) ≤ 2 / 3 by norm_num)]
    norm_num
  have hψm : MonotoneOn ψ I01 := by
    intro a ha b hb hab
    simp only [hψ]
    split_ifs with x y y
    · have := hs.mono (hdom a ⟨ha.1, x⟩) (hdom b ⟨hb.1, y⟩) (by linarith)
      linarith
    · have := (hs.maps (hdom a ⟨ha.1, x⟩)).2
      linarith [not_le.1 y]
    · exact absurd (hab.trans y) x
    · linarith
  have hψmaps : MapsTo ψ I01 I01 := fun s hs' =>
    ⟨hψ0 ▸ hψm (left_mem_Icc.2 zero_le_one) hs' hs'.1, hψ1 ▸ hψm hs' (right_mem_Icc.2 zero_le_one) hs'.2⟩
  have hψs : SurjOn ψ I01 I01 := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hψc
    rwa [hψ0, hψ1] at this
  rw [N1_1J.join_eq (A.join β) D]
  symm
  refine N62_7Fin.ofFun_reparam hGc ⟨hψm, hψmaps, hψs⟩ fun s hs' => ?_
  rcases le_or_gt s (2 / 3) with h | h
  · have h3 : χ (3 * s / 2) / 2 ≤ 1 / 2 := by
      have := (hs.maps (hdom s ⟨hs'.1, h⟩)).2
      linarith
    simp only [hψ, if_pos h]
    rw [N1_1J.joinF, if_pos h3, show (2 : ℝ) * (χ (3 * s / 2) / 2) = χ (3 * s / 2) by ring,
      hχr _ (hdom s ⟨hs'.1, h⟩), N1_1J.joinF, three]
    by_cases h4 : s ≤ 1 / 3
    · rw [if_pos h4, if_pos (show 3 * s / 2 ≤ 1 / 2 by linarith)]
      congr 1; ring
    · rw [if_neg h4, if_pos h, if_neg (show ¬ 3 * s / 2 ≤ 1 / 2 by linarith [not_le.1 h4])]
      congr 1; ring
  · simp only [hψ, if_neg (not_le.2 h)]
    rw [N1_1J.joinF, if_neg (show ¬ (3 * s - 1) / 2 ≤ 1 / 2 by linarith), three,
      if_neg (show ¬ s ≤ 1 / 3 by linarith), if_neg (not_le.2 h)]
    congr 1; ring

/-- The fibre of the end of the first stub under the clock of that stub. -/
theorem stub_end {X A : Curve} {t : ℝ} (ht : t ∈ I01) (eA : A = X.part 0 t)
    (hu : ∀ u ∈ I01, X.run u = A.finish → u = t) (v : ℝ) (hv : v ∈ I01) (h : A.run v = A.finish) :
    v = 1 ∨ ∀ z ∈ I01, A.run z = A.finish := by
  have hmul : ∀ u : ℝ, u ∈ I01 → t * u ∈ I01 := fun u hu' =>
    ⟨mul_nonneg ht.1 hu'.1, (mul_le_of_le_one_right ht.1 hu'.2).trans ht.2⟩
  set F : ℝ → Sph := fun u => X.run (t * u) with hF
  have hFc : ContinuousOn F I01 :=
    (N5_2Fin.continuousOn_run _).comp (by fun_prop : Continuous fun u : ℝ => t * u).continuousOn hmul
  have hAF : A = Curve.ofFun F := by
    rw [eA]
    unfold Curve.part
    congr 1
    funext u
    simp only [hF]
    congr 1
    ring
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hFc
  have hφr := hφ.run
  rw [← hAF] at hφr
  have hs := hφ.toClk
  have hfin : A.finish = X.run t := by rw [eA, N1_1J.part_finish]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · refine Or.inr fun z hz => ?_
    obtain ⟨u, hu', rfl⟩ := hs.surj hz
    rw [hφr u hu', hfin]
    simp only [hF, ← h0, zero_mul]
  · left
    obtain ⟨u, hu', rfl⟩ := hs.surj hv
    rw [hφr u hu'] at h
    have h1 := hu _ (hmul u hu') h
    have h2 : u = 1 := by
      have : t * u = t * 1 := by rw [mul_one]; exact h1
      exact mul_left_cancel₀ h0.ne' this
    rw [h2, hs.one]

/-- The same at the start of the last stub. -/
theorem stub_start {X D : Curve} {t' : ℝ} (ht : t' ∈ I01) (eD : D = X.part t' 1)
    (hu : ∀ u ∈ I01, X.run u = D.start → u = t') (v : ℝ) (hv : v ∈ I01) (h : D.run v = D.start) :
    v = 0 ∨ ∀ z ∈ I01, D.run z = D.start := by
  have hmap : ∀ u : ℝ, u ∈ I01 → t' + (1 - t') * u ∈ I01 := fun u hu' => by
    have h1 : 0 ≤ 1 - t' := by linarith [ht.2]
    exact ⟨add_nonneg ht.1 (mul_nonneg h1 hu'.1), by
      have := mul_le_of_le_one_right h1 hu'.2
      linarith⟩
  set F : ℝ → Sph := fun u => X.run (t' + (1 - t') * u) with hF
  have hFc : ContinuousOn F I01 :=
    (N5_2Fin.continuousOn_run _).comp (by fun_prop : Continuous fun u : ℝ => t' + (1 - t') * u).continuousOn hmap
  have hDF : D = Curve.ofFun F := by rw [eD]; rfl
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hFc
  have hφr := hφ.run
  rw [← hDF] at hφr
  have hs := hφ.toClk
  have hst : D.start = X.run t' := by rw [eD, N1_1J.part_start]
  rcases eq_or_lt_of_le ht.2 with h0 | h0
  · refine Or.inr fun z hz => ?_
    obtain ⟨u, hu', rfl⟩ := hs.surj hz
    rw [hφr u hu', hst]
    simp only [hF, h0, sub_self, zero_mul, add_zero]
  · left
    obtain ⟨u, hu', rfl⟩ := hs.surj hv
    rw [hφr u hu'] at h
    have h1 := hu _ (hmap u hu') h
    have h2 : (1 - t') * u = 0 := by linarith
    have h3 : u = 0 := (mul_eq_zero.1 h2).resolve_left (by linarith : (1 - t') ≠ 0)
    rw [h3, hs.zero]

/-- A neighbourhood of the end of a stub without loops through it. -/
theorem loop_nbhd (x : Sph) : ∃ W ∈ 𝓝 x, ∀ X : Curve, HasLog X → ∀ t ∈ I01, X.run t = x →
    (∀ u ∈ I01, X.run u = x → u = t) → ∀ v w, v ∈ I01 → w ∈ I01 → v ≤ t → t ≤ w → v < w →
    (∀ z ∈ Icc v w, X.run z ∈ W) → X.run v ≠ X.run w := by
  by_cases h0 : x = pt 0
  · refine ⟨univ, univ_mem, fun X hX t ht htx hu v w hv hw hvt _ hvw _ e => ?_⟩
    obtain ⟨L, -, -, -, hr0, -⟩ := hX
    have ht0 : t = 0 := (hu 0 (left_mem_Icc.2 zero_le_one) (hr0.trans h0.symm)).symm
    have hv0 : v = t := le_antisymm hvt (ht0.symm ▸ hv.1)
    rw [hv0, htx] at e
    exact hvw.ne (hv0.trans (hu w hw e.symm).symm)
  by_cases hp : x = pole
  · refine ⟨univ, univ_mem, fun X hX t ht htx hu v w hv hw _ htw hvw _ e => ?_⟩
    obtain ⟨L, -, -, -, -, hr1⟩ := hX
    have ht1 : t = 1 := (hu 1 (right_mem_Icc.2 zero_le_one) (hr1.trans hp.symm)).symm
    have hw1 : w = t := le_antisymm (ht1.symm ▸ hw.2) htw
    rw [hw1, htx] at e
    exact hvw.ne ((hu v hv e).trans hw1.symm)
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  have hc : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  have hW : pt '' ball c (‖c‖ / 2) ∈ 𝓝 (pt c) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self (by have := norm_pos_iff.2 hc; positivity)))
  exact ⟨_, hW, fun X hX t _ _ _ v w hv hw _ _ hvw hz => no_small_loop hX hc hv hw hvw hz⟩

/-- **A path near stub, arc, stub has its middle in the set which holds the arc and its sectors.** -/
theorem near_mid {A D β : Curve} {U : Set Sph} {ε : ℝ} (hU : IsOpen U) (hdis : Disjoint A.trace D.trace)
    (hrr : D.rev.rev = D) (hβ : β.Simple) (hs : β.start = A.finish) (hfi : β.finish = D.start)
    (hin : β.openTrace ⊆ U) (hUR : Disjoint U (A.trace ∪ D.trace)) (hε : 0 < ε)
    (hA0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall β.start ε \ (A.trace ∪ D.trace)) (β.run t) ⊆ U)
    (hA1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall β.finish ε \ (A.trace ∪ D.trace)) (β.run t) ⊆ U) :
    ∃ η > 0, ∀ X : Curve, HasLog X → A.Prefix X → D.rev.Prefix X.rev → X.visits A.finish = 1 →
      X.visits D.start = 1 → ((A.join β).join D).fd X < η →
      (X.between A.finish D.start).openTrace ⊆ U := by
  by_contra hcon
  push Not at hcon
  have h' : ∀ n : ℕ, ∃ X : Curve, HasLog X ∧ A.Prefix X ∧ D.rev.Prefix X.rev ∧ X.visits A.finish = 1 ∧
      X.visits D.start = 1 ∧ ((A.join β).join D).fd X < 1 / (n + 1) ∧
      ¬ (X.between A.finish D.start).openTrace ⊆ U := fun n => hcon (1 / (n + 1)) (by positivity)
  choose X hLog hA hD hvA hvD hfd hbad using h'
  set M := (A.join β).join D with hM
  set G := three A β D with hG
  have h1' : A.finish = β.start := hs.symm
  have hGc : ContinuousOn G I01 := continuousOn_three h1' hfi
  have hMG : M = Curve.ofFun G := join_join h1' hfi
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hGc
  have hφr := hφ.run
  rw [← hMG] at hφr
  have hsφ := hφ.toClk
  have hR : IsClosed (A.trace ∪ D.trace) :=
    (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run A)).isClosed.union
      (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run D)).isClosed
  -- the cut times of the paths
  have htimes := fun n => stubs_times (hA n) (hD n) hrr (hvA n) (hvD n) hdis
  choose t ht t' ht' htt eA eD hfA hfD hf1 hf2 huA huD using htimes
  -- a time of the middle part outside `U`
  have hbad' : ∀ n, ∃ u ∈ Ioo (t n) (t' n), (X n).run u ∉ U := by
    intro n
    obtain ⟨p, hp, hpU⟩ := not_subset.1 (hbad n)
    unfold Curve.between at hp
    rw [hf1 n, hf2 n] at hp
    have hm : ∀ v : ℝ, v ∈ I01 → t n + (t' n - t n) * v ∈ I01 := fun v hv => by
      have h2 : 0 ≤ t' n - t n := by linarith [htt n]
      exact ⟨add_nonneg (ht n).1 (mul_nonneg h2 hv.1), by
        have := mul_le_of_le_one_right h2 hv.2
        linarith [(ht' n).2]⟩
    have hFc : ContinuousOn (fun v => (X n).run (t n + (t' n - t n) * v)) I01 :=
      (N5_2Fin.continuousOn_run _).comp
        (by fun_prop : Continuous fun v : ℝ => t n + (t' n - t n) * v).continuousOn hm
    obtain ⟨χ, hχ⟩ := N62_7Fin.exists_clocked hFc
    obtain ⟨v, hv, rfl⟩ := hχ.openTrace hp
    have h2 : 0 < t' n - t n := by linarith [htt n]
    refine ⟨t n + (t' n - t n) * v, ⟨by have := mul_pos h2 hv.1; linarith, ?_⟩, hpU⟩
    have := mul_lt_of_lt_one_right h2 hv.2
    linarith
  choose u hu huU using hbad'
  have huI : ∀ n, u n ∈ I01 := fun n => ⟨(ht n).1.trans (hu n).1.le, (hu n).2.le.trans (ht' n).2⟩
  -- the clock which compares a path with `G`
  have hσ : ∀ n : ℕ, ∃ σ : ℝ → ℝ, MonotoneOn σ I01 ∧ MapsTo σ I01 I01 ∧
      (∀ z ∈ I01, dist ((X n).run z) (G (σ z)) < 1 / (n + 1)) ∧ (∀ s ∈ I01, ∃ w ∈ I01, G (σ w) = G s) := by
    intro n
    obtain ⟨e, he⟩ := close_reps (X n) M (hfd n)
    have hpre : ∀ z : ℝ, ∃ s ∈ I01, φ s = (e (projIcc 0 1 zero_le_one z) : ℝ) := fun z => hsφ.surj (e _).2
    choose σ hσI hσφ using hpre
    have hGσ : ∀ z ∈ I01, G (σ z) = M.run (e (projIcc 0 1 zero_le_one z)) := fun z _ => by
      rw [← hσφ z, hφr _ (hσI z)]
    refine ⟨σ, ?_, fun z _ => hσI z, ?_, ?_⟩
    · intro a ha b hb hab
      rcases eq_or_lt_of_le hab with h | h
      · rw [h]
      have h2 : (e (projIcc 0 1 zero_le_one a) : ℝ) < e (projIcc 0 1 zero_le_one b) := by
        rw [projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hb]
        exact e.strictMono (show (⟨a, ha⟩ : unitInterval) < ⟨b, hb⟩ from h)
      rw [← hσφ a, ← hσφ b] at h2
      by_contra h3
      exact absurd h2 (not_lt.2 (hsφ.mono (hσI b) (hσI a) (le_of_lt (not_le.1 h3))))
    · intro z hz
      rw [hGσ z hz, projIcc_of_mem zero_le_one hz]
      have h2 := he ⟨z, hz⟩
      rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep] at h2
      exact h2
    · intro s hsI
      set w := e.symm ⟨φ s, hsφ.maps hsI⟩ with hw
      refine ⟨w, w.2, ?_⟩
      rw [hGσ _ w.2, projIcc_val, hw, e.apply_symm_apply]
      exact hφr s hsI
  choose σ hσm hσI hσc hσs using hσ
  -- pass to a subsequence
  obtain ⟨b, hb, k, hk, hlim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq fun n => hσI n (huI n)
  have hkle : ∀ n : ℕ, (1 : ℝ) / (k n + 1) ≤ 1 / (n + 1) := fun n =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hk.id_le n))
  -- the middle of `G`
  have hxne : A.finish ≠ D.start := fun h =>
    disjoint_left.1 hdis (show A.finish ∈ A.trace from ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
      (h ▸ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)
  have hGmid : ∀ s ∈ Ioo (1 / 3 : ℝ) (2 / 3), G s = β.run (3 * s - 1) ∧ G s ∈ U := by
    intro s hs'
    have e1 : G s = β.run (3 * s - 1) := by
      simp only [hG, three, if_neg (not_le.2 hs'.1), if_pos hs'.2.le]
    refine ⟨e1, e1 ▸ hin ⟨3 * s - 1, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩⟩
  have hGA : ∀ s ∈ Icc (0 : ℝ) (1 / 3), G s = A.run (3 * s) ∧ G s ∈ A.trace := by
    intro s hs'
    have e1 : G s = A.run (3 * s) := by simp only [hG, three, if_pos hs'.2]
    exact ⟨e1, e1 ▸ ⟨3 * s, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩⟩
  have hGD : ∀ s ∈ Ioc (2 / 3 : ℝ) 1, G s = D.run (3 * s - 2) ∧ G s ∈ D.trace := by
    intro s hs'
    have e1 : G s = D.run (3 * s - 2) := by
      have : ¬ s ≤ 1 / 3 := not_le.2 (lt_trans (by norm_num) hs'.1)
      simp only [hG, three, if_neg this, if_neg (not_le.2 hs'.1)]
    exact ⟨e1, e1 ▸ ⟨3 * s - 2, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩⟩
  have hsplit : ∀ s ∈ I01, s ∈ Icc (0 : ℝ) (1 / 3) ∨ s ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∨ s = 2 / 3 ∨
      s ∈ Ioc (2 / 3 : ℝ) 1 := by
    intro s hs'
    rcases le_or_gt s (1 / 3) with h | h
    · exact Or.inl ⟨hs'.1, h⟩
    rcases lt_trichotomy s (2 / 3) with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨h, h2⟩)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, hs'.2⟩))
  have g13 : G (1 / 3) = A.finish := by
    rw [(hGA _ ⟨by norm_num, le_rfl⟩).1, show (3 : ℝ) * (1 / 3) = 1 by norm_num]
    rfl
  have g23 : G (2 / 3) = D.start := by
    have : G (2 / 3) = β.run (3 * (2 / 3) - 1) := by
      simp only [hG, three, if_neg (show ¬ (2 / 3 : ℝ) ≤ 1 / 3 by norm_num), if_pos le_rfl]
    rw [this, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num]
    exact hfi
  have hβinj : ∀ a ∈ I01, ∀ b ∈ I01, β.run a = β.run b → a = b := fun a ha b hb e => hβ ha hb e
  have hβA : ∀ a ∈ I01, β.run a = A.finish → a = 0 := fun a ha e =>
    hβinj a ha 0 (left_mem_Icc.2 zero_le_one) (e.trans hs.symm)
  have hβD : ∀ a ∈ I01, β.run a = D.start → a = 1 := fun a ha e =>
    hβinj a ha 1 (right_mem_Icc.2 zero_le_one) (e.trans hfi.symm)
  have hAf : A.finish ∈ A.trace := ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have hDs : D.start ∈ D.trace := ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  have hnotR : ∀ s ∈ Ioo (1 / 3 : ℝ) (2 / 3), G s ∉ A.trace ∪ D.trace := fun s hs' =>
    disjoint_left.1 hUR (hGmid s hs').2
  have huniq : ∀ s ∈ Ioo (1 / 3 : ℝ) (2 / 3), ∀ s' ∈ I01, G s' = G s → s' = s := by
    intro s hs' s'' hs'' e
    have hmem : 3 * s - 1 ∈ I01 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rcases hsplit s'' hs'' with h | h | h | h
    · exact absurd (e ▸ (hGA _ h).2) fun c => hnotR s hs' (Or.inl c)
    · rw [(hGmid _ h).1, (hGmid _ hs').1] at e
      have := hβinj _ ⟨by linarith [h.1], by linarith [h.2]⟩ _ hmem e
      linarith
    · rw [h, g23] at e
      exact absurd (e ▸ hDs) fun c => hnotR s hs' (Or.inr c)
    · exact absurd (e ▸ (hGD _ h).2) fun c => hnotR s hs' (Or.inr c)
  have hx1 : ∀ s ∈ I01, G s = G (1 / 3) → ∀ s' ∈ uIcc s (1 / 3), G s' = G (1 / 3) := by
    intro s hsI e s' hs'
    rw [g13] at e ⊢
    rcases hsplit s hsI with h | h | h | h
    · rw [(hGA _ h).1] at e
      rcases stub_end (ht 0) (eA 0) (huA 0) (3 * s) ⟨by linarith [h.1], by linarith [h.2]⟩ e with h3 | h3
      · have : s = 1 / 3 := by linarith
        rw [this, uIcc_self, mem_singleton_iff] at hs'
        rw [hs', g13]
      · rw [uIcc_of_le h.2] at hs'
        have h4 : s' ∈ Icc (0 : ℝ) (1 / 3) := ⟨h.1.trans hs'.1, hs'.2⟩
        rw [(hGA _ h4).1]
        exact h3 _ ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · rw [(hGmid _ h).1] at e
      have := hβA _ ⟨by linarith [h.1], by linarith [h.2]⟩ e
      linarith [h.1]
    · rw [h, g23] at e
      exact absurd e.symm hxne
    · exact absurd (disjoint_left.1 hdis hAf) (by rw [← e]; exact not_not_intro (hGD _ h).2)
  have hx2 : ∀ s ∈ I01, G s = G (2 / 3) → ∀ s' ∈ uIcc s (2 / 3), G s' = G (2 / 3) := by
    intro s hsI e s' hs'
    rw [g23] at e ⊢
    rcases hsplit s hsI with h | h | h | h
    · exact absurd hDs (e ▸ disjoint_left.1 hdis (hGA _ h).2)
    · rw [(hGmid _ h).1] at e
      have := hβD _ ⟨by linarith [h.1], by linarith [h.2]⟩ e
      linarith [h.2]
    · rw [h, uIcc_self, mem_singleton_iff] at hs'
      rw [hs', g23]
    · rw [(hGD _ h).1] at e
      rcases stub_start (ht' 0) (eD 0) (huD 0) (3 * s - 2) ⟨by linarith [h.1], by linarith [h.2]⟩ e with h3 | h3
      · linarith [h.1]
      · rw [uIcc_of_ge h.1.le] at hs'
        rcases eq_or_lt_of_le hs'.1 with h5 | h5
        · rw [← h5, g23]
        have h4 : s' ∈ Ioc (2 / 3 : ℝ) 1 := ⟨h5, hs'.2.trans h.2⟩
        rw [(hGD _ h4).1]
        exact h3 _ ⟨by linarith [h4.1], by linarith [h4.2]⟩
  -- the first end
  have hend1 : ¬ b ≤ 1 / 3 := by
    intro hbc
    obtain ⟨W, hW, hWl⟩ := loop_nbhd A.finish
    have hDc : D.traceᶜ ∈ 𝓝 A.finish :=
      (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run D)).isClosed.isOpen_compl.mem_nhds
        (disjoint_left.1 hdis hAf)
    have hsec : ∀ᶠ s in 𝓝[>] (1 / 3 : ℝ),
        connectedComponentIn (sBall (G (1 / 3)) ε \ (A.trace ∪ D.trace)) (G s) ⊆ U := by
      have htend : Tendsto (fun s : ℝ => 3 * s - 1) (𝓝[>] (1 / 3)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ => 3 * s - 1) (𝓝 (1 / 3)) (𝓝 (3 * (1 / 3) - 1)) :=
            (by fun_prop : Continuous fun s : ℝ => 3 * s - 1).tendsto _
          rw [show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs'
          simp only [mem_Ioi] at hs' ⊢
          linarith
      filter_upwards [htend.eventually hA0, Ioo_mem_nhdsGT (show (1 / 3 : ℝ) < 2 / 3 by norm_num)]
        with s h2 h3
      rw [(hGmid s h3).1, g13, ← hs]
      exact h2
    obtain ⟨s0, hs0, H⟩ := end_confined hGc hR (s1 := 1 / 3) (se := 2 / 3) (ε := ε) (by norm_num) (by norm_num)
      (by norm_num) hx1 (fun s hs' => ⟨hnotR s hs', huniq s hs'⟩) hε hsec
      (fun n => (X (k n)).run) (fun n => σ (k n)) (fun n => t (k n))
      (fun n => N5_2Fin.continuousOn_run _) (fun n => hσm _) (fun n => hσI _)
      (fun n z hz => (hσc (k n) z hz).trans_le (hkle n)) (fun n => hσs _) (fun n => ht _)
      (fun n => by rw [g13]; exact (hfA (k n)).symm) (W := W ∩ D.traceᶜ)
      (by rw [g13]; exact inter_mem hW hDc)
      (fun n p hp => by
        have h2 : p ∈ A.trace := hp.1.resolve_right hp.2.2
        rw [eA (k n), N15_1.trace_part _ le_rfl (ht (k n)).1 (ht (k n)).2] at h2
        exact h2)
      (fun n v w hv hw hz => hWl (X (k n)) (hLog _) (t (k n)) (ht _) (hfA _).symm (huA _) v w
        ⟨hv.1, hv.2.trans (ht _).2⟩ ⟨(ht _).1.trans hw.1.le, hw.2⟩ hv.2 hw.1.le (hv.2.trans_lt hw.1)
        fun z hz' => (hz z hz').1)
    have hlt : ∀ᶠ n in atTop, σ (k n) (u (k n)) < s0 :=
      hlim.eventually (gt_mem_nhds (hbc.trans_lt hs0.1))
    obtain ⟨n, h2, h3⟩ := (H.and hlt).exists
    exact huU (k n) (h2 (u (k n)) ⟨(hu (k n)).1, (huI (k n)).2⟩ h3.le)
  -- the last end, read backwards
  have hend2 : ¬ 2 / 3 ≤ b := by
    intro hbc
    obtain ⟨W, hW, hWl⟩ := loop_nbhd D.start
    have hAc : A.traceᶜ ∈ 𝓝 D.start :=
      (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run A)).isClosed.isOpen_compl.mem_nhds
        (disjoint_right.1 hdis hDs)
    have hr : ∀ z : ℝ, z ∈ I01 → 1 - z ∈ I01 := fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have g' : G (1 - 1 / 3) = D.start := by rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; exact g23
    have hsec : ∀ᶠ s in 𝓝[>] (1 / 3 : ℝ),
        connectedComponentIn (sBall (G (1 - 1 / 3)) ε \ (A.trace ∪ D.trace)) (G (1 - s)) ⊆ U := by
      have htend : Tendsto (fun s : ℝ => 2 - 3 * s) (𝓝[>] (1 / 3)) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ => 2 - 3 * s) (𝓝 (1 / 3)) (𝓝 (2 - 3 * (1 / 3))) :=
            (by fun_prop : Continuous fun s : ℝ => 2 - 3 * s).tendsto _
          rw [show (2 : ℝ) - 3 * (1 / 3) = 1 by norm_num] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs'
          simp only [mem_Ioi, mem_Iio] at hs' ⊢
          linarith
      filter_upwards [htend.eventually hA1, Ioo_mem_nhdsGT (show (1 / 3 : ℝ) < 2 / 3 by norm_num)]
        with s h2 h3
      rw [(hGmid (1 - s) ⟨by linarith [h3.2], by linarith [h3.1]⟩).1, g', ← hfi,
        show 3 * (1 - s) - 1 = 2 - 3 * s by ring]
      exact h2
    have hx' : ∀ s ∈ I01, G (1 - s) = G (1 - 1 / 3) → ∀ s' ∈ uIcc s (1 / 3), G (1 - s') = G (1 - 1 / 3) := by
      intro s hsI e s' hs'
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at e ⊢
      refine hx2 (1 - s) (hr s hsI) e (1 - s') ?_
      rcases mem_uIcc.1 hs' with h | h
      · exact mem_uIcc.2 (Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩)
    have hfold : ∀ (c : Curve), ContinuousOn (fun z => c.run (1 - z)) I01 := fun c =>
      (N5_2Fin.continuousOn_run c).comp (by fun_prop : Continuous fun z : ℝ => 1 - z).continuousOn hr
    obtain ⟨s0, hs0, H⟩ := end_confined (g := fun s => G (1 - s))
      (hGc.comp (by fun_prop : Continuous fun z : ℝ => 1 - z).continuousOn hr) hR
      (s1 := 1 / 3) (se := 2 / 3) (ε := ε) (U := U) (by norm_num) (by norm_num) (by norm_num) hx'
      (fun s hs' => by
        have hs2 : 1 - s ∈ Ioo (1 / 3 : ℝ) (2 / 3) := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        refine ⟨hnotR _ hs2, fun s'' hs'' e => ?_⟩
        have := huniq _ hs2 (1 - s'') (hr _ hs'') e
        linarith) hε hsec
      (fun n z => (X (k n)).run (1 - z)) (fun n z => 1 - σ (k n) (1 - z)) (fun n => 1 - t' (k n))
      (fun n => hfold _)
      (fun n a ha c hc h => by
        have := hσm (k n) (hr c hc) (hr a ha) (by linarith)
        simp only
        linarith)
      (fun n z hz => hr _ (hσI _ (hr z hz)))
      (fun n z hz => by
        simp only [sub_sub_cancel]
        exact (hσc (k n) _ (hr z hz)).trans_le (hkle n))
      (fun n s hsI => by
        obtain ⟨w, hw, e⟩ := hσs (k n) (1 - s) (hr s hsI)
        exact ⟨1 - w, hr w hw, by simpa only [sub_sub_cancel] using e⟩)
      (fun n => hr _ (ht' _))
      (fun n => by simp only [sub_sub_cancel]; rw [g']; exact (hfD (k n)).symm) (W := W ∩ A.traceᶜ)
      (by rw [g']; exact inter_mem hW hAc)
      (fun n p hp => by
        have h2 : p ∈ D.trace := hp.1.resolve_left hp.2.2
        rw [eD (k n), N15_1.trace_part _ (ht' (k n)).1 (ht' (k n)).2 le_rfl] at h2
        obtain ⟨z, hz, e⟩ := h2
        exact ⟨1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by simpa only [sub_sub_cancel] using e⟩)
      (fun n v w hv hw hz e => by
        have hv1 : v ∈ I01 := ⟨hv.1, hv.2.trans (hr _ (ht' _)).2⟩
        have hw1 : w ∈ I01 := ⟨(hr _ (ht' (k n))).1.trans hw.1.le, hw.2⟩
        have hwv : 1 - w < t' (k n) := by linarith [hw.1]
        have hvv : t' (k n) ≤ 1 - v := by linarith [hv.2]
        refine hWl (X (k n)) (hLog _) (t' (k n)) (ht' _) (hfD _).symm (huD _) (1 - w) (1 - v) (hr w hw1)
          (hr v hv1) hwv.le hvv (hwv.trans_le hvv) (fun q hq => ?_) e.symm
        have := (hz (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).1
        simpa only [sub_sub_cancel] using this)
    have hlt : ∀ᶠ n in atTop, 1 - σ (k n) (u (k n)) < s0 := by
      have h2 : Tendsto (fun n => 1 - σ (k n) (u (k n))) atTop (𝓝 (1 - b)) :=
        tendsto_const_nhds.sub hlim
      exact h2.eventually (gt_mem_nhds (lt_of_le_of_lt (by linarith) hs0.1))
    obtain ⟨n, h2, h3⟩ := (H.and hlt).exists
    refine huU (k n) ?_
    have := h2 (1 - u (k n)) ⟨by linarith [(hu (k n)).2], (hr _ (huI _)).2⟩
      (by simpa only [sub_sub_cancel] using h3.le)
    simpa only [sub_sub_cancel] using this
  -- the middle
  have hbm : b ∈ Ioo (1 / 3 : ℝ) (2 / 3) := ⟨not_le.1 hend1, not_le.1 hend2⟩
  have hXG : Tendsto (fun n => (X (k n)).run (u (k n))) atTop (𝓝 (G b)) := by
    have h2 : Tendsto (fun n => G (σ (k n) (u (k n)))) atTop (𝓝 (G b)) :=
      (hGc b hb).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun n => hσI _ (huI _)⟩)
    refine h2.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [dist_comm]
    exact ((hσc (k n) _ (huI _)).trans_le (hkle n)).le
  obtain ⟨n, hn⟩ := (hXG.eventually (hU.mem_nhds (hGmid b hbm).2)).exists
  exact huU (k n) hn

end IGBlueprint.Lib.N77_4Stubs
