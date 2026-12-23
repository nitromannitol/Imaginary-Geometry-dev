import IGBlueprint.Lib.N53_4FinPin
import IGBlueprint.Lib.N53_4FinDefs
import IGBlueprint.Lib.N48_4FinFrn

/-!
# Node 53.4: the past of a concatenated path

`Run.lns`: the past `S '' Iic s` lies between the walls and contains a tail of each. `Run.in_dom`: when the path is in an open cell. `Run.view`: at a
time in a cell the path is seen through a connected set off the past. `Run.grow`: the path leaves its past at once.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below deck_zero_comp pk packed_eq unpack_pk pk_injective range_notMem_sides pk_mem one_notMem_Diam neg_one_notMem_Diam)
open IGBlueprint.Lib.N53_2Fin (deck_zero' Ex)
open IGBlueprint.Lib.N48_4Fin

theorem Lns.gap_zero {A P : ℝ → ℂ} {T : Set ℂ} (R : Lns A P T) {x : ℂ} (h1 : x ∈ upSet A) (h2 : x ∈ downSet P) {n : ℤ} (hn : deck n x ∈ T) : n = 0 := by
  rcases lt_trichotomy n 0 with h | h | h
  · exfalso
    have h6 := (N29_5Fin.side_deck R.hA 1 n x).2
    have h5 : Below (deck (1 + n) ∘ A) A := by have := R.AA (show 1 + n ≤ 0 by omega); rwa [deck_zero_comp] at this
    exact R.down _ hn (h5.1 (h6.2 (R.PB.1 h2)))
  · exact h
  · exfalso
    have h5 : Below (deck (-n) ∘ P) A := by
      have := (R.sPA (-n)).trans (R.AA (show -n + 1 ≤ 0 by omega)); rwa [deck_zero_comp] at this
    have h6 := (N29_5Fin.side_deck R.hP (-n) n x).1
    rw [neg_add_cancel, deck_zero_comp] at h6
    exact R.up _ hn (h6.2 (h5.2 h1))

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens}

/-- The chart of a cell after the exchange. -/
def Gl (l : Lens) (x : Sph) : ℂ := unpack (l.chart (exchange x))

section
variable (H : Base a c T B φ S) (hl : l ∈ T)
include H hl

theorem gl_cont : ContinuousOn (Gl l) (closure half) :=
  (lens_cont (H.inc l hl).1 (H.cpt l hl)).comp N17_2Rev.continuous_exchange.continuousOn fun _ hx => exch_closure hx

theorem gl_half {x : Sph} (hx : x ∈ half) : Gl l x ∈ points l.dom := by
  obtain ⟨w, hw, e⟩ := (H.inc l hl).1.2.1 (N17_2Raw.mapsTo_exchange_half hx)
  unfold Gl; rw [← e, packed_eq, unpack_pk]; exact hw

theorem gl_inj : InjOn (Gl l) (closure half) := fun x hx y hy e => by
  have h1 := (lens_point (H.inc l hl).1 (H.cpt l hl) (exch_closure hx)).1
  have h2 := (lens_point (H.inc l hl).1 (H.cpt l hl) (exch_closure hy)).1
  have h3 : l.chart (exchange x) = l.chart (exchange y) := by rw [← h1, ← h2]; exact congrArg packed e
  have h4 := (H.inc l hl).1.2.2.2.1.injOn (exch_closure hx) (exch_closure hy) h3
  rw [← N3_2.exchange_exchange x, h4, N3_2.exchange_exchange]

theorem gl_of_dom {x : Sph} (hx : x ∈ closure half) (h : Gl l x ∈ points l.dom) : x ∈ half := by
  obtain ⟨y, hy, e⟩ := (H.inc l hl).1.1.2.2.1.surjOn ⟨_, h, rfl⟩
  have e : unpack (l.chart y) = Gl l x := OnePoint.coe_injective e
  have h1 : exchange y ∈ half := N17_2Raw.mapsTo_exchange_half hy
  have h2 : Gl l (exchange y) = Gl l x := by unfold Gl; rw [N3_2.exchange_exchange]; exact e
  rw [← gl_inj H hl (subset_closure h1) hx h2]; exact h1

theorem dom_gap : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := by
  obtain ⟨z₀, -, h1⟩ := (H.inc l hl).2.1
  exact h1 ▸ connectedComponentIn_subset _ _

theorem comp_gap {z : ℂ} (h : z ∈ closure (points l.dom)) (h' : z ∈ upSet a.pos ∩ downSet c.pos) : z ∈ points l.dom := by
  obtain ⟨z₀, h0, h1⟩ := (H.inc l hl).2.1
  have h2 : IsPreconnected (points l.dom) := h1 ▸ isPreconnected_connectedComponentIn
  have h3 : z₀ ∈ points l.dom := h1 ▸ mem_connectedComponentIn h0
  have h4 : IsPreconnected (closure (points l.dom) ∩ (upSet a.pos ∩ downSet c.pos)) :=
    h2.subset_closure (subset_inter subset_closure (dom_gap H hl)) inter_subset_left
  rw [h1] at h h3 h4 ⊢
  exact h4.subset_connectedComponentIn ⟨subset_closure h3, h0⟩ inter_subset_right ⟨h, h'⟩

end

namespace Run'

variable (H : Run a c T B φ S)
include H

theorem gap_dom (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (h : S (φ l v) ∈ upSet a.pos ∩ downSet c.pos) : (B l).run v ∈ half ∧ S (φ l v) = Gl l ((B l).run v) := by
  have hc : (B l).run v ∈ closure half := (H.ch l hl).sub ⟨v, hv, rfl⟩
  have e : S (φ l v) = Gl l ((B l).run v) := H.path l hl v hv
  refine ⟨gl_of_dom H.toBase hl hc ?_, e⟩
  rw [e] at h
  exact comp_gap H.toBase hl (H.toBase.lp_mem hl hv) h

/-- When the path is in an open cell. -/
theorem in_dom (hl : l ∈ T) {t : ℝ} (h : S t ∈ points l.dom) : ∃ v ∈ Ioo (0:ℝ) 1, φ l v = t ∧ (B l).run v ∈ half ∧ S t = Gl l ((B l).run v) := by
  rcases H.cov t with ⟨l', hl', v, hv, rfl⟩ | h1
  · have h2 : S (φ l' v) ∈ closure (points l'.dom) := by
      rw [H.path l' hl' v (Ioo_subset_Icc_self hv)]; exact H.toBase.lp_mem hl' (Ioo_subset_Icc_self hv)
    obtain ⟨z, h3, h4⟩ := mem_closure_iff.1 h2 _ l.dom.2 h
    obtain ⟨z₀, -, e⟩ := (H.inc l hl).2.1
    obtain ⟨z₁, -, e'⟩ := (H.inc l' hl').2.1
    have h5 : points l.dom = points l'.dom := by
      have h3 : z ∈ points l.dom := h3
      rw [e] at h3 ⊢; rw [e'] at h4 ⊢
      exact (connectedComponentIn_eq h3).trans (connectedComponentIn_eq h4).symm
    obtain rfl := H.one l hl l' hl' h5
    obtain ⟨h6, h7⟩ := gap_dom H hl (Ioo_subset_Icc_self hv) (dom_gap H.toBase hl h)
    exact ⟨v, hv, rfl, h6, h7⟩
  · obtain ⟨u, hu⟩ := h1.1
    exact absurd (hu ▸ (dom_gap H.toBase hl h).1) (range_notMem_sides H.str.la u).1

/-- A pinch is visited only once. -/
theorem once {t t' : ℝ} (h : S t ∈ range a.pos ∩ range c.pos) (e : S t' = S t) : t' = t := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, -⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨y, hy, h1⟩ := W.hit _ h
  exact Real.sigmoid_injective (hP.once hy (Ioo_subset_Icc_self (sig_mem t')) (Ioo_subset_Icc_self (sig_mem t)) (by rw [stp_sig, e, h1])
    (by rw [stp_sig, h1]))

theorem tail {e : Passage} {Z : Set ℝ} {u w : Lens → ℝ} (W : Wal a c T e.pos Z u w) (s : ℝ) {x x' : ℝ} (hx : x ≤ x')
    (h : e.pos x ∈ S '' Iic s) : e.pos x' ∈ S '' Iic s := by
  obtain ⟨t, ht, h1⟩ := h
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨t, ht, h1⟩
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨s', hs', h2, h3⟩ := H.order W hP (Real.sigmoid_nonneg x) (Real.sigmoid_lt hx) (Real.sigmoid_le_one x') (Ioo_subset_Icc_self (sig_mem t))
    (by rw [stp_sig, h1, arc_sig])
  rw [arc_sig] at h3
  rcases N29_5Fin.Icc_cases hs' with rfl | rfl | h
  · rw [stp_zero] at h3; exact absurd (h3 ▸ pk_mem (e.pos x')) one_notMem_Diam
  · rw [stp_one] at h3; exact absurd (h3 ▸ pk_mem (e.pos x')) neg_one_notMem_Diam
  · rw [stp_mid S h] at h3
    refine ⟨_, ?_, pk_injective h3⟩
    have h4 : Real.sigmoid (N29_5Fin.lt s') < Real.sigmoid t := by rw [sig_lt h]; exact h2
    exact (Real.sigmoid_lt_iff.1 h4).le.trans ht

/-- **The past between the walls.** -/
theorem lns (s : ℝ) : Lns a.pos c.pos (S '' Iic s) := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  refine ⟨H.str.la, H.str.lc, H.str.h1, H.str.h2, ?_, ?_, ?_, fun u u' hu h => tail H W s hu h, fun u u' hu h => tail H W' s hu h⟩
  · refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨M, hM⟩ := (tendsto_atBot_atTop.1 H.top) (z.re + 1)
    have h1 : S '' Iic s ⊆ S '' Icc M s ∪ {w | z.re + 1 ≤ w.re} := by
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total M t with h | h
      · exact .inl ⟨t, ⟨h, ht⟩, rfl⟩
      · exact .inr (hM t h)
    have h2 : IsClosed (S '' Icc M s ∪ {w : ℂ | z.re + 1 ≤ w.re}) :=
      (isCompact_Icc.image H.cS).isClosed.union (isClosed_le continuous_const Complex.continuous_re)
    rcases closure_minimal h1 h2 hz with ⟨t, ht, e⟩ | h
    · exact ⟨t, ht.2, e⟩
    · have h : z.re + 1 ≤ z.re := h
      linarith
  · rintro _ ⟨t, -, rfl⟩; exact (H.in_gap t).1
  · rintro _ ⟨t, -, rfl⟩; exact (H.in_gap t).2

/-- The past of a time in an open cell. -/
theorem not_ex (hl : l ∈ T) {s v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hs : s ≤ φ l v) {x : Sph} (hx : x ∈ half) (hn : x ∉ Pst (B l) v) : Gl l x ∉ Ex (S '' Iic s) := by
  rintro ⟨n, h⟩
  have h1 := gl_half H.toBase hl hx
  have h2 := dom_gap H.toBase hl h1
  obtain rfl := (lns H s).gap_zero h2.1 h2.2 h
  rw [deck_zero'] at h
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨v', hv', rfl, h3, h4⟩ := in_dom H hl (e ▸ h1)
  have h5 : v' ≤ v := ((H.mono l hl).le_iff_le (Ioo_subset_Icc_self hv') hv).1 (ht.trans hs)
  exact hn ⟨v', ⟨hv'.1.le, h5⟩, gl_inj H.toBase hl (subset_closure h3) (subset_closure hx) (h4.symm.trans e)⟩

omit H in
theorem ex_mem {s : ℝ} {z : ℂ} (h : z ∉ Ex (S '' Iic s)) : z ∉ S '' Iic s := fun h' => h ⟨0, by rwa [deck_zero']⟩

/-- **The path leaves its past at once.** -/
theorem grow (hO : ∀ l ∈ T, Own (B l)) {s a' b' : ℝ} (ha : s ≤ a') (hab : a' < b') :
    ∃ t ∈ Ioo a' b', S t ∈ upSet a.pos ∩ downSet c.pos ∧ S t ∉ Ex (S '' Iic s) := by
  obtain ⟨l, hl, _, ⟨h1, h2⟩, v, hv, rfl⟩ := H.dens a' b' hab
  have h3 : ∀ᶠ r in 𝓝 v, φ l r < b' := ((H.cont l hl).continuousAt (Icc_mem_nhds hv.1 hv.2)).eventually_lt_const h2
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  have h5 : v < min (v + δ) 1 := lt_min (by linarith) hv.2
  obtain ⟨r, hr, h6, h7⟩ := (hO l hl).grow v _ hv.1.le h5 (min_le_right _ _)
  have hr1 : r < v + δ := hr.2.trans_le (min_le_left _ _)
  have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hv.1.le.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
  have e : S (φ l r) = Gl l ((B l).run r) := H.path l hl r hrI
  have h8 : φ l v < φ l r := H.mono l hl (Ioo_subset_Icc_self hv) hrI hr.1
  refine ⟨φ l r, ⟨h1.trans h8, h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1])⟩, ?_, ?_⟩
  · rw [e]; exact dom_gap H.toBase hl (gl_half H.toBase hl h6)
  · rw [e]; exact not_ex H hl (Ioo_subset_Icc_self hv) (ha.trans h1.le) h6 h7

/-- The times near a time in a cell. -/
theorem near_time (hl : l ∈ T) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 v, p r) :
    ∀ᶠ t in 𝓝 (φ l v), ∃ r ∈ Ioo (0:ℝ) 1, φ l r = t ∧ p r := by
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (h.and (Ioo_mem_nhds hv.1 hv.2))
  have hd : ∀ r ∈ Icc (v - δ/2) (v + δ/2), p r ∧ r ∈ Ioo (0:ℝ) 1 := fun r hr => h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have h0 := hd (v - δ/2) ⟨le_rfl, by linarith⟩
  have h1 := hd (v + δ/2) ⟨by linarith, le_rfl⟩
  have hI : Icc (v - δ/2) (v + δ/2) ⊆ Icc 0 1 := fun r hr => Ioo_subset_Icc_self (hd r hr).2
  filter_upwards [Ioo_mem_nhds (H.mono l hl (Ioo_subset_Icc_self h0.2) (Ioo_subset_Icc_self hv) (by linarith))
    (H.mono l hl (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self h1.2) (by linarith))] with t ht
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by linarith) ((H.cont l hl).mono hI) (Ioo_subset_Icc_self ht)
  exact ⟨r, (hd r hr).2, e, (hd r hr).1⟩

omit H in
/-- A small connected set in the half-plane. -/
theorem half_loc {z : Sph} (hz : z ≠ pole) {N : Set Sph} (hN : N ∈ 𝓝 z) : ∃ W ⊆ N, IsPreconnected W ∧ W ⊆ half ∧ ∀ᶠ y in 𝓝 z, y ∈ half → y ∈ W := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hN)
  refine ⟨pt '' (ball z ε ∩ IGBlueprint.H), ?_, ?_, image_mono inter_subset_right, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact h1 hw.1
  · exact (((convex_ball z ε).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  · filter_upwards [OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds z hε)] with y hy hy'
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨w', hw', e⟩ := hy'
    obtain rfl : w' = w := OnePoint.coe_injective e
    exact ⟨w', ⟨hw, hw'⟩, rfl⟩

/-- **The path is seen through small connected sets off the past.** -/
theorem view (hO : ∀ l ∈ T, Own (B l)) {l₀ : Lens} (hl₀ : l₀ ∈ T) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) {τ : ℝ} (hτ : φ l₀ v₀ ≤ τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ⊆ ball (S τ) ε, IsPreconnected W ∧ W ⊆ (Ex (S '' Iic (φ l₀ v₀)))ᶜ ∧
      ∀ᶠ t in 𝓝[Ici (φ l₀ v₀)] τ, S t ∈ upSet a.pos ∩ downSet c.pos ∧ S t ∉ Ex (S '' Iic (φ l₀ v₀)) → S t ∈ W := by
  have hcov : (∃ l ∈ T, τ ∈ φ l '' Ioo 0 1) ∨ (S τ ∈ range a.pos ∩ range c.pos ∧ τ ≠ φ l₀ v₀) := by
    by_cases h : τ = φ l₀ v₀
    · exact .inl ⟨l₀, hl₀, v₀, hv₀, h.symm⟩
    · exact (H.cov τ).imp id fun h' => ⟨h', h⟩
  rcases hcov with ⟨l, hl, v, hv, rfl⟩ | ⟨hp, hne⟩
  · have hvI := Ioo_subset_Icc_self hv
    have hc : (B l).run v ∈ closure half := (H.ch l hl).sub ⟨v, hvI, rfl⟩
    have e : ∀ r ∈ Icc (0:ℝ) 1, S (φ l r) = Gl l ((B l).run r) := H.path l hl
    have hN : Gl l ⁻¹' ball (S (φ l v)) ε ∈ 𝓝[closure half] ((B l).run v) :=
      (gl_cont H.toBase hl _ hc) (by rw [← e v hvI]; exact ball_mem_nhds _ hε)
    obtain ⟨N, h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
    -- the set in the half-plane
    obtain ⟨W, w1, w2, w3, w4, w5⟩ : ∃ W ⊆ N, IsPreconnected W ∧ W ⊆ half ∧ (∀ x ∈ W, Gl l x ∉ Ex (S '' Iic (φ l₀ v₀))) ∧
        ∀ᶠ r in 𝓝 v, φ l₀ v₀ ≤ φ l r → (B l).run r ∈ half → S (φ l r) ∉ Ex (S '' Iic (φ l₀ v₀)) → (B l).run r ∈ W := by
      by_cases hll : l = l₀
      · subst hll
        have hv₀I := Ioo_subset_Icc_self hv₀
        have h3 : v₀ ≤ v := ((H.mono l hl).le_iff_le hv₀I hvI).1 hτ
        obtain ⟨W, w1, w2, w3, w4⟩ := (hO l hl).loc v₀ hv₀ v ⟨h3, hv.2⟩ N h1
        refine ⟨W, w1, w2, fun x hx => (w3 hx).1, fun x hx => not_ex H hl hv₀I le_rfl (w3 hx).1 (w3 hx).2, ?_⟩
        filter_upwards [mem_nhdsWithin_iff_eventually.1 w4, Ioo_mem_nhds hv.1 hv.2] with r hr hrI g1 g2 g3
        refine hr (((H.mono l hl).le_iff_le hv₀I (Ioo_subset_Icc_self hrI)).1 g1) ⟨g2, ?_⟩
        rintro ⟨r', hr', e'⟩
        have hr'I : r' ∈ Icc (0:ℝ) 1 := ⟨hr'.1, hr'.2.trans hv₀.2.le⟩
        refine ex_mem g3 ⟨φ l r', (H.mono l hl).monotoneOn hr'I hv₀I hr'.2, ?_⟩
        rw [e r' hr'I, e r (Ioo_subset_Icc_self hrI), e']
      · obtain ⟨W, w1, w2, w3, w4⟩ := half_loc ((H.ch l hl).fn' v ⟨hv.1.le, hv.2⟩) h1
        refine ⟨W, w1, w2, w3, fun x hx => ?_, ?_⟩
        · have h0 : φ l₀ v₀ ≤ φ l 0 := by
            by_contra hc'
            obtain ⟨r, hr, e'⟩ := intermediate_value_Icc hv.1.le ((H.cont l hl).mono (Icc_subset_Icc_right hv.2.le)) ⟨(not_le.1 hc').le, hτ⟩
            have hr0 : r ≠ 0 := by rintro rfl; exact hc' e'.ge
            exact hll (H.disj l hl l₀ hl₀ ⟨_, ⟨r, ⟨lt_of_le_of_ne hr.1 hr0.symm, hr.2.trans_lt hv.2⟩, e'⟩, v₀, hv₀, rfl⟩)
          refine not_ex H hl ⟨le_rfl, zero_le_one⟩ h0 (w3 hx) ?_
          rintro ⟨r, hr, e'⟩
          obtain rfl : r = 0 := le_antisymm hr.2 hr.1
          rw [(H.ch l hl).st] at e'
          have := w3 hx
          rw [← e'] at this
          obtain ⟨z, hz, e''⟩ := this
          obtain rfl : z = 0 := OnePoint.coe_injective e''
          exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hz)
        · filter_upwards [(N17_2Window.continuous_run (B l)).continuousAt.eventually w4] with r hr _ g2 _ using hr g2
    refine ⟨Gl l '' W, ?_, w2.image _ ((gl_cont H.toBase hl).mono (w3.trans subset_closure)), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact h2 ⟨w1 hx, subset_closure (w3 hx)⟩
    · rintro _ ⟨x, hx, rfl⟩; exact w4 x hx
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (near_time H hl hv w5), self_mem_nhdsWithin] with t ht hts hD
      obtain ⟨r, hr, rfl, h3⟩ := ht
      obtain ⟨g1, g2⟩ := gap_dom H hl (Ioo_subset_Icc_self hr) hD.1
      exact ⟨_, h3 hts g1 hD.2, g2.symm⟩
  · have hn : S τ ∉ S '' Iic (φ l₀ v₀) := by
      rintro ⟨t, ht, e⟩
      have h1 := once H hp e
      exact hne (le_antisymm (h1 ▸ ht) hτ)
    obtain ⟨W, w1, w2, w3, w4⟩ := (lns H (φ l₀ v₀)).pinch hp.1 hp.2 hn (ball_mem_nhds _ hε)
    refine ⟨W, w1, w2, w3, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (H.cS.continuousAt.eventually w4)] with t ht h using ht h.1

end Run'

end IGBlueprint.Lib.N53_4Fin
