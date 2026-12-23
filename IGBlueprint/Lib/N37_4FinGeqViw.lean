import IGBlueprint.Lib.N37_4FinTipSpl
import IGBlueprint.Lib.N37_4FinGeqCrd

/-!
# Node 37.4: the view at the tip as a chart of the half-plane

At a fresh tip the exterior coordinate has the driver as its limit (`J_tip`: the tip is reached by one access only). Hence the view `v` of
`AtRay`, seen in the half-plane coordinate `co` at the time `T`, is a chart which is flat near the root (`view_chart`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (CapChart hat FlatAt isOpen_H)

variable {e : PlaneRay} {T S : ℝ} {v : SlitView} {C : Window} {r : ℝ}

/-- The coordinate has modulus near one at the hull. -/
theorem J_one {K : Set ℂ} (hK : Hull K) {p : ℂ} (hp : p ∈ K) : Tendsto (fun x => ‖J K x‖) (𝓝[ext K] p) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hK.J_near (ρ := 1 - ε) (by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)] with x hx hx'
  have h1 := h x hx ⟨p, hp, hx'⟩
  have h2 := (N24_3Fin.mem_punc.1 (hK.J_mem hx)).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **One access to a fresh tip.** -/
theorem tip_only (hg : e.geometricTo S) (hTS : T ≤ S) (hfr : ∀ s < T, e.η T ∉ e.trace s) {u : ℂ} (hu : ‖u‖ = 1)
    (h : F (e.trace T) u = e.η T) : u = cis (-e.U T) := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨δ, hδ, h1⟩ := N24_3Fin.loc_e hg hTS hε
  have hlt : T - δ / 2 < T := by linarith
  have h0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have tr := N24_3Fin.trans_e hg hlt.le hTS
  rw [zero_add]
  refine h1 (T - δ / 2) hlt.le (by linarith) u hu ((tr.le hu.le).lt_of_ne fun h2 => ?_)
  have h3 := (hull_trace hg (hlt.le.trans hTS)).F_circle h2
  rw [tr.rel u hu.le h0, h] at h3
  exact hfr _ hlt h3

/-- **The limit of the coordinate at a fresh tip.** -/
theorem J_tip (hg : e.geometricTo S) (hTS : T ≤ S) (hfr : ∀ s < T, e.η T ∉ e.trace s) :
    Tendsto (J (e.trace T)) (𝓝[ext (e.trace T)] (e.η T)) (𝓝 (cis (-e.U T))) := by
  have hK := hull_trace hg hTS
  have hp : e.η T ∈ e.trace T := mem_insert_of_mem _ ⟨T, self_mem_Iic, rfl⟩
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ fun u _ hu => ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_closedBall_zero_iff.2 (N24_3Fin.mem_punc.1 (hK.J_mem hx)).1.le
  · obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 hu
    have h2 : ‖u‖ = 1 := tendsto_nhds_unique h1.norm ((J_one hK hp).mono_left hU)
    refine tip_only hg hTS hfr h2 ?_
    have h0 : u ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
    have hx : ∀ᶠ x in (U : Filter ℂ), x ∈ ext (e.trace T) := hU self_mem_nhdsWithin
    have h3 : Tendsto (fun x => F (e.trace T) (J (e.trace T) x)) U (𝓝 (F (e.trace T) u)) := by
      refine (hK.F_cont u ⟨mem_closedBall_zero_iff.2 h2.le, h0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
      filter_upwards [hx] with x hx
      have := N24_3Fin.mem_punc.1 (hK.J_mem hx)
      exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
    refine tendsto_nhds_unique (h3.congr' ?_) (tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds))
    filter_upwards [hx] with x hx using hK.F_J hx

/-! ### The view -/

theorem AtRay.fresh (h : AtRay v C e T S) : ∀ s < T, e.η T ∉ e.trace s := by
  rintro s hs (h1 | ⟨u, hu, h1⟩)
  · exact (h.ord.2.2 T h.lt.le).1 h1
  · exact h.free u (lt_of_le_of_lt hu hs) h1

theorem AtRay.pt_eq (h : AtRay v C e T S) {z : ℂ} (hz : z ∈ H) : v.f (pt z) = pt (localCoord v.f z) := by
  have h1 := h.off hz
  have h2 : localCoord v.f z ≠ 0 := fun h2 => by
    rw [h2] at h1
    exact Hull.ext_disjoint h1 (mem_insert _ _)
  show v.f (pt z) = pt (value (v.f (pt z)))
  have h3 : value (v.f (pt z)) ≠ 0 := h2
  generalize v.f (pt z) = p at h3
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h3
  | coe w => rfl

theorem AtRay.inj_on (h : AtRay v C e T S) : InjOn (localCoord v.f) H := fun z hz w hw he => by
  have h1 : v.f (pt z) = v.f (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, he]
  exact OnePoint.coe_injective (h.valid.2.2.2.2.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

theorem AtRay.diff_on (h : AtRay v C e T S) : DifferentiableOn ℂ (localCoord v.f) H := fun z hz =>
  (h.valid.2.2.2.2.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [h.pt_eq hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

/-- The boundary values of the view. -/
theorem AtRay.bdry (h : AtRay v C e T S) {x : ℝ} (hx : x ∈ v.I) {p : ℂ} (hp : v.f (realPt x) = pt p) :
    Tendsto (localCoord v.f) (𝓝[H] (x : ℂ)) (𝓝 p) := by
  have h1 := (h.valid.2.2.2.2.2.1 (realPt x) (Or.inr ⟨x, hx, rfl⟩)).tendsto
  rw [hp] at h1
  have h2 : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[half ∪ realPt '' v.I] (realPt x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using Or.inl ⟨z, hz, rfl⟩
  have h3 : Tendsto (fun z => pt (localCoord v.f z)) (𝓝[H] (x : ℂ)) (𝓝 (pt p)) := by
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using h.pt_eq hz
  exact (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 h3

theorem AtRay.bdry_ext (h : AtRay v C e T S) {x : ℝ} (hx : x ∈ v.I) {p : ℂ} (hp : v.f (realPt x) = pt p) :
    Tendsto (localCoord v.f) (𝓝[H] (x : ℂ)) (𝓝[ext (e.trace T)] p) := by
  refine tendsto_nhdsWithin_iff.2 ⟨h.bdry hx hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz using h.off hz

theorem AtRay.geoT (h : AtRay v C e T S) : e.geometricTo T :=
  ⟨h.geo.1, h.geo.2.1.mono (Iic_subset_Iic.2 h.lt.le), h.geo.2.2.1.mono (Iic_subset_Iic.2 h.lt.le), fun s hs =>
    ⟨(h.geo.2.2.2 s (hs.trans h.lt.le)).1, (h.geo.2.2.2 s (hs.trans h.lt.le)).2.1,
      (h.geo.2.2.2 s (hs.trans h.lt.le)).2.2.1.mono fun _ ht => le_trans ht h.lt.le,
      fun t ht => (h.geo.2.2.2 s (hs.trans h.lt.le)).2.2.2 t (ht.trans h.lt.le)⟩⟩

/-- The height in the half-plane from the modulus in the disc. -/
theorem im_le_of_norm {w : ℂ} (hw : 0 < w.im) : w.im ≤ (1 - ‖(o₀ r).f w‖ ^ 2) * (‖w‖ + ‖(o₀ r).z‖) ^ 2 := by
  have hz : (o₀ r).z.im = 1 := rfl
  have h1 : w - star (o₀ r).z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [hz] at this; linarith
  have h2 : ‖(o₀ r).f w‖ = ‖w - (o₀ r).z‖ / ‖w - star (o₀ r).z‖ := by
    unfold Opening.f
    rw [norm_div, norm_mul, N24_1Fin.norm_pole (o₀_im r), one_mul]
  have h3 : ‖w - star (o₀ r).z‖ ^ 2 - ‖w - (o₀ r).z‖ ^ 2 = 4 * w.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]; ring
  have h4 : ‖w - star (o₀ r).z‖ ≤ ‖w‖ + ‖(o₀ r).z‖ := (norm_sub_le _ _).trans (by rw [norm_star])
  have h5 : 0 < ‖w - star (o₀ r).z‖ := norm_pos_iff.2 h1
  have h6 : (1 - ‖(o₀ r).f w‖ ^ 2) * ‖w - star (o₀ r).z‖ ^ 2 = 4 * w.im := by
    rw [h2, div_pow, sub_mul, div_mul_cancel₀ _ (by positivity), one_mul, h3]
  have h7 : 0 ≤ 1 - ‖(o₀ r).f w‖ ^ 2 := by
    by_contra! h8
    nlinarith [mul_neg_of_neg_of_pos h8 (by positivity : 0 < ‖w - star (o₀ r).z‖ ^ 2)]
  have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5.le h4 2) h7
  linarith

/-- **The view is a chart.** -/
theorem view_chart (h : AtRay v C e T S) (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (δ : ℝ) (k : ℂ → ℂ),
    CapChart (co r e T ∘ localCoord v.f) δ k ∧ ∀ z ∈ ball (0 : ℂ) δ, ‖k z‖ < ε := by
  have hg := h.geoT
  have hK := hull_trace hg le_rfl
  set A := co r e T ∘ localCoord v.f with hA
  have hAH : MapsTo A H H := fun z hz => (co_f hg le_rfl (h.off hz)).2
  have hAd : DifferentiableOn ℂ A H := (co_diff hg le_rfl).comp h.diff_on h.off
  have hAi : InjOn A H := (co_inj hg le_rfl).comp h.inj_on h.off
  have h0I : (0 : ℝ) ∈ v.I := h.valid.2.2.2.1
  -- the limit at the root
  have hA0 : Tendsto A (𝓝[H] (0 : ℂ)) (𝓝 0) := by
    have h1 := (J_tip h.geo h.lt.le h.fresh).comp (h.bdry_ext h0I (p := e.η T) h.tip)
    have h2 : ContinuousAt (o₀ r).inv 1 := by
      have h3 : (1 : ℂ) - (o₀ r).poleImage ≠ 0 := by
        rw [← o₀_zero (r := r)]
        exact sub_ne_zero.2 (N24_1Fin.f_ne_pole (o₀_im r) (by simp))
      unfold Opening.inv
      exact ContinuousAt.div (by fun_prop) (by fun_prop) h3
    have h3 : Tendsto (fun z => cis (e.U T) * J (e.trace T) (localCoord v.f z)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 1) := by
      have := h1.const_mul (cis (e.U T))
      rwa [cis_cancel] at this
    have h4 := h2.tendsto.comp h3
    rw [o₀_inv_one, Complex.ofReal_zero] at h4
    exact h4
  obtain ⟨δ₁, hδ₁, hA1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hA0 1 one_pos
  obtain ⟨δ₂, hδ₂, hbk⟩ := h.bank
  obtain ⟨δ₃, hδ₃, hI⟩ := Metric.isOpen_iff.1 h.valid.2.1 0 h0I
  set δ₀ := min δ₁ (min δ₂ δ₃) with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hlt : ∀ t : ℝ, (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ₀ → |t| < δ₀ := fun t ht => by
    simpa using ht
  obtain ⟨k, hk, hkA⟩ := N27_1Fin.exists_flat_ext (φ := A) (x := 0) hδ₀p (hAd.mono inter_subset_left) (hAi.mono inter_subset_left)
    (hAH.mono_left inter_subset_left) (fun t ht => by
      have ht' := hlt t ht
      obtain ⟨p, hp, hvp⟩ := hbk t (ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have htI : t ∈ v.I := hI (by
        rw [mem_ball, Real.dist_eq, sub_zero]; exact ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 : Tendsto (fun z => ‖J (e.trace T) (localCoord v.f z)‖) (𝓝[H] (t : ℂ)) (𝓝 1) :=
        (J_one hK hp).comp (h.bdry_ext htI hvp)
      have h2 : Tendsto (fun z => (1 - ‖J (e.trace T) (localCoord v.f z)‖ ^ 2) * (1 + ‖(o₀ r).z‖) ^ 2) (𝓝[H] (t : ℂ)) (𝓝 0) := by
        have := ((h1.pow 2).const_sub 1).mul_const ((1 + ‖(o₀ r).z‖) ^ 2)
        simpa using this
      have h3 : 𝓝[ball ((0 : ℝ) : ℂ) δ₀ ∩ H] (t : ℂ) ≤ 𝓝[H] (t : ℂ) := nhdsWithin_mono _ inter_subset_right
      refine squeeze_zero' ?_ ?_ (h2.mono_left h3)
      · filter_upwards [self_mem_nhdsWithin] with z hz using (hAH hz.2).le
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have h4 : ‖A z‖ < 1 := by
          have h9 : ‖z‖ < δ₀ := by simpa using hz.1
          have := hA1 hz.2 (by rw [dist_zero_right]; exact h9.trans_le (min_le_left _ _))
          rwa [dist_zero_right] at this
        have h5 := im_le_of_norm (r := r) (hAH hz.2)
        have h6 : (o₀ r).f (A z) = cis (e.U T) * J (e.trace T) (localCoord v.f z) := (co_f hg le_rfl (h.off hz.2)).1
        rw [h6, norm_mul, N24_3Fin.norm_cis', one_mul] at h5
        refine h5.trans ?_
        have h7 := (N24_3Fin.mem_punc.1 (hK.J_mem (h.off hz.2))).1
        have h8 : 0 ≤ 1 - ‖J (e.trace T) (localCoord v.f z)‖ ^ 2 := by nlinarith [norm_nonneg (J (e.trace T) (localCoord v.f z))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) h8)
  have hkc : ContinuousAt k ((0 : ℝ) : ℂ) := hk.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀p))
  have hne : (𝓝[H] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp
  rw [Complex.ofReal_zero] at hkA hkc
  have hk0 : k 0 = 0 := by
    refine tendsto_nhds_unique ((hkc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_) hA0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ₀p)] with z hz hz'
    exact hkA ⟨hz, hz'⟩
  obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuousAt_iff.1 hkc ε hε
  have hsub : ball (0 : ℂ) (min δ₀ δ₄) ⊆ ball (0 : ℂ) δ₀ := ball_subset_ball (min_le_left _ _)
  refine ⟨min δ₀ δ₄, k, ⟨lt_min hδ₀p hδ₄, hAd, hAi, hAH, hk.mono ?_, hk0, fun z hz => (hkA ⟨hz.1, hsub hz.2⟩).symm⟩, fun z hz => ?_⟩
  · rw [Complex.ofReal_zero]; exact hsub
  · have := h4 (lt_of_lt_of_le hz (min_le_right _ _))
    rwa [hk0, dist_zero_right] at this

end IGBlueprint.Lib.N37_4Fin
