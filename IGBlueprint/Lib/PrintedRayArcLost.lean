import IGBlueprint.S29BanksData
import IGBlueprint.Lib.PrintedMeanBoundStmt
import IGBlueprint.Lib.PrintedHarmonicLimit
import IGBlueprint.Lib.PrintedFreshTimes
import IGBlueprint.Lib.PrintedRayArcHarmonic
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.PrintedRayArcConstant
import IGBlueprint.Lib.PrintedRayArcTouch

/-!
# The half disc is cut off before the time `q`

The difference of the two means when the image of the half disc has left the exterior of the first ray before
time `q`: the mean there is the limit of the means at earlier times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

/-- What is proved while the image of the half disc lies in the exterior. -/
def ExteriorCaseStmt (k α β : ℝ) (e : PlaneRay) (s r : ℝ) (E : PlaneRay) (T' : ℝ) (n : ℤ) : Prop :=
  ∀ (z0 : ℂ) (f G : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) →
    InjOn f (closure (halfDisk R)) →
    DifferentiableOn ℂ f (halfDisk R) → (∀ w ∈ halfDisk R, f w - z0 ∉ e.trace r) →
    ContinuousOn G (closure (halfDisk R)) → (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z0) →
    ∀ q : ℝ, s < q → q < r → ∀ ρ ∈ Ioo 0 R,
      (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s q, G y = e.tipLog t) →
      (∀ w ∈ halfDisk ρ, f w - z0 ∈ e.exterior q) →
      let D : ℂ → ℝ := fun w => (e.absolute q).mean (.flow k α β) q (f w - z0)
        - (E.mean (Seed.flow k 0 0) T' (f w - (e.η s + z0)) + α * (G w).im + β * (G w).re + n * period k)
      Harmonic (halfDisk ρ) D ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)

/-- A connected set off a trace which meets the exterior lies in the exterior. -/
theorem subset_exterior_of_meet {e : PlaneRay} {t : ℝ} {A : Set ℂ} (hA : IsPreconnected A)
    (hoff : A ⊆ (e.trace t)ᶜ) {a : ℂ} (ha : a ∈ A) (hx : a ∈ e.exterior t) : A ⊆ e.exterior t := by
  have h1 : IsPreconnected (pt '' A) := hA.image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' A ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact hoff hx (OnePoint.coe_injective he ▸ hx')
  intro b hb
  show pt b ∈ connectedComponentIn (pt '' e.trace t)ᶜ pole
  have h3 : pt a ∈ connectedComponentIn (pt '' e.trace t)ᶜ pole := hx
  rw [connectedComponentIn_eq h3]
  exact h1.subset_connectedComponentIn ⟨a, ha, rfl⟩ h2 ⟨b, hb, rfl⟩

/-- A connected set off the trace leaves the exterior at one time. -/
theorem lost_at_once {e : PlaneRay} (he : Tendsto e.η atBot (𝓝 0)) {A : Set ℂ} (hA : IsPreconnected A)
    {q r : ℝ} (hqr : q ≤ r) (hoff : A ⊆ (e.trace r)ᶜ) {z : ℂ} (hz : z ∈ A) (hzq : z ∉ e.exterior q) :
    e.loss z ≤ q ∧ (∀ t < e.loss z, A ⊆ e.exterior t) ∧ (∀ v, e.loss z < v → v ≤ r → Disjoint A (e.exterior v)) ∧
      ∀ a ∈ A, a ∉ e.exterior q ∧ e.loss a = e.loss z := by
  have hz0 : ∀ a ∈ A, a ≠ 0 := fun a ha h => hoff ha (h ▸ mem_insert _ _)
  have hoff' : ∀ t ≤ r, A ⊆ (e.trace t)ᶜ := fun t ht a ha h => hoff ha (N21_3.trace_mono e ht h)
  have hall : ∀ t ≤ r, ∀ a ∈ A, a ∈ e.exterior t → A ⊆ e.exterior t := fun t ht a ha h =>
    subset_exterior_of_meet hA (hoff' t ht) ha h
  have hTq : e.loss z ≤ q := N22_1Fin.loss_le he (hz0 z hz) hzq
  have hout : ∀ a ∈ A, a ∉ e.exterior q := fun a ha h => hzq (hall q hqr a ha h hz)
  have hset : ∀ a ∈ A, ∀ t, a ∈ e.exterior t ↔ z ∈ e.exterior t := by
    intro a ha t
    rcases le_or_gt t r with h | h
    · exact ⟨fun h1 => hall t h a ha h1 hz, fun h1 => hall t h z hz h1 ha⟩
    · exact ⟨fun h1 => absurd (N22_1Fin.exterior_anti e (hqr.trans h.le) h1) (hout a ha),
        fun h1 => absurd (N22_1Fin.exterior_anti e (hqr.trans h.le) h1) hzq⟩
  have hloss : ∀ a ∈ A, e.loss a = e.loss z := by
    intro a ha
    unfold PlaneRay.loss
    congr 1
    ext t
    exact hset a ha t
  obtain ⟨t1, ht1⟩ := N22_1Fin.starts_exterior he (hz0 z hz)
  refine ⟨hTq, fun t ht => ?_, fun v hv hvr => ?_, fun a ha => ⟨hout a ha, hloss a ha⟩⟩
  · obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨t1, ht1 t1 le_rfl⟩ ht
    exact hall t (ht.le.trans (hTq.trans hqr)) z hz (N22_1Fin.exterior_anti e htu.le hu)
  · refine Set.disjoint_left.2 fun a ha hax => ?_
    exact (le_csSup (N22_1Fin.bddAbove_exterior hzq) (hall v hvr a ha hax hz)).not_gt hv

/-- The times read on a set are continuous. -/
theorem read_continuousOn {η : ℝ → ℂ} {s q : ℝ} (hinj : InjOn η (Icc s q)) (hc : ContinuousOn η (Icc s q))
    {h : ℝ → ℂ} {S : Set ℝ} (hh : ContinuousOn h S) {τ : ℝ → ℝ}
    (hτ : ∀ x ∈ S, τ x ∈ Icc s q ∧ η (τ x) = h x) : ContinuousOn τ S := by
  have : CompactSpace (Icc s q) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hemb : Topology.IsClosedEmbedding (fun t : Icc s q => η t) :=
    (hc.domRestrict).isClosedEmbedding fun t t' h => Subtype.ext (hinj t.2 t'.2 h)
  set τ' : S → Icc s q := fun x => ⟨τ x, (hτ x x.2).1⟩ with hτ'
  have hτc : Continuous τ' := by
    rw [hemb.isEmbedding.continuous_iff]
    have : (fun t : Icc s q => η t) ∘ τ' = S.domRestrict h := funext fun x => (hτ x x.2).2
    rw [this]
    exact hh.domRestrict
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hτc)

/-- A fresh point in the closure of a set which has left the exterior is read before the loss. -/
theorem read_le_of_fresh {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) {s r : ℝ} (hrT : r ≤ Tm)
    (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0) {A : Set ℂ} {T : ℝ}
    (habove : ∀ v, T < v → v ≤ r → Disjoint A (e.exterior v)) {t : ℝ} (ht : t ∈ Icc s r)
    (hcl : e.η t ∈ closure A) (hf : e.η t ∉ e.trace s) : t ≤ T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hTv, hvt⟩ := exists_between hcon
  have hvr : v ≤ r := hvt.le.trans ht.2
  have h4 : e.η t ∉ e.trace v := by
    intro h4
    rcases mem_insert_iff.1 h4 with h5 | ⟨v', hv', h5⟩
    · exact hne _ ht.2 h5
    · rcases le_or_gt s v' with h6 | h6
      · have h7 := hinj ⟨h6, (mem_Iic.1 hv').trans hvr⟩ ht h5
        exact absurd (h7 ▸ mem_Iic.1 hv') hvt.not_ge
      · exact hf (h5 ▸ mem_insert_of_mem _ ⟨v', h6.le, rfl⟩)
  have h5 := fresh_mem_exterior hg hvt.le (ht.2.trans hrT) h4
  have hclosed : IsClosed (e.trace v) := N22_1Chg.geo_closed hg (hvr.trans hrT)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl _ h4
  have h6 : ball (e.η t) ε ⊆ e.exterior v :=
    subset_exterior_of_meet (convex_ball _ _).isPreconnected hb (mem_ball_self hε) h5
  obtain ⟨a, haB, haA⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hε)
  exact disjoint_left.1 (habove v hTv hvr) haA (h6 haB)

/-- All times read on the diameter are before the loss. -/
theorem read_lt_loss {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) {s r : ℝ} (hrT : r ≤ Tm)
    (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0) {A : Set ℂ} {T : ℝ}
    (habove : ∀ v, T < v → v ≤ r → Disjoint A (e.exterior v)) {h : ℝ → ℂ} {ρ : ℝ}
    (hh : ContinuousOn h (Ioo (-ρ) ρ)) (hhi : InjOn h (Ioo (-ρ) ρ)) (hcl : ∀ x ∈ Ioo (-ρ) ρ, h x ∈ closure A)
    {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (-ρ) ρ, τ x ∈ Icc s r ∧ e.η (τ x) = h x) :
    ∀ x ∈ Ioo (-ρ) ρ, τ x < T := by
  intro x hx
  have hηc : ContinuousOn e.η (Icc s r) := hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.trans hrT)
  have hτc : ContinuousOn τ (Ioo (-ρ) ρ) := read_continuousOn hinj hηc hh hτ
  have hτi : InjOn τ (Ioo (-ρ) ρ) := fun a ha b hb hab => hhi ha hb (by
    rw [← (hτ a ha).2, ← (hτ b hb).2, hab])
  have key : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, a < b → ¬ ∀ y ∈ Icc a b, T < τ y := by
    intro a ha b hb hab hall
    have hI : Icc a b ⊆ Ioo (-ρ) ρ := fun y hy => ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
    obtain ⟨y, hy, hyf⟩ := exists_fresh_between hg hrT hinj hηc hab.le (hh.mono hI)
      (fun y hy => hτ y (hI hy)) (lt_or_gt_of_ne fun h1 => hab.ne (hτi ha hb h1))
    have h1 := read_le_of_fresh hg hrT hinj hne habove (hτ y (hI hy)).1
      (by rw [(hτ y (hI hy)).2]; exact hcl y (hI hy)) (by rw [(hτ y (hI hy)).2]; exact hyf)
    exact (hall y hy).not_ge h1
  by_contra hcon
  push Not at hcon
  have hρ : -ρ < ρ := hx.1.trans hx.2
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo hρ hτc hτi with hm | hm
  · obtain ⟨a, hxa, haρ⟩ := exists_between hx.2
    obtain ⟨b, hab, hbρ⟩ := exists_between haρ
    have ha : a ∈ Ioo (-ρ) ρ := ⟨hx.1.trans hxa, haρ⟩
    refine key a ha b ⟨ha.1.trans hab, hbρ⟩ hab fun y hy => ?_
    exact hcon.trans_lt (hm hx ⟨ha.1.trans_le hy.1, hy.2.trans_lt hbρ⟩ (hxa.trans_le hy.1))
  · obtain ⟨b, hbρ, hbx⟩ := exists_between hx.1
    obtain ⟨a, haρ, hab⟩ := exists_between hbρ
    have hb : b ∈ Ioo (-ρ) ρ := ⟨hbρ, hbx.trans hx.2⟩
    refine key a ⟨haρ, hab.trans hb.2⟩ b hb hab fun y hy => ?_
    exact hcon.trans_lt (hm ⟨haρ.trans_le hy.1, hy.2.trans_lt hb.2⟩ hx (hy.2.trans_lt hbx))

/-- The mean of the ray stopped at `t` on its own exterior. -/
theorem absolute_mean {e : PlaneRay} {p : Seed} {t : ℝ} {z : ℂ} (hz : z ∈ e.exterior t) :
    (e.absolute t).mean p t z = e.extMean p t z ∧ e.mean p t z = e.extMean p t z := by
  have h1 : (e.absolute t).exterior t = e.exterior t := by rw [N22_1.exterior_absolute, min_self]
  refine ⟨?_, ite_eq_left hz⟩
  unfold PlaneRay.mean
  rw [ite_eq_left (by rw [h1]; exact hz), N22_1.extMean_absolute le_rfl]

/-- The mean at a lost point is the limit of the means at the earlier times. -/
theorem absolute_mean_lost {e : PlaneRay} {p : Seed} {q : ℝ} (hB : (e.absolute q).hasBanks p q) {z : ℂ}
    (hz : z ∉ e.trace q) (hzq : z ∉ e.exterior q) (hTq : e.loss z ≤ q) :
    Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 ((e.absolute q).mean p q z)) := by
  have hext : ∀ t, z ∈ (e.absolute q).exterior t ↔ z ∈ e.exterior t := by
    intro t
    rw [N22_1.exterior_absolute]
    rcases le_total t q with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h]
      exact ⟨fun h1 => absurd h1 hzq, fun h1 => absurd (N22_1Fin.exterior_anti e h h1) hzq⟩
  have hloss : (e.absolute q).loss z = e.loss z := by
    unfold PlaneRay.loss
    congr 1
    ext t
    exact hext t
  have h1 := hB.2 z ⟨fun h => hz (by rwa [N22_1.trace_absolute, min_self] at h), fun h => hzq ((hext q).1 h)⟩
  rw [hloss] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [N22_1.extMean_absolute ((mem_Iio.1 ht).le.trans hTq)]

/-- The half disc around a point of the diameter. -/
theorem add_mem_halfDisk {R y ρ : ℝ} (h : |y| + ρ ≤ R) {w : ℂ} (hw : w ∈ halfDisk ρ) : (y : ℂ) + w ∈ halfDisk R := by
  refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
  · show 0 < ((y : ℂ) + w).im
    have h1 : 0 < w.im := hw.1
    simpa using h1
  · have h1 := norm_add_le (y : ℂ) w
    rw [norm_real, Real.norm_eq_abs] at h1
    have h2 := mem_ball_zero_iff.1 hw.2
    linarith

theorem add_mem_closure_halfDisk {R y ρ : ℝ} (h : |y| + ρ ≤ R) {w : ℂ} (hw : w ∈ closure (halfDisk ρ)) :
    (y : ℂ) + w ∈ closure (halfDisk R) :=
  (show MapsTo (fun w : ℂ => (y : ℂ) + w) (halfDisk ρ) (halfDisk R) from fun _ hw => add_mem_halfDisk h hw).closure
    (by fun_prop) hw

theorem ray_arc_lost (hM : MeanUniformBoundStmt) {k α β : ℝ} (hk : flowing k) (hα : -chi k < α)
    {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) (hp : e.canonicalTo Tm) {s r : ℝ}
    (hsr : s < r) (hrT : r ≤ Tm) (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0) {E : PlaneRay} {T' : ℝ}
    (hEb : E.hasBanks (Seed.flow k 0 0) T')
    (hpre : E.prefixTo T' = IGBlueprint.Lib.N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r)
    (hE : E.canonicalTo T') {n : ℤ} (hn : ExteriorCaseStmt k α β e s r E T' n)
    (z0 : ℂ) (f G : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hfc : ContinuousOn f (closure (halfDisk R)))
    (hfi : InjOn f (closure (halfDisk R))) (hfd : DifferentiableOn ℂ f (halfDisk R))
    (hfm : ∀ w ∈ halfDisk R, f w - z0 ∉ e.trace r) (hGc : ContinuousOn G (closure (halfDisk R)))
    (hexp : ∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z0)
    (q : ℝ) (hsq : s < q) (hqr : q < r) (hfq : e.freshTip q)
    (hB : (e.absolute q).hasBanks (Seed.flow k α β) q) (ρ : ℝ) (hρ : ρ ∈ Ioo 0 R)
    (hGt : ∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s q, G y = e.tipLog t)
    (hlost : ¬ ∀ w ∈ halfDisk ρ, f w - z0 ∈ e.exterior q) :
    let D : ℂ → ℝ := fun w => (e.absolute q).mean (.flow k α β) q (f w - z0)
      - (E.mean (Seed.flow k 0 0) T' (f w - (e.η s + z0)) + α * (G w).im + β * (G w).re + n * period k)
    Harmonic (halfDisk ρ) D ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  intro D
  have hqT : q ≤ Tm := hqr.le.trans hrT
  have hsub : halfDisk ρ ⊆ halfDisk R := fun w hw => ⟨hw.1, ball_subset_ball hρ.2.le hw.2⟩
  have hax : ∀ x ∈ Ioo (-R) R, (x : ℂ) ∈ closure (halfDisk R) := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.2 (neBot_halfDisk' hx)
  have hρR : ∀ x ∈ Ioo (-ρ) ρ, x ∈ Ioo (-R) R := fun x hx =>
    ⟨by linarith [hx.1, hρ.2], by linarith [hx.2, hρ.2]⟩
  have hpg : (Seed.flow k α β).good := N28_3.flow_good k α β hk hα
  have htr := arc_ray_trace hg hrT hE hsr hinj hpre
  set A : Set ℂ := (fun w => f w - z0) '' halfDisk R with hA
  have hAc : IsPreconnected A :=
    (N30_2Fin.isPreconnected_halfDisk R).image _ (hfd.continuousOn.sub continuousOn_const)
  have hAt : A ⊆ (e.trace r)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact hfm w hw h
  obtain ⟨w1, hw1, hw1x⟩ : ∃ w ∈ halfDisk ρ, f w - z0 ∉ e.exterior q := by
    by_contra h
    push Not at h
    exact hlost h
  obtain ⟨hTq, hbelow, habove, hA1⟩ := lost_at_once hg.1 hAc hqr.le hAt (z := f w1 - z0) ⟨w1, hsub hw1, rfl⟩ hw1x
  set T := e.loss (f w1 - z0) with hT
  have hτ : ∀ x : ℝ, ∃ t : ℝ, x ∈ Ioo (-ρ) ρ → t ∈ Ioo s q ∧ G x = e.tipLog t ∧ e.η t = f x - z0 := by
    intro x
    by_cases hx : x ∈ Ioo (-ρ) ρ
    · obtain ⟨t, ht, hGx⟩ := hGt x hx
      refine ⟨t, fun _ => ⟨ht, hGx, ?_⟩⟩
      have htr' : t ≤ r := (ht.2.trans hqr).le
      rw [← N29_1.exp_tipLog (hg.2.2.2 t (htr'.trans hrT)).2.1 (hne t htr'), ← hGx]
      exact hexp _ (hax x (hρR x hx))
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using hτ
  have hhc : ContinuousOn (fun x : ℝ => f x - z0) (Ioo (-ρ) ρ) :=
    (hfc.comp continuous_ofReal.continuousOn fun x hx => hax x (hρR x hx)).sub continuousOn_const
  have hhi : InjOn (fun x : ℝ => f x - z0) (Ioo (-ρ) ρ) := fun a ha b hb hab =>
    ofReal_injective (hfi (hax a (hρR a ha)) (hax b (hρR b hb)) (sub_left_injective hab))
  have hcl : ∀ x ∈ Ioo (-ρ) ρ, f x - z0 ∈ closure A := by
    intro x hx
    exact (hfc.sub continuousOn_const).image_closure (mem_image_of_mem _ (hax x (hρR x hx)))
  have hτI : ∀ x ∈ Ioo (-ρ) ρ, τ x ∈ Icc s r ∧ e.η (τ x) = f x - z0 := fun x hx =>
    ⟨⟨(hτ x hx).1.1.le, ((hτ x hx).1.2.trans hqr).le⟩, (hτ x hx).2.2⟩
  have hτlt := read_lt_loss hg hrT hinj hne habove (h := fun x : ℝ => f x - z0) hhc hhi hcl hτI
  have hτc : ContinuousOn τ (Ioo (-ρ) ρ) := read_continuousOn hinj
    (hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.trans hrT)) hhc hτI
  have hm2 : ∀ w ∈ halfDisk R, f w - (e.η s + z0) ∈ E.outside T' := by
    intro w hw hin
    obtain ⟨m, hm, h2⟩ := htr hin
    dsimp only at h2
    have h3 : e.η m = f w - z0 := by linear_combination h2
    exact hfm w hw (h3 ▸ (show e.η m ∈ e.trace r from mem_insert_of_mem _ ⟨m, hm.2, rfl⟩))
  have hqoff : ∀ w ∈ halfDisk R, f w - z0 ∉ e.trace q := fun w hw h => hfm w hw (N21_3.trace_mono e hqr.le h)
  have hD : Harmonic (halfDisk ρ) D := by
    refine harmonic_arc_diff (N30_2Fin.isOpen_halfDisk ρ) hB.1 hEb.1 (g := f) (G := G) (hfd.mono hsub)
      (fun w hw h => hqoff w (hsub hw) (by rwa [N22_1.trace_absolute, min_self] at h)) (fun w hw => hm2 w (hsub hw))
      (hGc.mono (hsub.trans subset_closure))
      (fun w hw => hexp w (subset_closure (hsub hw))) α β (n * period k)
  refine ⟨hD, fun y hy => ?_⟩
  -- a time before the loss and after all times read near `y`
  obtain ⟨t0, hτ0, ht0T⟩ := exists_between (hτlt y hy)
  have hnear1 : ∀ᶠ x : ℝ in 𝓝 y, τ x < t0 :=
    (hτc.continuousAt (Ioo_mem_nhds hy.1 hy.2)).preimage_mem_nhds (Iio_mem_nhds hτ0)
  have hnear2 : ∀ᶠ x : ℝ in 𝓝 y, x ∈ Ioo (-ρ) ρ := Ioo_mem_nhds hy.1 hy.2
  have hnear : ∀ᶠ x : ℝ in 𝓝 y, τ x < t0 ∧ x ∈ Ioo (-ρ) ρ := hnear1.and hnear2
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have hnear' : ∀ x ∈ Ioo (y - δ) (y + δ), τ x < t0 ∧ x ∈ Ioo (-ρ) ρ := by
    intro x hx
    refine hnear ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hst0 : s < t0 := (hτ y hy).1.1.trans hτ0
  obtain ⟨r1, hr1, M, hMb⟩ := hM (Seed.flow k α β) hpg e Tm hg t0 T ht0T (hTq.trans hqT) f z0 R hR hfc hfi hfd
    (fun t ht w hw => hbelow t ht.2 ⟨w, hw, rfl⟩) y δ hδ (fun x hx => hρR x (hnear' x hx).2) τ
    (fun x hx => ⟨(hnear' x hx).1.le, ((hτ x (hnear' x hx).2).2.2).symm⟩)
  have hyR : |y| < ρ := abs_lt.2 ⟨hy.1, hy.2⟩
  have hR' : 0 < R - |y| := by linarith [hρ.2]
  set ρ1 := min (min δ r1) (ρ - |y|) with hρ1
  have hρ1pos : 0 < ρ1 := lt_min (lt_min hδ hr1) (by linarith)
  have hρ1δ : ρ1 ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1r : ρ1 ≤ r1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1ρ : |y| + ρ1 ≤ ρ := by linarith [min_le_right (min δ r1) (ρ - |y|)]
  have hρ1R : ρ1 ∈ Ioo 0 (R - |y|) := ⟨hρ1pos, by linarith [hρ.2]⟩
  have hin : ∀ w ∈ halfDisk (R - |y|), (y : ℂ) + w ∈ halfDisk R := fun w hw => add_mem_halfDisk (by linarith) hw
  have hin' : ∀ w ∈ closure (halfDisk (R - |y|)), (y : ℂ) + w ∈ closure (halfDisk R) := fun w hw =>
    add_mem_closure_halfDisk (by linarith) hw
  have hinρ : ∀ w ∈ halfDisk ρ1, (y : ℂ) + w ∈ halfDisk ρ := fun w hw => add_mem_halfDisk hρ1ρ hw
  have hshift : Continuous fun w : ℂ => (y : ℂ) + w := by fun_prop
  -- the part of the difference which does not depend on the time
  set c : ℂ → ℝ := fun w => E.mean (Seed.flow k 0 0) T' (f (y + w) - (e.η s + z0)) + α * (G (y + w)).im
    + β * (G (y + w)).re + n * period k with hc
  have hstep : ∀ t ∈ Ico t0 T, Harmonic (halfDisk ρ1) (fun w => (e.absolute t).mean (Seed.flow k α β) t (f (y + w) - z0) - c w) ∧
      ∀ x ∈ Ioo (-ρ1) ρ1, Tendsto (fun w => (e.absolute t).mean (Seed.flow k α β) t (f (y + w) - z0) - c w)
        (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
    intro t ht
    refine hn z0 (fun w => f (y + w)) (fun w => G (y + w)) (R - |y|) hR'
      (hfc.comp hshift.continuousOn hin') (fun a ha b hb hab => add_left_cancel (hfi (hin' a ha) (hin' b hb) hab))
      (hfd.comp (by fun_prop) hin) (fun w hw => hfm _ (hin w hw)) (hGc.comp hshift.continuousOn hin')
      (fun w hw => hexp _ (hin' w hw)) t (hst0.trans_le ht.1) (ht.2.trans_le (hTq.trans hqr.le) |>.trans_le le_rfl) ρ1 hρ1R
      (fun x hx => ?_) (fun w hw => hbelow t ht.2 ⟨_, hsub (hinρ w hw), rfl⟩)
    have hx' := hnear' (y + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨τ (y + x), ⟨(hτ _ hx'.2).1.1, hx'.1.trans_le ht.1⟩, ?_⟩
    have h1 := (hτ _ hx'.2).2.1
    push_cast at h1
    exact h1
  have hval : ∀ t ∈ Ico t0 T, ∀ w ∈ halfDisk ρ1, (e.absolute t).mean (Seed.flow k α β) t (f (y + w) - z0)
      = e.extMean (Seed.flow k α β) t (f (y + w) - z0) ∧
        e.mean (Seed.flow k α β) t (f (y + w) - z0) = e.extMean (Seed.flow k α β) t (f (y + w) - z0) :=
    fun t ht w hw => absolute_mean (hbelow t ht.2 ⟨_, hsub (hinρ w hw), rfl⟩)
  obtain ⟨tn, -, htn, htnT⟩ := exists_seq_strictMono_tendsto' ht0T
  have ht00 : t0 ∈ Ico t0 T := ⟨le_rfl, ht0T⟩
  have htn' : ∀ m, tn m ∈ Ico t0 T := fun m => ⟨(htn m).1.le, (htn m).2⟩
  obtain ⟨-, hlim⟩ := harmonic_limit_on_segment ρ1 hρ1pos
    (fun m w => ((e.absolute (tn m)).mean (Seed.flow k α β) (tn m) (f (y + w) - z0) - c w)
      - ((e.absolute t0).mean (Seed.flow k α β) t0 (f (y + w) - z0) - c w))
    (fun w => ((e.absolute q).mean (Seed.flow k α β) q (f (y + w) - z0) - c w)
      - ((e.absolute t0).mean (Seed.flow k α β) t0 (f (y + w) - z0) - c w)) M
    (fun m w hw => ((hstep _ (htn' m)).1 w hw).sub ((hstep _ ht00).1 w hw))
    (fun m x hx => by simpa using ((hstep _ (htn' m)).2 x hx).sub ((hstep _ ht00).2 x hx))
    (fun m w hw => by
      have h1 := hMb (tn m) (htn' m) (y + w) ⟨hsub (hinρ w hw), by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (mem_ball_zero_iff.1 hw.2).trans_le hρ1r⟩
      rw [(hval _ (htn' m) w hw).2, (hval _ ht00 w hw).2] at h1
      simp only [(hval _ (htn' m) w hw).1, (hval _ ht00 w hw).1]
      rwa [sub_sub_sub_cancel_right])
    (fun w hw => by
      refine (Tendsto.sub_const ?_ _).sub_const _
      have hwA : f (y + w) - z0 ∈ A := ⟨_, hsub (hinρ w hw), rfl⟩
      obtain ⟨h1, h2⟩ := hA1 _ hwA
      have h3 := absolute_mean_lost hB (hqoff _ (hsub (hinρ w hw))) h1 (h2.trans_le hTq)
      rw [h2] at h3
      have h4 : Tendsto tn atTop (𝓝[<] T) :=
        tendsto_nhdsWithin_iff.2 ⟨htnT, Eventually.of_forall fun m => (htn m).2⟩
      exact (h3.comp h4).congr fun m => ((hval _ (htn' m) w hw).1).symm)
  have h00 : (0 : ℝ) ∈ Ioo (-ρ1) ρ1 := ⟨by linarith, hρ1pos⟩
  have hsum := (hlim 0 h00).add ((hstep _ ht00).2 0 h00)
  rw [add_zero, ofReal_zero] at hsum
  have hmap : Tendsto (fun w : ℂ => w - y) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[IGBlueprint.H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun w : ℂ => w - y) (𝓝 (y : ℂ)) (𝓝 ((y : ℂ) - y)) := by
        exact (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show 0 < (w - (y : ℂ)).im
      have h1 : 0 < w.im := hw
      simpa using h1
  refine (hsum.comp hmap).congr fun w => ?_
  simp only [Function.comp, hc, D, add_sub_cancel]
  ring

end IGBlueprint.PrintedP5
