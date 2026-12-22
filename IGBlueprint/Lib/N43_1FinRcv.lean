import IGBlueprint.Lib.N43_1FinSg
import IGBlueprint.Lib.N43_1FinPull
import IGBlueprint.Lib.N43_1FinExt
import IGBlueprint.Lib.N43_1FinTip

/-!
# Node 43.1: stretches of a chord at the tip of a stopped ray

`receive`: if the first part of a simple chord is the tail of a stopped ray, read through a tip chart,
then the stretches of the chord in the inner cap are represented, in the physical domain, by codes of
the physical field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_1Fin (CapChart S0 hat hat_up kcap karc kcap_region inest lch phys)
open IGBlueprint.Lib.N27_3Fin (Hp phys_ext phys_injOn phys_cont trace_of_past)
open IGBlueprint.Lib.N27_5Fin (TipX Matched mid points_mid)
open IGBlueprint.Lib.N24_3Fin (F ext Hull hull_trace)
open IGBlueprint.Lib.N28_2Fin (arc)

local notation "I" => unitInterval

theorem ex_of_mem (p : RawCurve) {x : ℝ} (hx : x ∈ I) : ex p x = p ⟨x, hx⟩ := by
  unfold ex; rw [projIcc_of_mem zero_le_one hx]

/-- The image of a stretch of a parametrized curve. -/
theorem map_part_raw {p : RawCurve} {s s' : ℝ} (hss : s ≤ s') {Ψ : SphereMap}
    {K : Set Sph} (hK : IsCompact K) (hin : ∀ u ∈ Icc s s', ex p u ∈ K) (hΨ : ContinuousOn Ψ K) :
    (Curve.ofRaw (partOf p s s')).map Ψ = Curve.ofFun fun u => Ψ (ex p (s + (s' - s) * u)) := by
  have hm : ∀ u : I, s + (s' - s) * (u : ℝ) ∈ Icc s s' := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  have hv : ∀ u : I, partOf p s s' u = ex p (s + (s' - s) * u) := fun u => by
    rw [← ex_coe, ex_partOf p u.2]
  have hp : ∀ u : I, partOf p s s' u ∈ K := fun u => by rw [hv]; exact hin _ (hm u)
  rw [N17_2Chart.map_ofRaw hK hp hΨ]
  refine (N17_2Chart.ofFun_eq fun u => ?_).symm
  rw [N17_2Chart.comp_apply, hv]

variable {k : ℝ} {U V : Window} {z : ℂ} {e : PlaneRay} {τ : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ a D : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {q : ℕ → ℂ} {ι : Type} {wd : ι → Window × Window}

theorem kcap_mid (hD : 0 < D) : kcap a (D / 4) ⊆ points (mid a D) := by
  rw [points_mid]
  rintro u ⟨h1, h2⟩
  have h3 : (D / 4) ^ 2 ≤ (D / 3) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : 2 * a * u.im ≤ 2 * (a + 1) * u.im := by nlinarith
  exact ⟨h1, by linarith⟩

/-- The two images of one stretch. -/
theorem stretch_img {c : Curve} {p p' : RawCurve} {t t' s s' r r' T' L τ : ℝ} {G Ph : ℂ → ℂ} {η : ℝ → ℂ}
    {S Q : Set ℂ} (hQo : IsOpen Q) (hS : ∀ y ∈ Icc t t', value (c.run y) ∈ S)
    (hc : ∀ y ∈ Icc t t', c.run y = pt (value (c.run y)))
    (hG : ContinuousOn G S) (hGQ : MapsTo G S Q) (hPh : ContinuousOn Ph Q)
    (htt : t ≤ t') (hss : s ≤ s') (hrr : r ≤ r') (hTs : T' * s = t) (hTs' : T' * s' = t')
    (hp : ∀ u ∈ Icc s s', ex p u = pt (G (value (c.run (T' * u)))))
    (hp' : ∀ u ∈ Icc r r', ∃ y ∈ Icc t t', ex p' u = pt (G (value (c.run y))) ∧
      η (τ + L * u) = Ph (G (value (c.run y))))
    (hpart : Curve.ofRaw (partOf p s s') = Curve.ofRaw (partOf p' r r')) :
    (c.part t t').map (atInfinity fun u => Ph (G u) + z) =
      arc (fun y => η y + z) (τ + L * r) (τ + L * r') := by
  have hval : ContinuousOn (fun y => value (c.run y)) (Icc t t') := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run c).continuousOn (s := Icc t t')).congr fun y hy => (hc y hy).symm
  set K₁ : Set ℂ := (fun y => value (c.run y)) '' Icc t t' with hK₁
  have hK₁c : IsCompact K₁ := isCompact_Icc.image_of_continuousOn hval
  have hK₁S : K₁ ⊆ S := by rintro _ ⟨y, hy, rfl⟩; exact hS y hy
  have hGK : IsCompact (G '' K₁) := hK₁c.image_of_continuousOn (hG.mono hK₁S)
  have hGQ' : G '' K₁ ⊆ Q := by rintro _ ⟨u, hu, rfl⟩; exact hGQ (hK₁S hu)
  have hK₂ : IsCompact (pt '' (G '' K₁)) := hGK.image OnePoint.continuous_coe
  have hK₃ : IsCompact (pt '' K₁) := hK₁c.image OnePoint.continuous_coe
  have hΨc : ContinuousOn (atInfinity fun ζ => Ph ζ + z) (pt '' (G '' K₁)) :=
    (contOn_atInfinity hQo (hPh.add continuousOn_const)).mono (image_mono hGQ')
  have hct : ∀ u ∈ Icc t t', ex c.rep u ∈ pt '' K₁ := fun u hu => by
    rw [← run_ex, hc u hu]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hGc : ContinuousOn (atInfinity G) (pt '' K₁) := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ContinuousOn (fun p : Sph => atInfinity G p) (pt '' K₁) := by
      refine (Topology.IsInducing.continuousOn_image_iff (f := pt)
        OnePoint.isOpenEmbedding_coe.isInducing).2 ?_
      exact OnePoint.continuous_coe.comp_continuousOn (hG.mono hK₁S)
    exact h1 _ ⟨u, hu, rfl⟩
  have a0 : (c.part t t').map (atInfinity fun u => Ph (G u) + z) =
      ((c.part t t').map (atInfinity G)).map (atInfinity fun ζ => Ph ζ + z) := by
    have htr : (c.part t t').trace ⊆ pt '' K₁ := by
      rw [part_eq_partOf, N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      rw [← ex_coe, ex_partOf _ u.2]
      exact hct _ ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [N17_2Chart.map_map hK₃ hK₂ htr hGc (maps_atInfinity G K₁) hΨc]
    refine N17_2Chart.map_congr htr ?_
    rintro _ ⟨u, hu, rfl⟩; rfl
  have a1 : (c.part t t').map (atInfinity G) = Curve.ofRaw (partOf p s s') := by
    rw [part_eq_partOf, map_part_raw htt hK₃ hct hGc]
    refine N17_2Chart.ofFun_eq fun u => ?_
    have hu : s + (s' - s) * (u : ℝ) ∈ Icc s s' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    have hu2 : T' * (s + (s' - s) * (u : ℝ)) = t + (t' - t) * u := by rw [← hTs, ← hTs']; ring
    have hu3 : t + (t' - t) * (u : ℝ) ∈ Icc t t' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [← ex_coe, ex_partOf _ u.2, hp _ hu, hu2, ← run_ex, hc _ hu3]
    rfl
  rw [a0, a1, hpart, map_part_raw hrr hK₂ (fun u hu => ?_) hΨc]
  · refine N17_2Chart.ofFun_congr fun u => ?_
    have hu : r + (r' - r) * (u : ℝ) ∈ Icc r r' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    obtain ⟨y, hy, h3, h4⟩ := hp' _ hu
    show atInfinity _ (ex p' _) = pt (η _ + z)
    rw [h3, show τ + L * r + (τ + L * r' - (τ + L * r)) * (u : ℝ) = τ + L * (r + (r' - r) * u) by ring, h4]
    rfl
  · obtain ⟨y, hy, h3, h4⟩ := hp' u hu
    rw [h3]; exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩

/-- **Stretches of the chord, seen in the physical domain.** -/
theorem receive_core (X : TipX e τ (.flow k 0 0) V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D)
    {x : ExitPair (around U z)} (hx : x.1.absolute τ = e.absolute τ) (hA : Adm (.flow k 0 0) V x.1)
    (hτ : τ < x.1.exitTime V) {w : Curve × HField} (hM : Matched e τ (.flow k 0 0) o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w)
    (hs : w.1.Simple) (h0 : w.1.start = pt 0) (hcl : w.1.trace ⊆ closure half) (h1 : w.1.finish = pole)
    {t t' : ℝ} (ht : 0 < t) (htt : t < t') (ht1 : t' ≤ 1)
    (hin : ∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap a (D / 4)) :
    ∃ r v, r < v ∧ v ≤ x.1.exitTime V ∧
      (∀ y ∈ Icc r v, ∀ y₀ < y, x.1.η y₀ = x.1.η y → ∀ y₁ ∈ Icc y₀ y, x.1.η y₁ = x.1.η y) ∧
      x.1.η r = phys (e.trace τ) o (G (value (w.1.run t))) ∧
      (∀ y ∈ Icc r v, ∃ y' ∈ Icc t t', x.1.η y = phys (e.trace τ) o (G (value (w.1.run y')))) ∧
      (w.1.part t t').map (atInfinity fun u => phys (e.trace τ) o (G u) + z) =
        arc (fun y => x.1.η y + z) r v := by
  set c := w.1 with hc
  set T := x.1.exitTime V with hT
  have hg : x.1.geometricTo T := hA.2.1.1
  have htrE : x.1.trace τ = e.trace τ := trace_of_past hx
  have hUe : x.1.U τ = e.U τ := by
    have := congrArg (fun a : PlaneRay => a.U τ) hx
    simpa [PlaneRay.absolute] using this
  set K := e.trace τ with hKd
  have hK : Hull K := by rw [← htrE]; exact hull_trace hg hτ.le
  have hz : 0 < o.z.im := X.C.hz
  have ha := X.ha
  have hD := X.hD
  have hδ := X.hδ
  have how : o.a.w = -x.1.U τ := by rw [hUe, X.w]; rfl
  -- the two raw curves
  obtain ⟨L, hL0, hLT, p', hp', hp'v⟩ := edge_raw hg hτ hz how X.nst.valid (V := V) hA.1.1
    (by rw [htrE]; exact X.maps)
  rw [htrE] at hp'v
  have hfin : ∀ s ∈ Ico (0 : ℝ) 1, ∃ y : ℂ, 0 ≤ y.im ∧ c.run s = pt y := fun s hs' => by
    have h2 : c.run s ≠ pole := fun h3 => hs'.2.ne
      (hs ⟨hs'.1, hs'.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h3.trans h1.symm))
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 h2
    refine ⟨y, ?_, hy.symm⟩
    have h3 : c.run s ∈ closure half := hcl ⟨s, ⟨hs'.1, hs'.2.le⟩, rfl⟩
    rw [← hy] at h3
    have h4 : y ∈ closure H := by
      have h5 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image H
      rw [h5]; exact h3
    rwa [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im] at h4
  obtain ⟨b, hb0, hb1, hb2⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ value (c.run b) ∉ closure (kcap a (D / 4)) := by
    have h2 : (pt '' closure (kcap a (D / 4)))ᶜ ∈ 𝓝 (c.run 1) := by
      have h3 : IsCompact (pt '' closure (kcap a (D / 4))) :=
        (kcap_region (h := a) (d := D / 4) ha (by linarith)).cpt.image OnePoint.continuous_coe
      refine h3.isClosed.isOpen_compl.mem_nhds ?_
      rw [show c.run 1 = pole from h1]
      rintro ⟨y, -, hy⟩
      exact OnePoint.coe_ne_infty y hy
    have h4 := (N17_2Window.continuous_run c).continuousAt (x := 1) h2
    obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 h4
    refine ⟨max (1 / 2) (1 - ε / 2), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (by linarith), fun h6 => ?_⟩
    set b := max (1 / 2 : ℝ) (1 - ε / 2) with hb
    have hb01 : b ∈ Ico (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
    have h7 : b ∈ ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2), hb01.2]
    refine h5 h7 ⟨_, h6, ?_⟩
    obtain ⟨y, -, hy⟩ := hfin b hb01
    rw [hy]; rfl
  obtain ⟨T', hT', hTE, hTin, p, hp, hpv⟩ := seg_raw X.C.chart ha hD hδ X.launch h0 ⟨hb0, hb1.le⟩
    (fun s hs' => hfin s ⟨hs'.1, hs'.2.trans_lt hb1⟩) hb2
  have hcv : ∀ s ∈ Ioc 0 t', value (c.run s) ∈ kcap a (D / 4) ∧ c.run s = pt (value (c.run s)) := fun s hs' => by
    obtain ⟨y, hy, h2⟩ := hin s hs'
    rw [← h2]; exact ⟨hy, rfl⟩
  have ht'T : t' < T' := by
    by_contra hlt
    have h2 := (hcv T' ⟨hT'.1, not_lt.1 hlt⟩).1
    obtain ⟨u, hu, h3⟩ := hTE
    have h4 := N27_1Fin.karc_normSq (h := a) (d := D / 4) ha (by linarith) u
    rw [h3] at h4
    exact absurd h2.2 (not_lt.2 h4.ge)
  have hT0 := hT'.1
  have ht0' : 0 < t' := ht.trans htt
  set s := t / T' with hsd
  set s' := t' / T' with hsd'
  have hs0 : 0 < s := div_pos ht hT0
  have hss : s < s' := div_lt_div_of_pos_right htt hT0
  have hs1 : s' ≤ 1 := (div_le_one hT0).2 ht'T.le
  have hTs : T' * s = t := mul_div_cancel₀ _ hT0.ne'
  have hTs' : T' * s' = t' := mul_div_cancel₀ _ hT0.ne'
  have hpx : ∀ u ∈ Icc 0 s', ex p u = pt (hat G k₀ (value (c.run (T' * u)))) := fun u hu => by
    rw [ex_of_mem p ⟨hu.1, hu.2.trans hs1⟩]; exact hpv _
  have hmT : ∀ u ∈ Icc 0 s', T' * u ∈ Icc 0 t' := fun u hu =>
    ⟨mul_nonneg hT0.le hu.1, by rw [← hTs']; exact mul_le_mul_of_nonneg_left hu.2 hT0.le⟩
  have hS0 : ∀ u ∈ Icc 0 s', value (c.run (T' * u)) ∈ S0 δ := fun u hu =>
    X.C.chart.dom' (kcap_region (h := a) (d := D / 4) ha (by linarith)) (by linarith) (by linarith)
      (hTin _ ⟨(hmT u hu).1, (hmT u hu).2.trans ht'T.le⟩)
  have hcr : ∀ u ∈ Icc 0 t', c.run u = pt (value (c.run u)) := fun u hu => by
    obtain ⟨y, -, hy⟩ := hfin u ⟨hu.1, (hu.2.trans_lt ht'T).trans (hT'.2.trans hb1)⟩
    rw [hy]; rfl
  have hpi : InjOn (ex p) (Icc 0 s') := fun u hu u' hu' he => by
    rw [hpx u hu, hpx u' hu'] at he
    have h2 := X.C.chart.injS0 (hS0 u hu) (hS0 u' hu') (OnePoint.coe_injective he)
    have h3 : c.run (T' * u) = c.run (T' * u') := by rw [hcr _ (hmT u hu), hcr _ (hmT u' hu'), h2]
    exact mul_left_cancel₀ hT0.ne' (hs ⟨(hmT u hu).1, (hmT u hu).2.trans ht1⟩
      ⟨(hmT u' hu').1, (hmT u' hu').2.trans ht1⟩ h3)
  obtain ⟨r, r', hr0, hrr, hr1, hpart, hpr, hfw, hbk, hflat⟩ :=
    twin_parts (hp.symm.trans (hM.1.symm.trans hp')) hs0 hss hs1 hpi
  have hr'I : ∀ u ∈ Icc 0 r', u ∈ I := fun u hu => ⟨hu.1, hu.2.trans hr1⟩
  -- positions of the ray
  set Φ : ℂ → ℂ := fun u => phys K o (G u) with hΦ
  have hGH : ∀ u ∈ H, G u ∈ Hp o := fun u hu => ⟨X.C.chart.maps hu, fun h2 => X.C.ne u hu (by
    rw [mem_singleton_iff] at h2; rw [h2]; exact N24_1Fin.f_center)⟩
  have hmidH : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => N27_5Fin.mid_up hu
  have hpos : ∀ u ∈ Icc 0 r', ∃ ζ : ℂ, ex p' u = pt ζ ∧ phys K o ζ = x.1.η (τ + L * u) := fun u hu => by
    obtain ⟨ζ, h2, -, h3⟩ := hp'v ⟨u, hr'I u hu⟩
    exact ⟨ζ, by rw [ex_of_mem p' (hr'I u hu)]; exact h2, h3⟩
  have hfwd : ∀ u ∈ Icc r r', ∃ y ∈ Icc t t', value (c.run y) ∈ kcap a (D / 4) ∧
      ex p' u = pt (G (value (c.run y))) ∧ x.1.η (τ + L * u) = Φ (value (c.run y)) := fun u hu => by
    obtain ⟨y, hy, h2⟩ := hfw u hu
    have hy0 : y ∈ Icc 0 s' := ⟨hs0.le.trans hy.1, hy.2⟩
    have hyt : T' * y ∈ Icc t t' := ⟨by rw [← hTs]; exact mul_le_mul_of_nonneg_left hy.1 hT0.le, (hmT y hy0).2⟩
    have h3 := (hcv (T' * y) ⟨ht.trans_le hyt.1, hyt.2⟩).1
    have h4 : ex p' u = pt (G (value (c.run (T' * y)))) := by rw [h2, hpx y hy0, hat_up h3.1]
    refine ⟨_, hyt, h3, h4, ?_⟩
    obtain ⟨ζ, h5, h6⟩ := hpos u ⟨hr0.le.trans hu.1, hu.2⟩
    rw [← h6, OnePoint.coe_injective (h5.symm.trans h4)]
  have hLu : ∀ u, r ≤ u → u ≤ r' → τ + L * u ∈ Icc (τ + L * r) (τ + L * r') := fun u h2 h3 =>
    ⟨by nlinarith, by nlinarith⟩
  have hinv : ∀ y ∈ Icc (τ + L * r) (τ + L * r'), ∃ u ∈ Icc r r', y = τ + L * u := fun y hy =>
    ⟨(y - τ) / L, ⟨by rw [le_div_iff₀ hL0]; linarith [hy.1], by rw [div_le_iff₀ hL0]; linarith [hy.2]⟩, by
      rw [mul_div_cancel₀ _ hL0.ne']; ring⟩
  have hextΦ : ∀ u ∈ H, Φ u ∈ ext K := fun u hu => phys_ext hK hz (hGH u hu)
  -- the stretch of the ray is new
  have hnew : ∀ y ∈ Icc (τ + L * r) (τ + L * r'), ∀ y₀ < y, x.1.η y₀ = x.1.η y →
      ∀ v ∈ Icc y₀ y, x.1.η v = x.1.η y := by
    intro y hy y₀ hy₀ heq v hv
    obtain ⟨u, hu, rfl⟩ := hinv y hy
    obtain ⟨y1, hy1, h2, h3, h4⟩ := hfwd u hu
    have h5 : x.1.η (τ + L * u) ∉ K := by
      rw [h4]; exact Hull.ext_disjoint (hextΦ _ h2.1)
    have hy₀τ : τ < y₀ := by
      by_contra hle
      refine h5 ?_
      rw [← heq, ← htrE]; exact mem_insert_of_mem _ ⟨y₀, not_lt.1 hle, rfl⟩
    set u₀ := (y₀ - τ) / L with hu₀
    have e0 : y₀ = τ + L * u₀ := by rw [hu₀, mul_div_cancel₀ _ hL0.ne']; ring
    have hu00 : 0 ≤ u₀ := div_nonneg (by linarith) hL0.le
    have hu0u : u₀ < u := by rw [hu₀, div_lt_iff₀ hL0]; linarith
    have hu0r : u₀ ∈ Icc 0 r' := ⟨hu00, hu0u.le.trans hu.2⟩
    have hsame : ex p' u₀ = ex p' u := by
      obtain ⟨y2, hy2, h6⟩ := hbk u₀ hu0r
      obtain ⟨ζ, h7, h8⟩ := hpos u₀ hu0r
      have h9 : pt ζ = pt (hat G k₀ (value (c.run (T' * y2)))) := by rw [← h7, h6, hpx y2 hy2]
      have h9 := OnePoint.coe_injective h9
      rcases hy2.1.eq_or_lt with h10 | h10
      · exfalso
        rw [← h10, mul_zero, show c.run 0 = pt 0 from h0] at h9
        have h11 : ζ = 0 := h9.trans X.C.chart.hat_zero
        have h12 : phys K o 0 = x.1.η τ := by
          show F K (o.f 0) = _
          rw [← htrE]; exact tip_eq hg hτ.le hz how
        refine h5 ?_
        rw [← heq, e0, ← h8, h11, h12, ← htrE]
        exact mem_insert_of_mem _ ⟨τ, mem_Iic.2 le_rfl, rfl⟩
      · have h11 := (hcv (T' * y2) ⟨mul_pos hT0 h10, (hmT y2 hy2).2⟩).1
        rw [hat_up h11.1] at h9
        have h12 : phys K o ζ = phys K o (G (value (c.run y1))) := by
          rw [h8, ← e0, heq, h4]
        have h13 := phys_injOn hK hz (by rw [h9]; exact hGH _ h11.1) (hGH _ h2.1) h12
        rw [h7, h3, h13]
    set v₀ := (v - τ) / L with hv₀
    have ev : v = τ + L * v₀ := by rw [hv₀, mul_div_cancel₀ _ hL0.ne']; ring
    have hv1 : u₀ ≤ v₀ := by rw [hu₀, hv₀]; exact div_le_div_of_nonneg_right (by linarith [hv.1]) hL0.le
    have hv2 : v₀ ≤ u := by rw [hv₀, div_le_iff₀ hL0]; linarith [hv.2]
    have h14 := hflat u hu u₀ (hr'I _ hu0r) hu0u hsame v₀ ⟨hv1, hv2⟩
    obtain ⟨ζ, h15, h16⟩ := hpos v₀ ⟨hu00.trans hv1, hv2.trans hu.2⟩
    obtain ⟨ζ', h17, h18⟩ := hpos u ⟨hr0.le.trans hu.1, hu.2⟩
    rw [ev, ← h16, ← h18, OnePoint.coe_injective (h15.symm.trans (h14.trans h17))]
  refine ⟨τ + L * r, τ + L * r', by nlinarith, by nlinarith, hnew, ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨y, hy, h2, h3, h4⟩ := hfwd r ⟨le_rfl, hrr.le⟩
    have h5 : ex p s = pt (G (value (c.run t))) := by
      rw [hpx s ⟨hs0.le, hss.le⟩, hTs, hat_up (hcv t ⟨ht, htt.le⟩).1.1]
    rw [h4, X.C.chart.inj h2.1 (hcv t ⟨ht, htt.le⟩).1.1 (OnePoint.coe_injective (h3.symm.trans (hpr.trans h5)))]
  · obtain ⟨u, hu, rfl⟩ := hinv y hy
    obtain ⟨y', hy', h2, h3, h4⟩ := hfwd u hu
    exact ⟨y', hy', h4⟩
  · refine stretch_img (S := H) (N27_3Fin.isOpen_Hp o) (fun y hy => (hcv y ⟨ht.trans_le hy.1, hy.2⟩).1.1)
      (fun y hy => (hcv y ⟨ht.trans_le hy.1, hy.2⟩).2) X.C.chart.diff.continuousOn hGH
      (phys_cont hK hz) htt.le hss.le hrr.le hTs hTs' (fun u hu => ?_) (fun u hu => ?_) hpart
    · have hu0 : u ∈ Icc 0 s' := ⟨hs0.le.trans hu.1, hu.2⟩
      have hyt : T' * u ∈ Icc t t' := ⟨by rw [← hTs]; exact mul_le_mul_of_nonneg_left hu.1 hT0.le, (hmT u hu0).2⟩
      rw [hpx u hu0, hat_up (hcv _ ⟨ht.trans_le hyt.1, hyt.2⟩).1.1]
    · obtain ⟨y, hy, h2, h3, h4⟩ := hfwd u hu
      exact ⟨y, hy, h3, h4⟩

/-- **Stretches of the chord are represented in the physical domain.** -/
theorem receive (X : TipX e τ (.flow k 0 0) V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D) (hVU : V ≤ around U z)
    {x : ExitPair (around U z)} (hx : x.1.absolute τ = e.absolute τ) (hA : Adm (.flow k 0 0) V x.1)
    (hτ : τ < x.1.exitTime V) {w : Curve × HField} (hM : Matched e τ (.flow k 0 0) o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w)
    (hs : w.1.Simple) (h0 : w.1.start = pt 0) (hcl : w.1.trace ⊆ closure half) (h1 : w.1.finish = pole)
    (hR : Recv k U z q wd V x) :
    ∃ h : Fld U, x.2 = moveField (around U z) z 0 h ∧
      ∀ t t', 0 < t → t < t' → t' ≤ 1 → (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap a (D / 4)) →
        ∀ O D' : Set ℂ, IsOpen O → IsOpen D' → D' ⊆ points (mid a D) → w.1.run t ∈ pt '' O →
          (w.1.part t t').trace ⊆ pt '' D' →
          Hits RepF (.flow k 0 0) 0 q wd h ((fun u => phys (e.trace τ) o (G u) + z) '' (O ∩ points (mid a D)))
            ((fun u => phys (e.trace τ) o (G u) + z) '' D')
            ((w.1.part t t').map (atInfinity fun u => phys (e.trace τ) o (G u) + z)) := by
  obtain ⟨h, hh, hR⟩ := hR
  refine ⟨h, hh, fun t t' ht htt ht1 hin O D' hO hD' hDm hrO htr => ?_⟩
  obtain ⟨r, v, hrv, hvT, hnew, hr, hfw, heq⟩ := receive_core (z := z) X hx hA hτ hM hs h0 hcl h1 ht htt ht1 hin
  set c := w.1 with hc
  have hmidH : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => N27_5Fin.mid_up hu
  set Φz : ℂ → ℂ := fun u => phys (e.trace τ) o (G u) + z with hΦz
  have hΦd : DifferentiableOn ℂ Φz (points (mid a D)) := (X.C.phys_diff.mono hmidH).add_const z
  have hΦi : InjOn Φz (points (mid a D)) := fun u hu v hv h2 =>
    X.C.phys_inj (hmidH u hu) (hmidH v hv) (add_right_cancel h2)
  have hop : ∀ S ⊆ points (mid a D), IsOpen S → IsOpen (Φz '' S) := fun S hS hSo =>
    SmallGammaGeodesics.CC.isOpen_image_conf hSo (hΦd.mono hS) (hΦi.mono hS)
  have hcap := kcap_mid (a := a) (D := D) X.hD
  have hcv : ∀ s ∈ Ioc 0 t', value (c.run s) ∈ kcap a (D / 4) ∧ c.run s = pt (value (c.run s)) := fun s hs' => by
    obtain ⟨y, hy, h2⟩ := hin s hs'
    rw [← h2]; exact ⟨hy, rfl⟩
  rw [heq]
  refine hR r v hrv hvT hnew (Φz '' (O ∩ points (mid a D))) (Φz '' D')
    (hop _ inter_subset_right (hO.inter (mid a D).isOpen)) (hop _ hDm hD') ?_ ?_ ?_
  · refine ⟨value (c.run t), ⟨?_, hcap (hcv t ⟨ht, htt.le⟩).1⟩, by show _ + z = x.1.η r + z; rw [hr]⟩
    obtain ⟨y', hy', h7⟩ := hrO
    rw [← h7]; exact hy'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', h4⟩ := hfw y hy
    refine ⟨value (c.run y'), ?_, by show _ + z = x.1.η y + z; rw [h4]⟩
    have h5 : c.run y' ∈ (c.part t t').trace := by
      have hd : 0 < t' - t := sub_pos.2 htt
      have hu : (y' - t) / (t' - t) ∈ I := ⟨div_nonneg (by linarith [hy'.1]) hd.le,
        (div_le_one hd).2 (by linarith [hy'.2])⟩
      rw [part_eq_partOf, N19_2.trace_ofRaw]
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [← ex_coe, ex_partOf _ hu, run_ex]
      congr 1
      show t + (t' - t) * ((y' - t) / (t' - t)) = y'
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    obtain ⟨y2, hy2, h6⟩ := htr h5
    rw [← h6]; exact hy2
  · rintro _ ⟨u, hu, rfl⟩
    exact N25_1Fin.mem_around.1 (X.mapsV hVU (hDm hu))

end IGBlueprint.Lib.N43_1Fin
