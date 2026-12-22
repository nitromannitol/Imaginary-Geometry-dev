import IGBlueprint.Lib.N23_1Strict
import IGBlueprint.Lib.N27_5Capture
import IGBlueprint.Lib.N27_5PlainLift
import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N30_2Trace

/-! 28.2, copies: two marked passages of the same ordinary field which
meet have a copy read by helper rays. The meeting times need not be
fresh; a fresh time next to them is used for the bank match and the
identity is carried back along the common arc. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_5

local instance : BorelSpace Sph := ⟨rfl⟩

/-- A simple arc of a passage with local lifts is a local arc at each
interior time. -/
theorem localArc_of_inj {a : Passage} (hL : LocalLift a) (hc : ContinuousOn a.pos a.I)
    {l r x : ℝ} (hI : Icc l r ⊆ a.I) (hinj : InjOn a.pos (Icc l r)) (hx : x ∈ Ioo l r) :
    a.localArc x := by
  obtain ⟨ε, hε, hcont⟩ := hL.2 x (hI (Ioo_subset_Icc_self hx))
  set d := min (ε / 2) (min (x - l) (r - x)) with hd
  have hd0 : 0 < d := lt_min (by linarith) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hd1 : d ≤ ε / 2 := min_le_left _ _
  have hd2 : d ≤ x - l := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ r - x := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (x - d) (x + d) ⊆ Icc l r :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨d, hd0, hsub.trans hI, hc.mono (hsub.trans hI), hinj.mono hsub,
    hcont.mono ?_, ?_⟩
  · intro p hp
    refine ⟨⟨hI (hsub hp.1), hI (hsub hp.2.1), hp.2.2⟩, ?_⟩
    have h : ∀ y ∈ Icc (x - d) (x + d), dist y x < ε := fun y hy => by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (h _ hp.1) (h _ hp.2.1)
  · intro p hp
    exact hL.1 p.1 (hI (hsub hp.1)) p.2 (hI (hsub hp.2.1)) hp.2.2
      fun h => hp.2.2.ne (hinj (hsub hp.1) (hsub hp.2.1) h)

/-- A matched read at one interior time of a common arc is matched at
every interior time. -/
theorem same_read_far {k : ℝ} {a u : Passage} {l r l' r' s s0 : ℝ} {φ : ℝ → ℝ}
    (hφ : Corr a u l r l' r' φ) (hs : s ∈ Ioo l r) (hs0 : s0 ∈ Ioo l r)
    (ha : ∀ x ∈ Ioo l r, a.localArc x) (hu : ∀ x ∈ Ioo l r, u.localArc (φ x))
    (hlr' : Icc l' r' ⊆ u.I) (huinj : InjOn u.pos (Icc l' r'))
    (h0 : SameRead k a u s0 (φ s0)) : SameRead k a u s (φ s) := by
  have hlr : l < r := hs.1.trans hs.2
  have hmaps : MapsTo φ (Icc l r) (Icc l' r') := hφ.maps hlr.le
  have hin : ∀ x ∈ Ioo l r, φ x ∈ Ioo l' r' := fun x hx =>
    ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr.le) (Ioo_subset_Icc_self hx) hx.1,
      hφ.right ▸ hφ.mono (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hlr.le) hx.2⟩
  have hφc : ∀ x ∈ Ioo l r, ContinuousAt φ x := fun x hx =>
    hφ.cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  set Q : ℝ × ℝ → Prop := fun p =>
    a.offset + chi k * a.arg p.1 p.2 = u.offset + chi k * u.arg (φ p.1) (φ p.2) with hQ
  -- near one time the two lifted arguments differ by a constant
  have loc : ∀ x ∈ Ioo l r, ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo l r ∧
      ∀ p ∈ secantDomain (Ioo (x - δ) (x + δ)),
        ∀ q ∈ secantDomain (Ioo (x - δ) (x + δ)), Q p → Q q := by
    intro x hx
    obtain ⟨d, hd, -, -, -, hsa⟩ := ha x hx
    obtain ⟨d', hd', -, -, -, hsu⟩ := hu x hx
    have hN : Ioo l r ∩ Ioo (x - d) (x + d) ∩ φ ⁻¹' Ioo (φ x - d') (φ x + d') ∈ 𝓝 x := by
      refine inter_mem (inter_mem (Ioo_mem_nhds hx.1 hx.2)
        (Ioo_mem_nhds (by linarith) (by linarith))) ?_
      exact (hφc x hx).preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    rw [Real.ball_eq_Ioo] at hball
    set J : Set ℝ := Ioo (x - δ) (x + δ) with hJ
    have hJlr : J ⊆ Ioo l r := fun y hy => (hball hy).1.1
    refine ⟨δ, hδ, hJlr, fun p hp q hq hQp => ?_⟩
    set S := secantDomain J with hS
    have hSc : IsPreconnected S := secant_preconnected J (convex_Ioo _ _)
    have hSa : S ⊆ secantDomain (Icc (x - d) (x + d)) := fun p hp =>
      ⟨Ioo_subset_Icc_self (hball hp.1).1.2, Ioo_subset_Icc_self (hball hp.2.1).1.2, hp.2.2⟩
    have hmono : StrictMonoOn φ J := hφ.mono.mono (hJlr.trans Ioo_subset_Icc_self)
    have hcont : ContinuousOn φ J := hφ.cont.mono (hJlr.trans Ioo_subset_Icc_self)
    have hmapS : MapsTo (Prod.map φ φ) S (secantDomain (Icc (φ x - d') (φ x + d'))) :=
      fun p hp => ⟨Ioo_subset_Icc_self (hball hp.1).2, Ioo_subset_Icc_self (hball hp.2.1).2,
        hmono hp.1 hp.2.1 hp.2.2⟩
    have hpos : ∀ y ∈ J, u.pos (φ y) = a.pos y := fun y hy =>
      (hφ.pos y (Ioo_subset_Icc_self (hJlr hy))).symm
    have hfc : ContinuousOn (Function.uncurry a.arg) S := hsa.1.mono hSa
    have hgc : ContinuousOn (fun p : ℝ × ℝ => u.arg (φ p.1) (φ p.2)) S := by
      have h1 : ContinuousOn (Prod.map φ φ) S :=
        (hcont.comp continuousOn_fst fun p hp => hp.1).prodMk
          (hcont.comp continuousOn_snd fun p hp => hp.2.1)
      exact hsu.1.comp h1 hmapS
    have hfa : ∀ p ∈ S, ArgOf (a.arg p.1 p.2) (a.pos p.2 - a.pos p.1) := fun p hp =>
      hsa.2 p (hSa hp)
    have hga : ∀ p ∈ S, ArgOf (u.arg (φ p.1) (φ p.2)) (a.pos p.2 - a.pos p.1) := by
      intro p hp
      have := hsu.2 _ (hmapS hp)
      simp only [Prod.map_fst, Prod.map_snd] at this
      rwa [hpos _ hp.1, hpos _ hp.2.1] at this
    have hc := lifted_const (f := Function.uncurry a.arg)
      (g := fun p => u.arg (φ p.1) (φ p.2)) hSc hfc hgc
      (v := fun p => a.pos p.2 - a.pos p.1) hfa hga hp hq
    change a.arg p.1 p.2 - u.arg (φ p.1) (φ p.2)
      = a.arg q.1 q.2 - u.arg (φ q.1) (φ q.2) at hc
    change a.offset + chi k * a.arg p.1 p.2 = u.offset + chi k * u.arg (φ p.1) (φ p.2) at hQp
    change a.offset + chi k * a.arg q.1 q.2 = u.offset + chi k * u.arg (φ q.1) (φ q.2)
    linear_combination hQp - chi k * hc
  -- the matched times form a clopen set
  set G : Set ℝ := {x | ∃ δ > 0, ∀ p ∈ secantDomain (Ioo (x - δ) (x + δ)), Q p} with hG
  have hGo : IsOpen G := by
    refine Metric.isOpen_iff.2 fun x ⟨δ, hδ, h⟩ => ⟨δ / 2, by linarith, fun y hy => ?_⟩
    rw [Real.ball_eq_Ioo] at hy
    refine ⟨δ / 2, by linarith, fun p hp => h p ⟨?_, ?_, hp.2.2⟩⟩
    · exact ⟨by linarith [hp.1.1, hy.1], by linarith [hp.1.2, hy.2]⟩
    · exact ⟨by linarith [hp.2.1.1, hy.1], by linarith [hp.2.1.2, hy.2]⟩
  have hG0 : s0 ∈ G := by
    obtain ⟨-, -, -, -, I, hI, -, f, hfs, -, -, hfc, hfp, hfid⟩ := h0
    have hfat : ContinuousAt f s0 := hfc.continuousAt hI
    have h1 : ∀ᶠ y in 𝓝 s0, y ∈ I ∧ y ∈ Ioo l r ∧ f y ∈ Ioo l' r' := by
      refine (Filter.Eventually.and hI ((show ∀ᶠ y in 𝓝 s0, y ∈ Ioo l r from
        Ioo_mem_nhds hs0.1 hs0.2).and ?_))
      exact hfat.eventually (show ∀ᶠ w in 𝓝 (f s0), w ∈ Ioo l' r' from
        hfs ▸ Ioo_mem_nhds (hin s0 hs0).1 (hin s0 hs0).2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
    rw [Real.ball_eq_Ioo] at hball
    have hfφ : ∀ y ∈ Ioo (s0 - δ) (s0 + δ), f y = φ y := by
      intro y hy
      have h := hball hy
      refine huinj (Ioo_subset_Icc_self h.2.2) (hmaps (Ioo_subset_Icc_self h.2.1)) ?_
      rw [hfp y h.1, hφ.pos y (Ioo_subset_Icc_self h.2.1)]
    refine ⟨δ, hδ, fun p hp => ?_⟩
    have h := hfid p.1 (hball hp.1).1 p.2 (hball hp.2.1).1 hp.2.2
    rw [hfφ _ hp.1, hfφ _ hp.2.1] at h
    exact h
  have hsub : Ioo l r ⊆ G := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hGo ⟨s0, hs0, hG0⟩ ?_
    rintro x ⟨hxc, hx⟩
    obtain ⟨δ, hδ, -, hcon⟩ := loc x hx
    obtain ⟨y, ⟨ε, hε, hy⟩, hxy⟩ := Metric.mem_closure_iff.1 hxc δ hδ
    rw [Real.dist_eq, abs_lt] at hxy
    have hyx : y ∈ Ioo (x - δ) (x + δ) := ⟨by linarith [hxy.2], by linarith [hxy.1]⟩
    set e := min ε (min (y - (x - δ)) (x + δ - y)) with he
    have he0 : 0 < e := lt_min hε (lt_min (by linarith [hyx.1]) (by linarith [hyx.2]))
    have he1 : e ≤ ε := min_le_left _ _
    have he2 : e ≤ y - (x - δ) := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : e ≤ x + δ - y := (min_le_right _ _).trans (min_le_right _ _)
    have hp : (y - e / 2, y) ∈ secantDomain (Ioo (y - ε) (y + ε)) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        show y - e / 2 < y by linarith⟩
    have hp' : (y - e / 2, y) ∈ secantDomain (Ioo (x - δ) (x + δ)) :=
      ⟨⟨by linarith, by linarith [hyx.2]⟩, hyx, show y - e / 2 < y by linarith⟩
    exact ⟨δ, hδ, fun q hq => hcon _ hp' q hq (hy _ hp)⟩
  obtain ⟨δ, hδ, hQs⟩ := hsub hs
  obtain ⟨haI, hac, huI, huc, -⟩ := h0
  have hN : Ioo (s - δ) (s + δ) ∩ Ioo l r ∈ 𝓝 s :=
    inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds hs.1 hs.2)
  have hIa : Ioo l r ⊆ a.I := by
    intro x hx
    obtain ⟨d, hd, hI, -⟩ := ha x hx
    exact hI ⟨by linarith, by linarith⟩
  refine ⟨haI, hac, huI, huc, _, hN, inter_subset_right.trans hIa, φ, rfl,
    fun x hx => hlr' (hmaps (Ioo_subset_Icc_self hx.2)),
    hφ.mono.mono (inter_subset_right.trans Ioo_subset_Icc_self),
    hφ.cont.mono (inter_subset_right.trans Ioo_subset_Icc_self),
    fun x hx => (hφ.pos x (Ioo_subset_Icc_self hx.2)).symm,
    fun i hi j hj hij => hQs (i, j) ⟨hi.1, hj.1, hij⟩⟩

/-- A simple arc of a ray which does not stay in its own past has a
fresh time. -/
theorem exists_fresh_between {a : Passage} {e : PlaneRay} {z : ℂ} {T : ℝ}
    (hη : Continuous e.η) (hbot : Tendsto e.η atBot (𝓝 0))
    (hnc : ∀ s t, s < t → t ≤ T → ¬ ∀ u ∈ Icc s t, e.η u ∈ insert (0 : ℂ) (e.η '' Iic s))
    (hpos : ∀ u ≤ T, a.pos u = e.η u + z) (hL : LocalLift a) (hc : ContinuousOn a.pos a.I)
    {l r : ℝ} (hlr : l < r) (hrT : r ≤ T) (hI : Icc l r ⊆ a.I)
    (hinj : InjOn a.pos (Icc l r)) : ∃ x ∈ Ioo l r, a.fresh x := by
  set s := l + (r - l) / 3 with hs
  set t := l + 2 * (r - l) / 3 with ht
  have hls : l < s := by rw [hs]; linarith
  have hst : s < t := by rw [hs, ht]; linarith
  have htr : t < r := by rw [ht]; linarith
  have h := hnc s t hst (htr.le.trans hrT)
  push_neg at h
  obtain ⟨x, hx, hxn⟩ := h
  have hsx : s < x := by
    refine lt_of_le_of_ne hx.1 fun e => hxn ?_
    exact mem_insert_of_mem _ ⟨x, e.symm.le, rfl⟩
  have hxm : x ∈ Ioo l r := ⟨hls.trans hsx, hx.2.trans_lt htr⟩
  have hsub : Icc s x ⊆ Icc l r := Icc_subset_Icc hls.le hxm.2.le
  set C : Set ℂ := (fun w => w + z) '' insert (0 : ℂ) (e.η '' Iic s) with hC
  have hCc : IsClosed C :=
    ((N25_1.isCompact_trace_of_cont hη hbot s).image
      (show Continuous (fun w : ℂ => w + z) by fun_prop)).isClosed
  refine ⟨x, hxm, fresh_of_closed (hI (Ioo_subset_Icc_self hxm)) hsx
    (localArc_of_inj hL hc hI hinj hxm) (hc.mono (hsub.trans hI))
    (fun u hu e => hinj (hsub hu) (Ioo_subset_Icc_self hxm) e) hCc ?_ ?_⟩
  · intro u _ hu
    refine ⟨e.η u, mem_insert_of_mem _ ⟨u, hu, rfl⟩, ?_⟩
    exact (hpos u (hu.trans (hst.le.trans (htr.le.trans hrT)))).symm
  · rintro ⟨w, hw, hwx⟩
    refine hxn ?_
    have : w = e.η x := by
      have h := hwx.trans (hpos x (hxm.2.le.trans hrT))
      exact add_right_cancel h
    exact this ▸ hw

/-- Regularity of a sampled ray in its log coordinate, and the fact
that no positive time interval stays in the past. -/
theorem ae_line_facts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hq : p.q < 4)
    (hfits : b.fits p) (hS : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P,
      ContinuousOn (Ray.logPath (around b.U z) (γ x)) {t | Ray.live (around b.U z) (γ x) t} ∧
      (∀ t, Ray.live (around b.U z) (γ x) t →
        Complex.exp (Ray.logPath (around b.U z) (γ x) t)
          = (Ray.atClock (around b.U z) (γ x) t).η t) ∧
      ∀ n, Continuous (γ x n).η ∧ Tendsto (γ x n).η atBot (𝓝 0) ∧
        ∀ t ≤ Ray.endTime (around b.U z) (γ x) n,
          Complex.exp (Ray.logPath (around b.U z) (γ x) t) = (γ x n).η t := by
  obtain ⟨hExh, hae⟩ := ae_rayReg hp hq hfits hS
  filter_upwards [hae, ray_path hp hq hfits.1 hfits.2.1 hS] with x hx hc
  have ho := N27_1.StageOrder hExh hx.cons hx.cont
  have hreg := N27_1.ClockLog ho hExh hx.stage
  obtain ⟨-, -, -, hvc, -, -, hvexp⟩ := hreg
  refine ⟨hvc, fun t ht => hvexp t ht, fun n => ⟨hc.1 n, (hx.cont n).2, fun t ht => ?_⟩⟩
  rw [hvexp t ⟨n, ht⟩, (N27_1.ReadLogStage ho ht).2]
  change (γ x n).η (min t t) = _
  rw [min_self]

theorem not_past_of_noCross (e : PlaneRay) (T : ℝ) (hc : Continuous e.η)
    (hn : e.noCrossTo T) : ∀ s t, s < t → t ≤ T →
      ¬ ∀ u ∈ Icc s t, e.η u ∈ insert (0 : ℂ) (e.η '' Iic s) := by
  intro s t hst htT hall
  refine (hn s t hst htT).1 fun w hw => ?_
  have hF : ContinuousOn (fun u : ℝ => pt (e.η (s + (t - s) * u))) unitInterval :=
    ((OnePoint.continuous_coe : Continuous (fun v : ℂ => pt v)).comp
      (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  have hw' : pt w ∈ (e.portion s t).trace := hw
  unfold PlaneRay.portion at hw'
  rw [N30_2Trace.trace_ofFun hF] at hw'
  obtain ⟨v, hv, hvw⟩ := hw'
  have he : e.η (s + (t - s) * v) = w := OnePoint.coe_injective hvw
  have hm : s + (t - s) * v ∈ Icc s t :=
    ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) hv.1),
      by nlinarith [hv.2, mul_le_mul_of_nonneg_left hv.2 (show (0:ℝ) ≤ t - s by linarith)]⟩
  rw [← he]
  exact hall _ hm

/-- No positive time interval of a sampled ray stays in its own past. -/
theorem ae_noCross {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hq : p.q < 4)
    (hfits : b.fits p) (hS : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n s t, s < t → t ≤ Ray.endTime (around b.U z) (γ x) n →
      ¬ ∀ u ∈ Icc s t, (γ x n).η u ∈ insert (0 : ℂ) ((γ x n).η '' Iic s) := by
  have hfv : b.valid := hfits.1
  have hconn : IsConnected (points b.U) := hfits.2.1
  by_cases htop : b.U = ⊤
  · have hsam := hS.2.2
    simp only [htop, ↓reduceIte] at hsam
    obtain ⟨e, heLaw, hseq⟩ := hsam
    have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ ∀ T, a.noCrossTo T :=
      (N29_1.ae_logProps hp hq).and
        ((N23_1Strict.n23_1_strict p hp hq).1.mono fun a ha T => (ha T).1)
    have hent : ∀ᵐ y ∂entrance p, N29_1.LogProps y.1 ∧ ∀ T, y.1.noCrossTo T :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ ∀ T, a.noCrossTo T)
        measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
    have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) ∧ ∀ T, (e x).noCrossTo T :=
      ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hent)
    have har : around b.U z = ⊤ := by simp [around, htop]
    filter_upwards [he, hseq] with x hx hsq
    obtain ⟨i, -, hγx⟩ := hsq
    rw [har, hγx]
    have htp := hx.1.toTipProps
    have hη : ∀ n s, (((e x).addIndex i).sequence n).η s =
        (e x).η (min ((e x).exitTime (exhauster ⊤ n)) s) := by
      intro n s
      have hT : ((e x).addIndex i).exitTime (exhauster ⊤ n) =
          (e x).exitTime (exhauster ⊤ n) := rfl
      show (e x).η (min (((e x).addIndex i).exitTime (exhauster ⊤ n)) s) = _
      rw [hT]
    intro n s t hst ht hall
    rw [N29_1.endTime_sequence htp] at ht
    refine not_past_of_noCross (e x) _ htp.cont (hx.2 _) s t hst ht fun u hu => ?_
    have h1 := hall u hu
    rw [hη, min_eq_right (hu.2.trans ht)] at h1
    have h2 : ((((e x).addIndex i).sequence n).η) '' Iic s = (e x).η '' Iic s := by
      refine image_congr fun v hv => ?_
      rw [hη, min_eq_right ((show v ≤ s from hv).trans (hst.le.trans ht))]
    rwa [h2] at h1
  · set V := around b.U z with hVdef
    have hzU : z ∈ points b.U := hS.1
    have hprop := N25_1.properData_around hfv hconn htop hzU (θ * p.σ)
    have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
    have hex := N27_1.exhausts_exhauster h22 hp hprop
    have hMax := N27_1.maximal_spec h22 hp hprop
    have hsam := hS.2.2
    simp only [htop, ↓reduceIte] at hsam
    have hlv : ∀ᵐ y ∂maximal p V (fun w => b.m (w + z) + θ * p.σ),
        ∀ i, Continuous (y.1 i).η ∧ (y.1 i).noCrossTo ((y.1 i).exitTime (exhauster V i)) := by
      refine ae_all_iff.2 fun i => ?_
      have hl := N27_1.hasLawOn_maximal h22 hp hprop i
      have hP := N27_1.exitJoint_spec h22 hp hprop (hex.1 i).1
      have hO := (N23_1Strict.n23_1_strict p hp hq).2.1 V (exhauster V i) _ hprop (hex.1 i).1
      have h2 : ∀ᵐ y ∂(maximal p V (fun w => b.m (w + z) + θ * p.σ)).map
          (fun x => (x.1 i, x.2)),
          Continuous y.1.η ∧ y.1.noCrossTo (y.1.exitTime (exhauster V i)) := by
        rw [hl.2]
        filter_upwards [hP.2.1, hO] with y hy hy'
        exact ⟨(N22_1.continuous_stopped_plane hy.1 hy.2.1).1.2, hy'.1⟩
      exact ae_of_ae_map hl.1 h2
    have h3 := ae_of_ae_map hsam.1
      (show ∀ᵐ q ∂P.map (fun x => (γ x, moveField V z (θ * p.σ) (h x))),
        ∀ i, Continuous (q.1 i).η ∧ (q.1 i).noCrossTo ((q.1 i).exitTime (exhauster V i)) by
        rw [hsam.2]; exact hlv)
    filter_upwards [h3] with x hx
    intro n s t hst ht
    exact not_past_of_noCross (γ x n) _ (hx n).1 (hx n).2 s t hst ht

theorem sfinite_of_ensemble {k : ℝ} {U : Window} {z : List2} {θ : Fin 2 → ℝ}
    {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw} (he : Ensemble k U z θ μ Q) :
    SFinite (diskLaw0 U) := by
  obtain ⟨hf, -, hμ, -⟩ := he
  obtain ⟨-, -, hprob, -⟩ := hf
  by_contra h
  have h0 : μ = 0 := by rw [hμ]; exact Measure.compProd_of_not_sfinite _ _ h
  have h1 : μ univ = 1 := measure_univ
  rw [h0] at h1
  simp at h1

/-- The bank match of a fresh marked point of a view with a fresh point
of a helper ray. -/
theorem bankMatch {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    (hUO : insideCompactly U O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
        ∀ j n s w, (d.line x m).fresh s → (d.line x m).pos s ∈ points D →
          d.l.marked d.b.U (d.γ x) s m → (auxRay k U z θ y (i,j,n)).fresh w →
          (d.line x m).pos s = (auxRay k U z θ y (i,j,n)).pos w →
          (d.line x m).sameIn (auxRay k U z θ y (i,j,n)) s w →
          (d.line x m).matchedIn (auxRay k U z θ y (i,j,n)) k s w := by
  have hsf := sfinite_of_ensemble he
  obtain ⟨hf, hQ, hμ, -⟩ := he
  obtain ⟨-, hfits, hprob, hh, hsam, -⟩ := hf
  set bg : Background := Background.proper U (fun _ => 0) with hbg
  have htop : bg.U ≠ ⊤ := by
    intro e
    obtain ⟨c, r, -, hc⟩ := hU
    change U = ⊤ at e
    have hu : points U = univ := by rw [e]; rfl
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← hu, hc]; exact isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hpg : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  have hq : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  have hDsubU : D ≤ U := fun w hw => hDU.2 (subset_closure hw)
  have hUsubO : U ≤ O := fun w hw => hUO.2 (subset_closure hw)
  have hOb : O ≤ d.b.U := hd.2.2.2.2.2.1
  have hover : d.l.«over» O := hd.2.2.2.2.2.2
  -- the auxiliary samples are regular
  have hreg : ∀ c : ℕ × ℕ,
      Exhausts (around U (z i c.1)) (exhauster (around U (z i c.1))) ∧
      ∀ᵐ p ∂μ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s := by
    intro c
    have h1 := ae_rayReg hpg hq hfits (hsam (i, c.1, c.2))
    refine ⟨h1.1, h1.2.and ?_⟩
    exact sample_tip hk hfits htop (hsam (i, c.1, c.2))
  -- countably many disks, samples and sheets
  let ce : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let Good : (ℕ × ℚ) × (ℕ × ℕ) → Prop := fun c =>
    0 < (c.1.2 : ℝ) ∧ closedBall (ce c.1.1) (c.1.2 : ℝ) ⊆ points D ∧
      z i c.2.1 ∉ closedBall (ce c.1.1) (c.1.2 : ℝ)
  have main : ∀ c : ((ℕ × ℚ) × (ℕ × ℕ)) × ℤ, ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ p ∂μ, p ∈ B) ∧ (Good c.1 → ∀ x ∈ A, ∀ p ∈ B,
        restrictField D p.1 = restrictField D (d.read O x) →
        ∀ s w, (d.line x m).fresh s → (d.line x m).pos s ∈ ball (ce c.1.1.1) (c.1.1.2 : ℝ) →
          d.l.marked d.b.U (d.γ x) s m →
          (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)).fresh w →
          (d.line x m).pos s = (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)).pos w →
          turnLog (ce c.1.1.1) (z i c.1.2.1) c.1.1.2 c.2
              (Ray.atPoint U (z i c.1.2.1) (p.2 (i, c.1.2.1, c.1.2.2)) w)
            = Ray.logPath (around U (z i c.1.2.1)) (p.2 (i, c.1.2.1, c.1.2.2)) w →
          (d.line x m).sameIn (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)) s w →
          (d.line x m).matchedIn (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)) k s w) := by
    rintro ⟨c, j'⟩
    by_cases hc : Good c
    swap
    · exact ⟨univ, univ, ae_of_all _ fun _ => mem_univ _,
        ae_of_all _ fun _ => mem_univ _, fun h => (hc h).elim⟩
    set V : Window := win (ball (ce c.1.1) (c.1.2 : ℝ)) with hVdef
    have hVp : points V = ball (ce c.1.1) (c.1.2 : ℝ) := isOpen_ball.interior_eq
    have hVD : V ≤ D := by
      intro w hw
      have : w ∈ ball (ce c.1.1) (c.1.2 : ℝ) := hVp ▸ hw
      exact hc.2.1 (ball_subset_closedBall this)
    have hVU : V ≤ U := hVD.trans hDsubU
    have hVO : V ≤ O := hVU.trans hUsubO
    let vb : View (Fld U × Draw) := ⟨bg, .flow k 0 0,
      ⟨z i c.2.1, turnLog (ce c.1.1) (z i c.2.1) c.1.2 j'⟩, θ i, Prod.fst,
      fun p => p.2 (i, c.2.1, c.2.2)⟩
    have hva : d.valid P k V :=
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hVO.trans hOb,
        over_mono hover hVO⟩
    have hvb : vb.valid μ k V :=
      ⟨hpg, rfl, hfits, hh, hsam (i, c.2.1, c.2.2), hVU, turnLog_over hc.2.2 j'⟩
    obtain ⟨A, B, hA, hB', hAB⟩ := hB P μ V d vb hp hprob hva hvb
    refine ⟨A, B, hA, hB', fun _ x hx p hp' hread s w hfr hpos hmark hfr' hmeet hmb => ?_⟩
    have hread' : d.read V x = vb.read V p := by
      have h1 : d.read V x = restrictField V (d.read O x) :=
        (read_restrict d.l d.p hover hOb hVO (d.h x)).symm
      have h2 : vb.read V p = restrictField V p.1 := by
        show Sheet.field vb.l V (.flow k 0 0) p.1 = restrictField V p.1
        unfold Sheet.field
        rw [flow_insertion hk, N25_2.regular_zero, add_zero]
      rw [h1, h2, ← N21_2.restrictField_trans hVD (hDsubU.trans hUsubO) (d.read O x), ← hread,
        N21_2.restrictField_trans hVD hDsubU]
    have h0 : ∀ v : ℂ, deck 0 v = v := fun v => by simp [deck]
    exact (hAB x hx p hp' hread' m 0 s w ⟨hfr, hfr', hmeet⟩ (hVp.symm ▸ hpos) hmark
      (hmb.trans (h0 _).symm)).1
  choose A B hA hB' hAB using main
  refine ⟨{x | ∀ c, x ∈ A c},
    {p | (∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s) ∧ ∀ c, p ∈ B c},
    ae_all_iff.2 hA, ?_, ?_⟩
  · have h1 : ∀ᵐ p ∂μ, (∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s) ∧ ∀ c, p ∈ B c :=
      (ae_all_iff.2 fun c => (hreg c).2).and (ae_all_iff.2 hB')
    rw [hμ] at h1
    haveI := hQ
    exact Measure.ae_ae_of_ae_compProd h1
  · intro x hxA f y hfy hread j n s w hfr hpos hmark hufr hmeet hsame
    obtain ⟨hyreg, hyB⟩ := hfy
    set a := d.line x m with ha
    set u := auxRay k U z θ y (i, j, n) with hu
    have hwu : w ∈ u.I := by
      obtain ⟨dd, hdd, hI, -⟩ := hufr.1
      exact hI ⟨by linarith, by linarith⟩
    have hupos : u.pos w
        = Complex.exp (Ray.logPath (around U (z i j)) (y (i, j, n)) w) + z i j := by
      show Complex.exp (deck 0 _) + _ = _
      simp [deck]
    have hz : a.pos s ≠ z i j := by
      rw [hmeet, hupos]
      intro h
      exact Complex.exp_ne_zero _ (add_eq_right.1 h)
    -- a rational disk around the meeting point
    obtain ⟨c, hc, hmem⟩ : ∃ c : ℕ × ℚ, Good (c, (j, n)) ∧
        a.pos s ∈ ball (ce c.1) (c.2 : ℝ) := by
      have hopen : IsOpen (points D ∩ {z i j}ᶜ) := D.isOpen.inter isOpen_compl_singleton
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen (a.pos s) ⟨hpos, hz⟩
      obtain ⟨N, hN⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt
        (a.pos s) (show (0:ℝ) < ε/4 by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
      have hcl : closedBall (ce N) (q : ℝ) ⊆ ball (a.pos s) ε := by
        intro v hv
        rw [mem_closedBall] at hv
        rw [mem_ball]
        have h1 : dist (ce N) (a.pos s) < ε/4 := by rw [dist_comm]; exact hN
        linarith [dist_triangle v (ce N) (a.pos s)]
      refine ⟨(N, q), ⟨?_, fun v hv => (hsub (hcl hv)).1,
        fun hv => (hsub (hcl hv)).2 rfl⟩, ?_⟩
      · exact lt_trans (by positivity) hq1
      · exact mem_ball.2 (hN.trans hq1)
    -- the branch of the logarithm at the meeting point
    have hat : Complex.exp (Ray.logPath (around U (z i j)) (y (i, j, n)) w) + z i j
        = Ray.atPoint U (z i j) (y (i, j, n)) w := (hyreg (j, n)).2 w hwu
    have hatmem : Ray.atPoint U (z i j) (y (i, j, n)) w ∈ ball (ce c.1) (c.2 : ℝ) := by
      rw [← hat, ← hupos, ← hmeet]
      exact hmem
    obtain ⟨j', hj'⟩ := turnLog_branch hc.2.2 hatmem hat
    exact hAB (((c, (j, n)), j')) hc x (hxA _) (f, y) (hyB _) hread s w hfr hmem
      hmark hufr hmeet hj' hsame

/-- A marked point of a view which appears on a list is hit by an
auxiliary ray with the same local read. The point need not be fresh. -/
theorem hitNear {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    (hUO : insideCompactly U O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, ContinuousOn (d.line x m).pos (d.line x m).I ∧
        ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
          ∀ s, (d.line x m).pos s ∈ points D →
            (∀ᶠ s' in 𝓝 s, d.l.marked d.b.U (d.γ x) s' m) →
            Appears D U (z i) y i (d.line x m) s → HitCopy k U z θ y i (d.line x m) s := by
  obtain ⟨A, B, hA, hB', hAB⟩ := bankMatch hk hB P hp hD hU hDU hUO d hd m he i
  have hsf := sfinite_of_ensemble he
  obtain ⟨hf, hQ, hμ, -⟩ := he
  obtain ⟨-, hfits, hprob, -, hsam, -⟩ := hf
  have hpg : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  have hq : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  have hreg : ∀ c : ℕ × ℕ,
      Exhausts (around U (z i c.1)) (exhauster (around U (z i c.1))) ∧
      ∀ᵐ p ∂μ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) := fun c =>
    ae_rayReg hpg hq hfits (hsam (i, c.1, c.2))
  have hregQ : ∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, ∀ c : ℕ × ℕ,
      RayReg (around U (z i c.1)) (y (i, c.1, c.2)) := by
    have h1 : ∀ᵐ p ∂μ, ∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) :=
      ae_all_iff.2 fun c => (hreg c).2
    rw [hμ] at h1
    haveI := hQ
    exact Measure.ae_ae_of_ae_compProd h1
  have hd' := hd
  obtain ⟨hgood, hqk, hdfits, -, hsamd, -, -⟩ := hd'
  have hdq : d.p.q < 4 := hqk ▸ hk.2
  have hline := N27_5.line_regular hk P O d hd
  have hfacts := ae_line_facts hgood hdq hdfits hsamd
  have hnc := ae_noCross hgood hdq hdfits hsamd
  refine ⟨{x | x ∈ A ∧ LineReg d x ∧
      (∀ n, Continuous (d.γ x n).η ∧ Tendsto (d.γ x n).η atBot (𝓝 0) ∧
        ∀ t ≤ Ray.endTime (around d.b.U d.l.z) (d.γ x) n,
          Complex.exp (Ray.logPath (around d.b.U d.l.z) (d.γ x) t) = (d.γ x n).η t) ∧
      ∀ n s t, s < t → t ≤ Ray.endTime (around d.b.U d.l.z) (d.γ x) n →
        ¬ ∀ u ∈ Icc s t, (d.γ x n).η u ∈ insert (0 : ℂ) ((d.γ x n).η '' Iic s)},
    {p | p ∈ B ∧ ∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2))},
    ?_, ?_, ?_⟩
  · filter_upwards [hA, hline, hfacts, hnc] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3.2.2, h4⟩
  · filter_upwards [hB', hregQ] with f h1 h2
    filter_upwards [h1, h2] with y h3 h4
    exact ⟨h3, h4⟩
  · rintro x ⟨hxA, hlr, hstage, hncx⟩
    have hIm : (d.line x m).I = (d.line x 0).I := rfl
    have hcont : ContinuousOn (d.line x m).pos (d.line x m).I := by
      rw [line_pos_eq d x m, hIm]
      exact hlr.1
    refine ⟨hcont, fun f y hfy hread s hpos hmark happ => ?_⟩
    obtain ⟨hfyB, hyreg⟩ := hfy
    obtain ⟨l, r, hls, hsr, hlrI, hinj, j, n, e, hruns⟩ := happ
    set a := d.line x m with ha
    set u := auxRay k U z θ y (i, j, n) with hu
    obtain ⟨hlive, l', r', hl'r', hI', -, hpiece, hfresh⟩ :=
      runs_helper (A := D) (z := z i j) (v := y (i, j, n)) (hreg (j, n)).1
        (hyreg (j, n)) k (θ i) hruns
    change N27_1.liveSample u (z i j) at hlive
    change Icc l' r' ⊆ u.I at hI'
    change u.piece l' r' = a.piece l r at hpiece
    change ∀ w ∈ Ioo l' r', u.fresh w at hfresh
    have hlr0 : (l : ℝ) < r := hls.trans hsr
    have hac : ContinuousOn a.pos (Icc (l : ℝ) r) := hcont.mono hlrI
    have huc : ContinuousOn u.pos u.I := hlive.2.2.2.1
    have hm : Moving u l' r' := fun w hw => (hlive.2.2.2.2.2 w (hI' hw)).2
    obtain ⟨φ, hφ⟩ := corr_of_piece_eq hlr0 hl'r' hac hinj (huc.mono hI') hm hpiece.symm
    have hsm : s ∈ Ioo (l : ℝ) r := ⟨hls, hsr⟩
    have hin : ∀ t ∈ Ioo (l : ℝ) r, φ t ∈ Ioo l' r' := fun t ht =>
      ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr0.le) (Ioo_subset_Icc_self ht) ht.1,
        hφ.right ▸ hφ.mono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hlr0.le) ht.2⟩
    have hsI : s ∈ a.I := hlrI (Ioo_subset_Icc_self hsm)
    -- a subarc around `s` in the small disk, with the same sheet
    obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ t ∈ Ioo (s - δ) (s + δ),
        t ∈ Ioo (l : ℝ) r ∧ a.pos t ∈ points D ∧ d.l.marked d.b.U (d.γ x) t m := by
      have hcs : ContinuousAt a.pos s :=
        hac.continuousAt (Icc_mem_nhds hls hsr)
      have h1 : ∀ᶠ t in 𝓝 s, t ∈ Ioo (l : ℝ) r ∧ a.pos t ∈ points D ∧
          d.l.marked d.b.U (d.γ x) t m :=
        (show ∀ᶠ t in 𝓝 s, t ∈ Ioo (l : ℝ) r from Ioo_mem_nhds hls hsr).and
          ((hcs.eventually (D.isOpen.mem_nhds hpos)).and hmark)
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 h1
      rw [Real.ball_eq_Ioo] at h
      exact ⟨δ, hδ, fun t ht => h ht⟩
    have hsmall : Icc (s - δ/2) (s + δ/2) ⊆ Ioo (s - δ) (s + δ) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub : Icc (s - δ/2) (s + δ/2) ⊆ Icc (l : ℝ) r := fun t ht =>
      Ioo_subset_Icc_self (hball t (hsmall ht)).1
    -- a fresh time on the subarc
    have hrI : s + δ/2 ∈ (d.line x 0).I := hlrI (hsub (right_mem_Icc.2 (by linarith)))
    obtain ⟨n0, hn0⟩ : ∃ n0, s + δ/2 ≤ Ray.endTime (around d.b.U d.l.z) (d.γ x) n0 := hrI
    have hapos : ∀ t ≤ Ray.endTime (around d.b.U d.l.z) (d.γ x) n0,
        a.pos t = (d.γ x n0).η t + d.l.z := by
      intro t ht
      rw [ha, line_pos_eq d x m]
      show Complex.exp (deck 0 _) + _ = _
      rw [N29_1.exp_deck, (hstage n0).2.2 t ht]
    have hL : LocalLift a := hlr.2.2.2.2.1 m
    obtain ⟨s0, hs0, hfr0⟩ := exists_fresh_between (hstage n0).1 (hstage n0).2.1
      (hncx n0) hapos hL hcont (show s - δ/2 < s + δ/2 by linarith) hn0 (hsub.trans hlrI)
      (hinj.mono hsub)
    have hs0b := hball s0 (hsmall (Ioo_subset_Icc_self hs0))
    have hs0m : s0 ∈ Ioo (l : ℝ) r := hs0b.1
    set w := φ s0 with hw
    have hwI : w ∈ Ioo l' r' := hin s0 hs0m
    have hufr : u.fresh w := hfresh w hwI
    have hmeet : a.pos s0 = u.pos w := hφ.pos s0 (Ioo_subset_Icc_self hs0m)
    have haI : OrdConnected a.I := by
      refine ⟨fun p _ q hq v hv => ?_⟩
      exact hlr.2.1 q hq hv.2
    have huI : OrdConnected u.I := by
      refine ⟨fun p _ q hq v hv => ?_⟩
      exact hlive.2.2.1 q hq hv.2
    have hsame : a.sameIn u s0 w := by
      have hφls : Corr a u l s0 l' w φ := by
        have hsub' : Icc (l : ℝ) s0 ⊆ Icc (l : ℝ) r := Icc_subset_Icc_right hs0m.2.le
        refine ⟨hφ.mono.mono hsub', hφ.cont.mono hsub', hφ.left, rfl, ?_,
          fun v hv => hφ.pos v (hsub' hv)⟩
        have h := intermediate_value_Icc hs0m.1.le (hφ.cont.mono hsub')
        rw [hφ.left] at h
        exact h
      refine ⟨l, hlrI (left_mem_Icc.2 hlr0.le), l', hI' (left_mem_Icc.2 hl'r'.le),
        hs0m.1, hwI.1, ?_⟩
      exact piece_eq_of_corr hs0m.1 hwI.1 hφls (hac.mono (Icc_subset_Icc_right hs0m.2.le))
        (huc.mono ((Icc_subset_Icc_right hwI.2.le).trans hI'))
    have hmatch := hAB x hxA f y hfyB hread j n s0 w hfr0 hs0b.2.1 hs0b.2.2 hufr hmeet hsame
    have hread0 : SameRead k a u s0 w :=
      same_read hφ hs0m.1 hs0m.2 rfl haI hcont huI huc hlrI hI' hfr0.1 hufr.1 hmatch
    have huinj : InjOn u.pos (Icc l' r') := by
      intro p hp q hq e
      obtain ⟨p', hp', rfl⟩ := hφ.onto hp
      obtain ⟨q', hq', rfl⟩ := hφ.onto hq
      rw [← hφ.pos p' hp', ← hφ.pos q' hq'] at e
      rw [hinj hp' hq' e]
    have hfar : SameRead k a u s (φ s) :=
      same_read_far hφ hsm hs0m
        (fun t ht => localArc_of_inj hL hcont hlrI hinj ht)
        (fun t ht => (hfresh _ (hin t ht)).1) hI' huinj hread0
    exact ⟨j, n, φ s, hfresh _ (hin s hsm), (hφ.pos s (Ioo_subset_Icc_self hsm)).symm, hfar⟩

/-- Two lifts of the same exponential on a preconnected set which agree
at one point agree everywhere. -/
theorem log_unique {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (he : ∀ x ∈ S, Complex.exp (f x) = Complex.exp (g x)) {x0 : X} (h0 : x0 ∈ S)
    (hfg : f x0 = g x0) {x : X} (hx : x ∈ S) : f x = g x := by
  have hper : ∀ y ∈ S, ∃ n : ℤ, f y = g y + n * (2 * Real.pi * Complex.I) := fun y hy =>
    Complex.exp_eq_exp_iff_exists_int.1 (he y hy)
  have him : ∀ y ∈ S, ∃ n : ℤ, (f y - g y).im = n * (2 * Real.pi) := by
    intro y hy
    obtain ⟨n, hn⟩ := hper y hy
    refine ⟨n, ?_⟩
    rw [hn, add_sub_cancel_left]
    simp [Complex.mul_im, Complex.mul_re]
  obtain ⟨n, hn⟩ := hper x hx
  rcases eq_or_ne n 0 with h | h
  · simpa [h] using hn
  exfalso
  set d : X → ℝ := fun y => (f y - g y).im with hd
  have hdc : ContinuousOn d S := Complex.continuous_im.comp_continuousOn (hf.sub hg)
  have hd0 : d x0 = 0 := by simp [d, hfg]
  have hdx : d x = n * (2 * Real.pi) := by
    change (f x - g x).im = _
    rw [hn, add_sub_cancel_left]
    simp [Complex.mul_im, Complex.mul_re]
  have hpi := Real.pi_pos
  have hhit : ∃ y ∈ S, d y = Real.pi ∨ d y = -Real.pi := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have h2 : -Real.pi ∈ Icc (d x) (d x0) := by
        rw [hd0, hdx]
        exact ⟨by nlinarith, by linarith⟩
      obtain ⟨y, hy, e⟩ := hS.intermediate_value hx h0 hdc h2
      exact ⟨y, hy, Or.inr e⟩
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h2 : Real.pi ∈ Icc (d x0) (d x) := by
        rw [hd0, hdx]
        exact ⟨hpi.le, by nlinarith⟩
      obtain ⟨y, hy, e⟩ := hS.intermediate_value h0 hx hdc h2
      exact ⟨y, hy, Or.inl e⟩
  obtain ⟨y, hy, hval⟩ := hhit
  obtain ⟨m, hm⟩ := him y hy
  change d y = _ at hm
  rcases hval with e | e
  · have h1 : ((2 * m : ℤ) : ℝ) = 1 := by
      have : (2 * (m : ℝ) - 1) * Real.pi = 0 := by rw [hm] at e; linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · push_cast; linarith
      · exact absurd h hpi.ne'
    have h2 : 2 * m = 1 := by exact_mod_cast h1
    omega
  · have h1 : ((2 * m : ℤ) : ℝ) = -1 := by
      have : (2 * (m : ℝ) + 1) * Real.pi = 0 := by rw [hm] at e; linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · push_cast; linarith
      · exact absurd h hpi.ne'
    have h2 : 2 * m = -1 := by exact_mod_cast h1
    omega

/-- A sheet mark of a local arc persists at nearby times. -/
theorem marked_near {U O : Window} {γ : Ray} {p : Seed} {θ : ℝ} {j : ℤ} {l : Sheet}
    (hz : l.z = 0) (hl : l.«over» O)
    (hc : ContinuousOn (Ray.logPath (around U 0) γ) {t | Ray.live (around U 0) γ t})
    (hexp : ∀ t, Ray.live (around U 0) γ t →
      Complex.exp (Ray.logPath (around U 0) γ t) = (Ray.atClock (around U 0) γ t).η t)
    {s : ℝ} (ha : (Passage.fromRay U 0 γ p θ j).localArc s)
    (hsO : (Passage.fromRay U 0 γ p θ j).pos s ∈ points O)
    (hm : l.marked U γ s j) : ∀ᶠ t in 𝓝 s, l.marked U γ t j := by
  set a := Passage.fromRay U 0 γ p θ j with haa
  have hat : ∀ t, Ray.live (around U 0) γ t → a.pos t = Ray.atPoint U 0 γ t ∧
      Complex.exp (deck j (Ray.logPath (around U 0) γ t)) = a.pos t := by
    intro t hlt
    have h1 : a.pos t = Complex.exp (deck j (Ray.logPath (around U 0) γ t)) + 0 := rfl
    have h2 : a.pos t = Complex.exp (deck j (Ray.logPath (around U 0) γ t)) := by
      rw [h1, add_zero]
    refine ⟨?_, h2.symm⟩
    rw [h2, N29_1.exp_deck, hexp t hlt]
    change _ = _ + (0 : ℂ)
    rw [add_zero]
  obtain ⟨d, hd, hI, hcont, -, -⟩ := ha
  have hsI : s ∈ a.I := hI ⟨by linarith, by linarith⟩
  have h1 : ∀ᶠ t in 𝓝 s, t ∈ Ioo (s - d) (s + d) ∧ a.pos t ∈ points O :=
    (show ∀ᶠ t in 𝓝 s, t ∈ Ioo (s - d) (s + d) from
      Ioo_mem_nhds (by linarith) (by linarith)).and
      ((hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually
        (O.isOpen.mem_nhds hsO))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
  rw [Real.ball_eq_Ioo] at hball
  have hJ : Ioo (s - δ) (s + δ) ⊆ a.I := fun t ht =>
    hI (Ioo_subset_Icc_self (hball ht).1)
  have hs : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  refine Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun t ht => ?_
  have hposc : ContinuousOn a.pos (Ioo (s - δ) (s + δ)) :=
    hcont.mono fun t ht => Ioo_subset_Icc_self (hball ht).1
  have hf : ContinuousOn (fun t => l.log (a.pos t)) (Ioo (s - δ) (s + δ)) :=
    hl.1.continuousOn.comp hposc fun t ht => (hball ht).2
  have hg : ContinuousOn (fun t => deck j (Ray.logPath (around U 0) γ t))
      (Ioo (s - δ) (s + δ)) :=
    (hc.mono fun t ht => hJ ht).add continuousOn_const
  have he : ∀ t ∈ Ioo (s - δ) (s + δ), Complex.exp (l.log (a.pos t))
      = Complex.exp (deck j (Ray.logPath (around U 0) γ t)) := by
    intro t ht
    rw [hl.2 _ (hball ht).2, hz, sub_zero, (hat t (hJ ht)).2]
  have hs0 : l.log (a.pos s) = deck j (Ray.logPath (around U 0) γ s) := by
    have h := hm
    change l.log (Ray.atPoint U l.z γ s) = deck j (Ray.logPath (around U l.z) γ s) at h
    rw [hz] at h
    rw [(hat s hsI).1]
    exact h
  have := log_unique isPreconnected_Ioo hf hg he hs hs0 ht
  change l.log (Ray.atPoint U l.z γ t) = deck j (Ray.logPath (around U l.z) γ t)
  rw [hz, ← (hat t (hJ ht)).1]
  exact this

/-- **28.2, copies.** -/
theorem copies {R : N27_5.Test} {p : Seed} (hp : p.good) (hk : p.q < 4) (hr : Sites p.q R)
    (ha : AllVisits p R) {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hF : RayFamily b p P (fun _ => 0) θ h γ)
    (O : Window) (l : Sheet) (ho : O ≤ b.U) (hz : l.z = 0) (hl : l.«over» O)
    (T : GatePair → Set HField) (ht : Typical p.q T)
    (hB : Banks p.q) (hOrd : Ordinary p.q T) :
    ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
      let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
      let d := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
      a.pairedAt d s t → a.pos s ∈ points O →
      l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
      N27_5.Copy p.q T (l.field O p (h x)) a d s t := by
  obtain ⟨hfits, hprob, hlaw, hsam, -⟩ := hF
  haveI := hprob
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  let v : Fin 2 → View Ω := fun i => ⟨b, p, l, θ i, h, fun x => γ x i⟩
  have hv : ∀ i, (v i).valid P p.q O := by
    intro i
    refine ⟨hp, rfl, hfits, hlaw, ?_, ho, hl⟩
    show RaySample b p P l.z (θ i) h (fun x => γ x i)
    rw [hz]
    exact hsam i
  obtain ⟨L, hLc, hL, hcov⟩ := twoDisks O
  let W : ℚ × ℚ × ℚ → Window := fun q =>
    win (ball (((q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I) (q.2.2 : ℝ))
  have hWp : ∀ q, points (W q)
      = ball (((q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I) (q.2.2 : ℝ) :=
    fun q => isOpen_ball.interior_eq
  have key : ∀ DU ∈ L, ∀ c : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) × ℤ × ℤ, ∀ᵐ x ∂P,
      0 < (c.1.2.2 : ℝ) → 0 < (c.2.1.2.2 : ℝ) → points (W c.1) ⊆ points DU.1 →
      points (W c.2.1) ⊆ points DU.1 → ∀ s t : ℝ,
        ((v 0).line x c.2.2.1).localArc s → ((v 1).line x c.2.2.2).localArc t →
        ((v 0).line x c.2.2.1).pos s = ((v 1).line x c.2.2.2).pos t →
        ((v 0).line x c.2.2.1).pos s ∈ points (W c.1) →
        ((v 1).line x c.2.2.2).pos t ∈ points (W c.2.1) →
        (∀ᶠ s' in 𝓝 s, l.marked b.U (γ x 0) s' c.2.2.1) →
        (∀ᶠ t' in 𝓝 t, l.marked b.U (γ x 1) t' c.2.2.2) →
        N27_5.Visible R (restrictField (W c.1) ((v 0).read O x)) ((v 0).line x c.2.2.1) s →
        N27_5.Visible R (restrictField (W c.2.1) ((v 0).read O x)) ((v 1).line x c.2.2.2) t →
        N27_5.Copy p.q T ((v 0).read O x) ((v 0).line x c.2.2.1) ((v 1).line x c.2.2.2) s t := by
    intro DU hDUL c
    by_cases hcond : 0 < (c.1.2.2 : ℝ) ∧ 0 < (c.2.1.2.2 : ℝ) ∧
        points (W c.1) ⊆ points DU.1 ∧ points (W c.2.1) ⊆ points DU.1
    swap
    · exact ae_of_all _ fun x h1 h2 h3 h4 => (hcond ⟨h1, h2, h3, h4⟩).elim
    obtain ⟨hr1, hr2, h1D, h2D⟩ := hcond
    obtain ⟨hD, hU, hDU, hUO, hDO⟩ := hL DU hDUL
    obtain ⟨q1, q2, m, n⟩ := c
    dsimp only at hr1 hr2 h1D h2D ⊢
    set D := DU.1 with hDdef
    set U := DU.2 with hUdef
    have hD1 : Disk (W q1) := ⟨_, _, hr1, hWp q1⟩
    have hD2 : Disk (W q2) := ⟨_, _, hr2, hWp q2⟩
    have hin : ∀ V : Window, points V ⊆ points D → insideCompactly V U := fun V hV =>
      ⟨hDU.1.of_isClosed_subset isClosed_closure (closure_mono hV),
        (closure_mono hV).trans hDU.2⟩
    have h1U := hin _ h1D
    have h2U := hin _ h2D
    have hUa : LQGMetric.ZBAdmissible U := by
      obtain ⟨w₀, ρ, -, hball⟩ := hU
      exact LQGMetric.zbAdmissible_of_isBounded
        (show Bornology.IsBounded (points U) by rw [hball]; exact Metric.isBounded_ball)
    haveI : IsProbabilityMeasure (diskLaw0 U) :=
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hUa (locallyIntegrableOn_const 0)
    have hsub : D ≤ U := fun w h => hDU.2 (subset_closure h)
    have h1sub : W q1 ≤ D := fun w hw => h1D hw
    have h2sub : W q2 ≤ D := fun w hw => h2D hw
    obtain ⟨-, -, hRa, hac, -⟩ := fixList hflow hr P hprob O D U hD hU hDU hUO (v 0) (hv 0) 0
    obtain ⟨wa, hwa, -, -, hlistA⟩ :=
      fixList hflow hr P hprob O (W q1) U hD1 hU h1U hUO (v 0) (hv 0) m
    obtain ⟨wb, hwb, -, -, hlistB⟩ :=
      fixList hflow hr P hprob O (W q2) U hD2 hU h2U hUO (v 1) (hv 1) n
    set z : List2 := ![wa, wb] with hzdef
    have hzd : ∀ i, denseList U (z i) := by
      intro i
      fin_cases i
      · exact hwa
      · exact hwb
    set θ' : Fin 2 → ℝ := ![(θ 0 * p.σ + (m : ℝ) * p.r) / chi p.q,
      (θ 1 * p.σ + (n : ℝ) * p.r) / chi p.q] with hθdef
    have hchi : chi p.q ≠ 0 := (chi_pos' hflow).ne'
    obtain ⟨μ, Q, he⟩ := drawRows hflow U hU z hzd θ'
    haveI : IsMarkovKernel Q := he.2.1
    obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ :=
      hitNear hflow hB P hprob hD1 hU h1U hUO (v 0) (hv 0) m he 0
    obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ :=
      hitNear hflow hB P hprob hD2 hU h2U hUO (v 1) (hv 1) n he 1
    let G : Fld U → Prop := fun f =>
      (∀ᵐ y ∂Q f, ReadAll p.q T D U z θ' f y ∧ (f, y) ∈ B₀ ∧ (f, y) ∈ B₁) ∧
      (∀ e : Passage, ContinuousOn e.pos e.I → -e.offset = θ' 0 * chi p.q →
        ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField (W q1) f) e s (z 0) →
          Appears (W q1) U (z 0) y 0 e s) ∧
      (∀ e : Passage, ContinuousOn e.pos e.I → -e.offset = θ' 1 * chi p.q →
        ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField (W q2) f) e s (z 1) →
          Appears (W q2) U (z 1) y 1 e s)
    have hG : ∀ᵐ f ∂diskLaw0 U, G f := by
      filter_upwards [allPairs hOrd hD hU hDU hzd he, hB₀, hB₁,
        realizeLists hflow hr hD1 hU h1U he 0, realizeLists hflow hr hD2 hU h2U he 1]
        with f f1 f2 f3 f4 f5
      exact ⟨f1.and (f2.and f3), f4, f5⟩
    have hext := extend_read (μ := diskLaw0 U) (P := P)
      (L := fun f : Fld U => restrictField D f) (IGBlueprint.Lib.N2_3R.measurable_restrictField hsub)
      hRa hac hG
    filter_upwards [hext, hA₀, hA₁, hlistA, hlistB] with x hx hx₀ hx₁ hla hlb
    intro _ _ _ _ s t hsa htb hmeet hpa hpb hmka hmkb hvisa hvisb
    obtain ⟨f, hfD, hGf⟩ := hx.exists
    have hf1 : restrictField (W q1) f = restrictField (W q1) ((v 0).read O x) := by
      rw [← N21_2.restrictField_trans h1sub hsub f, hfD,
        N21_2.restrictField_trans h1sub (show D ≤ O from fun w h => hDO.2 (subset_closure h))]
    have hf2 : restrictField (W q2) f = restrictField (W q2) ((v 0).read O x) := by
      rw [← N21_2.restrictField_trans h2sub hsub f, hfD,
        N21_2.restrictField_trans h2sub (show D ≤ O from fun w h => hDO.2 (subset_closure h))]
    have hoa : -((v 0).line x m).offset = θ' 0 * chi p.q := by
      change -(-θ 0 * p.σ - (m : ℝ) * p.r) =
        (θ 0 * p.σ + (m : ℝ) * p.r) / chi p.q * chi p.q
      rw [div_mul_cancel₀ _ hchi]
      ring
    have hob : -((v 1).line x n).offset = θ' 1 * chi p.q := by
      change -(-θ 1 * p.σ - (n : ℝ) * p.r) =
        (θ 1 * p.σ + (n : ℝ) * p.r) / chi p.q * chi p.q
      rw [div_mul_cancel₀ _ hchi]
      ring
    have hya := hGf.2.1 _ (h₀ x hx₀).1 hoa
    have hyb := hGf.2.2 _ (h₁ x hx₁).1 hob
    obtain ⟨y, ⟨hread, hy₀, hy₁⟩, hapa, hapb⟩ := (hGf.1.and (hya.and hyb)).exists
    have hla' : OnList R (restrictField (W q1) f) ((v 0).line x m) s (z 0) := by
      rw [hf1]
      exact hla s hvisa
    have hlb' : OnList R (restrictField (W q2) f) ((v 1).line x n) t (z 1) := by
      rw [hf2]
      exact hlb t hvisb
    obtain ⟨j, nn, w, hu1, hu2, hu3⟩ :=
      (h₀ x hx₀).2 f y hy₀ hf1 s hpa hmka (hapa s hla')
    obtain ⟨j', nn', w', hv1, hv2, hv3⟩ :=
      (h₁ x hx₁).2 f y hy₁ hf2 t hpb hmkb (hapb t hlb')
    have hfr : (auxRay p.q U z θ' y (0, j, nn)).freshAt
        (auxRay p.q U z θ' y (1, j', nn')) w w' :=
      ⟨hu1, hv1, by rw [hu2, hv2, hmeet]⟩
    have hrule := hread j nn j' nn' w w' hfr (by rw [hu2]; exact h1D hpa)
    rw [hfD] at hrule
    exact ⟨D, _, _, w, w', fun w h => hDO.2 (subset_closure h), hfr, hu3, hv3, hrule⟩
  have hkey : ∀ᵐ x ∂P, ∀ DU ∈ L, ∀ c : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) × ℤ × ℤ,
      0 < (c.1.2.2 : ℝ) → 0 < (c.2.1.2.2 : ℝ) → points (W c.1) ⊆ points DU.1 →
      points (W c.2.1) ⊆ points DU.1 → ∀ s t : ℝ,
        ((v 0).line x c.2.2.1).localArc s → ((v 1).line x c.2.2.2).localArc t →
        ((v 0).line x c.2.2.1).pos s = ((v 1).line x c.2.2.2).pos t →
        ((v 0).line x c.2.2.1).pos s ∈ points (W c.1) →
        ((v 1).line x c.2.2.2).pos t ∈ points (W c.2.1) →
        (∀ᶠ s' in 𝓝 s, l.marked b.U (γ x 0) s' c.2.2.1) →
        (∀ᶠ t' in 𝓝 t, l.marked b.U (γ x 1) t' c.2.2.2) →
        N27_5.Visible R (restrictField (W c.1) ((v 0).read O x)) ((v 0).line x c.2.2.1) s →
        N27_5.Visible R (restrictField (W c.2.1) ((v 0).read O x)) ((v 1).line x c.2.2.2) t →
        N27_5.Copy p.q T ((v 0).read O x) ((v 0).line x c.2.2.1) ((v 1).line x c.2.2.2) s t :=
    (ae_ball_iff hLc).2 fun DU hDU => ae_all_iff.2 (key DU hDU)
  filter_upwards [hkey,
    ha b P (θ 0) h (fun x => γ x 0) hfits hprob hlaw (hsam 0),
    ha b P (θ 1) h (fun x => γ x 1) hfits hprob hlaw (hsam 1),
    ae_line_facts hp hk hfits (hsam 0), ae_line_facts hp hk hfits (hsam 1)]
    with x hx hs0 hs1 hf0 hf1
  intro m n s t a d hpair hposO hma hmb
  obtain ⟨hsa, htb, hmeet⟩ := hpair
  have hlive : ∀ {e : Passage} {u : ℝ}, e.localArc u → u ∈ e.I := by
    intro e u he
    obtain ⟨dd, hdd, hI, -⟩ := he
    exact hI ⟨by linarith, by linarith⟩
  have hsl : Ray.live (around b.U 0) (γ x 0) s := hlive hsa
  have htl : Ray.live (around b.U 0) (γ x 1) t := hlive htb
  have hdO : d.pos t ∈ points O := hmeet ▸ hposO
  have hnear0 := marked_near (p := p) (θ := θ 0) hz hl hf0.1 hf0.2.1 hsa hposO hma
  have hnear1 := marked_near (p := p) (θ := θ 1) hz hl hf1.1 hf1.2.1 htb hdO hmb
  obtain ⟨DU, hDUL, hsD⟩ := hcov (a.pos s) hposO
  obtain ⟨-, -, -, -, hDO⟩ := hL DU hDUL
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 DU.1.isOpen (a.pos s) hsD
  -- the visible small disk of each passage
  have small : ∀ (γ₀ : Ray) (θ₀ : ℝ) (j : ℤ) (u : ℝ),
      Ray.atPoint b.U 0 γ₀ u = a.pos s →
      (Ray.live (around b.U 0) γ₀ u → Seen R p (h x) γ₀ θ₀ u) →
      Ray.live (around b.U 0) γ₀ u → l.marked b.U γ₀ u j →
      ∃ q : ℚ × ℚ × ℚ, 0 < (q.2.2 : ℝ) ∧ points (W q) ⊆ points DU.1 ∧
        a.pos s ∈ points (W q) ∧
        N27_5.Visible R (restrictField (W q) (l.field O p (h x)))
          (Passage.fromRay b.U 0 γ₀ p θ₀ j) u := by
    intro γ₀ θ₀ j u hat hseen hu hmk
    obtain ⟨D1, l1, ⟨qx, qy, qr, hqr, hD1p⟩, -, hmem, hD1b, hl1z, hl1o, hl1m, hvis⟩ :=
      hseen hu j ε hε
    rw [hat] at hmem hD1b
    have hD1 : D1 = W (qx, qy, qr) := by
      refine TopologicalSpace.Opens.ext ?_
      change points D1 = points (W (qx, qy, qr))
      rw [hD1p, hWp]
      norm_num
    have hD1D : points D1 ⊆ points DU.1 := hD1b.trans hball
    have hD1O : D1 ≤ O := fun w hw => hDO.2 (subset_closure (hD1D hw))
    have hlog : ∀ w ∈ points D1, l1.log w = l.log w := by
      intro w hw
      have hpc : IsPreconnected (points D1) := by
        rw [hD1p]; exact (convex_ball _ _).isPreconnected
      refine log_unique hpc hl1o.1.continuousOn (hl.1.continuousOn.mono fun w hw => hD1O hw)
        ?_ hmem ?_ hw
      · intro y hy
        rw [hl1o.2 y hy, hl.2 y (hD1O hy), hl1z, hz]
      · have e1 := hl1m
        have e2 := hmk
        change l1.log (Ray.atPoint b.U l1.z γ₀ u) = deck j (Ray.logPath (around b.U l1.z) γ₀ u)
          at e1
        change l.log (Ray.atPoint b.U l.z γ₀ u) = deck j (Ray.logPath (around b.U l.z) γ₀ u)
          at e2
        rw [hl1z, hat] at e1
        rw [hz, hat] at e2
        rw [e1, e2]
    have hfield : l1.field D1 p (h x) = restrictField D1 (l.field O p (h x)) := by
      rw [read_restrict l p hl ho hD1O (h x)]
      unfold Sheet.field
      congr 1
      have hc : ∀ (ll : Sheet), DifferentiableOn ℂ ll.log (points D1) →
          LocallyIntegrableOn (ll.insertion p) (points D1) := by
        intro ll hd
        refine ContinuousOn.locallyIntegrableOn ?_ D1.isOpen.measurableSet
        exact (continuousOn_const.mul
            (Complex.continuous_im.comp_continuousOn hd.continuousOn)).sub
          (continuousOn_const.mul
            (Complex.continuous_re.comp_continuousOn hd.continuousOn))
      refine N4_1.regular_congr (hc l1 hl1o.1) (hc l (hl.1.mono fun w hw => hD1O hw))
        fun w hw => ?_
      unfold Sheet.insertion
      rw [hlog w hw]
    refine ⟨(qx, qy, qr), by exact_mod_cast hqr, ?_, ?_, ?_⟩
    · rw [← hD1]; exact hD1D
    · rw [← hD1]; exact hmem
    · rw [← hD1, ← hfield]
      exact hvis
  have hata : Ray.atPoint b.U 0 (γ x 0) s = a.pos s := by
    have e : a.pos s = Complex.exp (deck m (Ray.logPath (around b.U 0) (γ x 0) s)) + 0 := rfl
    rw [e, N29_1.exp_deck, hf0.2.1 s hsl]
    rfl
  have hatd : Ray.atPoint b.U 0 (γ x 1) t = a.pos s := by
    have e : d.pos t = Complex.exp (deck n (Ray.logPath (around b.U 0) (γ x 1) t)) + 0 := rfl
    rw [hmeet, e, N29_1.exp_deck, hf1.2.1 t htl]
    rfl
  obtain ⟨q1, hq1, h1D, h1m, h1v⟩ := small (γ x 0) (θ 0) m s hata (fun hh => hs0 s hh) hsl hma
  obtain ⟨q2, hq2, h2D, h2m, h2v⟩ := small (γ x 1) (θ 1) n t hatd (fun hh => hs1 t hh) htl hmb
  have ea : (v 0).line x m = a := by
    show Passage.fromRay b.U l.z (γ x 0) p (θ 0) m = _
    rw [hz]
  have ed : (v 1).line x n = d := by
    show Passage.fromRay b.U l.z (γ x 1) p (θ 1) n = _
    rw [hz]
  have := hx DU hDUL (q1, q2, m, n) hq1 hq2 h1D h2D s t
  dsimp only at this
  rw [ea, ed] at this
  exact this hsa htb hmeet h1m (hmeet ▸ h2m) hnear0 hnear1 h1v h2v

end IGBlueprint.Lib.N28_2
