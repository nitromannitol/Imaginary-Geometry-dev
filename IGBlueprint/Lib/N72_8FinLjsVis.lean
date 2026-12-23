import IGBlueprint.Lib.N72_8FinLjpVis

/-!
# Node 72.8, `LandJoinR`: the old sides are clear walks whose last turn is held for ever

ADAPTED COPY of `N72_8FinLjpVis` (U7FC): the same clear walks with charts in a countable set, and in addition the plan is visible: it is the plan of the first `n` turns and one turn
which is held for ever.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate NNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests Full SecantLift exists_sm sec_same Calibrated passageField DenseB late_tail rec_old pole_sec)
open IGBlueprint.Lib.N72_3Fin (Fit T Good LiftAt)
open Ljp (pic_list)

/-- `Clear` with the plan visible and with the chart in the set `F`; the chart is one to one on the closed half-plane and the walk is simple. -/
def WClear (F : Set SphereMap) (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    (f ∈ F ∧ ContinuousOn f (closure half) ∧ InjOn f (closure half) ∧ (Outward.result (dual p.K) b u G).state.past.Simple ∧
      (Outward.result (dual p.K) b u G).state.past.trace ⊆ closure half ∧ (Outward.result (dual p.K) b u G).state.past.finish = pole) ∧
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    (∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧ (∃ θ' s', u = u.take n ++ [foreverTurn θ' s']) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

section Band

open IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N72_7Fin (exists_amb clear_clause)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

/-- **The sides are clear walks between any two of their inner points.** (ADAPTED COPY of `clear_all`: the chart is visible.) -/
theorem clear_w {F : Set SphereMap} (hF0 : fc (el e l n) d.x ∈ F) (h : N72_5Fin.Pic p S x t e l M c n a b g d σ) (s : Side) {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo r 1) :
    WClear F p S x (s.θ+π) (upW p e l M c n g d s) r r' := by
  have hF := h.frm
  have hs := hF.slt
  have hd := h.chd
  have hK : 4 < p.K := hF.good.1
  set v := vw p e l M c n with hv
  obtain ⟨A, hA, hA1, hA2, hA3⟩ := hs.exists_turn
  obtain ⟨q₀, γ, hT, e1, e2⟩ := h.side s
  have hst := h.stay s hT.mem e2
  have hleg : N72_2Fin.Ch.Leg d v := ⟨hF.legal, hd.e⟩
  have hhalf : halfChord (lc d p.K v g s) := ⟨hd.beg s, hd.fin s, hd.sub s⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Icc q₀ 1, γ q = r := by
    have := intermediate_value_Icc hT.mem.2.le hT.cont
    rw [hT.zero, hT.one] at this
    exact this ⟨hr.1.le, hr.2.le⟩
  have hq1 : q < 1 := hq.2.lt_of_ne fun h1 => by rw [h1, hT.one] at hr; exact lt_irrefl _ hr.2
  obtain ⟨w, hwI, rfl⟩ : ∃ w ∈ Icc q₀ 1, γ w = r' := by
    have := intermediate_value_Icc hT.mem.2.le hT.cont
    rw [hT.zero, hT.one] at this
    exact this ⟨(hr.1.trans hr'.1).le, hr'.2.le⟩
  have hw : q < w ∧ w < 1 := ⟨(hT.mono.lt_iff_lt hq hwI).1 hr'.1, hwI.2.lt_of_ne fun h1 => by rw [h1, hT.one] at hr'; exact lt_irrefl _ hr'.2⟩
  obtain ⟨O, hO, hO1, hO2⟩ := exists_amb n d.x
  have hn := (rn_mem n).2
  refine ⟨Lc (el e l n) '' half, fc (el e l n) d.x, fun y => A (zt d.x y, zt d.x y), bs d p.K v, N72_5Fin.lp d s, O, Vw n d.x, slitField d p.K g,
    ⟨hF0, hs.fc_cont d.x, hs.fc_inj d.x, hd.smp s, hd.sub s, hd.fin s⟩,
    hs.fc_chart d.x, image_subset_iff.2 hs.mapsO, hs.cone_inj.mono (image_mono subset_closure), hs.fc_lift d.x hA hA1, bs_valid d p.K v,
    lp_valid hd.val s, lp_permits hK hleg hd.val s, fun y hy u hf _ => ?_, fun y u hf hm => (hF.hgt hd.e hf).1 hm, clear_clause hF d.x hO2, hO, hO1, hd.tst s,
    h.field_eq hA hA1 hA3, d.plan.length, by simp [N72_5Fin.lp], fun i hi => ?_, ⟨s.θ, s, by unfold N72_5Fin.lp; rw [List.take_left]⟩, ?_⟩
  · obtain ⟨k1, k2⟩ := (hF.hgt hd.e hf).2 hy
    obtain ⟨k3, k4⟩ := Slt.fc_edge d.x hA hA3 k1
    refine ⟨k4, ?_⟩
    rw [k2]
    show _ = _ - _ * A (zt d.x y, zt d.x y)
    rw [k3]; ring
  · have h3 : i = foreverTurn s.θ s := by
      unfold N72_5Fin.lp at hi; rw [List.drop_left] at hi; exact List.mem_singleton.1 hi
    rw [h3]; show s.θ = s.θ + π - π; ring
  · have h3 : (N72_5Fin.lp d s).take d.plan.length = d.plan := by unfold N72_5Fin.lp; exact List.take_left
    simp only [h3]
    refine ⟨q₀, ⟨hT.mem.1, hT.mem.2.le⟩, q, hq, w, ⟨hw.1.le, hw.2.le⟩, e1, ?_, (hT.part q hq w ⟨hw.1.le, hw.2.le⟩).symm, ?_⟩
    · show ((lc d p.K v g s).part q w).trace ⊆ O
      rw [N15_1.trace_part _ (hT.mem.1.trans hq.1) hw.1.le hw.2.le]
      rintro _ ⟨o, ho, rfl⟩
      exact (hO2 _ (hd.sub s ⟨o, ⟨(hT.mem.1.trans hq.1).trans ho.1, ho.2.trans hw.2.le⟩, rfl⟩)).2
        ((hst o ⟨hq.1.trans ho.1, ho.2.trans hw.2.le⟩).trans (by linarith))
    · exact secants hs (hd.smp s) hhalf hT (fun o ho => (hst o ho).trans (rn_mem n).2) hA hA1 hA2 q ⟨hq.1, hq1⟩ w ⟨hw.1, hw.2.le⟩

end Band

/-- **Clear walks between any two points pass to a curve with the same tail.** (ADAPTED COPY of `tail_all`: the chart is visible.) -/
theorem tail_w {F : Set SphereMap} {p : ConeProfile} {S : WalkTests} {x : DiskPair} {θ : ℝ} {A B : Curve} (hAs : A.Simple) (hBs : B.Simple) (hAs' : ∃ α, SecantLift A α)
    (hA1 : A.finish = pole) (hB1 : B.finish = pole) {c a : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (e : A.part c 1 = B.part a 1)
    {t v : ℝ} (ht : t ∈ Ioo c 1) (hv' : v ∈ Ioo t 1) (H : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo r 1, WClear F p S x θ B r b) : WClear F p S x θ A t v := by
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.lt_of_ne fun h1 => by
    rw [h1] at e
    have h2 : A.run c = B.run 1 := by rw [← N60_4Fin.part_start A c 1, e, N60_4Fin.part_start]
    exact hc.2.ne (hAs ⟨hc.1, hc.2.le⟩ i1 (h2.trans (hB1.trans hA1.symm)))⟩
  obtain ⟨κ, h⟩ := exists_sm hc ha1 (fun h1 => one_ne_zero (hAs i1 i0 h1)) (fun h1 => one_ne_zero (hBs i1 i0 h1)) e
  have hcI : c ∈ Icc c 1 := ⟨le_rfl, hc.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
  have htI : t ∈ Icc c 1 := ⟨ht.1.le, ht.2.le⟩
  have hkt : κ t ∈ Ioo a 1 := ⟨by rw [← h.zero]; exact h.mono hcI htI ht.1, by rw [← h.one]; exact h.mono htI h1I ht.2⟩
  have htv : t < v := hv'.1
  have hv1 : v < 1 := hv'.2
  have hv : v ∈ Icc c 1 := ⟨(ht.1.trans htv).le, hv1.le⟩
  have hb : κ v ∈ Ioo (κ t) 1 := ⟨h.mono htI hv htv, by rw [← h.one]; exact h.mono hv h1I hv1⟩
  have hP := H (κ t) ⟨ha1.1.trans_lt hkt.1, hkt.2⟩ (κ v) hb
  obtain ⟨U, f, a', b', u, O, V, G, pp, p1, p2, p3, p4, p5, p6, p7, p8, p9, p0, p10, p11, p12, p13, n, p14, p15, pz, q₀, p16, q, p17, w, p18, p19, p20, p21, α, β, s1, s2, z, hz, o₀, ho₀, s3, s4⟩ := hP
  refine ⟨U, f, a', b', u, O, V, G, pp, p1, p2, p3, p4, p5, p6, p7, p8, p9, p0, p10, p11, p12, p13, n, p14, p15, pz, q₀, p16, q, p17, w, p18, p19, p20,
    p21.trans (h.part t htI v ⟨htv.le, hv1.le⟩), ?_⟩
  obtain ⟨α', s1'⟩ := hAs'
  have hsame := sec_same hc ha1 h hA1 hB1 s1' s1
  obtain ⟨z', hz', rfl⟩ := h.surj (show z ∈ Icc a 1 from ⟨(hkt.1.trans hz.1).le, (hz.2.trans hb.2).le⟩)
  have m1 : t < z' := (h.mono.lt_iff_lt htI hz').1 hz.1
  have m2 : z' < v := (h.mono.lt_iff_lt hz' hv).1 hz.2
  refine ⟨α', β, s1', s2, z', ⟨m1, m2⟩, o₀, ho₀, s3.trans (h.run z' hz'), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, s5⟩ := s4 ε hε
  have hkc : ContinuousAt κ z' := h.cont.continuousAt (Icc_mem_nhds (ht.1.trans m1) (m2.trans hv1))
  obtain ⟨δ₁, hδ₁, s6⟩ := Metric.continuousAt_iff.1 hkc δ hδ
  obtain ⟨δ₂, hδ₂, s7⟩ := Metric.isOpen_iff.1 isOpen_Ioo z' (show z' ∈ Ioo c 1 from ⟨ht.1.trans m1, m2.trans hv1⟩)
  refine ⟨min δ (min δ₁ δ₂), by positivity, fun s hs s' hs' o ho o' ho' e1 e2 y hy hyd => ?_⟩
  have k0 := min_le_left δ (min δ₁ δ₂)
  have k1 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_left _ _)
  have k2 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_right _ _)
  set η := min δ (min δ₁ δ₂)
  have hs2 : s' ∈ Ioo (z' - η) (z' + η) := ⟨hs.1.trans hs'.1, hs'.2⟩
  have near : ∀ {r}, r ∈ Ioo (z' - η) (z' + η) → r ∈ Ioo c 1 ∧ κ r ∈ Ioo (κ z' - δ) (κ z' + δ) := fun {r} hr => by
    have h1 : dist r z' < η := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    refine ⟨s7 (h1.trans_le k2), ?_⟩
    have h2 := s6 (h1.trans_le k1)
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  obtain ⟨n1, n2⟩ := near hs
  obtain ⟨n3, n4⟩ := near hs2
  have i3 : s ∈ Icc c 1 := ⟨n1.1.le, n1.2.le⟩
  have i4 : s' ∈ Icc c 1 := ⟨n3.1.le, n3.2.le⟩
  rw [hsame s s' n1.1.le hs'.1 n3.2]
  exact s5 _ n2 _ ⟨h.mono i3 i4 hs'.1, n4.2⟩ o ⟨by linarith [ho.1], by linarith [ho.2]⟩ o' ⟨ho'.1, by linarith [ho'.2]⟩ (e1.trans (h.run s i3).symm) (e2.trans (h.run s' i4).symm) y hy (hyd.trans_le k0)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- `LateF` with the charts in `F`. -/
def LateW (F : Set SphereMap) (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ T p x.1 → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt x.1 v X ∧ W.encloses X ∧
    ∀ i : Side, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo r 1, WClear F p S x (i.θ+π) (W i) r b

/-- **The old sides** are clear walks between any two of their points. (ADAPTED COPY of `old_all`.) -/
theorem old_w {F : Set SphereMap} (h : Good p x.1) (hd : d.record p x) (hL : LateW F p S x) (s : Side) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℝ) (hv' : v ∈ Ioo t 1) :
    WClear F p S x (s.θ+π) (d.old s) t v := by
  obtain ⟨hZ, hZf⟩ := rec_old h hd
  have hl := h.old_lift
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2, -⟩ := hL a b hab hb
    exact ⟨v, hv, X, W, h1, h2⟩
  have hθ : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  obtain ⟨t₀, ht₀, h1⟩ := late_tail h hB hZ s hθ
  obtain ⟨w, hw, X, W, hX, hW, hC⟩ := hL t₀ _ ht₀ le_rfl
  obtain ⟨a, ha, e⟩ := h1 w hw X W hX hW
  have hc : (d.old s).trace ⊆ closure half := fun y hy => hZ.2.2.1 (Or.inr (N57_2Fin.rim_of hy))
  have h0 : (d.old s).start ≠ pt 0 := by
    rw [(hZ.1.1 s).2.1]
    exact fun e1 => hl.zero (e1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hf := (hZ.1.1 s).2.2.trans hl.start
  exact tail_w (hZ.1.1 s).1 (hW.1.1 s).1 (pole_sec (hZ.1.1 s).1 hc hf h0) hf ((hW.1.1 s).2.2.trans hX.start) ⟨hθ.1.le, hθ.2⟩ ha e.symm
    ⟨by linarith [ht.1], ht.2⟩ hv' (hC s)

/-- **One countable set of charts for the old sides**, for all full families of tests. -/
theorem old_listw (h42 : N72_2Fin.Open42_2L) (hp : Fit p) : ∃ F : Set SphereMap, F.Countable ∧ ∀ S : WalkTests, Full (dual p.K) S →
    ∀ᵐ x ∂markedLaw p, Good p x.1 → ∀ d : IGBlueprint.ConeCollision, d.record p x → ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo t 1,
      WClear F p S x (s.θ+π) (d.old s) t v := by
  obtain ⟨F, hF, h⟩ := pic_list h42 hp.1 (N72_3Fin.low hp)
  refine ⟨F, hF, fun S hS => ?_⟩
  filter_upwards [h S hS] with x hx hg d hd s
  refine old_w hg hd (fun s t hst ht => ?_) s
  obtain ⟨v, hv, e, l, M, c, n, a, b, g, d', σ, h1, h2⟩ := hx s t hst fun q hq => before ht hq
  exact ⟨v, hv, _, _, h1.liftAt, h1.enc, fun i r hr b hb => clear_w h2 h1 i hr hb⟩

end IGBlueprint.Lib.N72_8Fin.Ljs
