import IGBlueprint.Lib.N72_8FinTlgRun
import IGBlueprint.Lib.N72_8FinRidMee

/-!
# Node 72.8, `Tsn.LocalGo`: one more step at a point over the half-plane

`link_core`: two samples whose strands run along each other through a chart about an interior point are linked (`Rid.Link`). `inner_go`: they go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N72_8Fin.Rid (tr_cont tr_inj Good Link hul hul_mono trace_hul hull_back rst_inj exists_disc ball_pts ball_le ball_up)

variable {C : Set Sample} {k : ℝ} {w v : Word} {X Y : Stage} {g h : HField} {Φ : ℂ → ℂ} {α : ℂ → ℝ} {W : Set ℂ} {μ : ℝ → ℝ} {a s₁ : ℝ}

/-- **Two strands which run along each other about an interior point are linked.** -/
theorem link_core (hX : Smp C k w X g) (hY : Smp C k v Y h) (R : Runs Φ W X Y μ a s₁) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (up : ball (tr X s₁) δ₀ ⊆ H)
    (hd : DifferentiableOn ℂ Φ (ball (tr X s₁) δ₀)) (hi : InjOn Φ (ball (tr X s₁) δ₀)) (hm : MapsTo Φ (ball (tr X s₁) δ₀) H) (hl : Lift (ball (tr X s₁) δ₀) Φ α)
    (hf : restrictField (win (ball (tr X s₁) δ₀)) g = coordField (win (ball (tr X s₁) δ₀)) Φ α (chi k) h) (hin : ∀ s ∈ Icc a s₁, tr X s ∈ ball (tr X s₁) δ₀) :
    ∃ s₀ δ, Link C k w v X Y g h Φ α s₀ s₁ δ μ ∧ δ ≤ δ₀ := by
  have rX := hX.base.reg
  have rY := hY.base.reg
  have h0a := R.low
  have k1 := R.cont
  have k2 := R.mono
  have ma : a ∈ Icc a s₁ := ⟨le_rfl, R.lt.le⟩
  have mb : s₁ ∈ Icc a s₁ := ⟨R.lt.le, le_rfl⟩
  have k4 : ∀ s ∈ Icc a s₁, μ s ∈ Icc (μ a) (μ s₁) ∧ tr X s ∈ ball (tr X s₁) δ₀ ∧ tr Y (μ s) = Φ (tr X s) := fun s hs =>
    ⟨⟨k2.monotoneOn ma hs hs.1, k2.monotoneOn hs mb hs.2⟩, hin s hs, (R.run s hs).2⟩
  have tn : ∀ q : ℝ≥0, tr X q = X.η q := fun q => by show X.η (q : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have tn' : ∀ q : ℝ≥0, tr Y q = Y.η q := fun q => by show Y.η (q : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have lX : ∀ s ∈ Icc a s₁, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := fun s hs => (ENNReal.ofReal_le_ofReal hs.2).trans_lt R.high
  have lY : ∀ s ≤ μ s₁, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < Y.life := fun s hs => (ENNReal.ofReal_le_ofReal hs).trans_lt R.high'
  have uX : ∀ s ∈ Icc a s₁, tr X s ∈ H := fun s hs => up (hin s hs)
  have back : ∀ s ∈ Icc a s₁, ∀ s' ∈ Icc a s₁, s ≤ s' → ∀ q ∈ Icc (μ s) (μ s'), ∃ o ∈ Icc s s', μ o = q := fun s hs s' hs' hss q hq =>
    intermediate_value_Icc hss (k1.mono (Icc_subset_Icc hs.1 hs'.2)) hq
  have uY : ∀ s ∈ Icc (μ a) (μ s₁), tr Y s ∈ H := fun s hs => by
    obtain ⟨o, ho, e⟩ := back a ma s₁ mb R.lt.le s hs
    rw [← e, (k4 o ho).2.2]; exact hm (k4 o ho).2.1
  have gX : ∀ᵐ s : ℝ, s ∈ Ioo a s₁ → Good C k w X g s.toNNReal := by
    filter_upwards [hX.ae] with s hs h1
    exact hs (Real.toNNReal_pos.2 (h0a.trans h1.1)) (lX s (Ioo_subset_Icc_self h1))
  have gY' : ∀ᵐ s : ℝ, s ∈ Ioo (μ a) (μ s₁) → Good C k v Y h s.toNNReal := by
    filter_upwards [hY.ae] with s hs h1
    exact hs (Real.toNNReal_pos.2 (R.low'.trans h1.1)) (lY s h1.2.le)
  -- good times
  obtain ⟨r₀, hr₀, R₀⟩ := Rid.exists_ae (c := a) (d := s₁) gX R.lt le_rfl le_rfl
  have mr : r₀ ∈ Icc a s₁ := Ioo_subset_Icc_self hr₀
  obtain ⟨e₀, he₀, S₀⟩ := Rid.exists_ae (c := μ r₀) (d := μ s₁) gY' (k2 mr mb hr₀.2) (k4 r₀ mr).1.1 le_rfl
  have h0r : 0 < r₀ := h0a.trans hr₀.1
  have h0e : 0 < e₀ := R.low'.trans ((k4 r₀ mr).1.1.trans_lt he₀.1)
  obtain ⟨δ₁, hδ₁, -, q2⟩ := exists_disc R₀.1 ((Real.toNNReal_lt_toNNReal_iff (h0r.trans hr₀.2)).2 hr₀.2) (lX _ mb) (uX _ mb)
  obtain ⟨δ₂, hδ₂, -, q4⟩ := exists_disc S₀.1 ((Real.toNNReal_lt_toNNReal_iff (h0e.trans he₀.2)).2 he₀.2) (lY _ le_rfl) (uY _ (k4 s₁ mb).1)
  have cΨ : ContinuousAt Φ (tr X s₁) := (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).continuousAt
  obtain ⟨δ₃, hδ₃, q5⟩ := Metric.eventually_nhds_iff_ball.1 (cΨ.eventually (isOpen_ball.mem_nhds (show Φ (tr X s₁) ∈ ball (tr Y (μ s₁)) δ₂ by
    rw [← (k4 s₁ mb).2.2]; exact mem_ball_self hδ₂)))
  set δ := min δ₀ (min δ₁ δ₃) with hδd
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₃)
  have b0 : ball (tr X s₁) δ ⊆ ball (tr X s₁) δ₀ := ball_subset_ball (min_le_left _ _)
  have b1 : ball (tr X s₁) δ ⊆ ball (tr X s₁) δ₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : ball (tr X s₁) δ ⊆ ball (tr X s₁) δ₃ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  -- the start
  have e1 : ∀ᶠ s in 𝓝[Icc a s₁] s₁, e₀ < μ s ∧ tr X s ∈ ball (tr X s₁) δ ∧ r₀ < s := by
    filter_upwards [(k1 _ mb).eventually (lt_mem_nhds he₀.2), nhdsWithin_le_nhds ((tr_cont rX).continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))),
      nhdsWithin_le_nhds (lt_mem_nhds hr₀.2)] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨d, hd0, e2⟩ := Metric.mem_nhdsWithin_iff.1 e1
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ Ioo (max a (s₁ - d)) s₁ := exists_between (max_lt R.lt (by linarith))
  have hs0a : a < s₀ := (le_max_left _ _).trans_lt hs₀.1
  have hI : Icc s₀ s₁ ⊆ Icc a s₁ := Icc_subset_Icc hs0a.le le_rfl
  have e3 : ∀ s ∈ Icc s₀ s₁, e₀ < μ s ∧ tr X s ∈ ball (tr X s₁) δ ∧ r₀ < s := fun s hs => e2 ⟨by
    rw [Real.ball_eq_Ioo]; exact ⟨((le_max_right _ _).trans_lt hs₀.1).trans_le hs.1, by linarith [hs.2]⟩, hI hs⟩
  have m0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs₀.2.le⟩
  -- the strands are in their hulls
  have tX : ∀ q ∈ Icc a s₁, ∀ s ∈ Icc a s₁, q ≤ s → tr X q ∈ hul X s.toNNReal := fun q hq s hs hqs =>
    trace_hul rX.gen (lX s hs) (Real.toNNReal_le_toNNReal hqs) (uX q hq)
  have tY : ∀ q ∈ Icc (μ a) (μ s₁), ∀ s ≤ μ s₁, q ≤ s → tr Y q ∈ hul Y s.toNNReal := fun q hq s hs hqs =>
    trace_hul rY.gen (lY s hs) (Real.toNNReal_le_toNNReal hqs) (uY q hq)
  have gY : ∀ s ≤ μ s₁, e₀ ≤ s → ∀ z ∈ hul Y s.toNNReal, z ∉ hul Y e₀.toNNReal → ∃ q ∈ Ioc e₀ s, z = tr Y q := fun s hs hes z hz hn => by
    obtain ⟨q, hq, e⟩ := hull_back S₀.1 (rst_inj rY S₀.1) (Real.toNNReal_le_toNNReal hes) (lY s hs) (fun q hq => by
      rw [← tn' q]
      exact uY q ⟨by have := Real.toNNReal_lt_iff_lt_coe h0e.le |>.1 hq.1; linarith [(k4 r₀ mr).1.1, he₀.1], (Real.le_toNNReal_iff_coe_le (h0e.le.trans hes)).1 hq.2 |>.trans hs⟩) hz hn
    exact ⟨q, ⟨(Real.toNNReal_lt_iff_lt_coe h0e.le).1 hq.1, (Real.le_toNNReal_iff_coe_le (h0e.le.trans hes)).1 hq.2⟩, by rw [e, tn' q]⟩
  refine ⟨s₀, δ, ⟨rX, rY, h0a.trans hs0a, hs₀.2, R.high, R.low'.trans_le (k4 s₀ (hI m0)).1.1, R.high', ?_, ?_, hδ, b0.trans up,
    hd.mono b0, hi.mono b0, fun z hz => hm (b0 hz), ⟨hl.1.mono b0, fun z hz => hl.2 z (b0 hz)⟩, ?_, k1.mono hI, k2.mono hI, fun s hs => ⟨(e3 s hs).2.1, (k4 s (hI hs)).2.2⟩, ?_, ?_⟩,
    min_le_left _ _⟩
  · filter_upwards [gX] with s hs hs'
    exact hs ⟨hs0a.trans hs'.1, hs'.2⟩
  · filter_upwards [gY'] with s hs hs'
    exact hs ⟨(k4 s₀ (hI m0)).1.1.trans_lt hs'.1, hs'.2⟩
  · have := congrArg (restrictField (win (ball (tr X s₁) δ))) hf
    rw [N21_2.restrictField_trans (ball_le b0) (ball_up up) g] at this
    rw [this]
    exact N21_2.restrictField_pullAdd (ball_le b0) (by rw [ball_pts]; exact hd) (by rw [ball_pts]; exact hi) (by rw [ball_pts]; exact hm)
      (by rw [ball_pts]; exact continuousOn_const.mul hl.1) h
  · intro s hs z hz
    have hs' := hI hs
    constructor
    · intro hz'
      obtain ⟨q, hq, e⟩ := hull_back R₀.1 (rst_inj rX R₀.1) (Real.toNNReal_le_toNNReal (e3 s hs).2.2.le) (lX s hs') (fun q hq => by
        rw [← tn q]
        exact uX q ⟨by have := Real.toNNReal_lt_iff_lt_coe h0r.le |>.1 hq.1; linarith [hr₀.1], ((Real.le_toNNReal_iff_coe_le (h0a.le.trans hs'.1)).1 hq.2).trans hs'.2⟩) hz' (disjoint_left.1 q2 (b1 hz))
      have h1 := (Real.toNNReal_lt_iff_lt_coe h0r.le).1 hq.1
      have h2 := (Real.le_toNNReal_iff_coe_le (h0a.le.trans hs'.1)).1 hq.2
      have h3 : (q : ℝ) ∈ Icc a s₁ := ⟨by linarith [hr₀.1], h2.trans hs'.2⟩
      rw [e, ← tn q, ← (k4 q h3).2.2]
      exact tY _ (k4 q h3).1 _ (k4 s hs').1.2 (k2.monotoneOn h3 hs' h2)
    · intro hz'
      obtain ⟨q, hq, e⟩ := gY _ (k4 s hs').1.2 (e3 s hs).1.le _ hz' (disjoint_left.1 q4 (q5 z (b3 hz)))
      obtain ⟨o, ho, h1⟩ := back r₀ mr s hs' (e3 s hs).2.2.le q ⟨he₀.1.le.trans hq.1.le, hq.2⟩
      have h2 : o ∈ Icc a s₁ := ⟨mr.1.trans ho.1, ho.2.trans hs'.2⟩
      rw [← h1, (k4 o h2).2.2] at e
      rw [hi (b0 hz) (k4 o h2).2.1 e]
      exact tX o h2 s hs' ho.2
  · intro s hs s' hs' hss z hz hn
    obtain ⟨q, hq, e⟩ := gY _ (k4 s' (hI hs')).1.2 (e3 s' hs').1.le z hz fun h1 => hn (hul_mono (Real.toNNReal_le_toNNReal (e3 s hs).1.le) h1)
    have h1 : μ s < q := by
      by_contra hc
      refine hn ?_
      rw [e]
      exact tY q ⟨by linarith [(k4 r₀ mr).1.1, he₀.1, hq.1], hq.2.trans (k4 s' (hI hs')).1.2⟩ _ (k4 s (hI hs)).1.2 (not_lt.1 hc)
    obtain ⟨o, ho, h2⟩ := back s (hI hs) s' (hI hs') hss q ⟨h1.le, hq.2⟩
    exact ⟨o, ⟨lt_of_le_of_ne ho.1 fun e' => h1.ne (by rw [← h2, ← e']), ho.2⟩, by rw [h2, e]⟩

/-- **At a point over the half-plane the two samples go on together.** -/
theorem inner_go (hR : Rigid k C) (hC : ∀ p ∈ C, Reads k p.1 p.2.2) (hX : Smp C k w X g) (hY : Smp C k v Y h) {V : Set ℂ} (R : Runs Φ V X Y μ a s₁) (hW : IsOpen W) (hWV : W ⊆ V)
    (up : W ⊆ H) (hd : DifferentiableOn ℂ Φ W) (hi : InjOn Φ W) (hm : MapsTo Φ W H) (hl : Lift W Φ α)
    (hf : restrictField (win W) g = coordField (win W) Φ α (chi k) h) (hin : tr X s₁ ∈ W) : Go Φ V X Y s₁ (μ s₁) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hW _ hin
  have mb : s₁ ∈ Icc a s₁ := ⟨R.lt.le, le_rfl⟩
  obtain ⟨d, hd0, e⟩ := Metric.eventually_nhds_iff_ball.1 ((tr_cont hX.base.reg).continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ : tr X s₁ ∈ ball (tr X s₁) δ)))
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt R.lt (show s₁ - d < s₁ by linarith))
  have R' := R.later (b := b) ⟨(le_max_left _ _).trans hb1.le, hb2⟩
  have hp : points (win W) = W := hW.interior_eq
  have hle : win (ball (tr X s₁) δ) ≤ win W := by show points _ ⊆ points _; rw [ball_pts, hp]; exact hb
  have hf' : restrictField (win (ball (tr X s₁) δ)) g = coordField (win (ball (tr X s₁) δ)) Φ α (chi k) h := by
    have := congrArg (restrictField (win (ball (tr X s₁) δ))) hf
    rw [N21_2.restrictField_trans hle (by show points _ ⊆ points hWin; rw [hp]; exact up) g] at this
    rw [this]
    exact N21_2.restrictField_pullAdd hle (by rw [hp]; exact hd) (by rw [hp]; exact hi) (by rw [hp]; exact hm) (by rw [hp]; exact continuousOn_const.mul hl.1) h
  obtain ⟨s₀, δ', L, hle'⟩ := link_core hX hY R' hδ (hb.trans up) (hd.mono hb) (hi.mono hb) (hm.mono hb Subset.rfl) ⟨hl.1.mono hb, fun z hz => hl.2 z (hb hz)⟩ hf'
    fun s hs => e s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1, le_max_right a (s₁ - d)], by linarith [hs.2]⟩)
  obtain ⟨b', hb', q, q', c1, m1, z1, c2, m2, z2, hr⟩ := L.next hR hC hY.base.ready
  exact ⟨b', hb', q, q', c1, m1, z1, c2, m2, z2, fun u hu => ⟨hWV (hb (ball_subset_ball hle' (hr u hu).1)), (hr u hu).2⟩⟩

end IGBlueprint.Lib.N72_8Fin.Tlg
