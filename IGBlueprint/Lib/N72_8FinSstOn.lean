import IGBlueprint.Lib.N72_8FinSstLoc
import IGBlueprint.Lib.N72_8FinLstOn

/-!
# Node 72.8, `StartStage`: the stage runs through the start of the lap

`stage_at`: one pair, one chart of `Near`, one stage whose path has the walk of 72.7 (`Thr`), and the old side on the diameter (`Rim`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good shape banks T)
open IGBlueprint.Lib.N72_5Fin (WalkTests mE passageField)
open IGBlueprint.Lib.N72_7Fin (seam Cur Near cap)
open Goi (plane)
open QuantumZipper (H Hbar)

/-- The inverse of a strict clock. -/
theorem inv_mono {κ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn κ (Icc a b)) (hs : StrictMonoOn κ (Icc a b)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc (κ a) (κ b)) ∧ StrictMonoOn σ (Icc (κ a) (κ b)) ∧ MapsTo σ (Icc (κ a) (κ b)) (Icc a b) ∧
      (∀ v ∈ Icc (κ a) (κ b), κ (σ v) = v) ∧ ∀ o ∈ Icc a b, σ (κ o) = o := by
  have h1 : Icc (κ a) (κ b) ⊆ κ '' Icc a b := intermediate_value_Icc hab hc
  have h2 : ∀ v ∈ Icc (κ a) (κ b), Function.invFunOn κ (Icc a b) v ∈ Icc a b ∧ κ (Function.invFunOn κ (Icc a b) v) = v := fun v hv =>
    ⟨Function.invFunOn_mem (h1 hv), Function.invFunOn_eq (h1 hv)⟩
  refine ⟨Function.invFunOn κ (Icc a b), ContinuousOn.mono ?_ h1, fun v hv w hw hvw => ?_, fun v hv => (h2 v hv).1, fun v hv => (h2 v hv).2, fun o ho => ?_⟩
  · rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨κ '' (C ∩ Icc a b), ((isCompact_Icc.inter_left hC).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
    have e : ∀ {o}, o ∈ Icc a b → Function.invFunOn κ (Icc a b) (κ o) = o := fun ho =>
      hs.injOn (Function.invFunOn_mem ⟨_, ho, rfl⟩) ho (Function.invFunOn_eq ⟨_, ho, rfl⟩)
    ext w
    constructor
    · rintro ⟨h3, o, ho, rfl⟩
      exact ⟨⟨o, ⟨by rw [mem_preimage, e ho] at h3; exact h3, ho⟩, rfl⟩, o, ho, rfl⟩
    · rintro ⟨⟨o, ⟨h3, ho⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, e ho]; exact h3, o, ho, rfl⟩
  · refine (hs.lt_iff_lt (h2 v hv).1 (h2 w hw).1).1 ?_
    rwa [(h2 v hv).2, (h2 w hw).2]
  · have h3 : κ o ∈ Icc (κ a) (κ b) := ⟨hs.monotoneOn ⟨le_rfl, hab⟩ ho ho.1, hs.monotoneOn ho ⟨hab, le_rfl⟩ ho.2⟩
    exact hs.injOn (h2 _ h3).1 ho (h2 _ h3).2

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {v : ℝ≥0} {y ρ s δ : ℝ} {f : SphereMap} {ν : ℝ → ℝ} {a : ℂ → ℝ} {X : Curve} {t : ℝ}

/-- **The wall before the start of the lap.** -/
theorem wall_end (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hcr : crit p.K < p.c) (h0 : realPt 0 ∈ closure ((d.walls .left).trace ∩ half))
    (ht : t ∈ Ioo (0:ℝ) 1) (hte : (banks p x .left).run t = d.lap.start) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, η < t ∧
      (∀ w ∈ Ioo (t - η) t, (∃ y ∈ Ioo (0:ℝ) ε, (banks p x .left).run w = d.embed (realPt y)) ∨ (banks p x .left).run w ∈ d.embed '' half) ∧
      ∀ l' ∈ Ioo (t - η) t, ∃ w ∈ Ioo l' t, (banks p x .left).run w ∈ d.embed '' half := by
  obtain ⟨φ, φc, φm, φmap, φrun⟩ := Lst.bank_clock (s := .left) hg hp hs hd ht hte
  have tI : t ∈ Icc (0:ℝ) t := ⟨ht.1.le, le_rfl⟩
  have hw := hd.root.walls .left
  have hcl : ∀ u ∈ Icc (0:ℝ) 1, (d.walls .left).run u ∈ closure half := fun u hu => hw.2.2.1.trans hd.root.sub ⟨u, hu, rfl⟩
  have hsW : (d.walls .left).Simple := (hd.rcd.2.1.2.2.2.1 .left).2.1
  have hf : (d.walls .left).run 1 = realPt 0 := hd.rcd.2.1.2.2.1
  have hφt : φ t ∈ Icc (0:ℝ) 1 := by
    have h1 := φmap.closure_of_continuousOn (by rw [closure_Ioo ht.1.ne]; exact φc)
    rw [closure_Ioo ht.1.ne, closure_Ioo zero_ne_one] at h1
    exact h1 tI
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : φ t = 1 := by
    refine hsW hφt i1 ?_
    rw [hf]
    refine N72_6Fin.emb_inj hg hd.rcd (hcl _ hφt) (N72_3Fin.real_cl 0) ?_
    rw [φrun t tI, hte, (N72_7Fin.lap_start hd.rcd).1]
  have hO : IsOpen (pt '' ball (0:ℂ) ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h2 : ContinuousWithinAt (fun w => (d.walls .left).run (φ w)) (Icc 0 t) t := (N17_2Window.continuous_run _).continuousAt.comp_continuousWithinAt (φc t tI)
  have h3 := h2 (hO.mem_nhds (by show (d.walls .left).run (φ t) ∈ _; rw [h1, hf]; exact ⟨0, mem_ball_self hε, congrArg pt Complex.ofReal_zero.symm⟩))
  obtain ⟨η, hη, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨min η (t / 2), lt_min hη (half_pos ht.1), (min_le_right _ _).trans_lt (half_lt_self ht.1), fun w hw' => ?_, fun l' hl' => ?_⟩
  · have w1 : t - η < w := by linarith [hw'.1, min_le_left η (t / 2)]
    have w2 : w ∈ Ioo 0 t := ⟨by linarith [hw'.1, min_le_right η (t / 2), ht.1], hw'.2⟩
    have w3 := φmap w2
    obtain ⟨z, hz, ez⟩ := h4 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw'.2], Ioo_subset_Icc_self w2⟩
    have e1 := φrun w (Ioo_subset_Icc_self w2)
    have ez : pt z = (d.walls .left).run (φ w) := ez
    by_cases hz0 : 0 < z.im
    · right; rw [← e1, ← ez]; exact ⟨_, ⟨z, hz0, rfl⟩, rfl⟩
    · left
      have h5 := N1_1.mem_closure_half (ez ▸ hcl _ (Ioo_subset_Icc_self w3))
      have ez' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using le_antisymm (not_lt.1 hz0) h5)
      have h6 : (d.walls .left).run (φ w) = realPt z.re := ez.symm.trans (congrArg pt ez')
      obtain ⟨j, hj, -, -, -, hyj⟩ := Lst.cell_of hp hd.rcd w3 h6 fun h => hcr.ne' h.1
      have h7 : (1:ℝ) ≤ j := by exact_mod_cast hj
      rw [mem_ball_zero_iff, ez', Complex.norm_real] at hz
      exact ⟨z.re, ⟨by linarith [hyj.1], (le_abs_self _).trans_lt hz⟩, by rw [← e1, h6]⟩
  · have w2 : l' ∈ Ioo 0 t := ⟨by linarith [hl'.1, min_le_right η (t / 2), ht.1], hl'.2⟩
    have w3 : φ l' < 1 := h1 ▸ φm (Ioo_subset_Icc_self w2) tI hl'.2
    have h5 := time_near hsW i1 (show (1:ℝ) ∈ Ioo (φ l') 2 from ⟨w3, by norm_num⟩)
    rw [hf] at h5
    obtain ⟨P, h6, ⟨τ, hτ, eτ⟩, h7⟩ := mem_closure_iff_nhds.1 h0 _ h5
    have h8 := h6 τ hτ eτ
    have h9 : τ ≠ 1 := fun e => by
      rw [← eτ, e, hf] at h7
      obtain ⟨z, hz, e'⟩ := h7
      have : z.im = 0 := by rw [OnePoint.coe_injective e']; simp
      exact absurd hz (by show ¬ 0 < z.im; rw [this]; exact lt_irrefl _)
    obtain ⟨w, hw', e'⟩ := intermediate_value_Ioo hl'.2.le (φc.mono fun a ha => ⟨w2.1.le.trans ha.1, ha.2⟩) (show τ ∈ Ioo (φ l') (φ t) by
      rw [h1]; exact ⟨h8.1, lt_of_le_of_ne hτ.2 h9⟩)
    exact ⟨w, hw', by rw [← φrun w ⟨w2.1.le.trans hw'.1.le, hw'.2.le⟩, e', eτ]; exact ⟨_, h7, rfl⟩⟩

/-- **The stage at the start of the lap.** -/
theorem stage_at (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hcr : crit p.K < p.c) (hv : v < T p x.1)
    (h0 : realPt 0 ∈ closure ((d.walls .left).trace ∩ half)) (ht : t ∈ Ioo (0:ℝ) 1) (hte : (banks p x .left).run t = d.lap.start) (hN : Near p x v y ρ f)
    (hs0 : s ∈ Ioo (-(1 / 2) : ℝ) 0) (e1 : f (realPt s) = d.lap.start) (e2 : (x.1.rest v).tip (T p x.1 - v) = Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s))))
    (hR : Rim d f s δ ν) {Y : HeldStage} (hT : Thr p x t f a Y.h Y.X.path) {q : ℝ} (hq : -2 < q) (hcum : ∀ r, 0 ≤ r → Y.w.cum .left r = q) :
    StageAt p x d .left (banks p x .left) t Y := by
  obtain ⟨l, hl, r, hr, q₀, w₀, hq0, hqw, hw0, hball, hmap⟩ := hT.run
  obtain ⟨κ, k1, k2, k3, k5, u, hu, hut, hus⟩ := piece_at hg hp hs hd hv h0 ht hte hN e1 e2 hT.simple hT.half hl hr hq0 hqw hw0 hmap
  have ho : (d.old .right).Simple := hd.lap.2.1
  have hs4 : |s| < 1 / 4 := by
    have h1 : realPt s ∈ (Y.X.path.part q₀ w₀).trace := by rw [N15_1.trace_part _ hq0 hqw.le hw0]; exact ⟨u, Ioo_subset_Icc_self hu, hus⟩
    obtain ⟨z, hz, ez⟩ := hball h1
    rw [show z = ((s : ℝ) : ℂ) from OnePoint.coe_injective ez, mem_ball_zero_iff, Complex.norm_real] at hz
    exact hz
  rw [abs_of_neg hs0.2] at hs4
  obtain ⟨V, hV, hVi, hVs, hVo, hVinj⟩ := win_near (lap_half hd.rcd hN e1).1
  obtain ⟨r₀, hr₀, hF⟩ := f_near hN hVo (e1 ▸ hVs)
  obtain ⟨r₁, hr₁, hinj⟩ := rim_inj hd.rcd ho hN e1 hR
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, c < r₀ ∧ c < r₁ ∧ c < -s ∧ c < 1 / 4 + s ∧ c < δ := by
    have hm : 0 < min (min r₀ r₁) (min (min (-s) (1 / 4 + s)) δ) := lt_min (lt_min hr₀ hr₁) (lt_min (lt_min (by linarith [hs0.2]) (by linarith)) hR.pos)
    refine ⟨_, half_pos hm, ?_⟩
    have := half_lt_self hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine this.trans_le ?_ <;> simp
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  set R : Receiver := ⟨s, c, .left, f, a⟩ with hRd
  have r1 : ∀ P ∈ R.rim, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w - s‖ ≤ c ∧ P = pt w := fun P hP => by
    obtain ⟨w, hw, rfl⟩ := Lst.rim_sub R hP; exact ⟨w, hw.1, hw.2, rfl⟩
  have r2 : R.rim ⊆ closure half := fun P hP => by obtain ⟨w, h1, -, rfl⟩ := r1 P hP; exact N4_5.pt_mem_closure_half h1
  have hcapH : points R.cap ⊆ H := by rw [Lst.cap_pts]; exact inter_subset_left
  have hcap4 : points R.cap ⊆ points cap := fun w hw => by
    rw [Lst.cap_pts] at hw
    show w ∈ points (hCap (1 / 4))
    rw [N27_1Q3.points_hCap]
    refine ⟨hw.1, mem_ball_zero_iff.2 ?_⟩
    have h1 := hw.2
    rw [mem_ball, dist_eq_norm] at h1
    have h1 : ‖w - (s : ℂ)‖ < c := h1
    have h2 : ‖w‖ ≤ ‖w - s‖ + ‖(s : ℂ)‖ := by simpa using norm_add_le (w - s) (s : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hs0.2] at h2
    linarith
  have mF : MapsTo f R.rim (onSphere V) := fun P hP => by
    obtain ⟨w, h1, h2, rfl⟩ := r1 P hP; exact hF w h1 (h2.trans_lt c0)
  have iF : InjOn f R.rim := fun P hP Q hQ e => by
    obtain ⟨w, h1, h2, rfl⟩ := r1 P hP
    obtain ⟨w', h1', h2', rfl⟩ := r1 Q hQ
    exact congrArg pt (hinj w w' h1 h1' (h2.trans_lt c1) (h2'.trans_lt c1) e)
  have mL : MapsTo (localCoord f) (points R.cap) (points V) := fun w hw => by
    obtain ⟨z, hz, e⟩ := mF (subset_closure ⟨w, hw, rfl⟩)
    rw [show localCoord f w = z from congrArg value e.symm]; exact hz
  -- the field
  have hfld : restrictField R.cap Y.h = coordField R.cap (localCoord f) a (chi (dual p.K)) (shift (plane p x V) (Side.left.θ * chi (dual p.K))) := by
    have j1 : R.cap ≤ cap := hcap4
    have : Fact (points R.cap).Nonempty := ⟨⟨s + (c / 2 : ℝ) * Complex.I, by
      rw [Lst.cap_pts]
      refine ⟨by show 0 < (s + ((c / 2 : ℝ) : ℂ) * Complex.I).im; simp [hc0], ?_⟩
      show _ ∈ ball ((s : ℝ) : ℂ) c
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hc0)]
      exact half_lt_self hc0⟩⟩
    have : Fact (points cap).Nonempty := ⟨this.out.mono j1⟩
    rw [← N21_2Fin.restrict_restrict j1 N72_7Fin.Abf.cap_le Y.h, hT.fld, N21_2Fin.restrict_shift j1, N21_2Fin.restrict_restrict j1 N72_7Fin.Abf.cap_le]
    exact near_plane hN hT.lift hcapH hV hVi mL _
  -- the wall and the old side
  obtain ⟨ε, hε, hcov⟩ := cover hg hd.rcd ho hR hc0
  obtain ⟨η, hη, hηt, g1, g2⟩ := wall_end hg hp hs hd hcr h0 ht hte hε
  -- the times
  have hXc : ContinuousAt Y.X.path.run u := (N17_2Window.continuous_run _).continuousAt
  have hκc : ContinuousAt κ u := k1.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have ev : ∀ᶠ o in 𝓝 u, (o ∈ Ioo q₀ w₀ ∧ κ o ∈ Ioo (t - η) (t + η)) ∧ Y.X.path.run o ∈ pt '' ball (s : ℂ) c :=
    ((eventually_mem_set.2 (Ioo_mem_nhds hu.1 hu.2)).and (hκc.eventually (Ioo_mem_nhds (by rw [hut]; linarith) (by rw [hut]; linarith)))).and
      (hXc.eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [hus]; exact ⟨s, mem_ball_self hc0, rfl⟩)))
  obtain ⟨ζ, hζ, hev⟩ := Metric.eventually_nhds_iff_ball.1 ev
  set o₁ := u - ζ / 2 with ho₁
  set o₂ := u + ζ / 2 with ho₂
  have hI : ∀ o ∈ Icc o₁ o₂, o ∈ ball u ζ := fun o ho => by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ho.1, ho.2]
  have uI : u ∈ Icc o₁ o₂ := ⟨by linarith, by linarith⟩
  have h01 : ∀ o ∈ Icc o₁ o₂, o ∈ Ioo (0:ℝ) 1 := fun o ho => ⟨hq0.trans_lt (hev o (hI o ho)).1.1.1, (hev o (hI o ho)).1.1.2.trans_le hw0⟩
  have hqw' : ∀ o ∈ Icc o₁ o₂, o ∈ Icc q₀ w₀ := fun o ho => Ioo_subset_Icc_self (hev o (hI o ho)).1.1
  have hrim : ∀ o ∈ Icc o₁ o₂, Y.X.path.run o ∈ R.rim := fun o ho' => by
    obtain ⟨z, hz, ez⟩ := (hev o (hI o ho')).2
    have h1 : Y.X.path.run o ∈ closure half := hT.half.2.2 ⟨o, Ioo_subset_Icc_self (h01 o ho'), rfl⟩
    rw [mem_ball, dist_eq_norm] at hz
    rw [← ez] at h1 ⊢
    exact N62_8Fin.mem_rim (d := R) hc0 (N1_1.mem_closure_half h1) hz.le
  have κs : StrictMonoOn κ (Icc o₁ o₂) := fun o ho' o' ho'' h => by
    refine lt_of_le_of_ne (k2 (hqw' o ho') (hqw' o' ho'') h.le) fun e => h.ne ?_
    refine hT.simple (Ioo_subset_Icc_self (h01 o ho')) (Ioo_subset_Icc_self (h01 o' ho'')) (iF (hrim o ho') (hrim o' ho'') ?_)
    rw [← k5 o (hqw' o ho'), ← k5 o' (hqw' o' ho''), e]
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := inv_mono (show o₁ ≤ o₂ by linarith) (k1.mono hqw') κs
  have o1I : o₁ ∈ Icc o₁ o₂ := ⟨le_rfl, by linarith⟩
  have o2I : o₂ ∈ Icc o₁ o₂ := ⟨by linarith, le_rfl⟩
  have hlt : κ o₁ < t := hut ▸ κs o1I uI (by linarith)
  have htr : t < κ o₂ := hut ▸ κs uI o2I (by linarith)
  have hrun : ∀ w ∈ Icc (κ o₁) (κ o₂), f (Y.X.path.run (σ w)) = (banks p x .left).run w := fun w hw => by
    rw [← k5 _ (hqw' _ (s3 hw)), s4 w hw]
  have hdiff : ∀ {w}, w ∈ R.base → w ∈ Ioo (s - δ) (s + δ) := fun {w} hw => by
    have h1 : s - c < w := hw.1
    have h2 : w < s + c := hw.2
    constructor <;> linarith
  have hκη : t - η < κ o₁ := (hev o₁ (hI _ o1I)).1.2.1
  refine ⟨R, q, V, κ o₁, κ o₂, σ, ν,
    { rad := hc0
      low := hq
      read := ⟨isOpen_Ioo, isConnected_Ioo (by show s - c < s + c; linarith), fun w hw => ?_, fun w _ => hcum _ (abs_nonneg _)⟩
      cont := hN.chart.1.2.mono r2
      inj := iF
      diff := (N72_7Fin.Abf.Near.diff hN).mono hcapH
      lift := ⟨hT.lift.1.mono hcapH, fun w hw => hT.lift.2 w (hcapH hw)⟩
      up := hV
      proj := hVi
      fld := ⟨mF, hfld⟩
      time := ⟨hl.1.trans_le (k3 (hqw' _ o1I)).1, hlt, htr, (k3 (hqw' _ o2I)).2.trans_lt hr.2⟩
      clk := s1
      mono := s2
      maps := fun w hw => h01 _ (s3 hw)
      at_ := by rw [← hut, s5 u uI]; exact hus
      run := fun w hw => ⟨hrim _ (s3 hw), hrun w hw⟩
      base := fun w hw => ?_
      near := fun l' hl' => g2 l' ⟨hκη.trans_le hl'.1, hl'.2⟩
      oldc := hR.cont.mono fun w hw => hdiff hw
      oldm := fun w hw w' hw' h => hR.anti (hdiff hw') (hdiff hw) ?_
      oldi := fun w hw => hR.maps (hdiff hw)
      old := fun w hw => hR.old w (hdiff hw) }⟩
  · have h2 : w < s + c := hw.2
    show 0 < (-1 : ℝ) * w
    linarith
  · rcases hw.2.eq_or_lt with e | h
    · left; rw [e, ← hut, s5 u uI, hus]; exact ⟨s, ⟨by show s - c < s; linarith, by show s < s + c; linarith⟩, rfl⟩
    · rcases g1 w ⟨hκη.trans_le hw.1, h⟩ with ⟨y', hy', e⟩ | h1
      · left
        have hw' : w ∈ Icc (κ o₁) (κ o₂) := ⟨hw.1, hw.2.trans htr.le⟩
        obtain ⟨b, hb, eb⟩ := hcov y' hy'
        have hbr : realPt b ∈ R.rim := N62_8Fin.mem_rim (d := R) (z := (b : ℂ)) hc0 (by simp) (by
          show ‖(b : ℂ) - (s : ℂ)‖ ≤ c
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hb.1, hb.2])
        refine ⟨b, hb, iF hbr (hrim _ (s3 hw')) (hVinj _ (mF hbr) _ (mF (hrim _ (s3 hw'))) ?_)⟩
        rw [eb, hrun w hw', e]
      · exact Or.inr h1
  · have h1 : (-1 : ℝ) * w < -1 * w' := h
    linarith

end IGBlueprint.Lib.N72_8Fin.Sst
