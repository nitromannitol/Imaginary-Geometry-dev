import IGBlueprint.Lib.N72_8FinLnrFol
import IGBlueprint.Lib.N72_8FinLnrCal
import IGBlueprint.Lib.N72_8FinLnrFld
import IGBlueprint.Lib.N72_7FinAbvAsm
import IGBlueprint.Lib.N72_4FinPrbVis

/-!
# Node 72.8, `LandRun`: one pair with its probes

`Tst`: what the tests on the samples of the flat words ask. `cell_at`: the cell of a landing. `land_lim`: a landing is a limit of times over the open disk. `land_on`: the bank follows the walk
at a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good shape banks T real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests mE_mem)
open IGBlueprint.Lib.N72_7Fin (seam Cur part_const)
open IGBlueprint.Lib.N72_4Fin (rad fut gap TestFamily Prb.Good Fut)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open Lst (Prs bank_clock emb_cont pfl)
open Inn (ins)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- The weight of a wall and a cell. -/
def wg (p : ConeProfile) (s : Side) (j : ℕ) : ℝ := gap p s j / lam (dual p.K) - 2

/-- What is asked for the samples of the word of a wall and a cell: the walks of all rational scales are there. -/
def Tst (Q : Set Sample) (S : WalkTests) (p : ConeProfile) (c : ℝ) (𝒯 : Side → ℕ → TestFamily) : Prop :=
  ∀ s j, ∀ v : Curve × HField, (wd (wg p s j)).ready → (wd (wg p s j), v) ∈ 𝒯 s j →
    Prb.Good (dual p.K) (wg p s j) univ c v.1 v.2 ∧ (wd (wg p s j), v) ∈ Q ∧ -2 < wg p s j ∧ wg p s j < 0 ∧
      ∀ r : ℚ, 0 < (r : ℝ) → ∃ G ∈ S (dt (dual p.K) (wg p s j) s) (pl s), (wk (dual p.K) (wg p s j) s G).Simple ∧ halfChord (wk (dual p.K) (wg p s j) s G) ∧
        (wd (wg p s j), (wk (dual p.K) (wg p s j) s G, shift G (s.θ * chi (dual p.K)))) ∈ Q ∧
        restrictField (hCap (1/4)) (shift G (s.θ * chi (dual p.K))) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi (dual p.K)) v.2

/-- **The cell of a landing.** -/
theorem cell_at (hp : Fit p) (hd : Cur p S x d) {s : Side} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : (d.walls s).run τ = realPt y) (hne : ¬ Inn.Copy p d s y) :
    ∃ j : ℕ, 1 ≤ j ∧ 0 < gap p s j ∧ τ ∈ d.trueVisits s j ∧ d.reading s τ = y := by
  have hr : d.reading s τ = y := by
    show (value ((d.walls s).run τ)).re = y
    rw [hy]; exact Complex.ofReal_re y
  unfold Inn.Copy at hne
  rw [N72_3Fin.crit_iff hp] at hne
  rcases hd.root.real s τ hτ ⟨y, hy.symm⟩ with ⟨j, hj, h2⟩ | ⟨h2, h3, h4⟩
  · obtain ⟨y', hy', e⟩ := h2
    rw [hy] at e
    obtain rfl := N43_3Fin.realPt_injective e
    refine ⟨j, hj, N72_4Fin.gap_pos hp hj fun h h' hj1 => hne ⟨h, h', ?_⟩, ⟨hτ, y', hy', hy.symm⟩, hr⟩
    subst hj1
    norm_num at hy'
    exact ⟨hy'.1.le, hy'.2.le⟩
  · have : (value ((d.walls s).run τ)).re = y := hr
    rw [this] at h4; exact absurd ⟨h2, h3, h4⟩ hne

/-- **The wall does not run along the line.** -/
theorem not_run' {Q : Set Sample} {c : ℝ} {𝒯 : Side → ℕ → TestFamily} (hT : Tst Q S p c 𝒯) (hF : Fut p (fut p x) d) (hP : Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d) {s : Side} {j : ℕ}
    (hj : 1 ≤ j) (hg : 0 < gap p s j) {τ : ℝ} (hτ : τ ∈ d.trueVisits s j) : ∀ c < τ, ∃ q ∈ Ioo c τ, q ∉ d.trueVisits s j := by
  refine N72_4Fin.Prb.not_run hF hj hg (fun t' ht' => ?_) hτ
  obtain ⟨δ, hδ, h1⟩ := hP s j t' hj hg ht' 1 one_pos
  refine ⟨δ, hδ, fun y hy hoff => ?_⟩
  obtain ⟨C, G, hQ, hJ⟩ := h1 y hy hoff
  exact N72_4Fin.Prb.run_off (hT s j (C, G) hQ.ready hQ.mem).1 hJ

/-- **A landing is a limit of times over the open disk.** -/
theorem land_lim {s : Side} {j : ℕ} (hF : Fut p (fut p x) d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) {φ : ℝ → ℝ} (φc : ContinuousOn φ (Icc 0 c))
    (φm : StrictMonoOn φ (Icc 0 c)) (φrun : ∀ v ∈ Icc 0 c, d.embed ((d.walls s).run (φ v)) = (banks p x s).run v) (hτ : φ t ∈ d.trueVisits s j)
    (hn : ∀ c < φ t, ∃ q ∈ Ioo c (φ t), q ∉ d.trueVisits s j) {ε : ℝ} (hε : 0 < ε) : ∃ t' ∈ Ioo (t - ε) t, (banks p x s).run t' ∈ ins d := by
  obtain ⟨c₀, h1, -, h2⟩ := N72_4Fin.Prb.window hF hj hg hτ
  have tI : t ∈ Icc (0 : ℝ) c := Ioo_subset_Icc_self ht
  set e := max (t - ε) (t / 2) with he
  have he1 : e < t := max_lt (by linarith) (by linarith [ht.1])
  have he0 : 0 < e := lt_of_lt_of_le (by linarith [ht.1]) (le_max_right _ _)
  have eI : e ∈ Icc (0 : ℝ) c := ⟨he0.le, he1.le.trans ht.2.le⟩
  obtain ⟨q, hq, hqn⟩ := hn (max c₀ (φ e)) (max_lt h1 (φm eI tI he1))
  have sub : Icc e t ⊆ Icc 0 c := Icc_subset_Icc he0.le ht.2.le
  obtain ⟨t', ht', e1⟩ := intermediate_value_Icc he1.le (φc.mono sub) ⟨((le_max_right _ _).trans_lt hq.1).le, hq.2.le⟩
  have h3 : t' ∈ Icc 0 c := sub ht'
  have h4 : e < t' := (φm.lt_iff_lt eI h3).1 (by rw [e1]; exact (le_max_right _ _).trans_lt hq.1)
  have h5 : t' < t := (φm.lt_iff_lt h3 tI).1 (by rw [e1]; exact hq.2)
  refine ⟨t', ⟨(le_max_left _ _).trans_lt h4, h5⟩, ?_⟩
  rw [← φrun t' h3, e1]
  exact ⟨_, (h2 q ⟨((le_max_left _ _).trans_lt hq.1).le, hq.2.le⟩).resolve_left hqn, rfl⟩

theorem take_none (k h : ℝ) (s : Side) (G : HField) : (Outward.result k (dt k h s) ((pl s).take 0) G).state.past = Curve.const (realPt 0) := by
  have h1 : Outward.count k (dt k h s) ((pl s).take 0) G = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ?_)
    exact Or.inr (Nat.zero_le _)
  unfold Outward.result
  rw [h1]; rfl

/-- **The bank follows the walk at a landing.** -/
theorem land_on (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) {Q : Set Sample} (hQ : Rigid (dual p.K) Q) {c' : ℝ} {𝒯 : Side → ℕ → TestFamily}
    (hT : Tst Q S p c' 𝒯) (hP : Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d) {s : Side} {j : ℕ} (hj : 1 ≤ j) (hgap : 0 < gap p s j) {c t : ℝ} (hc : c < 1) (ht : t ∈ Ioo (0 : ℝ) c)
    {φ : ℝ → ℝ} (φc : ContinuousOn φ (Icc 0 c)) (φm : StrictMonoOn φ (Icc 0 c)) (φrun : ∀ v ∈ Icc 0 c, d.embed ((d.walls s).run (φ v)) = (banks p x s).run v)
    (hτ : φ t ∈ d.trueVisits s j) {y : ℝ} (hy : d.reading s (φ t) = y) (hlim : ∀ ε > 0, ∃ t' ∈ Ioo (t - ε) t, (banks p x s).run t' ∈ ins d) {N : Region} (hN : IsOpen N)
    (htN : (banks p x s).run t ∈ N) : ∃ m, ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Inn.Runs m N univ (ins d) p S x (s.θ + π) (banks p x s) l r := by
  have hF : Fut p (fut p x) d := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  have tI : t ∈ Icc (0 : ℝ) c := Ioo_subset_Icc_self ht
  have eτ := N72_4Fin.visit_real hτ
  have hyj := N72_4Fin.Prb.cell hτ
  rw [hy] at eτ hyj
  obtain ⟨hBs, hBh⟩ := bank_half hs s
  have hf := hd.root.foot
  -- the radius
  obtain ⟨ρ₀, hρ₀, hρN⟩ : ∃ ρ > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z - y‖ < ρ → d.embed (pt z) ∈ N := by
    have c1 : ContinuousOn (fun z : ℂ => d.embed (pt z)) {z : ℂ | 0 ≤ z.im} := (emb_cont hd.rcd).comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
    have c2 := (c1 (y : ℂ) (by simp)).eventually (hN.mem_nhds (by
      have h := φrun t tI
      rw [eτ] at h
      show d.embed (realPt y) ∈ N; rw [h]; exact htN))
    rw [eventually_nhdsWithin_iff] at c2
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 c2
    exact ⟨ρ, hρ, fun z hz hzy => h3 z (by rw [mem_ball, dist_eq_norm]; exact hzy) hz⟩
  set ρ₁ := min (y - (j - 1)) ((j + d.foot - y) / 2) / 2 with hρ₁
  have hw0 : 0 < (j + d.foot - y) / 2 := by linarith [hyj.2]
  have hρ1 : 0 < ρ₁ := half_pos (lt_min (by linarith [hyj.1]) hw0)
  obtain ⟨r, hr0, hrm⟩ := exists_rat_btwn (show (0 : ℝ) < min (ρ₀ / 2) ρ₁ from lt_min (half_pos hρ₀) hρ1)
  have hr1 : (r : ℝ) < ρ₀ / 2 := hrm.trans_le (min_le_left _ _)
  have hr2 : (r : ℝ) < ρ₁ := hrm.trans_le (min_le_right _ _)
  -- the probe
  obtain ⟨δ, hδ, hpr⟩ := hP s j (φ t) hj hgap hτ ((r : ℝ) / 32) (by linarith)
  obtain ⟨q, hq, hoff⟩ := N72_4Fin.Prb.off_right hF hj hgap hτ (not_run' hT hF hP hj hgap hτ) (δ := min δ (min (r / 32) ((j + d.foot - y) / 2))) (lt_min hδ (lt_min (by linarith) hw0))
  obtain ⟨C, G₀, hPb, hJ⟩ := hpr q ⟨hq.1, hq.2.trans_le (by linarith [min_le_left δ (min ((r : ℝ) / 32) ((j + d.foot - y) / 2))])⟩ hoff
  rw [hy] at hq hJ
  have q1 : (q : ℝ) < y + r / 32 := hq.2.trans_le (by linarith [(min_le_right δ (min ((r : ℝ) / 32) ((j + d.foot - y) / 2))).trans (min_le_left _ _)])
  have q2 : (q : ℝ) < y + (j + d.foot - y) / 2 := hq.2.trans_le (by linarith [(min_le_right δ (min ((r : ℝ) / 32) ((j + d.foot - y) / 2))).trans (min_le_right _ _)])
  have hrq : (r : ℝ) < rad q := hr2.trans_le (N72_4Fin.Prb.rad_low hf.2 hyj ⟨hq.1, q2⟩)
  have hrh : (r : ℝ) < 1/2 := hrq.trans (Lst.rad_lt q)
  -- the walk
  obtain ⟨hGd, m2, w1, w2, hwalk⟩ := hT s j (C, G₀) hPb.ready hPb.mem
  obtain ⟨G, hGS, hRs, hRh, m1, hGf⟩ := hwalk r hr0
  obtain ⟨v, hv, b, hb, ψ, ψc, ψm, ψmap, ψrun⟩ := ride hQ hr0 m1 m2 hGf (hd.root.walls s).2.1 hGd.goes.simple (by rw [abs_of_pos (by linarith [hq.1])]; linarith) hJ
  set R := wk (dual p.K) (wg p s j) s G with hR
  -- the times
  have φct : ContinuousAt φ t := (φc t tI).continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨η, hη, hev⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 (Ioo_mem_nhds ht.1 ht.2)).and (φct.eventually (Ioo_mem_nhds hv.2 hb.1)))
  set l := t - η / 2 with hl
  set e := t + η / 2 with he
  have hlt : l < t := by rw [hl]; linarith
  have hte : t < e := by rw [he]; linarith
  have hle : l < e := hlt.trans hte
  have hI : ∀ u ∈ Icc l e, u ∈ Ioo 0 c ∧ φ u ∈ Ioo v b := fun u hu => hev u (by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have k1 : ∀ u ∈ Icc l e, u ∈ Icc 0 c := fun u hu => Ioo_subset_Icc_self (hI u hu).1
  have k2 : ∀ u ∈ Icc l e, φ u ∈ Icc v b := fun u hu => Ioo_subset_Icc_self (hI u hu).2
  have ml : l ∈ Icc l e := ⟨le_rfl, hle.le⟩
  have me : e ∈ Icc l e := ⟨hle.le, le_rfl⟩
  have Ψc : ContinuousOn (fun u => ψ (φ u)) (Icc l e) := ψc.comp (φc.mono k1) k2
  have Ψm : StrictMonoOn (fun u => ψ (φ u)) (Icc l e) := fun u hu u' hu' h => ψm (k2 u hu) (k2 u' hu') (φm (k1 u hu) (k1 u' hu') h)
  have Ψmap : MapsTo (fun u => ψ (φ u)) (Icc l e) (Ioo 0 1) := fun u hu => ψmap (k2 u hu)
  set f := mp d q r with hfd
  have Ψz : ∀ u ∈ Icc l e, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < 1/4 ∧ R.run (ψ (φ u)) = pt z ∧ f (pt z) = (banks p x s).run u := fun u hu => by
    obtain ⟨z, z1, z2, z3, z4⟩ := ψrun _ (k2 u hu)
    refine ⟨z, z1, z2, z3, ?_⟩
    rw [← φrun u (k1 u hu), z4]; rfl
  have Ψrun : ∀ u ∈ Icc l e, f (R.run (ψ (φ u))) = (banks p x s).run u := fun u hu => by
    obtain ⟨z, -, -, z3, z4⟩ := Ψz u hu; rw [z3, z4]
  have Ψsurj : ∀ o ∈ Icc (ψ (φ l)) (ψ (φ e)), ∃ u ∈ Icc l e, ψ (φ u) = o := fun o ho => intermediate_value_Icc hle.le Ψc ho
  have hin : ∀ u ∈ Icc l e, (banks p x s).run u ∈ ins d → R.run (ψ (φ u)) ∈ half := fun u hu h => by
    obtain ⟨z, z1, z2, z3, z4⟩ := Ψz u hu
    rw [z3]; exact mp_half hg hd.rcd hr0 z1 z2 (by rw [← z4] at h; exact h)
  obtain ⟨F1, F2, F3, F4⟩ := mp_facts (q := q) hg hd.rcd hr0 hrh
  obtain ⟨g1, g2, -, -⟩ := N72_6Fin.Car.chart_facts F1 F2
  obtain ⟨t', ht', hti⟩ := hlim (η / 2) (half_pos hη)
  have ht'' : t' ∈ Ioo l e := ⟨ht'.1, ht'.2.trans hte⟩
  obtain ⟨n, hcal⟩ := calib hBs hBh hRs hRh (mp_inj hg hd.rcd hr0) g2 g1 F4 (hI l ml).1.1 ((hI e me).1.2.trans hc) Ψc Ψm Ψmap Ψrun ht'' (hin t' (Ioo_subset_Icc_self ht'') hti)
  have hq0 := Ψmap ml
  have hw1 := Ψmap me
  have hqw : ψ (φ l) ≤ ψ (φ e) := (Ψm ml me hle).le
  have hfc := mp_cont (q := q) hd.rcd hr0
  refine ⟨n * fullTurn * chi (dual p.K), l, ⟨(hI l ml).1.1, hlt⟩, e, ⟨hte, (hI e me).1.2.trans hc⟩, f '' half, f, fun z => am x.1.W (T p x.1) q r z + n * fullTurn,
    dt (dual p.K) (wg p s j) s, pl s, pt '' ball 0 (1/4), hCap (1/4), G, F1, F2, F3, ?_, ⟨F4.1.add continuousOn_const, fun z hz => ?_⟩, dt_valid, pl_valid,
    dt_permits (N72_4Fin.flow hp) w1 w2, OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball, subset_univ _, ?_, hGS, ?_, 0, by simp [pl], fun i hi => ?_,
    0, ⟨le_rfl, zero_le_one⟩, ψ (φ l), ⟨hq0.1.le, hq0.2.le⟩, ψ (φ e), ⟨hqw, hw1.2.le⟩, ?_, ?_, ?_, fun o ho h => ?_, hcal⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine hρN _ (sm_im hr0 hw) ?_
    have h1 := (mE_mem hw).2
    have e1 : ((r : ℝ) * N72_5Fin.mE w + (q : ℝ) - y : ℂ) = (r : ℝ) * N72_5Fin.mE w + (((q : ℝ) - y : ℝ) : ℂ) := by push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by linarith [hq.1])]
    nlinarith [norm_nonneg (N72_5Fin.mE w)]
  · exact (N29_1.argOf_add_int_mul n).2 (F4.2 z hz)
  · unfold onSphere
    rw [N27_1Q3.points_hCap]
    show pt '' (H ∩ _) = _
    exact (image_inter OnePoint.coe_injective).trans (inter_comm _ _)
  · exact fld_id hp hg hd.rcd s hr0 hrq hPb.field hGf n
  · have h6 : i = foreverTurn s.θ s := List.mem_singleton.1 hi
    rw [h6]; show s.θ = s.θ + π - π; ring
  · exact (part_const hRh.1).trans (take_none _ _ s G).symm
  · rw [N15_1.trace_part _ hq0.1.le hqw hw1.2.le]
    rintro _ ⟨o, ho, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Ψsurj o ho
    obtain ⟨z, -, z2, z3, -⟩ := Ψz u hu
    exact ⟨z, mem_ball_zero_iff.2 z2, z3.symm⟩
  · have h1 := N47_2Fin.part_of (d := R) (G := fun u => R.run (ψ (φ u))) hle.le Ψc Ψm.monotoneOn fun _ _ => rfl
    have aff : ∀ s ∈ Icc (0 : ℝ) 1, l + (e - l) * s ∈ Icc l e := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hRc : ContinuousOn (fun s : ℝ => R.run (ψ (φ (l + (e - l) * s)))) (Icc 0 1) :=
      ((N17_2Window.continuous_run R).comp_continuousOn Ψc).comp (by fun_prop) aff
    show (R.part (ψ (φ l)) (ψ (φ e))).map f = _
    rw [h1, N47_2Fin.map_ofFun hRc (hfc.mono (by
      rintro _ ⟨s, hs, rfl⟩
      exact hRh.2.2 ⟨_, Ioo_subset_Icc_self (Ψmap (aff s hs)), rfl⟩))]
    exact N1_2.ofFun_congr fun s hs => Ψrun _ (aff s hs)
  · obtain ⟨u, hu, rfl⟩ := Ψsurj o ho
    have h' : f (R.run (ψ (φ u))) ∈ ins d := h
    rw [Ψrun u hu] at h'
    exact hin u hu h'

end IGBlueprint.Lib.N72_8Fin.Lnr
