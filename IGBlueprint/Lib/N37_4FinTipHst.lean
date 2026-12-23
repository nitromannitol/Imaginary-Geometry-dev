import IGBlueprint.Lib.N37_4FinTipPtu
import IGBlueprint.Lib.N37_4FinTipJon
import IGBlueprint.Lib.N50_2FinYBlk
import IGBlueprint.Lib.N47_3FinOne

/-!
# Node 37.4: the first time of the partner at which the ray is stopped

`early`: the ray is not stopped before `T`. `hset_stop`: the time of the partner at the stop `T` is the first time at which its segment brings the part
of the ray, in the chart, into the set of the stopped curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N8_1Fin (fold continuous_fold fold_mem fold_eq)

variable {U C : Window} {q : Ray} {S : PrefixStop} {T : ℝ}

/-- **The ray is not stopped before the stop.** -/
theorem early (h : Fine U q) (hS : S.Valid) (hT : THit U C S q T) {y : ℝ} (hy : y < T) (ho : ∀ s, entry U q C = some s → s ≤ y) :
    Bt U C q y ∉ S.hits := fun hd => by
  have hya := low_alive hT.1.1 hy.le
  have h1 : (Bt U C q y).Prefix (Bt U C q T) := cut_pre h hT.1.1 hy.le ho
  have h2 := ((hS.2.2 _ hd).2 _ (StrongMarkov.prefix_trans (hS.2.2 _ hd).1 h1)).2
  rw [hT.2.2.1] at h2
  have h3 : (Bt U C q T).Prefix (Bt U C q y) := by rw [h2]; exact (hS.2.2 _ hd).1
  obtain ⟨T₁, k1, k2, k3⟩ := pre_cut h hya ho h3 hT.2.2.2.1
  refine cut_ne h hT.1.1 (k1.trans_lt hy) k2 ?_ k3.symm
  rw [← k3]; exact hT.2.2.2.2.2.1

/-- A curve joined to its end point. -/
theorem join_const {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : (Curve.ofFun F).join (Curve.const (F 1)) = Curve.ofFun F := by
  have h := fun_join hF (r := 1) ⟨zero_le_one, le_rfl⟩
  have e1 : (Curve.ofFun fun x => F (1 * x)) = Curve.ofFun F := N5_2.ofFun_congr fun x _ => by rw [one_mul]
  have e2 : (Curve.ofFun fun x => F (1 + (1 - 1) * x)) = Curve.const (F 1) := N5_2.ofFun_congr fun x _ => by
    show F _ = F 1
    congr 1; ring
  rwa [e1, e2] at h

theorem bt_const (h : Fine U q) (hT : T ∈ Alive U q) (ho : ∀ s, entry U q C = some s → s ≤ T) :
    (Bt U C q T).join (Curve.const (pt (posAt U q T))) = Bt U C q T := by
  show (Ray.betweenCuts U q (entry U q C) T).join _ = Ray.betweenCuts U q (entry U q C) T
  rcases he : entry U q C with _ | s
  · rw [cut_none h hT (head_cont h hT)]
    have := join_const (head_cont h hT)
    rwa [show headF U q T 1 = pt (posAt U q T) by unfold headF; rw [ite_eq_right (by norm_num), Real.log_one, add_zero]] at this
  · have hs := ho s he
    rw [cut_some h hT hs]
    have := join_const (mid_cont h hT hs)
    rwa [show midF U q s T 1 = pt (posAt U q T) by unfold midF; rw [mul_one, add_sub_cancel]] at this

variable {k ρ : ℝ} {i : Chx} {T' : ℝ} {a : Stage} {t : ℝ≥0} {σ : ℝ → ℝ} {n : ℕ}

theorem PClk.at {e : PlaneRay} (h : PClk ρ e i T T' a t σ) {y : ℝ} (hy : y ∈ Ioc (i.s : ℝ) T) : PClk ρ e i y T' a (σ y).toNNReal σ := by
  have hyT : y < T' := hy.2.trans_lt h.lt
  have h0 : 0 ≤ σ y := by
    rw [← h.zero]; exact h.mono.monotoneOn ⟨le_rfl, hy.1.le.trans hyT.le⟩ ⟨hy.1.le, hyT.le⟩ hy.1.le
  exact ⟨hyT, h.cont, h.mono, h.zero, (Real.coe_toNNReal _ h0).symm, h.live, h.ride, fun u hu => h.first u ⟨hu.1, hu.2.trans hy.2⟩, h.last⟩

/-- **The first time of the partner.** -/
theorem hset_stop (hq : Fine U q) (hS : S.Valid) (hT : THit U C S q T) (hsT : (i.s : ℝ) < T) (hs : (i.s : ℝ) ∈ Ray.inFace U q C)
    (hTn : T' ≤ Ray.endTime U q n) (hP : PClk ρ (q n) i T T' a t σ) (hR : Rgl k a) {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half))
    (hχ : ∀ z ∈ closure (kcap i.h i.a₂) ∩ H, Φ (pt z) = pt (i.χ ρ (q n) z)) (h0 : Φ (pt 0) = pt ((q n).η i.s)) :
    hset (reachS S.hits (Bt U C q i.s) Φ) a = t := by
  have hpos : ∀ u ≤ T', posAt U q u = (q n).η u := fun u hu => (hq.walks.read (hu.trans hTn)).2
  have hcf : Continuous (Φ ∘ fold) := hΦ.comp_continuous continuous_fold fold_mem
  have hho : ∀ z ∈ H, fold (pt z) = pt z := fun z hz => fold_eq (subset_closure ⟨z, hz, rfl⟩)
  have hf0 : fold (pt 0) = pt 0 := fold_eq (frontier_subset_closure (N17_2Far.pt_real_mem 0))
  have hent : ∀ s, entry U q C = some s → s ≤ i.s := fun s h => (entry_lt hq hs s h).le
  have hsa : (i.s : ℝ) ∈ Alive U q := hs.1
  -- the image of a segment
  have key : ∀ y ∈ Ioc (i.s : ℝ) T, (Bt U C q i.s).join ((a.segment (σ y).toNNReal).map (Φ ∘ fold)) = Bt U C q y := fun y hy => by
    have hyT : y < T' := hy.2.trans_lt hP.lt
    rw [(hP.at hy).seg_eq hy.1 hR]
    have hm : ∀ x ∈ Icc (0 : ℝ) 1, (i.s : ℝ) + (y - i.s) * x ∈ Icc (i.s : ℝ) T' := fun x hx =>
      ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.1]⟩
    have hFc : ContinuousOn (fun x => pt (a.η (σ (i.s + (y - i.s) * x)).toNNReal)) (Icc 0 1) :=
      (OnePoint.continuous_coe.comp (hR.1.reg.cont.comp continuous_real_toNNReal)).comp_continuousOn
        (hP.cont.comp (f := fun x : ℝ => (i.s : ℝ) + (y - i.s) * x) (by fun_prop) hm)
    rw [N62_7Fin.map_ofFun hFc (hcf.comp_continuousOn hFc)]
    refine Eq.trans ?_ (cut_join hq (low_alive hT.1.1 hy.2) hy.1 hent)
    congr 1
    refine N5_2.ofFun_congr fun x hx => ?_
    show Φ (fold (pt _)) = _
    rcases hx.1.eq_or_lt with hx0 | hx0
    · rw [← hx0, mul_zero, add_zero, hP.zero, Real.toNNReal_zero, eta_zero hR, hf0, h0, hpos _ (hsT.le.trans hP.lt.le)]
    · have hu : (i.s : ℝ) + (y - i.s) * x ∈ Ioc (i.s : ℝ) T' := ⟨by nlinarith [mul_pos (sub_pos.2 hy.1) hx0], (hm x hx).2⟩
      obtain ⟨k1, k2⟩ := hP.ride _ hu
      rw [hho _ k1.2, hχ _ k1, ← k2, hpos _ hu.2]
  have key0 : (Bt U C q i.s).join ((a.segment 0).map (Φ ∘ fold)) = Bt U C q i.s := by
    have h1 : a.segment 0 = Curve.ofFun fun _ => pt 0 := N5_2.ofFun_congr fun x _ => by
      show pt (a.η _) = _
      rw [NNReal.coe_zero, zero_mul, Real.toNNReal_zero, eta_zero hR]
    rw [h1, N62_7Fin.map_ofFun continuousOn_const continuousOn_const]
    show (Bt U C q i.s).join (Curve.const (Φ (fold (pt 0)))) = _
    rw [hf0, h0, ← hpos _ (hsT.le.trans hP.lt.le)]
    exact bt_const hq hsa hent
  have hσt : (σ T).toNNReal = t := by rw [hP.stop, Real.toNNReal_coe]
  have hBT := key T ⟨hsT, le_rfl⟩
  rw [hσt] at hBT
  refine hset_eq hR.gen hR.w_cont hR.w_zero (hP.alive hsT) (fun s hst => ?_) fun s hst hsl => ?_
  · show ¬ (Bt U C q i.s).join ((a.segment s).map (Φ ∘ fold)) ∈ S.hits
    obtain ⟨y, hy, hys⟩ : ∃ y ∈ Icc (i.s : ℝ) T, σ y = s := by
      have := intermediate_value_Icc hsT.le (hP.cont.mono (Icc_subset_Icc_right hP.lt.le))
      rw [hP.zero, hP.stop] at this
      exact this ⟨s.2, NNReal.coe_le_coe.2 hst.le⟩
    have hyT : y < T := hy.2.lt_of_ne fun h => by
      rw [h, hP.stop] at hys; exact hst.ne' (NNReal.coe_injective hys)
    rcases hy.1.eq_or_lt with h1 | h1
    · have : s = 0 := NNReal.coe_injective (by rw [← hys, ← h1, hP.zero]; rfl)
      rw [this, key0]
      exact early hq hS hT hsT hent
    · have h2 := key y ⟨h1, hy.2⟩
      rw [hys, Real.toNNReal_coe] at h2
      rw [h2]
      exact early hq hS hT hyT fun u hu => (hent u hu).trans h1.le
  · show (Bt U C q i.s).join ((a.segment s).map (Φ ∘ fold)) ∈ S.hits
    refine (tips_cut hS hT.2 ?_).1
    rw [← hBT]
    refine join_prefix ?_ (N11_1Rep.prefix_map (N4_6PrefixGeom.segment_prefix_mono hR.gen
      (N10_6Fin.Lpos ⟨hR.gen, hR.w_cont, hR.w_zero⟩ (bot_le.trans_lt hsl)) hst.le) hcf.continuousOn)
    rw [N50_2Fin.LowY.start_mp hcf, N47_3Fin.seg_start hR.1.reg]
    show (Ray.betweenCuts U q (entry U q C) i.s).finish = Φ (fold (pt 0))
    rw [hf0, h0, cut_finish hq hsa hent, hpos _ (hsT.le.trans hP.lt.le)]

end IGBlueprint.Lib.N37_4Fin
