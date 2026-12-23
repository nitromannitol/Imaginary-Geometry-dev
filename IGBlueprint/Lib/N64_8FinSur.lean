import IGBlueprint.Lib.N64_8FinBox
import IGBlueprint.Lib.N64_8FinRad
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 64.8: the surviving region

`surv`: a point of the disk is in the region of the exit off the past if and only if its projection is in the region of the target. `visit`: the path
is at once in the region of the exit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N49_3Fin (toH continuous_toH toH_mem_half)
open IGBlueprint.Lib.N57_2Fin (Kap)

local notation "I" => unitInterval

theorem P_half {u : ℂ} (hu : u ∈ H) {x : Sph} (hx : x ∈ half) : coverIn u x ∈ half := by
  obtain ⟨p, hp, e⟩ := N57_2Fin.cov_disc u hx
  show diskToHalf u (coverDisk u x) ∈ half
  rw [← e]; exact toH_mem_half hu hp

theorem P_open {u : ℂ} (hu : u ∈ H) {V : Set Sph} (hV : IsOpen V) (hs : V ⊆ half) : IsOpen (coverIn u '' V) := by
  have h1 : IsOpen (coverDisk u '' V) := N57_2Fin.cov_open u hV hs
  have e : coverIn u '' V = half ∩ roundIn u ⁻¹' (coverDisk u '' V) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨P_half hu (hs hx), x, hx, ?_⟩
      exact (N47_2Fin.roundIn_dth hu (subset_closure (N57_2Fin.cov_disc u (hs hx)))).symm
    · rintro ⟨hy, x, hx, e⟩
      refine ⟨x, hx, ?_⟩
      show diskToHalf u (coverDisk u x) = y
      rw [e]; exact (N47_2Fin.dth_roundIn hu (subset_closure hy)).2
  rw [e]
  have hc : ContinuousOn (roundIn u) half := fun x hx => by
    have h2 := (N49_3Fin.continuousOn_toD hu).mono (subset_closure (s := half)) x hx
    refine ((OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt h2).congr (fun y hy => ?_) ?_)
    · exact (N49_3Fin.pt_toD hu (subset_closure hy)).symm
    · exact (N49_3Fin.pt_toD hu (subset_closure hx)).symm
  exact hc.isOpen_inter_preimage N17_2Far.isOpen_half h1

/-- Off a compact set a component which touches a free ray of the line is unbounded. -/
theorem free_ray {K : Set ℂ} (hK : IsCompact K) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hf : ∀ y : ℝ, σ * x ≤ σ * y → (y : ℂ) ∉ K) {z : ℂ}
    (hx : (x : ℂ) ∈ closure (connectedComponentIn (H \ K) z)) : ¬ Bornology.IsBounded (connectedComponentIn (H \ K) z) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set L : Set ℂ := (fun y : ℝ => (y : ℂ)) '' {y | σ * x ≤ σ * y} with hL
  have hLc : IsClosed L := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
  obtain ⟨δ, hδ, hd⟩ := Disjoint.exists_thickenings (s := K) (t := L) (disjoint_left.2 (by rintro _ hk ⟨y, hy, rfl⟩; exact hf y hy hk)) hK hLc
  set E : Set ℂ := {q | σ * x - δ / 2 < σ * q.re} ∩ {q | q.im < δ / 2} ∩ H with hE
  have hEc : Convex ℝ E := by
    refine Convex.inter (Convex.inter ?_ ?_) ?_
    · have : IsLinearMap ℝ fun q : ℂ => σ * q.re := ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩
      exact convex_halfSpace_gt this _
    · exact convex_halfSpace_lt Complex.imLm.isLinear _
    · exact convex_halfSpace_gt Complex.imLm.isLinear _
  have hEK : E ⊆ H \ K := fun q hq => ⟨hq.2, fun hk => by
    refine disjoint_left.1 hd (self_subset_thickening hδ _ hk) (mem_thickening_iff.2 ?_)
    have h1 : σ * x - δ / 2 < σ * q.re := hq.1.1
    have h2 : q.im < δ / 2 := hq.1.2
    have h3 : 0 < q.im := hq.2
    refine ⟨((σ * max (σ * x) (σ * q.re) : ℝ) : ℂ), ⟨_, ?_, rfl⟩, ?_⟩
    · show σ * x ≤ σ * (σ * _)
      rw [← mul_assoc, hσ2, one_mul]; exact le_max_left _ _
    · rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, abs_of_pos h3]
      have h4 : |q.re - σ * max (σ * x) (σ * q.re)| ≤ δ / 2 := by
        have : q.re - σ * max (σ * x) (σ * q.re) = σ * (σ * q.re - max (σ * x) (σ * q.re)) := by rw [mul_sub, ← mul_assoc, hσ2, one_mul]
        rw [this, abs_mul, hσa, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_max_right _ _)), sub_le_iff_le_add]
        exact max_le (by linarith) (by linarith)
      linarith⟩
  -- a common point
  obtain ⟨q, hq, hqO⟩ := mem_closure_iff.1 hx ({q | σ * x - δ / 2 < σ * q.re} ∩ {q | q.im < δ / 2})
    ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter (isOpen_lt Complex.continuous_im continuous_const))
    ⟨by show _ < σ * (x : ℂ).re; rw [Complex.ofReal_re]; linarith, by show (x : ℂ).im < _; rw [Complex.ofReal_im]; linarith⟩
  have hqE : q ∈ E := ⟨hq, (connectedComponentIn_subset _ _ hqO).1⟩
  rw [connectedComponentIn_eq hqO]
  have hsub : E ⊆ connectedComponentIn (H \ K) q := hEc.isPreconnected.subset_connectedComponentIn hqE hEK
  intro hb
  obtain ⟨M, hM⟩ := (hb.subset hsub).subset_closedBall 0
  have hy : ((σ * (|σ * x| + |M| + 1) : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I ∈ E := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show _ < σ * (_ : ℂ).re
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [← mul_assoc, hσ2, one_mul]
      linarith [le_abs_self (σ * x), abs_nonneg M]
    · show (_ : ℂ).im < _
      simp; linarith
    · show 0 < (_ : ℂ).im
      simp; linarith
  have h5 := mem_closedBall_zero_iff.1 (hM hy)
  have h6 := (Complex.abs_re_le_norm _).trans h5
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h6
  rw [abs_mul, hσa, one_mul, abs_of_pos (by positivity)] at h6
  linarith [le_abs_self M, abs_nonneg (σ * x)]

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b t : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
include h

theorem FU {z : ℂ} (hz : z ∈ H) : F (pt z) ∈ U := by rw [h.Ui]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem zero_off : pt 0 ∉ U := fun h0 => by
  obtain ⟨z, hz, e⟩ := h.sub h0
  rw [OnePoint.coe_injective e] at hz
  exact lt_irrefl (0:ℝ) hz

theorem Uo : IsOpen U := h.strip.1.1.1.2.1.1

/-- A point of the disk is on the past if its projection is. -/
theorem mem_past (ht : t ∈ Ico a b) {z : ℂ} (hz : z ∈ H) : coverIn u (F (pt z)) ∈ coverIn u '' (X '' Icc 0 t) ↔ z ∈ Kt F X a t := by
  rw [h.mem_K ht (le_of_lt hz)]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
    have hsI : s ∈ I := ⟨hs.1, hs.2.trans (ht.2.le.trans h.hb)⟩
    have h1 := h.inj _ (h.FU hz) s hsI e.symm
    exact ⟨s, ⟨(h.inside s hsI (h1 ▸ h.FU hz)).1, hs.2⟩, h1⟩
  · rintro ⟨s, hs, e⟩; exact ⟨_, ⟨s, ⟨h.ha.trans hs.1, hs.2⟩, rfl⟩, by rw [e]⟩

theorem Q_cont : ContinuousOn (fun z => coverIn u (F (pt z))) {z : ℂ | 0 ≤ z.im} := by
  refine h.cont.comp (h.Fc.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_shut.2 hz) fun z hz => ?_
  rw [h.Ucl]; exact ⟨_, mem_shut.2 hz, rfl⟩

theorem Q_open {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ H) : IsOpen ((fun z => coverIn u (F (pt z))) '' O) := by
  have h1 : IsOpen (F '' (pt '' O)) := by
    have e : F '' (pt '' O) = U ∩ InverseOn F (closure half) ⁻¹' (pt '' O) := by
      ext y; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨h.FU (hs hz), z, hz, (h.inv_F (mem_shut.2 (le_of_lt (hs hz)))).symm⟩
      · rintro ⟨hy, z, hz, e⟩
        refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
        rw [e]; exact (h.inv_spec (subset_closure hy)).2
    rw [e]
    exact (h.inv_cont.mono subset_closure).isOpen_inter_preimage h.Uo (OnePoint.isOpenMap_coe _ hO)
  have := P_open h.hu h1 (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact h.sub (h.FU (hs hz)))
  rwa [image_image, image_image] at this

include k

theorem PX (s : ℝ≥0) : coverIn u (X (κ s)) = toH u (r.tip s) := by rw [h.run]; exact P_run h.gen h.start k s

theorem Ppast (s : ℝ≥0) : coverIn u '' (X '' Icc 0 (κ s)) = toH u '' r.trace s := by rw [h.run]; exact past_eq h.gen h.start k s

theorem time_of (ht : t ∈ Ico a b) : ∃ s, κ s = t := k.surj t ⟨h.ha.trans ht.1, ht.2.trans_le h.hb⟩

/-- The projection of a point off the past is off the past. -/
theorem Q_off {s : ℝ≥0} (hs : κ s ∈ Ico a b) {z : ℂ} (hz : z ∈ H) (hK : z ∉ Kt F X a (κ s)) :
    coverIn u (F (pt z)) ∈ half \ toH u '' r.trace s :=
  ⟨P_half h.hu (h.sub (h.FU hz)), fun h1 => hK ((h.mem_past hs hz).1 (by rw [h.Ppast k]; exact h1))⟩

/-- **The surviving points.** -/
theorem surv {s : ℝ≥0} (hs : κ s ∈ Ico a b) {z : ℂ} (hz : z ∈ H) :
    z ∈ H \ fillH (Kt F X a (κ s)) ↔ coverIn u (F (pt z)) ∈ Dm u r s := by
  set K := Kt F X a (κ s) with hKd
  have hKc : IsCompact K := h.K_compact hs
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, K ⊆ ball (0:ℂ) R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hcl : closure K = K := hKc.isClosed.closure_eq
  constructor
  · intro h1
    -- a late visit
    obtain ⟨x, hx, hxU, hxR⟩ : ∃ x ∈ Ioo (κ s) b, X x ∈ U ∧ R ≤ ‖et F X x‖ := by
      have h2 := h.et_lim.eventually_ge_atTop R
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
      obtain ⟨δ, hδ, h2⟩ := h2
      have hm : max (κ s) (b - δ) < b := max_lt hs.2 (by linarith)
      obtain ⟨x, hx, hxU⟩ := h.dense (max (κ s) (b - δ)) b (hs.1.trans (le_max_left _ _)) hm le_rfl
      refine ⟨x, ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, hxU, h2 ?_ ⟨hs.1.trans ((le_max_left _ _).trans hx.1.le), hx.2⟩⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      have := (le_max_right (κ s) (b - δ)).trans_lt hx.1
      constructor <;> linarith [hx.2]
    have hxI : x ∈ Ico a b := ⟨hs.1.trans hx.1.le, hx.2⟩
    have hxH : et F X x ∈ H := (h.inU hxI).1 hxU
    have hV : IsPreconnected (H \ fillH K) := by
      have : H \ fillH K = _ := H_diff_fillH hR0 (show closure K ⊆ ball 0 R by rw [hcl]; exact hR)
      rw [this]; exact isPreconnected_connectedComponentIn
    have hx1 : et F X x ∈ H \ fillH K := HalfPlaneSep.mem_H_diff_fillH_of_le_norm hKc.isClosed hR0 hR hxH hxR
    have hoff : ∀ y ∈ H \ fillH K, y ∉ K := fun y hy hyK => hy.2 ⟨hy.1, Or.inl (subset_closure hyK)⟩
    set Q := fun z => coverIn u (F (pt z)) with hQ
    have hA : IsPreconnected (Q '' (H \ fillH K)) := hV.image _ (h.Q_cont.mono fun y hy => (show (0:ℝ) < y.im from hy.1).le)
    have hAs : Q '' (H \ fillH K) ⊆ half \ toH u '' r.trace s := by
      rintro _ ⟨y, hy, rfl⟩; exact h.Q_off k hs hy.1 (hoff y hy)
    -- the visit is in the region of the target
    obtain ⟨v, rfl⟩ := h.time_of k hxI
    have hxQ : Q (et F X (κ v)) = toH u (r.tip v) := by show coverIn u (F (pt _)) = _; rw [h.F_et hxI, h.PX k]
    have h3 : Q (et F X (κ v)) ∈ closure (Dm u r s) := by rw [hxQ]; exact tail h.whole h.gen h.hu (k.mono.lt_iff_lt.1 hx.1).le
    have h4 : insert (Q (et F X (κ v))) (Dm u r s) ⊆ Dm u r s := by
      refine in_dm h.whole h.hu ?_ (insert_subset (hAs ⟨_, hx1, rfl⟩) (dm_sub h.whole h.hu s)) ⟨_, mem_insert_of_mem _ (u_mem h.whole h.hu s), u_mem h.whole h.hu s⟩
      exact (dm_conn h.whole h.hu s).subset_closure (subset_insert _ _) (insert_subset h3 subset_closure)
    exact in_dm h.whole h.hu hA hAs ⟨_, ⟨_, hx1, rfl⟩, h4 (mem_insert _ _)⟩ ⟨z, h1, rfl⟩
  · intro h1
    have hzK : z ∉ K := fun hzK => (dm_sub h.whole h.hu s h1).2 (by rw [← h.Ppast k]; exact (h.mem_past hs hz).2 hzK)
    by_contra hn
    have hb : Bornology.IsBounded (connectedComponentIn (H \ K) z) := by
      by_contra hb; exact hn ((HalfPlaneSep.mem_H_diff_fillH_of_isClosed hKc.isClosed).2 ⟨⟨hz, hzK⟩, hb⟩)
    set O := connectedComponentIn (H \ K) z with hO
    have hzO : z ∈ O := mem_connectedComponentIn ⟨hz, hzK⟩
    have hOs : O ⊆ H \ K := connectedComponentIn_subset _ _
    have hOo : IsOpen O := (QuantumZipper.isOpen_H.sdiff hKc.isClosed).connectedComponentIn
    -- the boundary of the component is in the past
    have hfr : ∀ w ∈ closure O, w ∉ O → w ∈ K := fun w hw hwO => by
      by_contra hwK
      have hwi : 0 ≤ w.im := (closure_minimal (fun q hq => (show (0:ℝ) < q.im from (hOs hq).1).le)
        (isClosed_le continuous_const Complex.continuous_im) : closure O ⊆ {q : ℂ | 0 ≤ q.im}) hw
      rcases hwi.lt_or_eq with h2 | h2
      · have h3 : w ∈ connectedComponentIn (H \ K) w := mem_connectedComponentIn ⟨h2, hwK⟩
        obtain ⟨q, (h4 : q ∈ connectedComponentIn (H \ K) w), h5⟩ := mem_closure_iff.1 hw _ ((QuantumZipper.isOpen_H.sdiff hKc.isClosed).connectedComponentIn (x := w)) h3
        rw [hO, connectedComponentIn_eq h5, ← connectedComponentIn_eq h4] at hwO
        exact hwO h3
      · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext (by simp) (by simp [h2])⟩
        have hS : ∀ y : ℝ, (y : ℂ) ∈ K ↔ F (realPt y) ∈ X '' Icc a (κ s) := fun y => h.mem_K hs (by simp)
        have h0S : (0 : ℝ) ∈ {x : ℝ | F (realPt x) ∈ X '' Icc a (κ s)} :=
          ⟨a, ⟨le_rfl, hs.1⟩, by rw [show realPt 0 = pt 0 from N7_3Fin.realPt_zero]; exact h.F0.symm⟩
        have ho := h.ord _ hs
        rcases le_total 0 x with h3 | h3
        · exact free_ray hKc (Or.inl rfl) (x := x) (fun y hy hyK => hwK ((hS x).2 (ho.out h0S ((hS y).1 hyK) ⟨h3, by linarith⟩))) hw hb
        · exact free_ray hKc (Or.inr rfl) (x := x) (fun y hy hyK => hwK ((hS x).2 (ho.out ((hS y).1 hyK) h0S ⟨by linarith, h3⟩))) hw hb
    set Q := fun z => coverIn u (F (pt z)) with hQ
    have hcO : IsCompact (closure O) := hb.isCompact_closure
    have hOi : closure O ⊆ {q : ℂ | 0 ≤ q.im} := closure_minimal (fun q hq => (show (0:ℝ) < q.im from (hOs hq).1).le)
      (isClosed_le continuous_const Complex.continuous_im)
    have hB : IsClosed (Q '' closure O) := (hcO.image_of_continuousOn (h.Q_cont.mono hOi)).isClosed
    have hsub : Dm u r s ⊆ Q '' O := by
      refine (dm_conn h.whole h.hu s).subset_left_of_subset_union (h.Q_open hOo fun q hq => (hOs hq).1) hB.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (image_mono subset_closure hy)) (fun y hy => ?_) ⟨_, h1, _, hzO, rfl⟩
      by_cases h2 : y ∈ Q '' closure O
      · obtain ⟨w, hw, rfl⟩ := h2
        by_cases hwO : w ∈ O
        · exact Or.inl ⟨w, hwO, rfl⟩
        · refine absurd ?_ (dm_sub h.whole h.hu s hy).2
          rw [← h.Ppast k]
          obtain ⟨v, hv, e⟩ := (h.mem_K hs (hOi hw)).1 (hfr w hw hwO)
          exact ⟨_, ⟨v, ⟨h.ha.trans hv.1, hv.2⟩, rfl⟩, by rw [e]⟩
      · exact Or.inr h2
    obtain ⟨w, hw, e⟩ := hsub (u_mem h.whole h.hu s)
    have h2 := h.FU (hOs hw).1
    rw [P_eq_u h.hu e] at h2
    exact h.zero_off h2

/-- **The path is at once in the region of the exit.** -/
theorem visit {s : ℝ≥0} (hs : κ s ∈ Ico a b) {t : ℝ} (hst : κ s < t) (ht : t ≤ b) :
    ∃ x ∈ Ioo (κ s) t, X x ∈ U ∧ et F X x ∈ H \ fillH (Kt F X a (κ s)) := by
  obtain ⟨t', h1, h2⟩ := exists_between hst
  obtain ⟨v', rfl⟩ := h.time_of k ⟨hs.1.trans h1.le, h2.trans_le ht⟩
  obtain ⟨v, hv, hvD⟩ := enters h.whole h.gen h.hu (k.mono.lt_iff_lt.1 h1)
  have hne : X (κ v) ≠ pt 0 := by rw [h.run, k.run]; exact N57_2Fin.wp_ne _
  have hc : ContinuousAt (fun x => coverIn u (X x)) (κ v) := (N56_9Fin.coverIn_at h.hu hne).comp h.Xc.continuousAt
  have hv' : κ v ∈ Ioo (κ s) t := ⟨k.mono hv.1, (k.mono hv.2).trans h2⟩
  have hD : Dm u r s ∈ 𝓝 (coverIn u (X (κ v))) := (dm_open h.whole h.hu s).mem_nhds (by rw [h.PX k]; exact hvD)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (hc.eventually hD)
  obtain ⟨x, hx, hxU⟩ := h.dense (max (κ s) (κ v - ε)) (κ v) (hs.1.trans (le_max_left _ _)) (max_lt hv'.1 (by linarith)) (hv'.2.le.trans ht)
  have h4 := (le_max_left _ _).trans_lt hx.1
  have h5 := (le_max_right (κ s) (κ v - ε)).trans_lt hx.1
  have hxI : x ∈ Ico a b := ⟨hs.1.trans h4.le, (hx.2.trans hv'.2).trans_le ht⟩
  refine ⟨x, ⟨h4, hx.2.trans hv'.2⟩, hxU, (h.surv k hs ((h.inU hxI).1 hxU)).2 ?_⟩
  rw [h.F_et hxI]
  exact h3 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hx.2])

/-- **`survives`** at one time. -/
theorem survive {s : ℝ≥0} (hs : κ s ∈ Ico a b) :
    coverIn u '' activeRegion U (X b) (X '' Icc a (κ s)) = activeRegion half (pt u) (coverIn u '' (X '' Icc 0 (κ s))) ∩ coverIn u '' U := by
  rw [h.region hs, h.Ppast k, active_dm h.whole h.hu]
  ext y; constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(h.surv k hs hz.1).1 hz, _, h.FU hz.1, rfl⟩
  · rintro ⟨h1, z, hz, rfl⟩
    rw [h.Ui] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    exact ⟨_, ⟨_, ⟨w, (h.surv k hs hw).2 h1, rfl⟩, rfl⟩, rfl⟩

end Box

end IGBlueprint.Lib.N64_8Fin
