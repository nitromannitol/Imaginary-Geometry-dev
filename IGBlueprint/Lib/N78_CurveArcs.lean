import IGBlueprint.Lib.N29_5Curve
import IGBlueprint.Lib.N29_6Plain
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.N17_2Window

/-! Curves which are given by an injective continuous path on `[0, 1]`: their hitting times,
pieces, tails and joins in terms of the path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped unitInterval

namespace IGBlueprint.Lib.N78_Arc
open IGBlueprint IGBlueprint.Lib

lemma finish_ofFun {G : ℝ → Sph} (hG : ContinuousOn G unitInterval) :
    (Curve.ofFun G).finish = G 1 := by
  rw [N1_1.ofFun_eq_rawOf hG, N4_3Rep.finish_ofRaw]
  rfl

structure Arc (F : ℝ → Sph) : Prop where
  cont : ContinuousOn F (Icc 0 1)
  inj : InjOn F (Icc 0 1)

structure IsClock (F : ℝ → Sph) (τ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn τ (Icc 0 1)
  image : τ '' Icc 0 1 = Icc 0 1
  run : ∀ u ∈ Icc (0:ℝ) 1, (Curve.ofFun F).run (τ u) = F u

variable {F : ℝ → Sph} {τ : ℝ → ℝ}

lemma Arc.clock (h : Arc F) : ∃ τ, IsClock F τ := by
  obtain ⟨τ, h1, h2, h3⟩ := N29_5.exists_clock h.cont h.inj
  exact ⟨τ, h1, h2, h3⟩

lemma IsClock.mem (h : IsClock F τ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : τ u ∈ Icc (0:ℝ) 1 := by
  have := mem_image_of_mem τ hu
  rwa [h.image] at this

lemma IsClock.surj (h : IsClock F τ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ u ∈ Icc (0:ℝ) 1, τ u = t := by
  have : t ∈ τ '' Icc 0 1 := by rwa [h.image]
  exact this

lemma IsClock.zero (h : IsClock F τ) : τ 0 = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨a, ha, e⟩ := h.surj h0
  exact le_antisymm (e ▸ h.mono.monotoneOn h0 ha ha.1) (h.mem h0).1

lemma IsClock.one (h : IsClock F τ) : τ 1 = 1 := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨a, ha, e⟩ := h.surj h1
  refine le_antisymm (h.mem h1).2 ?_
  have := h.mono.monotoneOn ha h1 ha.2
  rwa [e] at this

lemma IsClock.start (h : IsClock F τ) : (Curve.ofFun F).start = F 0 := by
  have := h.run 0 (left_mem_Icc.2 zero_le_one)
  rwa [h.zero] at this

lemma IsClock.finish (h : IsClock F τ) : (Curve.ofFun F).finish = F 1 := by
  have := h.run 1 (right_mem_Icc.2 zero_le_one)
  rwa [h.one] at this

lemma IsClock.simple (h : IsClock F τ) (hF : Arc F) : (Curve.ofFun F).Simple := by
  intro s hs t ht e
  obtain ⟨u, hu, rfl⟩ := h.surj hs
  obtain ⟨v, hv, rfl⟩ := h.surj ht
  rw [h.run u hu, h.run v hv] at e
  rw [hF.inj hu hv e]

lemma IsClock.openTrace (h : IsClock F τ) : (Curve.ofFun F).openTrace = F '' Ioo 0 1 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surj (Ioo_subset_Icc_self ht)
    refine ⟨u, ⟨hu.1.lt_of_ne fun e => ?_, hu.2.lt_of_ne fun e => ?_⟩, (h.run u hu).symm⟩
    · rw [← e, h.zero] at ht
      exact lt_irrefl _ ht.1
    · rw [e, h.one] at ht
      exact lt_irrefl _ ht.2
  · rintro ⟨u, hu, rfl⟩
    have hu' := Ioo_subset_Icc_self hu
    refine ⟨τ u, ⟨?_, ?_⟩, h.run u hu'⟩
    · have := h.mono h0 hu' hu.1
      rwa [h.zero] at this
    · have := h.mono hu' h1 hu.2
      rwa [h.one] at this

lemma trace_ofFun (hF : Arc F) : (Curve.ofFun F).trace = F '' Icc 0 1 :=
  N5_2.trace_ofFun hF.cont

lemma IsClock.firstTime (h : IsClock F τ) {A : Set Sph} {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hA : F a ∈ A) (hlt : ∀ u ∈ Icc (0:ℝ) 1, u < a → F u ∉ A) :
    (Curve.ofFun F).firstTime A = τ a := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine mem_insert_of_mem _ ⟨h.mem ha, ?_⟩
    rwa [h.run a ha]
  · rintro t (rfl | ⟨ht, htA⟩)
    · exact (h.mem ha).2
    obtain ⟨u, hu, rfl⟩ := h.surj ht
    rw [h.run u hu] at htA
    exact h.mono.monotoneOn ha hu (not_lt.1 fun hc => hlt u hu hc htA)

lemma IsClock.firstTime_point (h : IsClock F τ) (hF : Arc F) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (Curve.ofFun F).firstTime {F a} = τ a :=
  h.firstTime ha rfl fun u hu hlt e => hlt.ne (hF.inj hu ha e)

lemma affine_mem {a b s : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : a + (b-a)*s ∈ Icc (0:ℝ) 1 := by
  have := (convex_Icc (0:ℝ) 1).add_smul_sub_mem ha hb hs
  rwa [smul_eq_mul, mul_comm] at this

lemma Arc.affine (hF : Arc F) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a < b) : Arc fun s => F (a + (b-a)*s) := by
  refine ⟨hF.cont.comp (by fun_prop) fun s hs => affine_mem ha hb hs, fun s hs t ht e => ?_⟩
  have h := hF.inj (affine_mem ha hb hs) (affine_mem ha hb ht) e
  exact mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h)

/-- Two arcs with the same ends, one inside the other, are the same curve. -/
lemma Arc.ofFun_eq {P G : ℝ → Sph} (hP : Arc P) (hG : Arc G)
    (hmem : ∀ u ∈ Icc (0:ℝ) 1, G u ∈ P '' Icc 0 1) (h0 : G 0 = P 0) (h1 : G 1 = P 1) :
    Curve.ofFun G = Curve.ofFun P :=
  N29_6.ofFun_eq_of_mem_arc hP.cont hP.inj hG.cont hG.inj hmem h0 h1

lemma IsClock.part (h : IsClock F τ) (hF : Arc F) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hab : a < b) :
    (Curve.ofFun F).part (τ a) (τ b) = Curve.ofFun fun s => F (a + (b-a)*s) := by
  have htab : τ a < τ b := h.mono ha hb hab
  have hmem : ∀ s ∈ Icc (0:ℝ) 1, τ a + (τ b - τ a)*s ∈ Icc (0:ℝ) 1 := fun s hs =>
    affine_mem (h.mem ha) (h.mem hb) hs
  have hkey : ∀ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc a b, τ u = τ a + (τ b - τ a)*s := fun s hs => by
    obtain ⟨u, hu, e⟩ := h.surj (hmem s hs)
    have h1 : τ a ≤ τ u := by
      rw [e]; exact le_add_of_nonneg_right (mul_nonneg (sub_pos.2 htab).le hs.1)
    have h2 : τ u ≤ τ b := by
      rw [e]
      have := mul_le_of_le_one_right (sub_pos.2 htab).le hs.2
      linarith
    exact ⟨u, ⟨(h.mono.le_iff_le ha hu).1 h1, (h.mono.le_iff_le hu hb).1 h2⟩, e⟩
  refine (hF.affine ha hb hab).ofFun_eq (G := fun s => (Curve.ofFun F).run (τ a + (τ b - τ a)*s))
    ⟨?_, fun s hs t ht e => ?_⟩ (fun s hs => ?_) ?_ ?_
  · exact (N1_2.continuousOn_run _).comp (by fun_prop) hmem
  · have e' := h.simple hF (hmem s hs) (hmem t ht) e
    exact mul_left_cancel₀ (sub_pos.2 htab).ne' (add_left_cancel e')
  · obtain ⟨u, hu, e⟩ := hkey s hs
    have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    have hba := sub_pos.2 hab
    refine ⟨(u - a)/(b - a), ⟨div_nonneg (sub_nonneg.2 hu.1) hba.le,
      (div_le_one hba).2 (by linarith [hu.2])⟩, ?_⟩
    show F (a + (b-a)*((u-a)/(b-a))) = (Curve.ofFun F).run (τ a + (τ b - τ a)*s)
    rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel, ← e, h.run u hu1]
  · show (Curve.ofFun F).run (τ a + (τ b - τ a)*0) = F (a + (b-a)*0)
    rw [mul_zero, add_zero, mul_zero, add_zero, h.run a ha]
  · show (Curve.ofFun F).run (τ a + (τ b - τ a)*1) = F (a + (b-a)*1)
    rw [mul_one, mul_one, add_sub_cancel, add_sub_cancel, h.run b hb]

lemma finish_part (c : Curve) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (c.part 0 t).finish = c.run t := by
  have h : ContinuousOn (fun s => c.run (0 + (t-0)*s)) unitInterval :=
    (N1_2.continuousOn_run c).comp (by fun_prop) fun s hs =>
      affine_mem (left_mem_Icc.2 zero_le_one) ht hs
  unfold Curve.part
  rw [finish_ofFun h]
  congr 1
  ring

/-- The tail behind the piece which ends at `F p`. -/
lemma IsClock.after (h : IsClock F τ) (hF : Arc F) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hp1 : p < 1) :
    (Curve.ofFun F).after ((Curve.ofFun F).part 0 (τ p))
      = Curve.ofFun fun s => F (p + (1-p)*s) := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpart : (Curve.ofFun F).part (τ p) 1 = Curve.ofFun fun s => F (p + (1-p)*s) := by
    have := h.part hF hp h1 hp1
    rwa [h.one] at this
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval,
      (Curve.ofFun F).part 0 t = (Curve.ofFun F).part 0 (τ p) ∧ (Curve.ofFun F).part t 1 = c :=
    ⟨_, τ p, h.mem hp, rfl, rfl⟩
  obtain ⟨t, ht, e1, e2⟩ := Classical.epsilon_spec hex
  have e3 := congrArg Curve.finish e1
  rw [finish_part _ ht, finish_part _ (h.mem hp)] at e3
  have e4 := h.simple hF ht (h.mem hp) e3
  rw [e4] at e2
  unfold Curve.after
  rw [← hpart]
  exact e2.symm

/-- Two arcs which meet in one common end make the arc which contains both. -/
lemma join_eq {G1 G2 H : ℝ → Sph} (hH : Arc H) (h1 : Arc G1) (h2 : Arc G2) (hm : G1 1 = G2 0)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, G1 u = G2 v → u = 1)
    (mem1 : ∀ u ∈ Icc (0:ℝ) 1, G1 u ∈ H '' Icc 0 1)
    (mem2 : ∀ u ∈ Icc (0:ℝ) 1, G2 u ∈ H '' Icc 0 1) (h0 : G1 0 = H 0) (h3 : G2 1 = H 1) :
    (Curve.ofFun G1).join (Curve.ofFun G2) = Curve.ofFun H := by
  obtain ⟨τ1, c1⟩ := h1.clock
  obtain ⟨τ2, c2⟩ := h2.clock
  set a := Curve.ofFun G1 with ha
  set b := Curve.ofFun G2 with hb
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hl : ∀ t ∈ Icc (0:ℝ) 1, t ≤ 1/2 → 2*t ∈ Icc (0:ℝ) 1 := fun t ht h =>
    ⟨by linarith [ht.1], by linarith⟩
  have hr : ∀ t ∈ Icc (0:ℝ) 1, ¬ t ≤ 1/2 → 2*t-1 ∈ Icc (0:ℝ) 1 := fun t ht h =>
    ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  have hab : a.run 1 = b.run 0 := by
    have e1 : a.run 1 = G1 1 := c1.finish
    have e2 : b.run 0 = G2 0 := c2.start
    rw [e1, e2, hm]
  have hcross : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, t ≤ 1/2 → ¬ u ≤ 1/2 →
      a.run (2*t) ≠ b.run (2*u-1) := by
    intro t ht u hu htl hul e
    obtain ⟨x, hx, ex⟩ := c1.surj (hl t ht htl)
    obtain ⟨y, hy, ey⟩ := c2.surj (hr u hu hul)
    rw [← ex, ← ey, c1.run x hx, c2.run y hy] at e
    have hx1 := hd x hx y hy e
    rw [hx1, hm] at e
    have hy0 := h2.inj hz hy e
    rw [← hy0, c2.zero] at ey
    exact hul (by linarith)
  have hJ : Arc fun t => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := by
    refine ⟨?_, fun t ht u hu e => ?_⟩
    · refine (continuous_if_le continuous_id continuous_const ?_ ?_ fun t ht => ?_).continuousOn
      · exact ((N17_2Window.continuous_run a).comp (by fun_prop)).continuousOn
      · exact ((N17_2Window.continuous_run b).comp (by fun_prop)).continuousOn
      · rw [show t = 1/2 from ht, show (2:ℝ)*(1/2) = 1 by norm_num, sub_self, hab]
    · split_ifs at e with p q q
      · have := c1.simple h1 (hl t ht p) (hl u hu q) e
        linarith
      · exact (hcross t ht u hu p q e).elim
      · exact (hcross u hu t ht q p e.symm).elim
      · have := c2.simple h2 (hr t ht p) (hr u hu q) e
        linarith
  refine hH.ofFun_eq hJ (fun t ht => ?_) ?_ ?_
  · split_ifs with p
    · obtain ⟨x, hx, ex⟩ := c1.surj (hl t ht p)
      rw [← ex, c1.run x hx]
      exact mem1 x hx
    · obtain ⟨y, hy, ey⟩ := c2.surj (hr t ht p)
      rw [← ey, c2.run y hy]
      exact mem2 y hy
  · rw [ite_eq_left (by norm_num : (0:ℝ) ≤ 1/2), mul_zero]
    have e1 : a.run 0 = G1 0 := c1.start
    rw [e1, h0]
  · rw [ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 1/2), show (2:ℝ)*1-1 = 1 by norm_num]
    have e1 : b.run 1 = G2 1 := c2.finish
    rw [e1, h3]

end IGBlueprint.Lib.N78_Arc
