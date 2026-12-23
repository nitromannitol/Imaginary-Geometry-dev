import IGBlueprint.Lib.N11_4TfeArc

/-! # Node 11.4, the third gate, `ReadStep`: the loop of the two flanks and the gate

`Ring`: two simple curves `C s` from `0` to the pole in the closed half plane, and a gate `F` from the one to the other. `lp`: the closed curve of the first parts of
the curves and the middle arc of the gate. Its inside `S` lies in the half plane, in the disc, and misses both curves (`off_all`); it is open and closed off the
curves and the arc (`sep`); if the near half of the gate is outside the far half is inside (`far_in`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap

structure Ring (C : Side → ℝ → Sph) (r : Side → ℝ) (F : ℂ → Sph) (R : ℝ) : Prop where
  cont : ∀ s, ContinuousOn (C s) (Icc 0 1)
  inj : ∀ s, InjOn (C s) (Icc 0 1)
  zero : ∀ s, C s 0 = pt 0
  one : ∀ s, C s 1 = pole
  sub : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, C s u ∈ closure half
  rt : ∀ s, r s ∈ Ioo (0 : ℝ) 1
  fc : ContinuousOn F withRails
  fi : InjOn F withRails
  fm : MapsTo F rect half
  e₀ : F 0 = C .left (r .left)
  e₁ : F Complex.I = C .right (r .right)
  rad : ∀ s, ∀ u ∈ Icc 0 (r s), ‖value (C s u)‖ ≤ R
  radF : ∀ z ∈ withRails, ‖value (F z)‖ ≤ R
  off : ∀ z ∈ rect, ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, F z ≠ C s u
  only : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc 0 (r s.opp), C s u = C s.opp v → v = 0

/-- The middle arc. -/
def mid (F : ℂ → Sph) (t : ℝ) : ℂ := value (F ((t : ℂ) * Complex.I))
/-- The two first parts, from the left rail to the right one. -/
def bks (C : Side → ℝ → Sph) (r : Side → ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1/2 then value (C .left ((1 - 2 * t) * r .left)) else value (C .right ((2 * t - 1) * r .right))

def lp (C : Side → ℝ → Sph) (r : Side → ℝ) (F : ℂ → Sph) : Set ℂ := arc (mid F) ∪ arc (bks C r)

/-- The inside. -/
def ins (C : Side → ℝ → Sph) (r : Side → ℝ) (F : ℂ → Sph) : Set Sph := pt '' jordanIn (lp C r F)

theorem tI_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * Complex.I ∈ transverse := ⟨⟨by simp, by simpa using ht⟩, by simp⟩

theorem tI_rect {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (t : ℂ) * Complex.I ∈ rect := ⟨by simp, by simpa using ht⟩

theorem trans_eq {z : ℂ} (hz : z ∈ transverse) : ((z.im : ℝ) : ℂ) * Complex.I = z := Complex.ext (by simpa using hz.2.symm) (by simp)

theorem val_inj {p q : Sph} (hp : p ≠ pole) (hq : q ≠ pole) (h : value p = value q) : p = q := by
  rw [← N17_2Chart.pt_value hp, ← N17_2Chart.pt_value hq, h]

/-- A set of finite points near the pole is not bounded. -/
theorem not_bdd {S : Set Sph} (hs : ∀ p ∈ S, p ≠ pole) (h : pole ∈ closure S) : ¬ Bornology.IsBounded (value '' S) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) R) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h1 : S ⊆ pt '' Metric.closedBall (0 : ℂ) R := fun p hp => ⟨value p, hR ⟨p, hp, rfl⟩, N17_2Chart.pt_value (hs p hp)⟩
  obtain ⟨z, -, e⟩ := closure_minimal h1 hK h
  exact OnePoint.coe_ne_infty _ e

namespace Ring
variable {C : Side → ℝ → Sph} {r : Side → ℝ} {F : ℂ → Sph} {R : ℝ} (h : Ring C r F R)
include h

theorem fin {s : Side} {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : C s u ≠ pole := fun e =>
  hu.2.ne (h.inj s ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (h.one s).symm))

theorem sub1 {s : Side} {u : ℝ} (hu : u ∈ Icc 0 (r s)) : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt (h.rt s).2⟩

theorem mid_zero : F ((0 : ℝ) * Complex.I) = C .left (r .left) := by rw [Complex.ofReal_zero, zero_mul, h.e₀]
theorem mid_one : F ((1 : ℝ) * Complex.I) = C .right (r .right) := by rw [Complex.ofReal_one, one_mul, h.e₁]

theorem rr (s : Side) : r s ∈ Icc 0 (r s) := ⟨(h.rt s).1.le, le_rfl⟩

/-- A point of the middle arc is an inner point of the gate or an end of it. -/
theorem mid_or {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * Complex.I ∈ rect ∨ ∃ s, F ((t : ℂ) * Complex.I) = C s (r s) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact Or.inr ⟨.left, h.mid_zero⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact Or.inr ⟨.right, h.mid_one⟩
  · exact Or.inl (tI_rect ⟨h0, h1⟩)

theorem mid_fin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : F ((t : ℂ) * Complex.I) ≠ pole := by
  rcases h.mid_or ht with k | ⟨s, e⟩
  · exact half_fin (h.fm k)
  · rw [e]; exact h.fin (h.sub1 (h.rr s))

theorem bks_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ s, ∃ u ∈ Icc 0 (r s), bks C r t = value (C s u) := by
  unfold bks
  split_ifs with k
  · refine ⟨.left, _, ⟨mul_nonneg (by linarith) (h.rt _).1.le, ?_⟩, rfl⟩
    nlinarith [ht.1, (h.rt .left).1]
  · rw [not_le] at k
    refine ⟨.right, _, ⟨mul_nonneg (by linarith) (h.rt _).1.le, ?_⟩, rfl⟩
    nlinarith [ht.2, (h.rt .right).1]

theorem bks_surj {s : Side} {u : ℝ} (hu : u ∈ Icc 0 (r s)) : value (C s u) ∈ arc (bks C r) := by
  have h0 := (h.rt s).1
  have h1 : u / r s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 h0.le, (div_le_one h0).2 hu.2⟩
  have h2 : u / r s * r s = u := div_mul_cancel₀ _ h0.ne'
  cases s
  · refine ⟨(1 - u / r .left) / 2, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
    rw [bks, ite_eq_left (by linarith [h1.1]), show 1 - 2 * ((1 - u / r .left) / 2) = u / r .left by ring, h2]
  · rcases h1.1.eq_or_lt with k | k
    · have hu0 : u = 0 := by rw [← h2, ← k, zero_mul]
      refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [bks, ite_eq_left le_rfl, hu0, h.zero, show (1 - 2 * (1/2 : ℝ)) * r .left = 0 by ring, h.zero]
    · refine ⟨(1 + u / r .right) / 2, ⟨by linarith, by linarith [h1.2]⟩, ?_⟩
      rw [bks, ite_eq_right (by linarith), show 2 * ((1 + u / r .right) / 2) - 1 = u / r .right by ring, h2]

theorem only' {u v : ℝ} (hu : u ∈ Icc 0 (r .left)) (hv : v ∈ Icc 0 (r .right)) (e : C .left u = C .right v) : u = 0 ∧ v = 0 :=
  ⟨h.only .right v ⟨hv.1, (h.sub1 hv).2.le⟩ u hu e.symm, h.only .left u ⟨hu.1, (h.sub1 hu).2.le⟩ v hv e⟩

theorem bks_arc : IsArcFrom (bks C r) (value (C .left (r .left))) (value (C .right (r .right))) := by
  have vc : ContinuousOn value {p : Sph | p ≠ pole} := N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)
  have p0 := (h.rt .left).1
  have p1 := (h.rt .right).1
  have m0 : ∀ t ∈ Icc (0 : ℝ) (1/2), (1 - 2 * t) * r .left ∈ Icc 0 (r .left) := fun t ht =>
    ⟨mul_nonneg (by linarith [ht.2]) p0.le, by nlinarith [ht.1]⟩
  have m1 : ∀ t ∈ Icc (1/2 : ℝ) 1, (2 * t - 1) * r .right ∈ Icc 0 (r .right) := fun t ht =>
    ⟨mul_nonneg (by linarith [ht.1]) p1.le, by nlinarith [ht.2]⟩
  have ic : ∀ s, Icc 0 (r s) ⊆ Icc (0 : ℝ) 1 := fun s u hu => ⟨hu.1, (h.sub1 hu).2.le⟩
  have c0 : ContinuousOn (fun t => value (C .left ((1 - 2 * t) * r .left))) (Icc 0 (1/2)) :=
    vc.comp ((h.cont .left).comp (by fun_prop) fun t ht => ic _ (m0 t ht)) fun t ht => h.fin (h.sub1 (m0 t ht))
  have c1 : ContinuousOn (fun t => value (C .right ((2 * t - 1) * r .right))) (Icc (1/2) 1) :=
    vc.comp ((h.cont .right).comp (by fun_prop) fun t ht => ic _ (m1 t ht)) fun t ht => h.fin (h.sub1 (m1 t ht))
  have half1 : bks C r (1/2) = value (C .right ((2 * (1/2) - 1) * r .right)) := by
    rw [bks, ite_eq_left le_rfl, show (1 - 2 * (1/2 : ℝ)) * r .left = 0 by ring, show (2 * (1/2 : ℝ) - 1) * r .right = 0 by ring, h.zero, h.zero]
  have e0 : EqOn (bks C r) (fun t => value (C .left ((1 - 2 * t) * r .left))) (Icc 0 (1/2)) := fun t ht => ite_eq_left ht.2
  have e1 : EqOn (bks C r) (fun t => value (C .right ((2 * t - 1) * r .right))) (Icc (1/2) 1) := fun t ht => by
    rcases ht.1.eq_or_lt with k | k
    · rw [← k]; exact half1
    · exact ite_eq_right (not_le.2 k)
  have i0 : ∀ s ∈ Icc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) (1/2), bks C r s = bks C r t → s = t := fun s hs t ht e => by
    rw [e0 hs, e0 ht] at e
    have := h.inj _ (ic _ (m0 s hs)) (ic _ (m0 t ht)) (val_inj (h.fin (h.sub1 (m0 s hs))) (h.fin (h.sub1 (m0 t ht))) e)
    linarith [mul_right_cancel₀ p0.ne' this]
  have i1 : ∀ s ∈ Icc (1/2 : ℝ) 1, ∀ t ∈ Icc (1/2 : ℝ) 1, bks C r s = bks C r t → s = t := fun s hs t ht e => by
    rw [e1 hs, e1 ht] at e
    have := h.inj _ (ic _ (m1 s hs)) (ic _ (m1 t ht)) (val_inj (h.fin (h.sub1 (m1 s hs))) (h.fin (h.sub1 (m1 t ht))) e)
    linarith [mul_right_cancel₀ p1.ne' this]
  have ix : ∀ s ∈ Icc (0 : ℝ) (1/2), ∀ t ∈ Icc (1/2 : ℝ) 1, bks C r s = bks C r t → s = t := fun s hs t ht e => by
    rw [e0 hs, e1 ht] at e
    obtain ⟨k0, k1⟩ := h.only' (m0 s hs) (m1 t ht) (val_inj (h.fin (h.sub1 (m0 s hs))) (h.fin (h.sub1 (m1 t ht))) e)
    have := (mul_eq_zero.1 k0).resolve_right p0.ne'
    have := (mul_eq_zero.1 k1).resolve_right p1.ne'
    linarith
  refine ⟨?_, fun s hs t ht e => ?_, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) ≤ 1 by norm_num)]
    exact (c0.congr e0).union_of_isClosed (c1.congr e1) isClosed_Icc isClosed_Icc
  · rcases le_total s (1/2) with k | k <;> rcases le_total t (1/2) with k' | k'
    · exact i0 s ⟨hs.1, k⟩ t ⟨ht.1, k'⟩ e
    · exact ix s ⟨hs.1, k⟩ t ⟨k', ht.2⟩ e
    · exact (ix t ⟨ht.1, k'⟩ s ⟨k, hs.2⟩ e.symm).symm
    · exact i1 s ⟨k, hs.2⟩ t ⟨k', ht.2⟩ e
  · rw [bks, ite_eq_left (by norm_num)]; congr 2; ring
  · rw [bks, ite_eq_right (by norm_num)]; congr 2; ring

theorem mid_arc : IsArcFrom (mid F) (value (C .left (r .left))) (value (C .right (r .right))) := by
  have vc : ContinuousOn value {p : Sph | p ≠ pole} := N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)
  refine ⟨vc.comp (h.fc.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun s hs => trans_sub (tI_mem hs)) fun s hs => h.mid_fin hs,
    fun s hs t ht e => ?_, congrArg value h.mid_zero, congrArg value h.mid_one⟩
  have := h.fi (trans_sub (tI_mem hs)) (trans_sub (tI_mem ht)) (val_inj (h.mid_fin hs) (h.mid_fin ht) e)
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero this)

theorem jordan : IsJordanCurve (lp C r F) := by
  refine isJordanCurve_arc_union h.mid_arc h.bks_arc ?_
  rintro _ ⟨⟨t, ht, rfl⟩, k⟩
  obtain ⟨v, hv, e⟩ := k
  obtain ⟨s, u, hu, e'⟩ := h.bks_mem hv
  rcases ht.1.eq_or_lt with rfl | h0
  · exact Or.inl (congrArg value h.mid_zero)
  rcases ht.2.eq_or_lt with rfl | h1
  · exact Or.inr (congrArg value h.mid_one)
  · exact absurd (val_inj (h.mid_fin ht) (h.fin (h.sub1 hu)) (e.symm.trans e')) (h.off _ (tI_rect ⟨h0, h1⟩) s u ⟨hu.1, (h.sub1 hu).2.le⟩)

/-- The points of the loop. -/
theorem lp_mem {z : ℂ} (hz : z ∈ lp C r F) : pt z ∈ F '' transverse ∨ ∃ s, ∃ u ∈ Icc 0 (r s), C s u = pt z := by
  rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨_, tI_mem ht, (N17_2Chart.pt_value (h.mid_fin ht)).symm⟩
  · obtain ⟨s, u, hu, e⟩ := h.bks_mem ht
    exact Or.inr ⟨s, u, hu, by rw [e]; exact (N17_2Chart.pt_value (h.fin (h.sub1 hu))).symm⟩

theorem lp_nonneg : ∀ z ∈ lp C r F, 0 ≤ z.im := fun z hz => by
  have : pt z ∈ closure half := by
    rcases h.lp_mem hz with ⟨w, hw, e⟩ | ⟨s, u, hu, e⟩
    · have : w = ((w.im : ℝ) : ℂ) * Complex.I := (trans_eq hw).symm
      rw [← e, this]
      rcases h.mid_or hw.1.2 with k | ⟨s, e'⟩
      · exact subset_closure (h.fm k)
      · rw [e']; exact h.sub s _ ⟨(h.rt s).1.le, (h.rt s).2.le⟩
    · rw [← e]; exact h.sub s u ⟨hu.1, (h.sub1 hu).2.le⟩
  exact N1_1.mem_closure_half this

theorem lp_rad : ∀ z ∈ lp C r F, ‖z‖ ≤ R := fun z hz => by
  have : z = value (pt z) := rfl
  rw [this]
  rcases h.lp_mem hz with ⟨w, hw, e⟩ | ⟨s, u, hu, e⟩ <;> rw [← e]
  · exact h.radF w hw.1
  · exact h.rad s u hu

/-- Points beyond the disc are outside. -/
theorem far_out {z : ℂ} (hz : R < ‖z‖) : z ∈ jordanOut (lp C r F) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (h.rad .left _ (h.rr _))
  have hS : IsPreconnected ((fun t : ℝ => (t : ℂ) * z) '' Ici 1) := isPreconnected_Ici.image _ (by fun_prop)
  refine subset_jordanOut_of_not_isBounded hS ?_ ?_ ⟨1, le_refl (1 : ℝ), by simp⟩
  · rintro _ ⟨t, ht, rfl⟩ k
    have h1 := h.lp_rad _ k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht)] at h1
    nlinarith [show (1 : ℝ) ≤ t from ht, norm_nonneg z]
  · intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    have h0 : 0 < ‖z‖ := hR.trans_lt hz
    have h2 : (1 : ℝ) ≤ max 1 ((|M| + 1) / ‖z‖) := le_max_left _ _
    have := hM ⟨_, h2, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h2)] at this
    have h3 : (|M| + 1) / ‖z‖ * ‖z‖ ≤ max 1 ((|M| + 1) / ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le
    rw [div_mul_cancel₀ _ h0.ne'] at h3
    linarith [le_abs_self M]

theorem ins_rad {p : Sph} (hp : p ∈ ins C r F) : ‖value p‖ ≤ R := by
  obtain ⟨z, hz, rfl⟩ := hp
  by_contra k
  exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) hz (h.far_out (not_le.1 k))

theorem ins_half : ins C r F ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, inn_pos h.jordan h.lp_nonneg hz, rfl⟩

theorem ins_conn : IsPreconnected (ins C r F) := (isPreconnected_jordanIn h.jordan).image _ OnePoint.continuous_coe.continuousOn

omit h in
theorem ins_trans {p : Sph} (hp : p ∈ ins C r F) : p ∉ F '' transverse := by
  obtain ⟨z, hz, rfl⟩ := hp
  rintro ⟨w, hw, e⟩
  rw [← trans_eq hw] at e
  refine hz.1 (Or.inl ⟨w.im, hw.1.2, ?_⟩)
  rw [mid, e]; rfl

/-- **The curves miss the inside.** -/
theorem off_all {p : Sph} (hp : p ∈ ins C r F) (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : C s u ≠ p := by
  obtain ⟨z, hz, rfl⟩ := hp
  intro e
  rcases le_or_gt u (r s) with k | k
  · refine hz.1 (Or.inr ?_)
    have := h.bks_surj (s := s) ⟨hu.1, k⟩
    rwa [e] at this
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun k => by
    rw [k, h.one] at e; exact OnePoint.coe_ne_infty _ e.symm
  have r0 := h.rt s
  have ic : Ioo (r s) 1 ⊆ Icc (0 : ℝ) 1 := fun v hv => ⟨(r0.1.trans hv.1).le, hv.2.le⟩
  have fn : ∀ v ∈ Ioo (r s) 1, C s v ≠ pole := fun v hv => h.fin ⟨(ic hv).1, hv.2⟩
  have hX : IsPreconnected (value '' (C s '' Ioo (r s) 1)) := by
    refine (isPreconnected_Ioo.image _ ((h.cont s).mono ic)).image _ ((N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).mono ?_)
    rintro _ ⟨v, hv, rfl⟩; exact fn v hv
  have out : value '' (C s '' Ioo (r s) 1) ⊆ jordanOut (lp C r F) := by
    refine subset_jordanOut_of_not_isBounded hX ?_ (not_bdd ?_ ?_)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ k
      have ev : pt (value (C s v)) = C s v := N17_2Chart.pt_value (fn v hv)
      have key : ∀ s', ∀ w ∈ Icc 0 (r s'), C s' w = C s v → False := by
        intro s' w hw e'
        by_cases hs : s' = s
        · subst hs
          have := h.inj _ ⟨hw.1, (h.sub1 hw).2.le⟩ (ic hv) e'
          linarith [hw.2, hv.1]
        · obtain rfl : s' = s.opp := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          have h0 := h.only s v (ic hv) w hw e'.symm
          rw [h0, h.zero, ← h.zero s] at e'
          have := h.inj _ ⟨le_rfl, zero_le_one⟩ (ic hv) e'
          linarith [r0.1, hv.1]
      rcases h.lp_mem k with ⟨w, hw, e'⟩ | ⟨s', w, hw, e'⟩ <;> rw [ev] at e'
      · rw [← trans_eq hw] at e'
        rcases h.mid_or hw.1.2 with k | ⟨s', e''⟩
        · exact h.off _ k s v (ic hv) e'
        · exact key s' _ (h.rr s') (e''.symm.trans e')
      · exact key s' w hw e'
    · rintro _ ⟨v, hv, rfl⟩; exact fn v hv
    · rw [← h.one s]
      have h1 : (1 : ℝ) ∈ closure (Ioo (r s) 1) := by rw [closure_Ioo r0.2.ne]; exact ⟨r0.2.le, le_rfl⟩
      exact (((h.cont s) 1 ⟨zero_le_one, le_rfl⟩).mono ic).mem_closure_image h1
  have hm := out ⟨_, ⟨u, ⟨k, hu1⟩, rfl⟩, rfl⟩
  rw [e] at hm
  exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) hz hm

theorem off_lp {Y : Set Sph} (hf : ∀ p ∈ Y, p ≠ pole) (ho : Disjoint Y (F '' transverse)) (hC : ∀ s, ∀ u ∈ Icc 0 (r s), C s u ∉ Y) :
    value '' Y ⊆ (lp C r F)ᶜ := by
  rintro _ ⟨p, hp, rfl⟩ k
  have := h.lp_mem k
  rw [N17_2Chart.pt_value (hf p hp)] at this
  rcases this with k | ⟨s, u, hu, e⟩
  · exact disjoint_left.1 ho hp k
  · exact hC s u hu (e ▸ hp)

/-- **The inside is open and closed off the first parts of the curves and the arc.** -/
theorem sep {Y : Set Sph} (hY : IsPreconnected Y) (hf : Y ⊆ half) (ho : Disjoint Y (F '' transverse)) (hC : ∀ s, ∀ u ∈ Icc 0 (r s), C s u ∉ Y)
    (hm : (Y ∩ ins C r F).Nonempty) : Y ⊆ ins C r F := by
  have hf' : ∀ p ∈ Y, p ≠ pole := fun p hp => half_fin (hf hp)
  have hv : IsPreconnected (value '' Y) := hY.image _ ((N10_8Fin.Wc.value_cont N17_2Comp.pole_not_mem_half).mono hf)
  obtain ⟨_, hq, z, hz, rfl⟩ := hm
  have := (subset_jordanIn_or_subset_jordanOut h.jordan hv (h.off_lp hf' ho hC)).resolve_right fun k =>
    disjoint_left.1 (disjoint_jordanIn_jordanOut _) hz (k ⟨_, hq, rfl⟩)
  exact fun p hp => ⟨value p, this ⟨p, hp, rfl⟩, N17_2Chart.pt_value (hf' p hp)⟩

theorem piece {T : Set ℂ} (ht : T ⊆ rect) (hT : IsPreconnected T) (h0 : ∀ z ∈ T, z.re ≠ 0) (hm : (F '' T ∩ ins C r F).Nonempty) : F '' T ⊆ ins C r F := by
  refine h.sep (hT.image _ (h.fc.mono (ht.trans rect_sub))) ?_ (disjoint_left.2 ?_) (fun s u hu => ?_) hm
  · rintro _ ⟨z, hz, rfl⟩; exact h.fm (ht hz)
  · rintro _ ⟨z, hz, rfl⟩; exact lo_off h.fi (ht hz) (h0 z hz)
  · rintro ⟨z, hz, e⟩; exact h.off z (ht hz) s u ⟨hu.1, (h.sub1 hu).2.le⟩ e

/-- **If the near half of the gate is outside, the far half is inside.** -/
theorem far_in (hn : F ⟨-2, 1/2⟩ ∉ ins C r F) : F '' Hi ⊆ ins C r F := by
  have hJ : value (F ⟨0, 1/2⟩) ∈ lp C r F := Or.inl ⟨1/2, ⟨by norm_num, by norm_num⟩, by
    rw [mid]; congr 2; exact Complex.ext (by simp) (by simp)⟩
  have ho : IsOpen (F '' rect) := open_img rect_open (h.fc.mono rect_sub) (h.fi.mono rect_sub) h.fm
  have hO : IsOpen (pt ⁻¹' (F '' rect)) := ho.preimage OnePoint.continuous_coe
  obtain ⟨z, ⟨w, hw, e⟩, hz⟩ := mem_closure_iff.1 (mem_closure_jordanIn h.jordan hJ) _ hO
    ⟨_, mid_rect, (N17_2Chart.pt_value (half_fin (h.fm mid_rect))).symm⟩
  have hS : F w ∈ ins C r F := ⟨z, hz, e.symm⟩
  rcases rect_cases hw with k | k | k
  · exact absurd (h.piece lo_sub lo_conn (fun z hz => hz.2.ne) ⟨_, ⟨w, k, rfl⟩, hS⟩ ⟨_, mid_lo, rfl⟩) hn
  · exact absurd (mem_image_of_mem F k) (ins_trans hS)
  · exact h.piece hi_sub hi_conn (fun z hz => hz.2.ne') ⟨_, ⟨w, k, rfl⟩, hS⟩

end Ring

end IGBlueprint.Lib.N11_4Tfe
