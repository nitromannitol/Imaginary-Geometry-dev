import IGBlueprint.Lib.N77_3FinFirstTub
import IGBlueprint.Lib.N13_2FinSJ

/-!
# Node 77.3, first clause: the chord of the bare word

`ray`: the straight path from a point to infinity. `sup_zero`: a chord without weights is close to each path with
positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### The path to infinity -/

/-- The straight path from a point to infinity. -/
def ray (w : ℂ) : Curve := (cv (fun t : ℝ => ((t : ℂ) - 1) * w⁻¹) (by fun_prop)).map exchange

theorem ray_facts {w : ℂ} (hw : w ∈ H) : (ray w).Simple ∧ (ray w).start = pt w ∧ (ray w).finish = pole ∧
    ∀ p ∈ (ray w).trace, p ≠ pole → ∃ z ∈ H, p = pt z ∧ ‖w‖ ≤ ‖z‖ ∧ (p ≠ pt w → ‖w‖ < ‖z‖) := by
  have hw0 : w ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  have hx : ContinuousOn exchange univ := N17_2Rev.continuous_exchange.continuousOn
  have hg : Continuous fun t : ℝ => ((t : ℂ) - 1) * w⁻¹ := by fun_prop
  have hinj : InjOn (fun t : ℝ => ((t : ℂ) - 1) * w⁻¹) (Icc 0 1) := fun x _ y _ e => by
    have := mul_right_cancel₀ (inv_ne_zero hw0) e
    exact_mod_cast sub_left_injective this
  obtain ⟨m1, m2, m3⟩ := N9_3Fin.map_facts' hK (c := cv _ hg) (subset_univ _) hx
  have ms : (ray w).Simple := N9_3Fin.simple_map' hK (cv_simple hg hinj) (subset_univ _) hx N7_1C.exchange_injective.injOn
  have r0 : (ray w).start = pt w := by
    show ((cv _ hg).map exchange).start = _
    rw [m1, cv_start, N6_3.exchange_pt (by simpa using hw0)]
    congr 1; simp
  have r1 : (ray w).finish = pole := by
    show ((cv _ hg).map exchange).finish = _
    rw [m2, cv_finish]
    simp only [Complex.ofReal_one, sub_self, zero_mul]
    exact N7_1C.exchange_zero
  refine ⟨ms, r0, r1, fun p hp hpp => ?_⟩
  rw [show (ray w).trace = _ from m3, cv_trace] at hp
  obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩ := hp
  have ht1 : t ≠ 1 := by
    rintro rfl
    refine hpp ?_
    simp only [Complex.ofReal_one, sub_self, zero_mul]
    exact N7_1C.exchange_zero
  have h1 : 0 < 1 - t := by have := ht.2.lt_of_ne ht1; linarith
  have h2 : ((t : ℂ) - 1) ≠ 0 := by
    intro h; exact ht1 (by exact_mod_cast sub_eq_zero.1 h)
  have e : -(((t : ℂ) - 1) * w⁻¹)⁻¹ = (((1 - t)⁻¹ : ℝ) : ℂ) * w := by
    have h3 : (1 - (t : ℂ)) ≠ 0 := by
      rw [← neg_ne_zero, neg_sub]; exact h2
    push_cast
    rw [mul_inv, inv_inv, ← neg_mul, ← inv_neg, neg_sub]
  have e2 : exchange (pt (((t : ℂ) - 1) * w⁻¹)) = pt ((((1 - t)⁻¹ : ℝ) : ℂ) * w) := by
    rw [N6_3.exchange_pt (mul_ne_zero h2 (inv_ne_zero hw0)), e]
  have h4 : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ h1).2 (by linarith [ht.1])
  have h5 : ‖(((1 - t)⁻¹ : ℝ) : ℂ) * w‖ = (1 - t)⁻¹ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨_, ?_, e2, ?_, fun hne => ?_⟩
  · show 0 < ((((1 - t)⁻¹ : ℝ) : ℂ) * w).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 h1) hw
  · rw [h5]; nlinarith
  · rw [h5]
    have h6 : t ≠ 0 := by
      rintro rfl
      refine hne ?_
      show exchange (pt ((((0 : ℝ) : ℂ) - 1) * w⁻¹)) = pt w
      rw [e2]; simp
    have h7 : 1 < (1 - t)⁻¹ := (one_lt_inv₀ h1).2 (by have := ht.1.lt_of_ne (Ne.symm h6); linarith)
    nlinarith

/-! ### Near infinity -/

/-- The outside of a disk. -/
def far (ρ : ℝ) : Set Sph := (pt '' closedBall (0 : ℂ) ρ)ᶜ

theorem far_open (ρ : ℝ) : IsOpen (far ρ) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl

theorem pole_far (ρ : ℝ) : pole ∈ far ρ := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e

theorem pt_far {ρ : ℝ} {z : ℂ} : pt z ∈ far ρ ↔ ρ < ‖z‖ := by
  constructor
  · intro h
    by_contra h1
    exact h ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
  · rintro h ⟨w, hw, e⟩
    rw [pt_injective e] at hw
    exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 h)

theorem far_small {O : Set Sph} (hO : IsOpen O) (h : pole ∈ O) : ∃ ρ > 0, far ρ ⊆ O := by
  have h2 : IsCompact ((pt ⁻¹' O)ᶜ) := ((OnePoint.isOpen_iff_of_mem h).1 hO).2
  obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun p hp => ?_⟩
  by_contra hpO
  have hpp : p ≠ pole := fun e => hpO (e ▸ h)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpp
  have h3 := mem_closedBall_zero_iff.1 (hR (show z ∈ (pt ⁻¹' O)ᶜ from hpO))
  exact absurd (pt_far.1 hp) (not_lt.2 (h3.trans (le_max_left _ _)))

theorem low_pt {L : ℝ} {z : ℂ} : low L (pt z) ↔ ‖z‖ < Real.exp L := by
  by_cases h : z = 0
  · subst h
    exact ⟨fun _ => by rw [norm_zero]; exact Real.exp_pos _, fun _ => .inl rfl⟩
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 h
    refine Iff.trans ⟨fun h1 => ?_, fun h1 => .inr ⟨OnePoint.coe_ne_infty z, h1⟩⟩ (Real.log_lt_iff_lt_exp hn)
    exact (h1.resolve_left fun e => h (pt_injective e)).2

theorem high_pt {L : ℝ} {z : ℂ} : high L (pt z) ↔ Real.exp L < ‖z‖ := by
  by_cases h : z = 0
  · subst h
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rcases h1 with h1 | h1
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · exact absurd rfl h1.1
    · rw [norm_zero] at h1; exact absurd h1 (Real.exp_pos _).not_gt
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 h
    refine Iff.trans ⟨fun h1 => ?_, fun h1 => .inr ⟨fun e => h (pt_injective e), h1⟩⟩ (Real.lt_log_iff_exp_lt hn)
    exact (h1.resolve_left (OnePoint.coe_ne_infty z)).2

theorem at_pt {L : ℝ} {z : ℂ} : pt z ∈ atLevel L ↔ ‖z‖ = Real.exp L := by
  show ¬ high L (pt z) ∧ ¬ low L (pt z) ↔ _
  rw [low_pt, high_pt, not_lt, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### The support for words without weights -/

/-- The chord is close to each path in the open half-plane. -/
def Supp (k : ℝ) (v : Word) : Prop := ∀ a, Middle a → ∀ ε > 0, chordal k v {C | a.fd C < ε} ≠ 0

theorem fd_small {ε : ℝ} (hε : 0 < ε) {P : Set Sph} (hP : P ⊆ ball pole (ε / Real.pi)) {c c' : Curve}
    (h : c.trace ⊆ P) (h' : c'.trace ⊆ P) : c.fd c' ≤ ε := by
  have h0 := (small_nbhd (Q := univ) isOpen_univ hε pole).2.2
  have h1 : ∀ x ∈ P, ∀ y ∈ P, sdist x y ≤ ε := fun x hx y hy => h0 x ⟨mem_univ _, hP hx⟩ y ⟨mem_univ _, hP hy⟩
  refine (N17_2Glue.fd_le_sDiam h h' ⟨ε, ?_⟩).trans (Real.sSup_le ?_ hε.le)
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact h1 x hx y hy
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact h1 x hx y hy

theorem fd_join {a b a' b' : Curve} (h : a.finish = b.start) (h' : a'.finish = b'.start) {ε : ℝ}
    (h1 : a.fd a' ≤ ε) (h2 : b.fd b' ≤ ε) : (a.join b).fd (a'.join b') ≤ ε := by
  have h3 := CurveMeas.dist_join_le h h'
  rw [CurveBorel.dist_eq_fd, CurveBorel.dist_eq_fd, CurveBorel.dist_eq_fd] at h3
  exact h3.trans (max_le h1 h2)

theorem total_zero {S : Shp} {σ : Vals S} (h : ∀ s j, σ s j = 0) (s : Side) : (S.word σ).total s = 0 := by
  rw [total_list, Shp.atSide]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h s 0
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
    simp [jmp, h]

theorem sup_zero {k : ℝ} (hk : ordinary k) (hk4 : k ≤ 4) {S : Shp} {σ : Vals S} (h0 : ∀ s j, σ s j = 0) :
    Supp k (S.word σ) := by
  intro a ha ε hε
  have hσ : ∀ s j, avoid k ≤ σ s j := fun s j => by rw [h0]; unfold avoid; linarith
  set e := ε / 2 with he
  have he0 : 0 < e := by positivity
  have hac := N17_2Window.continuous_run a
  -- a neighborhood of infinity
  obtain ⟨ρ, hρ, hρs⟩ := far_small (O := ball pole (e / Real.pi)) isOpen_ball (mem_ball_self (by positivity))
  obtain ⟨t₁, ht₁, htP⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, a.run '' Icc t 1 ⊆ far ρ := by
    have h1 : ∀ᶠ v in 𝓝 (1 : ℝ), a.run v ∈ far ρ := (hac.tendsto 1).eventually ((far_open ρ).mem_nhds (by
      rw [show a.run 1 = pole from ha.1.2.1]; exact pole_far ρ))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨max (1 / 2) (1 - η / 2), ⟨by positivity, max_lt (by norm_num) (by linarith)⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine h2 ?_
    have h3 := (le_max_right _ _).trans hv.1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hv.2])]
    linarith
  obtain ⟨M₀, hM₀, hM₀s⟩ := far_small (O := (a.run '' Icc 0 t₁)ᶜ) (isCompact_Icc.image hac).isClosed.isOpen_compl (by
    rintro ⟨v, hv, e'⟩
    have := ha.2.1 ⟨hv.1, hv.2.trans ht₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e'.trans ha.1.2.1.symm)
    linarith [hv.2, ht₁.2])
  set M := max M₀ ρ + 1 with hM
  have hM0 : 0 < M := by positivity
  set L := Real.log M with hL
  have hLe : Real.exp L = M := Real.exp_log hM0
  have hMρ : ρ < M := by have := le_max_right M₀ ρ; linarith
  -- the path up to the level
  obtain ⟨τ, hτ, hτA, hτL⟩ := (lv_low L).first (c := a) (by rw [ha.1.1]; exact low_origin _)
    (by rw [ha.1.2.1]; exact high_end _)
  have hτ₁ : t₁ ≤ τ := by
    by_contra h1
    have h2 : a.run τ ∉ far M₀ := fun h3 => hM₀s h3 ⟨τ, ⟨hτ.1.le, (not_le.1 h1).le⟩, rfl⟩
    have h3 : a.run τ ≠ pole := fun h4 => h2 (h4 ▸ pole_far _)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h3
    have h4 : pt z = a.run τ := hz
    rw [← h4] at h2 hτA
    refine h2 (pt_far.2 ?_)
    rw [at_pt.1 hτA, hLe]
    have := le_max_left M₀ ρ; linarith
  obtain ⟨e1, e2⟩ := split_simple ha.2.1 le_rfl hτ.1 hτ.2
  rw [N1_1.part_zero_one] at e2
  set c := a.part 0 τ with hc
  have cs : c.Simple := N4_5B.simple_part ha.2.1 le_rfl hτ.1 hτ.2.le
  have ct : c.trace = a.run '' Icc 0 τ := N15_1.trace_part a le_rfl hτ.1.le hτ.2.le
  have c0 : c.start = pt 0 := by rw [hc, N31_6.start_part]; exact ha.1.1
  have c1 : c.finish = a.run τ := N31_6.finish_part a 0 τ
  have clow : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ∈ {p | low L p} := fun u hu => by
    have h1 : c.run u ∈ c.trace := ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
    rw [ct] at h1
    obtain ⟨v, hv, h2⟩ := h1
    rcases hv.2.lt_or_eq with h3 | h3
    · rw [← h2]; exact hτL v ⟨hv.1, h3⟩
    · rw [h3, ← c1] at h2
      have := cs ⟨zero_le_one, le_rfl⟩ ⟨hu.1, hu.2.le⟩ h2
      exact absurd this hu.2.ne'
  have csub : c.run '' Ioc 0 1 ⊆ half := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : c.run u ∈ c.trace := ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩
    rw [ct] at h1
    obtain ⟨v, hv, h2⟩ := h1
    rw [← h2]
    refine ha.2.2 ⟨v, ⟨hv.1.lt_of_ne fun h3 => ?_, hv.2.trans_lt hτ.2⟩, rfl⟩
    rw [← h3, show a.run 0 = pt 0 from ha.1.1, ← c0] at h2
    exact hu.1.ne (cs ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩ h2)
  have cfin : c.finish ∈ half := csub ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  have hho : IsOpen (half : Set Sph) := N1_1.isOpen_half
  obtain ⟨l₁, V₁, q₁, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := (lv_low L).exists_list cs clow
    (fun V hV hfV => by
      obtain ⟨q, q0, q1, q2, q3, q4⟩ := across (s := 1) one_ne_zero (by rw [c1]; exact hτA) cfin hV hfV
      have q5 : ∀ p ∈ q.trace, p ≠ q.start → high L p := fun p hp hne => by
        obtain ⟨x1, -, x3⟩ := q4 p hp hne
        exact .inr ⟨x1, by linarith⟩
      exact ⟨q, q0, q5 _ (finish_mem q) (by rw [q0]; exact q1), q2, q3, q5⟩)
    (hho.union (lv_low L).oL) (tail_half csub (by rw [c0]; exact low_origin _)) he0
  have q1H : q₁.trace ⊆ half := fun p hp => by
    by_cases h : p = q₁.start
    · rw [h, ← u4]; exact cfin
    · exact (u6 hp).resolve_right fun h' => low_high h' (u9 p hp h)
  have sd1 : Stub (c.join q₁) := ⟨u7, by rw [start_join u4, c0], ext_sub u4 u7 csub q1H⟩
  have hN1 : IsOpen ({p | high L p} ∩ {pole}ᶜ) := (lv_low L).oH.inter isOpen_compl_singleton
  have hKm : Met (atL id L) := by
    have := met_first N7_3Fin.Emb.id rfl (-L); rwa [neg_neg] at this
  refine restart_pos hk hσ hKm (G := {b | Trk (l₁ ++ [V₁]) b ∧ IsA id (-L) b}) (fun hnull => ?_) ?_
  · refine follow_all hk hσ (fun V hV => (u1 V hV).1) sd1 u8 hN1
      ⟨by rw [finish_join u4]; exact u5, fun h => pole_half (h ▸ sd1.finish_mem)⟩
      (measure_mono_null (fun X hX => ?_) (measure_union_null hnull (ae_iff.1 (ae_mid hk hσ))))
    by_cases hm : Middle X
    swap; · exact Or.inr hm
    have hA := isA_of N7_3Fin.Emb.id rfl (n := -L) hm
    rw [neg_neg] at hA
    refine Or.inl ⟨?_, hA⟩
    have hth : X.through (atL id L) = X.through (atLevel L) :=
      through_congr fun t ht => ⟨fun h => h.2, fun h => ⟨hm.1.2.2 ⟨t, ht, rfl⟩, h⟩⟩
    show Trk (l₁ ++ [V₁]) (X.through (atL id L))
    rw [hth]
    exact (lv_low L).cross (N := {p | high L p} ∩ {pole}ᶜ) u2 inter_subset_left hm.2.1
      (by rw [hm.1.1]; exact low_origin _) (by rw [hm.1.2.1]; exact fun h => h.1 (high_end _))
      (by rw [hm.1.2.1]; exact fun h => h.2 rfl) hX
  · rintro b ⟨hb, hA⟩ sb
    obtain ⟨h, r, hs⟩ := exists_slit sb
    refine ⟨h, r, hs, ?_⟩
    have hA1 := hA.fin
    have hA2 := hA.low
    simp only [neg_neg, id] at hA1 hA2
    have hf := hs.fine sb
    have hU : h '' half = half \ b.trace := hs.chart.1.1.2.2.1.image_eq
    obtain ⟨w, hw, hwb⟩ := sb.finish_mem
    have hwM : ‖w‖ = M := by rw [← hwb, at_pt, hLe] at hA1; exact hA1
    obtain ⟨r1, r2, r3, r4⟩ := ray_facts hw
    have hbM : ∀ z, pt z ∈ b.trace → ‖z‖ ≤ M := by
      rintro z ⟨u, hu, e'⟩
      rcases hu.2.lt_or_eq with h1 | h1
      · have h2 := hA2 u ⟨hu.1, h1⟩
        rw [e', low_pt, hLe] at h2
        exact h2.le
      · rw [h1, show b.run 1 = pt w from hwb.symm] at e'
        rw [← pt_injective e', hwM]
    have ho : (ray w).openTrace ⊆ h '' half := by
      rw [hU]
      rintro _ ⟨u, hu, rfl⟩
      have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
      have n1 : (ray w).run u ≠ pole := fun e' => hu.2.ne
        (r1 huI ⟨zero_le_one, le_rfl⟩ (e'.trans r3.symm))
      have n2 : (ray w).run u ≠ pt w := fun e' => hu.1.ne'
        (r1 huI ⟨le_rfl, zero_le_one⟩ (e'.trans r2.symm))
      obtain ⟨z, hz, e', -, h2⟩ := r4 _ ⟨u, huI, rfl⟩ n1
      rw [e']
      refine ⟨mem_half.2 hz, fun h3 => ?_⟩
      have := h2 n2
      linarith [hbM z h3]
    obtain ⟨m1, m2⟩ := hf.lift_mid r1 (by rw [r2, hs.chart.2.1, hwb]) (by rw [r3, hs.chart.2.2]) ho
    have hV := pull_spec hf.cont (far_open ρ)
    have hrP : (ray w).trace ⊆ far ρ := fun p hp => by
      by_cases h1 : p = pole
      · rw [h1]; exact pole_far ρ
      · obtain ⟨z, -, rfl, h2, -⟩ := r4 p hp h1
        exact pt_far.2 (by linarith)
    have hW0 : ∀ s, (cutW (r := r) (hr := hs.pos) (hm := hs.mono) σ) s 0 = 0 := fun s => rfl
    have hWσ := cutW_ge hk hσ (r := r) (hr := hs.pos) (hm := hs.mono)
    have hWz : ∀ s j, (cutW (r := r) (hr := hs.pos) (hm := hs.mono) σ) s j = 0 := fun s j => by
      refine Fin.cases rfl (fun i => ?_) j
      exact h0 s i
    rw [cutD, tl_chordal hk.1 _ hW0]
    have key := live_tube hk (Shp.legal _ fun s j => (avoid_gt' hk).trans_le (hWσ s j)) (total_zero hWz) m1 hV.1
      (fun p hp => (hV.2 p (m1.1.2.2 hp)).2 (hrP (by
        rw [← m2, (map_facts m1.1.2.2 hf.cont).2.2]; exact ⟨p, hp, rfl⟩)))
    refine fun hz => key (measure_mono_null (fun C hC => ?_) (measure_union_null hz (ae_iff.1 (ae_mid hk hWσ))))
    by_cases hm : Middle C
    swap; · exact Or.inr hm
    refine Or.inl ?_
    have hCf := map_facts hm.1.2.2 hf.cont
    have hj : b.finish = (C.map h).start := by rw [hCf.1, hm.1.1, hs.chart.2.1]
    show a.fd (b.join (C.map h)) < ε
    rw [e2]
    refine (fd_join e1 hj (Trk.close he0.le (fun V hV => (u1 V hV).2.2) u3 hb) (fd_small he0 hρs ?_ ?_)).trans_lt
      (by linarith)
    · rw [N15_1.trace_part a hτ.1.le hτ.2.le le_rfl]
      exact (image_mono (Icc_subset_Icc_left hτ₁)).trans htP
    · rw [hCf.2.2]
      rintro _ ⟨p, hp, rfl⟩
      exact (hV.2 p (hm.1.2.2 hp)).1 (hC hp)

end IGBlueprint.Lib.N77_3Fin.Sup
